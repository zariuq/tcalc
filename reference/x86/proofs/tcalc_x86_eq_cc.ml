(* ========================================================================= *)
(* HOL Light machine-code verification of congruence-closure fixed-point     *)
(* engine tcalc_x86_eq_cc_close in build/tcalc_x86_eq.o:                     *)
(*   - Slice 14: tcalc_x86_eq_cc_close [0x068d .. 0x0991) (772 bytes)        *)
(* Composes TCALC_X86_EQ_DEREF_CORRECT, TCALC_X86_EQ_UF_FIND_CORRECT, and    *)
(* TCALC_X86_EQ_UF_UNION_CORRECT, plus algebraic invariants:                 *)
(*   - EQ_CC_CLOSE_PRESERVES_DECR (canonical decreasing UF forest)           *)
(*   - EQ_CC_CLOSE_FIXPOINT_CONGRUENT (congruence closure on active APPs)    *)
(* ========================================================================= *)

let tcalc_x86_eq_cc_close_mc =
  assert_elf_slice "tcalc_x86_eq_cc_close_mc" tcalc_x86_core_object 0x068d
[
  0x53;                                     (* 0x068d (+0x000): push   %rbx *)
  0x55;                                     (* 0x068e (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x068f (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x0691 (+0x004): push   %r13 *)
  0x41; 0x56;                               (* 0x0693 (+0x006): push   %r14 *)
  0x41; 0x57;                               (* 0x0695 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                   (* 0x0697 (+0x00a): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0x069b (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                         (* 0x069e (+0x011): mov    %rsi,%rbp *)
  0x8b; 0x83; 0xd8; 0x00; 0x00; 0x00;       (* 0x06a1 (+0x014): mov    0xd8(%rbx),%eax *)
  0x89; 0x44; 0x24; 0x0c;                   (* 0x06a7 (+0x01a): mov    %eax,0xc(%rsp) *)
  0x4c; 0x8b; 0x65; 0x00;                   (* 0x06ab (+0x01e): mov    0x0(%rbp),%r12 *)
  0x4d; 0x85; 0xe4;                         (* 0x06af (+0x022): test   %r12,%r12 *)
  0x0f; 0x84; 0xc3; 0x02; 0x00; 0x00;       (* 0x06b2 (+0x025): je     0x97b (+0x2ee) *)
  0x48; 0x3b; 0x45; 0x08;                   (* 0x06b8 (+0x02b): cmp    0x8(%rbp),%rax *)
  0x0f; 0x87; 0xb9; 0x02; 0x00; 0x00;       (* 0x06bc (+0x02f): ja     0x97b (+0x2ee) *)
  0x4c; 0x8b; 0x6d; 0x30;                   (* 0x06c2 (+0x035): mov    0x30(%rbp),%r13 *)
  0x4d; 0x85; 0xed;                         (* 0x06c6 (+0x039): test   %r13,%r13 *)
  0x0f; 0x84; 0xac; 0x02; 0x00; 0x00;       (* 0x06c9 (+0x03c): je     0x97b (+0x2ee) *)
  0x48; 0x8b; 0x55; 0x48;                   (* 0x06cf (+0x042): mov    0x48(%rbp),%rdx *)
  0x48; 0x85; 0xd2;                         (* 0x06d3 (+0x046): test   %rdx,%rdx *)
  0x0f; 0x84; 0x9f; 0x02; 0x00; 0x00;       (* 0x06d6 (+0x049): je     0x97b (+0x2ee) *)
  0x31; 0xc9;                               (* 0x06dc (+0x04f): xor    %ecx,%ecx *)
  0x3b; 0x4c; 0x24; 0x0c;                   (* 0x06de (+0x051): cmp    0xc(%rsp),%ecx *)
  0x73; 0x0f;                               (* 0x06e2 (+0x055): jae    0x6f3 (+0x066) *)
  0x41; 0x89; 0x0c; 0x8c;                   (* 0x06e4 (+0x057): mov    %ecx,(%r12,%rcx,4) *)
  0xc7; 0x04; 0x8a; 0x00; 0x00; 0x00; 0x00; (* 0x06e8 (+0x05b): movl   $0x0,(%rdx,%rcx,4) *)
  0xff; 0xc1;                               (* 0x06ef (+0x062): inc    %ecx *)
  0xeb; 0xeb;                               (* 0x06f1 (+0x064): jmp    0x6de (+0x051) *)
  0x41; 0xbe; 0x01; 0x00; 0x00; 0x00;       (* 0x06f3 (+0x066): mov    $0x1,%r14d *)
  0x44; 0x3b; 0x74; 0x24; 0x0c;             (* 0x06f9 (+0x06c): cmp    0xc(%rsp),%r14d *)
  0x73; 0x45;                               (* 0x06fe (+0x071): jae    0x745 (+0x0b8) *)
  0x44; 0x89; 0xf0;                         (* 0x0700 (+0x073): mov    %r14d,%eax *)
  0x48; 0x8d; 0x0c; 0x80;                   (* 0x0703 (+0x076): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                   (* 0x0707 (+0x07a): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                         (* 0x070b (+0x07e): add    (%rbx),%rcx *)
  0x0f; 0xb6; 0x11;                         (* 0x070e (+0x081): movzbl (%rcx),%edx *)
  0x83; 0xfa; 0x03;                         (* 0x0711 (+0x084): cmp    $0x3,%edx *)
  0x74; 0x05;                               (* 0x0714 (+0x087): je     0x71b (+0x08e) *)
  0x83; 0xfa; 0x04;                         (* 0x0716 (+0x089): cmp    $0x4,%edx *)
  0x75; 0x25;                               (* 0x0719 (+0x08c): jne    0x740 (+0x0b3) *)
  0x48; 0x89; 0xdf;                         (* 0x071b (+0x08e): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                         (* 0x071e (+0x091): mov    %r14d,%esi *)
  0xe8; 0x02; 0xf9; 0xff; 0xff;             (* 0x0721 (+0x094): call   0x0028 (.Leq_deref) *)
  0x44; 0x39; 0xf0;                         (* 0x0726 (+0x099): cmp    %r14d,%eax *)
  0x74; 0x15;                               (* 0x0729 (+0x09c): je     0x740 (+0x0b3) *)
  0x4c; 0x89; 0xe7;                         (* 0x072b (+0x09e): mov    %r12,%rdi *)
  0x48; 0x8b; 0x75; 0x08;                   (* 0x072e (+0x0a1): mov    0x8(%rbp),%rsi *)
  0x44; 0x89; 0xf2;                         (* 0x0732 (+0x0a5): mov    %r14d,%edx *)
  0x89; 0xc1;                               (* 0x0735 (+0x0a8): mov    %eax,%ecx *)
  0x4c; 0x8b; 0x45; 0x48;                   (* 0x0737 (+0x0aa): mov    0x48(%rbp),%r8 *)
  0xe8; 0xc8; 0xf9; 0xff; 0xff;             (* 0x073b (+0x0ae): call   0x0108 (.Leq_uf_union) *)
  0x41; 0xff; 0xc6;                         (* 0x0740 (+0x0b3): inc    %r14d *)
  0xeb; 0xb4;                               (* 0x0743 (+0x0b6): jmp    0x6f9 (+0x06c) *)
  0x45; 0x31; 0xf6;                         (* 0x0745 (+0x0b8): xor    %r14d,%r14d *)
  0x4c; 0x3b; 0x75; 0x18;                   (* 0x0748 (+0x0bb): cmp    0x18(%rbp),%r14 *)
  0x73; 0x3e;                               (* 0x074c (+0x0bf): jae    0x78c (+0x0ff) *)
  0x48; 0x8b; 0x45; 0x10;                   (* 0x074e (+0x0c1): mov    0x10(%rbp),%rax *)
  0x42; 0x8b; 0x34; 0xf0;                   (* 0x0752 (+0x0c5): mov    (%rax,%r14,8),%esi *)
  0x48; 0x89; 0xdf;                         (* 0x0756 (+0x0c9): mov    %rbx,%rdi *)
  0xe8; 0xca; 0xf8; 0xff; 0xff;             (* 0x0759 (+0x0cc): call   0x0028 (.Leq_deref) *)
  0x41; 0x89; 0xc7;                         (* 0x075e (+0x0d1): mov    %eax,%r15d *)
  0x48; 0x8b; 0x45; 0x10;                   (* 0x0761 (+0x0d4): mov    0x10(%rbp),%rax *)
  0x42; 0x8b; 0x74; 0xf0; 0x04;             (* 0x0765 (+0x0d8): mov    0x4(%rax,%r14,8),%esi *)
  0x48; 0x89; 0xdf;                         (* 0x076a (+0x0dd): mov    %rbx,%rdi *)
  0xe8; 0xb6; 0xf8; 0xff; 0xff;             (* 0x076d (+0x0e0): call   0x0028 (.Leq_deref) *)
  0x4c; 0x89; 0xe7;                         (* 0x0772 (+0x0e5): mov    %r12,%rdi *)
  0x48; 0x8b; 0x75; 0x08;                   (* 0x0775 (+0x0e8): mov    0x8(%rbp),%rsi *)
  0x44; 0x89; 0xfa;                         (* 0x0779 (+0x0ec): mov    %r15d,%edx *)
  0x89; 0xc1;                               (* 0x077c (+0x0ef): mov    %eax,%ecx *)
  0x4c; 0x8b; 0x45; 0x48;                   (* 0x077e (+0x0f1): mov    0x48(%rbp),%r8 *)
  0xe8; 0x81; 0xf9; 0xff; 0xff;             (* 0x0782 (+0x0f5): call   0x0108 (.Leq_uf_union) *)
  0x49; 0xff; 0xc6;                         (* 0x0787 (+0x0fa): inc    %r14 *)
  0xeb; 0xbc;                               (* 0x078a (+0x0fd): jmp    0x748 (+0x0bb) *)
  0xc7; 0x44; 0x24; 0x08; 0x00; 0x00; 0x00; 0x00; (* 0x078c (+0x0ff): movl   $0x0,0x8(%rsp) *)
  0x48; 0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00; (* 0x0794 (+0x107): movq   $0x0,(%rsp) *)
  0x41; 0xbe; 0x01; 0x00; 0x00; 0x00;       (* 0x079c (+0x10f): mov    $0x1,%r14d *)
  0x44; 0x3b; 0x74; 0x24; 0x0c;             (* 0x07a2 (+0x115): cmp    0xc(%rsp),%r14d *)
  0x73; 0x67;                               (* 0x07a7 (+0x11a): jae    0x810 (+0x183) *)
  0x44; 0x89; 0xf0;                         (* 0x07a9 (+0x11c): mov    %r14d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                   (* 0x07ac (+0x11f): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                   (* 0x07b0 (+0x123): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x3b;                         (* 0x07b4 (+0x127): add    (%rbx),%r15 *)
  0x41; 0x0f; 0xb6; 0x17;                   (* 0x07b7 (+0x12a): movzbl (%r15),%edx *)
  0x83; 0xfa; 0x00;                         (* 0x07bb (+0x12e): cmp    $0x0,%edx *)
  0x75; 0x4b;                               (* 0x07be (+0x131): jne    0x80b (+0x17e) *)
  0x45; 0x8b; 0x5f; 0x04;                   (* 0x07c0 (+0x133): mov    0x4(%r15),%r11d *)
  0x45; 0x85; 0xdb;                         (* 0x07c4 (+0x137): test   %r11d,%r11d *)
  0x74; 0x42;                               (* 0x07c7 (+0x13a): je     0x80b (+0x17e) *)
  0x45; 0x8b; 0x57; 0x08;                   (* 0x07c9 (+0x13c): mov    0x8(%r15),%r10d *)
  0x45; 0x31; 0xc9;                         (* 0x07cd (+0x140): xor    %r9d,%r9d *)
  0x45; 0x39; 0xd9;                         (* 0x07d0 (+0x143): cmp    %r11d,%r9d *)
  0x73; 0x36;                               (* 0x07d3 (+0x146): jae    0x80b (+0x17e) *)
  0x48; 0x8b; 0x43; 0x08;                   (* 0x07d5 (+0x148): mov    0x8(%rbx),%rax *)
  0x43; 0x8d; 0x14; 0x0a;                   (* 0x07d9 (+0x14c): lea    (%r10,%r9,1),%edx *)
  0x8b; 0x14; 0x90;                         (* 0x07dd (+0x150): mov    (%rax,%rdx,4),%edx *)
  0x4c; 0x89; 0xe7;                         (* 0x07e0 (+0x153): mov    %r12,%rdi *)
  0x48; 0x8b; 0x75; 0x08;                   (* 0x07e3 (+0x156): mov    0x8(%rbp),%rsi *)
  0xe8; 0xf1; 0xf8; 0xff; 0xff;             (* 0x07e7 (+0x15a): call   0x00dd (.Leq_uf_find) *)
  0x48; 0x8b; 0x4d; 0x48;                   (* 0x07ec (+0x15f): mov    0x48(%rbp),%rcx *)
  0x83; 0x3c; 0x81; 0x00;                   (* 0x07f0 (+0x163): cmpl   $0x0,(%rcx,%rax,4) *)
  0x75; 0x05;                               (* 0x07f4 (+0x167): jne    0x7fb (+0x16e) *)
  0x41; 0xff; 0xc1;                         (* 0x07f6 (+0x169): inc    %r9d *)
  0xeb; 0xd5;                               (* 0x07f9 (+0x16c): jmp    0x7d0 (+0x143) *)
  0x48; 0x8b; 0x04; 0x24;                   (* 0x07fb (+0x16e): mov    (%rsp),%rax *)
  0x45; 0x89; 0x74; 0x85; 0x00;             (* 0x07ff (+0x172): mov    %r14d,0x0(%r13,%rax,4) *)
  0x48; 0xff; 0xc0;                         (* 0x0804 (+0x177): inc    %rax *)
  0x48; 0x89; 0x04; 0x24;                   (* 0x0807 (+0x17a): mov    %rax,(%rsp) *)
  0x41; 0xff; 0xc6;                         (* 0x080b (+0x17e): inc    %r14d *)
  0xeb; 0x92;                               (* 0x080e (+0x181): jmp    0x7a2 (+0x115) *)
  0x48; 0xc7; 0x44; 0x24; 0x10; 0x00; 0x00; 0x00; 0x00; (* 0x0810 (+0x183): movq   $0x0,0x10(%rsp) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;             (* 0x0819 (+0x18c): mov    0x10(%rsp),%rax *)
  0x48; 0x3b; 0x04; 0x24;                   (* 0x081e (+0x191): cmp    (%rsp),%rax *)
  0x0f; 0x83; 0x3f; 0x01; 0x00; 0x00;       (* 0x0822 (+0x195): jae    0x967 (+0x2da) *)
  0x45; 0x8b; 0x74; 0x85; 0x00;             (* 0x0828 (+0x19b): mov    0x0(%r13,%rax,4),%r14d *)
  0x4c; 0x89; 0xe7;                         (* 0x082d (+0x1a0): mov    %r12,%rdi *)
  0x48; 0x8b; 0x75; 0x08;                   (* 0x0830 (+0x1a3): mov    0x8(%rbp),%rsi *)
  0x44; 0x89; 0xf2;                         (* 0x0834 (+0x1a7): mov    %r14d,%edx *)
  0xe8; 0xa1; 0xf8; 0xff; 0xff;             (* 0x0837 (+0x1aa): call   0x00dd (.Leq_uf_find) *)
  0x89; 0x44; 0x24; 0x20;                   (* 0x083c (+0x1af): mov    %eax,0x20(%rsp) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;             (* 0x0840 (+0x1b3): mov    0x10(%rsp),%rax *)
  0x48; 0xff; 0xc0;                         (* 0x0845 (+0x1b8): inc    %rax *)
  0x48; 0x89; 0x44; 0x24; 0x18;             (* 0x0848 (+0x1bb): mov    %rax,0x18(%rsp) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;             (* 0x084d (+0x1c0): mov    0x18(%rsp),%rax *)
  0x48; 0x3b; 0x04; 0x24;                   (* 0x0852 (+0x1c5): cmp    (%rsp),%rax *)
  0x0f; 0x83; 0x01; 0x01; 0x00; 0x00;       (* 0x0856 (+0x1c9): jae    0x95d (+0x2d0) *)
  0x45; 0x8b; 0x7c; 0x85; 0x00;             (* 0x085c (+0x1cf): mov    0x0(%r13,%rax,4),%r15d *)
  0x4c; 0x89; 0xe7;                         (* 0x0861 (+0x1d4): mov    %r12,%rdi *)
  0x48; 0x8b; 0x75; 0x08;                   (* 0x0864 (+0x1d7): mov    0x8(%rbp),%rsi *)
  0x44; 0x89; 0xfa;                         (* 0x0868 (+0x1db): mov    %r15d,%edx *)
  0xe8; 0x6d; 0xf8; 0xff; 0xff;             (* 0x086b (+0x1de): call   0x00dd (.Leq_uf_find) *)
  0x3b; 0x44; 0x24; 0x20;                   (* 0x0870 (+0x1e3): cmp    0x20(%rsp),%eax *)
  0x0f; 0x84; 0xd9; 0x00; 0x00; 0x00;       (* 0x0874 (+0x1e7): je     0x953 (+0x2c6) *)
  0x44; 0x89; 0xf1;                         (* 0x087a (+0x1ed): mov    %r14d,%ecx *)
  0x48; 0x8d; 0x0c; 0x89;                   (* 0x087d (+0x1f0): lea    (%rcx,%rcx,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                   (* 0x0881 (+0x1f4): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                         (* 0x0885 (+0x1f8): add    (%rbx),%rcx *)
  0x44; 0x89; 0xfa;                         (* 0x0888 (+0x1fb): mov    %r15d,%edx *)
  0x48; 0x8d; 0x14; 0x92;                   (* 0x088b (+0x1fe): lea    (%rdx,%rdx,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                   (* 0x088f (+0x202): shl    $0x3,%rdx *)
  0x48; 0x03; 0x13;                         (* 0x0893 (+0x206): add    (%rbx),%rdx *)
  0x4c; 0x8b; 0x41; 0x18;                   (* 0x0896 (+0x209): mov    0x18(%rcx),%r8 *)
  0x4c; 0x3b; 0x42; 0x18;                   (* 0x089a (+0x20d): cmp    0x18(%rdx),%r8 *)
  0x0f; 0x85; 0xaf; 0x00; 0x00; 0x00;       (* 0x089e (+0x211): jne    0x953 (+0x2c6) *)
  0x44; 0x8b; 0x41; 0x04;                   (* 0x08a4 (+0x217): mov    0x4(%rcx),%r8d *)
  0x44; 0x3b; 0x42; 0x04;                   (* 0x08a8 (+0x21b): cmp    0x4(%rdx),%r8d *)
  0x0f; 0x85; 0xa1; 0x00; 0x00; 0x00;       (* 0x08ac (+0x21f): jne    0x953 (+0x2c6) *)
  0x44; 0x8b; 0x49; 0x08;                   (* 0x08b2 (+0x225): mov    0x8(%rcx),%r9d *)
  0x44; 0x8b; 0x52; 0x08;                   (* 0x08b6 (+0x229): mov    0x8(%rdx),%r10d *)
  0x45; 0x31; 0xdb;                         (* 0x08ba (+0x22d): xor    %r11d,%r11d *)
  0x45; 0x39; 0xc3;                         (* 0x08bd (+0x230): cmp    %r8d,%r11d *)
  0x73; 0x5c;                               (* 0x08c0 (+0x233): jae    0x91e (+0x291) *)
  0x48; 0x8b; 0x43; 0x08;                   (* 0x08c2 (+0x235): mov    0x8(%rbx),%rax *)
  0x43; 0x8d; 0x14; 0x19;                   (* 0x08c6 (+0x239): lea    (%r9,%r11,1),%edx *)
  0x8b; 0x14; 0x90;                         (* 0x08ca (+0x23d): mov    (%rax,%rdx,4),%edx *)
  0x41; 0x50;                               (* 0x08cd (+0x240): push   %r8 *)
  0x41; 0x51;                               (* 0x08cf (+0x242): push   %r9 *)
  0x41; 0x52;                               (* 0x08d1 (+0x244): push   %r10 *)
  0x41; 0x53;                               (* 0x08d3 (+0x246): push   %r11 *)
  0x4c; 0x89; 0xe7;                         (* 0x08d5 (+0x248): mov    %r12,%rdi *)
  0x48; 0x8b; 0x75; 0x08;                   (* 0x08d8 (+0x24b): mov    0x8(%rbp),%rsi *)
  0xe8; 0xfc; 0xf7; 0xff; 0xff;             (* 0x08dc (+0x24f): call   0x00dd (.Leq_uf_find) *)
  0x89; 0xc1;                               (* 0x08e1 (+0x254): mov    %eax,%ecx *)
  0x4c; 0x8b; 0x1c; 0x24;                   (* 0x08e3 (+0x256): mov    (%rsp),%r11 *)
  0x4c; 0x8b; 0x54; 0x24; 0x08;             (* 0x08e7 (+0x25a): mov    0x8(%rsp),%r10 *)
  0x48; 0x8b; 0x43; 0x08;                   (* 0x08ec (+0x25f): mov    0x8(%rbx),%rax *)
  0x43; 0x8d; 0x14; 0x1a;                   (* 0x08f0 (+0x263): lea    (%r10,%r11,1),%edx *)
  0x8b; 0x14; 0x90;                         (* 0x08f4 (+0x267): mov    (%rax,%rdx,4),%edx *)
  0x51;                                     (* 0x08f7 (+0x26a): push   %rcx *)
  0x48; 0x83; 0xec; 0x08;                   (* 0x08f8 (+0x26b): sub    $0x8,%rsp *)
  0x4c; 0x89; 0xe7;                         (* 0x08fc (+0x26f): mov    %r12,%rdi *)
  0x48; 0x8b; 0x75; 0x08;                   (* 0x08ff (+0x272): mov    0x8(%rbp),%rsi *)
  0xe8; 0xd5; 0xf7; 0xff; 0xff;             (* 0x0903 (+0x276): call   0x00dd (.Leq_uf_find) *)
  0x48; 0x83; 0xc4; 0x08;                   (* 0x0908 (+0x27b): add    $0x8,%rsp *)
  0x59;                                     (* 0x090c (+0x27f): pop    %rcx *)
  0x41; 0x5b;                               (* 0x090d (+0x280): pop    %r11 *)
  0x41; 0x5a;                               (* 0x090f (+0x282): pop    %r10 *)
  0x41; 0x59;                               (* 0x0911 (+0x284): pop    %r9 *)
  0x41; 0x58;                               (* 0x0913 (+0x286): pop    %r8 *)
  0x39; 0xc8;                               (* 0x0915 (+0x288): cmp    %ecx,%eax *)
  0x75; 0x3a;                               (* 0x0917 (+0x28a): jne    0x953 (+0x2c6) *)
  0x41; 0xff; 0xc3;                         (* 0x0919 (+0x28c): inc    %r11d *)
  0xeb; 0x9f;                               (* 0x091c (+0x28f): jmp    0x8bd (+0x230) *)
  0x4c; 0x89; 0xe7;                         (* 0x091e (+0x291): mov    %r12,%rdi *)
  0x48; 0x8b; 0x75; 0x08;                   (* 0x0921 (+0x294): mov    0x8(%rbp),%rsi *)
  0x44; 0x89; 0xf2;                         (* 0x0925 (+0x298): mov    %r14d,%edx *)
  0x44; 0x89; 0xf9;                         (* 0x0928 (+0x29b): mov    %r15d,%ecx *)
  0x4c; 0x8b; 0x45; 0x48;                   (* 0x092b (+0x29e): mov    0x48(%rbp),%r8 *)
  0xe8; 0xd4; 0xf7; 0xff; 0xff;             (* 0x092f (+0x2a2): call   0x0108 (.Leq_uf_union) *)
  0x85; 0xc0;                               (* 0x0934 (+0x2a7): test   %eax,%eax *)
  0x74; 0x1b;                               (* 0x0936 (+0x2a9): je     0x953 (+0x2c6) *)
  0xc7; 0x44; 0x24; 0x08; 0x01; 0x00; 0x00; 0x00; (* 0x0938 (+0x2ab): movl   $0x1,0x8(%rsp) *)
  0x4c; 0x89; 0xe7;                         (* 0x0940 (+0x2b3): mov    %r12,%rdi *)
  0x48; 0x8b; 0x75; 0x08;                   (* 0x0943 (+0x2b6): mov    0x8(%rbp),%rsi *)
  0x44; 0x89; 0xf2;                         (* 0x0947 (+0x2ba): mov    %r14d,%edx *)
  0xe8; 0x8e; 0xf7; 0xff; 0xff;             (* 0x094a (+0x2bd): call   0x00dd (.Leq_uf_find) *)
  0x89; 0x44; 0x24; 0x20;                   (* 0x094f (+0x2c2): mov    %eax,0x20(%rsp) *)
  0x48; 0xff; 0x44; 0x24; 0x18;             (* 0x0953 (+0x2c6): incq   0x18(%rsp) *)
  0xe9; 0xf0; 0xfe; 0xff; 0xff;             (* 0x0958 (+0x2cb): jmp    0x84d (+0x1c0) *)
  0x48; 0xff; 0x44; 0x24; 0x10;             (* 0x095d (+0x2d0): incq   0x10(%rsp) *)
  0xe9; 0xb2; 0xfe; 0xff; 0xff;             (* 0x0962 (+0x2d5): jmp    0x819 (+0x18c) *)
  0x83; 0x7c; 0x24; 0x08; 0x00;             (* 0x0967 (+0x2da): cmpl   $0x0,0x8(%rsp) *)
  0x0f; 0x85; 0x1a; 0xfe; 0xff; 0xff;       (* 0x096c (+0x2df): jne    0x78c (+0x0ff) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x0972 (+0x2e5): mov    $0x1,%rax *)
  0xeb; 0x07;                               (* 0x0979 (+0x2ec): jmp    0x982 (+0x2f5) *)
  0x48; 0xc7; 0xc0; 0xee; 0xff; 0xff; 0xff; (* 0x097b (+0x2ee): mov    $0xffffffffffffffee,%rax *)
  0x48; 0x83; 0xc4; 0x28;                   (* 0x0982 (+0x2f5): add    $0x28,%rsp *)
  0x41; 0x5f;                               (* 0x0986 (+0x2f9): pop    %r15 *)
  0x41; 0x5e;                               (* 0x0988 (+0x2fb): pop    %r14 *)
  0x41; 0x5d;                               (* 0x098a (+0x2fd): pop    %r13 *)
  0x41; 0x5c;                               (* 0x098c (+0x2ff): pop    %r12 *)
  0x5d;                                     (* 0x098e (+0x301): pop    %rbp *)
  0x5b;                                     (* 0x098f (+0x302): pop    %rbx *)
  0xc3                                      (* 0x0990 (+0x303): ret *)
];;

let TCALC_X86_EQ_CC_CLOSE_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_cc_close_mc;;
let BYTES_LOADED_EQ_CC_CLOSE =
  prove_eq_slice_loaded 0x068d tcalc_x86_eq_cc_close_mc;;

(* Memory predicates for eq_cc_close *)

let eq_cc_view_mem = new_definition
 `eq_cc_view_mem (eqv:int64) (uf:int64) (cap_uf:int64) (eq_pairs:int64)
                 (neq_pairs:int64) (active_apps:int64) (touched:int64) (s:x86state) <=>
    read (memory :> bytes64 eqv) s = uf /\
    read (memory :> bytes64 (word_add eqv (word 8))) s = cap_uf /\
    read (memory :> bytes64 (word_add eqv (word 16))) s = eq_pairs /\
    read (memory :> bytes64 (word_add eqv (word 24))) s = neq_pairs /\
    read (memory :> bytes64 (word_add eqv (word 48))) s = active_apps /\
    read (memory :> bytes64 (word_add eqv (word 72))) s = touched`;;

let eq_pairs_ro_mem = new_definition
 `eq_pairs_ro_mem (eq_pairs:int64) (neq_pairs:int64)
                  (eqp_l:num->int32) (eqp_r:num->int32) (s:x86state) <=>
    !i:num. i < val neq_pairs
      ==> read (memory :> bytes32 (word_add eq_pairs (word (8 * i)))) s = eqp_l i /\
          read (memory :> bytes32 (word_add eq_pairs (word (8 * i + 4)))) s = eqp_r i`;;

let eq_active_mem = new_definition
 `eq_active_mem (active_apps:int64) (napps:num) (act_fn:num->int32) (s:x86state) <=>
    !i:num. i < napps
      ==> read (memory :> bytes32 (word_add active_apps (word (4 * i)))) s = act_fn i`;;
let () = ro_mem_defs := eq_cc_view_mem :: eq_pairs_ro_mem :: eq_active_mem :: !ro_mem_defs;;
let ENSURES_FINAL_STATE_TAC = ENSURES_FINAL_STATE_TAC THEN PROP_NO_WRITE_MEM_TAC;;

let eq_cc_write_frame = new_definition
 `eq_cc_write_frame (stackpointer:int64) (uf:int64) (active_apps:int64)
                    (touched:int64) (cap_uf:int64) (ok:bool) =
    (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11;
                RBX; RBP; R12; R13; R14; R15] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 144);
                memory :> bytes (uf, if ok then 4 * val cap_uf else 0);
                memory :> bytes (active_apps, if ok then 4 * val cap_uf else 0);
                memory :> bytes (touched, if ok then 4 * val cap_uf else 0)] ,,
     MAYCHANGE [events])`;;

let eq_cc_nonoverlap = new_definition
 `eq_cc_nonoverlap (pc:num) (vm:int64) (eqv:int64) (nodes:int64) (argv:int64)
                   (bind_p:int64) (env_p:int64) (eq_pairs:int64)
                   (uf:int64) (active_apps:int64) (touched:int64)
                   (nnodes:int32) (nargv:num) (capbind:int32) (capenv:int32)
                   (neq_pairs:int64) (cap_uf:int64) (stackpointer:int64) <=>
    let code_r = (word pc, 5475) in
    let sp_r = (word_sub stackpointer (word 144), 152) in
    let vm_r = (vm, 232) in
    let eqv_r = (eqv, 96) in
    let nodes_r = (nodes, 40 * val nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let eqp_r = (eq_pairs, 8 * val neq_pairs) in
    let uf_r = (uf, 4 * val cap_uf) in
    let act_r = (active_apps, 4 * val cap_uf) in
    let tch_r = (touched, 4 * val cap_uf) in
    nonoverlapping code_r sp_r /\
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r eqv_r /\
    nonoverlapping sp_r nodes_r /\ nonoverlapping sp_r argv_r /\
    nonoverlapping sp_r bind_r /\ nonoverlapping sp_r env_r /\
    nonoverlapping sp_r eqp_r /\
    (~(uf = word 0) /\ val nnodes <= val cap_uf /\
     ~(active_apps = word 0) /\ ~(touched = word 0) ==>
       nonoverlapping code_r uf_r /\ nonoverlapping code_r act_r /\ nonoverlapping code_r tch_r /\
       nonoverlapping sp_r uf_r /\ nonoverlapping sp_r act_r /\ nonoverlapping sp_r tch_r /\
       nonoverlapping vm_r uf_r /\ nonoverlapping vm_r act_r /\ nonoverlapping vm_r tch_r /\
       nonoverlapping eqv_r uf_r /\ nonoverlapping eqv_r act_r /\ nonoverlapping eqv_r tch_r /\
       nonoverlapping nodes_r uf_r /\ nonoverlapping nodes_r act_r /\ nonoverlapping nodes_r tch_r /\
       nonoverlapping argv_r uf_r /\ nonoverlapping argv_r act_r /\ nonoverlapping argv_r tch_r /\
       nonoverlapping bind_r uf_r /\ nonoverlapping bind_r act_r /\ nonoverlapping bind_r tch_r /\
       nonoverlapping env_r uf_r /\ nonoverlapping env_r act_r /\ nonoverlapping env_r tch_r /\
       nonoverlapping eqp_r uf_r /\ nonoverlapping eqp_r act_r /\ nonoverlapping eqp_r tch_r /\
       nonoverlapping uf_r act_r /\ nonoverlapping uf_r tch_r /\ nonoverlapping act_r tch_r)`;;

(* Pure recursive specifications of all phases of tcalc_x86_eq_cc_close *)

let eq_cc_init_uf = new_definition
 `eq_cc_init_uf (nnodes:int32) (uf_fn:int32->int32) (u:int32) : int32 =
    if val u < val nnodes then u else uf_fn u`;;

let eq_cc_init_tch = new_definition
 `eq_cc_init_tch (nnodes:int32) (tch_fn:int32->int32) (u:int32) : int32 =
    if val u < val nnodes then word 0 else tch_fn u`;;

let eq_cc_scan_vars_spec = new_recursive_definition num_RECURSION
 `(eq_cc_scan_vars_spec 0 (uf:int64) (cap_uf:int64) (df:int32->int32) (kind_fn:int32->byte)
                        (t:num) (uf_fn:int32->int32) (tch_fn:int32->int32) =
     (uf_fn, tch_fn)) /\
  (eq_cc_scan_vars_spec (SUC rem_n) uf cap_uf df kind_fn t uf_fn tch_fn =
     let tw = word t:int32 in
     let k = kind_fn tw in
     let u = eq_uf_union_spec uf cap_uf uf_fn tch_fn tw (df tw) in
     let uf1 = if (k = word 3 \/ k = word 4) /\ ~(df tw = tw) then FST (SND u) else uf_fn in
     let tch1 = if (k = word 3 \/ k = word 4) /\ ~(df tw = tw) then SND (SND u) else tch_fn in
     eq_cc_scan_vars_spec rem_n uf cap_uf df kind_fn (SUC t) uf1 tch1)`;;

let eq_cc_eq_pairs_spec = new_recursive_definition num_RECURSION
 `(eq_cc_eq_pairs_spec 0 (uf:int64) (cap_uf:int64) (df:int32->int32)
                       (eqp_l:num->int32) (eqp_r:num->int32)
                       (idx:num) (uf_fn:int32->int32) (tch_fn:int32->int32) =
     (uf_fn, tch_fn)) /\
  (eq_cc_eq_pairs_spec (SUC rem_n) uf cap_uf df eqp_l eqp_r idx uf_fn tch_fn =
     let l = df (eqp_l idx) in
     let r = df (eqp_r idx) in
     let u = eq_uf_union_spec uf cap_uf uf_fn tch_fn l r in
     eq_cc_eq_pairs_spec rem_n uf cap_uf df eqp_l eqp_r (SUC idx) (FST (SND u)) (SND (SND u)))`;;

let eq_cc_act_arg_spec = new_recursive_definition num_RECURSION
 `(eq_cc_act_arg_spec 0 (uf:int64) (cap_uf:int64) (argv_fn:int32->int32)
                      (uf_fn:int32->int32) (tch_fn:int32->int32)
                      (args_base:int32) (k:num) : bool = F) /\
  (eq_cc_act_arg_spec (SUC rem_n) uf cap_uf argv_fn uf_fn tch_fn args_base k =
     let arg = argv_fn (word (val args_base + k)) in
     let ra = eq_uf_find_spec uf cap_uf uf_fn arg in
     if ~(tch_fn ra = word 0) then T
     else eq_cc_act_arg_spec rem_n uf cap_uf argv_fn uf_fn tch_fn args_base (SUC k))`;;

let eq_cc_act_collect_spec = new_recursive_definition num_RECURSION
 `(eq_cc_act_collect_spec 0 (uf:int64) (cap_uf:int64)
                          (kind_fn:int32->byte) (nargs_fn:int32->int32)
                          (args_fn:int32->int32) (argv_fn:int32->int32)
                          (uf_fn:int32->int32) (tch_fn:int32->int32)
                          (t:num) (napps:num) (act_fn:num->int32) =
     (napps, act_fn)) /\
  (eq_cc_act_collect_spec (SUC rem_n) uf cap_uf kind_fn nargs_fn args_fn argv_fn
                          uf_fn tch_fn t napps act_fn =
     let tw = word t:int32 in
     let push <=>
       kind_fn tw = word 0 /\ ~(nargs_fn tw = word 0) /\
       eq_cc_act_arg_spec (val (nargs_fn tw)) uf cap_uf argv_fn uf_fn tch_fn (args_fn tw) 0 in
     let napps1 = if push then SUC napps else napps in
     let act1 = if push then (\idx. if idx = napps then tw else act_fn idx) else act_fn in
     eq_cc_act_collect_spec rem_n uf cap_uf kind_fn nargs_fn args_fn argv_fn
                            uf_fn tch_fn (SUC t) napps1 act1)`;;

let eq_cc_cong_args_spec = new_recursive_definition num_RECURSION
 `(eq_cc_cong_args_spec 0 (uf:int64) (cap_uf:int64) (argv_fn:int32->int32)
                        (uf_fn:int32->int32) (args_u:int32) (args_v:int32) (k:num) : bool = T) /\
  (eq_cc_cong_args_spec (SUC rem_n) uf cap_uf argv_fn uf_fn args_u args_v k =
     let ru = eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val args_u + k))) in
     let rv = eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val args_v + k))) in
     if ~(ru = rv) then F
     else eq_cc_cong_args_spec rem_n uf cap_uf argv_fn uf_fn args_u args_v (SUC k))`;;

let eq_cc_j_loop_spec = new_recursive_definition num_RECURSION
 `(eq_cc_j_loop_spec 0 (uf:int64) (cap_uf:int64)
                     (val_fn:int32->int64) (nargs_fn:int32->int32)
                     (args_fn:int32->int32) (argv_fn:int32->int32)
                     (act_fn:num->int32) (u:int32) (j:num)
                     (changed:bool) (ru:int32) (uf_fn:int32->int32) (tch_fn:int32->int32) =
     (changed, ru, uf_fn, tch_fn)) /\
  (eq_cc_j_loop_spec (SUC rem_n) uf cap_uf val_fn nargs_fn args_fn argv_fn
                     act_fn u j changed ru uf_fn tch_fn =
     let v = act_fn j in
     let rv = eq_uf_find_spec uf cap_uf uf_fn v in
     let same_cong <=>
       ~(rv = ru) /\ val_fn u = val_fn v /\ nargs_fn u = nargs_fn v /\
       eq_cc_cong_args_spec (val (nargs_fn u)) uf cap_uf argv_fn uf_fn (args_fn u) (args_fn v) 0 in
     let un = eq_uf_union_spec uf cap_uf uf_fn tch_fn u v in
     let ch1 = if same_cong /\ ~(FST un = word 0) then T else changed in
     let ru1 = if same_cong /\ ~(FST un = word 0) then eq_uf_find_spec uf cap_uf (FST (SND un)) u else ru in
     let uf1 = if same_cong then FST (SND un) else uf_fn in
     let tch1 = if same_cong then SND (SND un) else tch_fn in
     eq_cc_j_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
                       act_fn u (SUC j) ch1 ru1 uf1 tch1)`;;

let eq_cc_i_loop_spec = new_recursive_definition num_RECURSION
 `(eq_cc_i_loop_spec 0 (uf:int64) (cap_uf:int64)
                     (val_fn:int32->int64) (nargs_fn:int32->int32)
                     (args_fn:int32->int32) (argv_fn:int32->int32)
                     (napps:num) (act_fn:num->int32) (i:num)
                     (changed:bool) (uf_fn:int32->int32) (tch_fn:int32->int32) =
     (changed, uf_fn, tch_fn)) /\
  (eq_cc_i_loop_spec (SUC rem_n) uf cap_uf val_fn nargs_fn args_fn argv_fn
                     napps act_fn i changed uf_fn tch_fn =
     let u = act_fn i in
     let ru = eq_uf_find_spec uf cap_uf uf_fn u in
     let jr = eq_cc_j_loop_spec (napps - SUC i) uf cap_uf val_fn nargs_fn args_fn argv_fn
                act_fn u (SUC i) changed ru uf_fn tch_fn in
     let ch1 = FST jr in
     let uf1 = FST (SND (SND jr)) in
     let tch1 = SND (SND (SND jr)) in
     eq_cc_i_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
                       napps act_fn (SUC i) ch1 uf1 tch1)`;;

let eq_cc_fp_pass_spec = new_definition
 `eq_cc_fp_pass_spec (uf:int64) (cap_uf:int64) (nnodes:int32)
                     (kind_fn:int32->byte) (val_fn:int32->int64)
                     (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
                     (uf_fn:int32->int32) (tch_fn:int32->int32) (act_fn:num->int32) =
    let col = eq_cc_act_collect_spec (val nnodes - 1) uf cap_uf
                kind_fn nargs_fn args_fn argv_fn uf_fn tch_fn 1 0 act_fn in
    let napps = FST col in
    let act1 = SND col in
    let il = eq_cc_i_loop_spec napps uf cap_uf val_fn nargs_fn args_fn argv_fn
               napps act1 0 F uf_fn tch_fn in
    (FST il, FST (SND il), SND (SND il), napps, act1)`;;

let eq_cc_fp_spec = new_recursive_definition num_RECURSION
 `(eq_cc_fp_spec 0 (uf:int64) (cap_uf:int64) (nnodes:int32)
                 (kind_fn:int32->byte) (val_fn:int32->int64)
                 (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
                 (uf_fn:int32->int32) (tch_fn:int32->int32) (act_fn:num->int32) =
     (uf_fn, tch_fn)) /\
  (eq_cc_fp_spec (SUC nsteps) uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
                 uf_fn tch_fn act_fn =
     let pass = eq_cc_fp_pass_spec uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
                  uf_fn tch_fn act_fn in
     let ch_v = FST pass in
     let uf1 = FST (SND pass) in
     let tch1 = FST (SND (SND pass)) in
     let act1 = SND (SND (SND (SND pass))) in
     if ch_v then eq_cc_fp_spec nsteps uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
                  uf1 tch1 act1
     else (uf1, tch1))`;;

let eq_cc_fp_halts = new_recursive_definition num_RECURSION
 `(eq_cc_fp_halts 0 (uf:int64) (cap_uf:int64) (nnodes:int32)
                  (kind_fn:int32->byte) (val_fn:int32->int64)
                  (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
                  (uf_fn:int32->int32) (tch_fn:int32->int32) (act_fn:num->int32) <=> F) /\
  (eq_cc_fp_halts (SUC nsteps) uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
                  uf_fn tch_fn act_fn <=>
     let pass = eq_cc_fp_pass_spec uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
                  uf_fn tch_fn act_fn in
     let ch_v = FST pass in
     let uf1 = FST (SND pass) in
     let tch1 = FST (SND (SND pass)) in
     let act1 = SND (SND (SND (SND pass))) in
     ~ch_v \/ eq_cc_fp_halts nsteps uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
              uf1 tch1 act1)`;;

let eq_cc_close_spec = new_definition
 `eq_cc_close_spec (fp_steps:num) (uf:int64) (cap_uf:int64) (active_apps:int64) (touched:int64)
                   (nnodes:int32) (neq_pairs:int64) (df:int32->int32)
                   (kind_fn:int32->byte) (val_fn:int32->int64)
                   (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
                   (eqp_l:num->int32) (eqp_r:num->int32)
                   (uf_fn:int32->int32) (tch_fn:int32->int32) (act_fn:num->int32) =
    if uf = word 0 \/ val cap_uf < val nnodes \/ active_apps = word 0 \/ touched = word 0 then
      (word 0xffffffffffffffee:int64, uf_fn, tch_fn)
    else
      let uf0 = eq_cc_init_uf nnodes uf_fn in
      let tch0 = eq_cc_init_tch nnodes tch_fn in
      let sv = eq_cc_scan_vars_spec (val nnodes - 1) uf cap_uf df kind_fn 1 uf0 tch0 in
      let ep = eq_cc_eq_pairs_spec (val neq_pairs) uf cap_uf df eqp_l eqp_r 0 (FST sv) (SND sv) in
      let fp = eq_cc_fp_spec fp_steps uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
                 (FST ep) (SND ep) act_fn in
      (word 1:int64, FST fp, SND fp)`;;

let eq_cc_close_halts = new_definition
 `eq_cc_close_halts (fp_steps:num) (uf:int64) (cap_uf:int64) (active_apps:int64) (touched:int64)
                    (nnodes:int32) (neq_pairs:int64) (df:int32->int32)
                    (kind_fn:int32->byte) (val_fn:int32->int64)
                    (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
                    (eqp_l:num->int32) (eqp_r:num->int32)
                    (uf_fn:int32->int32) (tch_fn:int32->int32) (act_fn:num->int32) <=>
    if uf = word 0 \/ val cap_uf < val nnodes \/ active_apps = word 0 \/ touched = word 0 then T
    else
      let uf0 = eq_cc_init_uf nnodes uf_fn in
      let tch0 = eq_cc_init_tch nnodes tch_fn in
      let sv = eq_cc_scan_vars_spec (val nnodes - 1) uf cap_uf df kind_fn 1 uf0 tch0 in
      let ep = eq_cc_eq_pairs_spec (val neq_pairs) uf cap_uf df eqp_l eqp_r 0 (FST sv) (SND sv) in
      eq_cc_fp_halts fp_steps uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
        (FST ep) (SND ep) act_fn`;;

(* ========================================================================= *)
(* Algebraic invariants of eq_cc_close_spec                                  *)
(* ========================================================================= *)

let EQ_CC_ACT_COLLECT_BOUNDS = prove
 (`!rem_n uf cap_uf kind_fn nargs_fn args_fn argv_fn uf_fn tch_fn t napps act_fn (nnodes:int32).
     t + rem_n <= val nnodes /\
     (!idx. idx < napps ==> val (act_fn idx) < val nnodes /\ kind_fn (act_fn idx) = word 0)
     ==> let res = eq_cc_act_collect_spec rem_n uf cap_uf kind_fn nargs_fn args_fn argv_fn
                     uf_fn tch_fn t napps act_fn in
         FST res <= napps + rem_n /\
         (!idx. idx < FST res ==> val (SND res idx) < val nnodes /\ kind_fn (SND res idx) = word 0)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_cc_act_collect_spec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    ASM_REWRITE_TAC[ADD_CLAUSES; LE_REFL];
    ASM_CASES_TAC `kind_fn (word t:int32) = (word 0:byte) /\ ~((nargs_fn:int32->int32) (word t:int32) = word 0) /\
                   eq_cc_act_arg_spec (val (nargs_fn (word t:int32))) uf cap_uf argv_fn uf_fn tch_fn (args_fn (word t:int32)) 0` THENL [
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `val (word t:int32) = t` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
       MP_TAC (ISPEC `nnodes:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`uf:int64`; `cap_uf:int64`; `kind_fn:int32->byte`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `argv_fn:int32->int32`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
         `SUC t`; `SUC napps`; `(\idx:num. if idx = napps then (word t:int32) else act_fn idx)`; `nnodes:int32`]) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        X_GEN_TAC `idx:num` THEN DISCH_TAC THEN BETA_TAC THEN
        COND_CASES_TAC THENL [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
        STRIP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]
      ];
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`uf:int64`; `cap_uf:int64`; `kind_fn:int32->byte`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `argv_fn:int32->int32`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
         `SUC t`; `napps:num`; `act_fn:num->int32`; `nnodes:int32`]) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [
        CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
        STRIP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]
      ]
    ]
  ]);;

let EQ_CC_SCAN_VARS_DECR = prove
 (`!rem_n uf cap_uf df kind_fn t uf_fn tch_fn.
     (!i:int32. val i < val cap_uf ==> val (uf_fn i) <= val i)
     ==> (!i:int32. val i < val cap_uf ==>
            val (FST (eq_cc_scan_vars_spec rem_n uf cap_uf df kind_fn t uf_fn tch_fn) i) <= val i)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_scan_vars_spec; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL [
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC (SPECL [`uf:int64`; `cap_uf:int64`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
                   `word t:int32`; `(df:int32->int32) (word t)`] EQ_UF_UNION_PRESERVES_DECR) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]
  ]);;

let EQ_CC_EQ_PAIRS_DECR = prove
 (`!rem_n uf cap_uf df eqp_l eqp_r idx uf_fn tch_fn.
     (!i:int32. val i < val cap_uf ==> val (uf_fn i) <= val i)
     ==> (!i:int32. val i < val cap_uf ==>
            val (FST (eq_cc_eq_pairs_spec rem_n uf cap_uf df eqp_l eqp_r idx uf_fn tch_fn) i) <= val i)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_eq_pairs_spec; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC (SPECL [`uf:int64`; `cap_uf:int64`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
                 `(df:int32->int32) ((eqp_l:num->int32) idx)`; `(df:int32->int32) ((eqp_r:num->int32) idx)`] EQ_UF_UNION_PRESERVES_DECR) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]);;

let EQ_CC_J_LOOP_DECR = prove
 (`!rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn act_fn u j changed ru uf_fn tch_fn.
     (!i:int32. val i < val cap_uf ==> val (uf_fn i) <= val i)
     ==> (!i:int32. val i < val cap_uf ==>
            val (FST (SND (SND (eq_cc_j_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
                                 act_fn u j changed ru uf_fn tch_fn))) i) <= val i)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_j_loop_spec; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MP_TAC (SPECL [`uf:int64`; `cap_uf:int64`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
                 `u:int32`; `(act_fn:num->int32) j`] EQ_UF_UNION_PRESERVES_DECR) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]);;

let EQ_CC_I_LOOP_DECR = prove
 (`!rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn napps act_fn i changed uf_fn tch_fn.
     (!k:int32. val k < val cap_uf ==> val (uf_fn k) <= val k)
     ==> (!k:int32. val k < val cap_uf ==>
            val (FST (SND (eq_cc_i_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
                             napps act_fn i changed uf_fn tch_fn)) k) <= val k)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_i_loop_spec; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC EQ_CC_J_LOOP_DECR THEN ASM_REWRITE_TAC[]);;

let EQ_CC_FP_DECR = prove
 (`!nsteps uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn uf_fn tch_fn act_fn.
     (!k:int32. val k < val cap_uf ==> val (uf_fn k) <= val k)
     ==> (!k:int32. val k < val cap_uf ==>
            val (FST (eq_cc_fp_spec nsteps uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
                        uf_fn tch_fn act_fn) k) <= val k)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_fp_spec; eq_cc_fp_pass_spec; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  COND_CASES_TAC THENL [
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC EQ_CC_I_LOOP_DECR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_CC_I_LOOP_DECR THEN ASM_REWRITE_TAC[]
  ]);;

let EQ_CC_CLOSE_PRESERVES_DECR = prove
 (`!fp_steps uf cap_uf active_apps touched nnodes neq_pairs df
    kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn.
     (!k:int32. val k < val cap_uf ==> val (uf_fn k) <= val k)
     ==> (!k:int32. val k < val cap_uf ==>
            val (FST (SND (eq_cc_close_spec fp_steps uf cap_uf active_apps touched nnodes neq_pairs df
                             kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn)) k) <= val k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_close_spec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THENL [
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_CC_FP_DECR THEN
    MATCH_MP_TAC EQ_CC_EQ_PAIRS_DECR THEN
    MATCH_MP_TAC EQ_CC_SCAN_VARS_DECR THEN
    X_GEN_TAC `k:int32` THEN DISCH_TAC THEN REWRITE_TAC[eq_cc_init_uf] THEN
    COND_CASES_TAC THENL [REWRITE_TAC[LE_REFL]; ASM_SIMP_TAC[]]
  ]);;

let EQ_CC_CONG_ARGS_ALL = prove
 (`!rem_n uf cap_uf argv_fn uf_fn args_u args_v k.
     eq_cc_cong_args_spec rem_n uf cap_uf argv_fn uf_fn args_u args_v k <=>
     (!d. d < rem_n ==>
        eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val args_u + k + d))) =
        eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val args_v + k + d))))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_cong_args_spec; LET_DEF; LET_END_DEF] THENL [
    REWRITE_TAC[LT];
    COND_CASES_TAC THENL [
      EQ_TAC THEN REWRITE_TAC[] THEN DISCH_THEN (MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[LT_0; ADD_CLAUSES] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN EQ_TAC THEN REPEAT STRIP_TAC THENL [
        ASM_CASES_TAC `d = 0` THENL [
          ASM_REWRITE_TAC[ADD_CLAUSES];
          FIRST_X_ASSUM (MP_TAC o SPEC `d - 1`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `val (args_u:int32) + SUC k + d - 1 = val args_u + k + d /\
                        val (args_v:int32) + SUC k + d - 1 = val args_v + k + d`
            (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC
        ];
        FIRST_X_ASSUM (MP_TAC o SPEC `SUC d`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `val (args_u:int32) + k + SUC d = val args_u + SUC k + d /\
                      val (args_v:int32) + k + SUC d = val args_v + SUC k + d`
          (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC
      ]
    ]
  ]);;

let EQ_CC_J_LOOP_NO_CHANGE_INV = prove
 (`!rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn act_fn u j changed ru uf_fn tch_fn.
     FST (eq_cc_j_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
            act_fn u j changed ru uf_fn tch_fn) = F
     ==> changed = F /\
         FST (SND (SND (eq_cc_j_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
                          act_fn u j changed ru uf_fn tch_fn))) = uf_fn /\
         (ru = eq_uf_find_spec uf cap_uf uf_fn u ==>
          !d. d < rem_n ==>
            let v = act_fn (j + d) in
            val_fn u = val_fn v /\ nargs_fn u = nargs_fn v /\
            (!k. k < val (nargs_fn u) ==>
               eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val (args_fn u) + k))) =
               eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val (args_fn v) + k))))
            ==> eq_uf_find_spec uf cap_uf uf_fn u = eq_uf_find_spec uf cap_uf uf_fn v)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_j_loop_spec; LET_DEF; LET_END_DEF] THENL [
    DISCH_TAC THEN ASM_REWRITE_TAC[LT];
    ABBREV_TAC `v:int32 = act_fn (j:num)` THEN
    ABBREV_TAC `rv:int32 = eq_uf_find_spec uf cap_uf uf_fn v` THEN
    ASM_CASES_TAC `~(rv:int32 = ru) /\ (val_fn:int32->int64) (u:int32) = val_fn (v:int32) /\
                   (nargs_fn:int32->int32) u = nargs_fn v /\
                   eq_cc_cong_args_spec (val (nargs_fn u)) uf cap_uf argv_fn uf_fn (args_fn u) (args_fn v) 0` THENL [
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `FST (eq_uf_union_spec uf cap_uf uf_fn tch_fn u v) = (word 0:int64)` THENL [
        (* Note: if ru = uf_find u, then rv != ru contradicts FST (uf_union u v) = 0! *)
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN `uf_fn = FST (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn u v))` ASSUME_TAC THENL
        [POP_ASSUM (K ALL_TAC) THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[eq_uf_union_spec; LET_DEF; LET_END_DEF] THEN
         REPEAT (COND_CASES_TAC THEN REWRITE_TAC[FST; SND]) THEN
         CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`uf:int64`; `cap_uf:int64`; `val_fn:int32->int64`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `argv_fn:int32->int32`; `act_fn:num->int32`;
           `u:int32`; `SUC j`; `changed:bool`; `ru:int32`;
           `FST (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn u v))`;
           `SND (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn u v))`]) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        REPEAT CONJ_TAC THENL [
          ASM_REWRITE_TAC[];
          UNDISCH_TAC `uf_fn:int32->int32 = FST (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn u v))` THEN
          DISCH_THEN (fun h -> ASM_REWRITE_TAC[GSYM h]);
          DISCH_TAC THEN
          SUBGOAL_THEN `F` CONTR_TAC THEN
          UNDISCH_TAC `FST (eq_uf_union_spec uf cap_uf uf_fn tch_fn u v) = (word 0:int64)` THEN
          REWRITE_TAC[eq_uf_union_spec; LET_DEF; LET_END_DEF] THEN
          SUBGOAL_THEN `~(eq_uf_find_spec uf cap_uf uf_fn u = eq_uf_find_spec uf cap_uf uf_fn v)`
            (fun th -> REWRITE_TAC[th]) THENL
          [UNDISCH_TAC `~(rv:int32 = ru) /\ (val_fn:int32->int64) (u:int32) = val_fn (v:int32) /\
                        (nargs_fn:int32->int32) u = nargs_fn v /\
                        eq_cc_cong_args_spec (val (nargs_fn u)) uf cap_uf argv_fn uf_fn (args_fn u) (args_fn v) 0` THEN
           STRIP_TAC THEN EXPAND_TAC "rv" THEN
           REWRITE_TAC[GSYM (ASSUME `ru:int32 = eq_uf_find_spec uf cap_uf uf_fn u`)] THEN
           ASM_MESON_TAC[]; ALL_TAC] THEN
          COND_CASES_TAC THEN REWRITE_TAC[FST] THEN CONV_TAC WORD_REDUCE_CONV
        ];
        (* Changed becomes T, so recursive call cannot return F! *)
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`uf:int64`; `cap_uf:int64`; `val_fn:int32->int64`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `argv_fn:int32->int32`; `act_fn:num->int32`;
           `u:int32`; `SUC j`; `T`;
           `eq_uf_find_spec uf cap_uf (FST (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn u v))) u`;
           `FST (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn u v))`;
           `SND (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn u v))`]) THEN
        ASM_REWRITE_TAC[]
      ];
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`uf:int64`; `cap_uf:int64`; `val_fn:int32->int64`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `argv_fn:int32->int32`; `act_fn:num->int32`;
         `u:int32`; `SUC j`; `changed:bool`; `ru:int32`; `uf_fn:int32->int32`; `tch_fn:int32->int32`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      FIRST_ASSUM (fun th ->
        if is_imp (concl th) && lhand (concl th) = `ru:int32 = eq_uf_find_spec uf cap_uf uf_fn u` then
          ASSUME_TAC (MP th (ASSUME `ru:int32 = eq_uf_find_spec uf cap_uf uf_fn u`))
        else fail()) THEN
      X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `d = 0` THENL [
        ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
        SUBGOAL_THEN `eq_cc_cong_args_spec (val (nargs_fn (u:int32))) uf cap_uf argv_fn uf_fn (args_fn u) (args_fn v) 0`
          ASSUME_TAC THENL
        [REWRITE_TAC[EQ_CC_CONG_ARGS_ALL; ADD_CLAUSES] THEN ASM_REWRITE_TAC[];
         UNDISCH_TAC `~(~(rv:int32 = ru) /\ (val_fn:int32->int64) (u:int32) = val_fn (v:int32) /\
                        (nargs_fn:int32->int32) u = nargs_fn v /\
                        eq_cc_cong_args_spec (val (nargs_fn u)) uf cap_uf argv_fn uf_fn (args_fn u) (args_fn v) 0)` THEN
         ASM_REWRITE_TAC[] THEN EXPAND_TAC "rv" THEN MESON_TAC[]];
        FIRST_X_ASSUM (MP_TAC o SPEC `d - 1`) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `SUC j + d - 1 = j + d` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[LET_DEF; LET_END_DEF]
      ]
    ]
  ]);;

let EQ_CC_I_LOOP_NO_CHANGE_INV = prove
 (`!rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn napps act_fn i changed uf_fn tch_fn.
     i + rem_n = napps /\
     FST (eq_cc_i_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
            napps act_fn i changed uf_fn tch_fn) = F
     ==> changed = F /\
         FST (SND (eq_cc_i_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
                     napps act_fn i changed uf_fn tch_fn)) = uf_fn /\
         (!a b. i <= a /\ a < b /\ b < napps ==>
            let u = act_fn a in
            let v = act_fn b in
            val_fn u = val_fn v /\ nargs_fn u = nargs_fn v /\
            (!k. k < val (nargs_fn u) ==>
               eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val (args_fn u) + k))) =
               eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val (args_fn v) + k))))
            ==> eq_uf_find_spec uf cap_uf uf_fn u = eq_uf_find_spec uf cap_uf uf_fn v)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_i_loop_spec; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN ASM_ARITH_TAC;
    STRIP_TAC THEN
    ABBREV_TAC `jr = eq_cc_j_loop_spec (napps - SUC i) uf cap_uf val_fn nargs_fn args_fn argv_fn
                       act_fn (act_fn i) (SUC i) changed
                       (eq_uf_find_spec uf cap_uf uf_fn (act_fn i)) uf_fn tch_fn` THEN
    FIRST_X_ASSUM (MP_TAC o SPECL
      [`uf:int64`; `cap_uf:int64`; `val_fn:int32->int64`; `nargs_fn:int32->int32`;
       `args_fn:int32->int32`; `argv_fn:int32->int32`; `napps:num`; `act_fn:num->int32`;
       `SUC i`; `FST (jr:bool#int32#(int32->int32)#(int32->int32))`;
       `FST (SND (SND (jr:bool#int32#(int32->int32)#(int32->int32))))`;
       `SND (SND (SND (jr:bool#int32#(int32->int32)#(int32->int32))))`]) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC (SPECL [`napps - SUC i`; `uf:int64`; `cap_uf:int64`; `val_fn:int32->int64`;
                   `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`;
                   `act_fn:num->int32`; `(act_fn:num->int32) i`; `SUC i`; `changed:bool`;
                   `eq_uf_find_spec uf cap_uf uf_fn ((act_fn:num->int32) i)`; `uf_fn:int32->int32`; `tch_fn:int32->int32`]
                  EQ_CC_J_LOOP_NO_CHANGE_INV) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `a:num = i` THENL [
        SUBST_ALL_TAC (ASSUME `a:num = i`) THEN
        FIRST_X_ASSUM (MP_TAC o SPEC `b - SUC i`) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `SUC i + b - SUC i = b` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM (MP_TAC o SPECL [`a:num`; `b:num`]) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]]
      ]
    ]
  ]);;

let EQ_CC_CLOSE_FIXPOINT_CONGRUENT = prove
 (`!uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn uf_fn tch_fn act_fn.
     let pass = eq_cc_fp_pass_spec uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
                  uf_fn tch_fn act_fn in
     let napps = FST (SND (SND (SND pass))) in
     let act1 = SND (SND (SND (SND pass))) in
     FST pass = F
     ==> FST (SND pass) = uf_fn /\
         (!a b. a < b /\ b < napps ==>
            let u = act1 a in
            let v = act1 b in
            val_fn u = val_fn v /\ nargs_fn u = nargs_fn v /\
            (!k. k < val (nargs_fn u) ==>
               eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val (args_fn u) + k))) =
               eq_uf_find_spec uf cap_uf uf_fn (argv_fn (word (val (args_fn v) + k))))
            ==> eq_uf_find_spec uf cap_uf uf_fn u = eq_uf_find_spec uf cap_uf uf_fn v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_fp_pass_spec; LET_DEF; LET_END_DEF] THEN DISCH_TAC THEN
  ABBREV_TAC `col = eq_cc_act_collect_spec (val (nnodes:int32) - 1) uf cap_uf
                      kind_fn nargs_fn args_fn argv_fn uf_fn tch_fn 1 0 act_fn` THEN
  MP_TAC (SPECL [`FST (col:num#(num->int32))`; `uf:int64`; `cap_uf:int64`; `val_fn:int32->int64`;
                 `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`;
                 `FST (col:num#(num->int32))`; `SND (col:num#(num->int32))`; `0`; `F`;
                 `uf_fn:int32->int32`; `tch_fn:int32->int32`] EQ_CC_I_LOOP_NO_CHANGE_INV) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; LE_0; LET_DEF; LET_END_DEF] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Machine-code sublemmas for tcalc_x86_eq_cc_close                          *)
(* ========================================================================= *)

let TCALC_X86_EQ_CC_CLOSE_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x068d)) tcalc_x86_eq_cc_close_mc /\
            read RIP s = word (pc + 0x0982) /\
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
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_cc = pc + 0x068d` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x2f5)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 757 = pc + 2434`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY SAFE_MONOTONE_MAYCHANGE_TAC);;

(* Phase 1: Init loop [0x06de .. 0x06f3) *)
let TCALC_X86_EQ_CC_INIT_LOOP = prove
 (`!rem_n pc uf cap_uf touched nnodes c uf_fn tch_fn stackpointer.
     c + rem_n = val nnodes /\ val nnodes <= val cap_uf /\ 4 * val cap_uf <= 2 EXP 64 /\
     ~(uf = word 0) /\ ~(touched = word 0) /\
     nonoverlapping (word pc, 5475) (uf, 4 * val cap_uf) /\
     nonoverlapping (word pc, 5475) (touched, 4 * val cap_uf) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (uf, 4 * val cap_uf) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (touched, 4 * val cap_uf) /\
     nonoverlapping (uf, 4 * val cap_uf) (touched, 4 * val cap_uf)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x068d)) tcalc_x86_eq_cc_close_mc /\
                read RIP s = word (pc + 0x06de) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read R12 s = uf /\ read RDX s = touched /\
                read RCX s = word c /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s)
           (\s. read RIP s = word (pc + 0x06f3) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read R12 s = uf /\
                eq_uf_mem uf cap_uf (\u. if c <= val u /\ val u < val nnodes then u else uf_fn u) s /\
                eq_touched_mem touched cap_uf (\u. if c <= val u /\ val u < val nnodes then word 0 else tch_fn u) s)
           (MAYCHANGE [RIP; RCX] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (uf, 4 * val cap_uf);
                       memory :> bytes (touched, 4 * val cap_uf)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THENL [
    SUBGOAL_THEN `val (word c:int32) = c /\ c = val (nnodes:int32)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `nnodes:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x051)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 81 = pc + 1758`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; CMP32_CF_EQ; LE_REFL] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THENL [
      REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(c <= val (u:int32) /\ val u < val (nnodes:int32)) /\
                    ~(val (nnodes:int32) <= val u /\ val u < val nnodes)`
        (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      PRESERVE_READ_BY_MAYCHANGE_TAC THEN
      FIRST_ASSUM (MP_TAC o SPEC `u:int32` o REWRITE_RULE[eq_uf_mem] o
        check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(c <= val (u:int32) /\ val u < val (nnodes:int32)) /\
                    ~(val (nnodes:int32) <= val u /\ val u < val nnodes)`
        (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      PRESERVE_READ_BY_MAYCHANGE_TAC THEN
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o
        check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN
      ASM_SIMP_TAC[]
    ];
    SUBGOAL_THEN `c < val (nnodes:int32) /\ c < val (cap_uf:int64) /\
                  val (word c:int32) = c /\ val (word c:int64) = c /\
                  word_zx (word_add (word c:int32) (word 1)):int64 = word (SUC c)`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `nnodes:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
        REWRITE_TAC[ADD1] THEN
        SUBGOAL_THEN `c MOD 2 EXP 32 = c /\ 1 MOD 2 EXP 32 = 1 /\ (c + 1) MOD 2 EXP 32 = c + 1 /\ (c + 1) MOD 2 EXP 64 = c + 1`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC
      ]; ALL_TAC
    ] THEN
    ABBREV_TAC `uf1 = (\u:int32. if u = word c then (word c:int32) else uf_fn u)` THEN
    ABBREV_TAC `tch1 = (\u:int32. if u = word c then (word 0:int32) else tch_fn u)` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x06de`
     `\s. bytes_loaded s (word (pc + 0x068d)) tcalc_x86_eq_cc_close_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read R12 s = uf /\ read RDX s = touched /\
          read RCX s = word (SUC c) /\
          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
          eq_uf_mem uf cap_uf uf1 s /\
          eq_touched_mem touched cap_uf tch1 s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_cc = pc + 0x068d` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x051)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 81 = pc + 1758`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; CMP32_CF_EQ; GSYM NOT_LT] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--6) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
      SUBGOAL_THEN
        `nonoverlapping (word (pc + 0x068d), 772) (word_add uf (word (4 * c)), 4) /\
         nonoverlapping (word (pc + 0x068d), 772) (word_add touched (word (4 * c)), 4) /\
         nonoverlapping (word_sub stackpointer (word 76), 4) (word_add uf (word (4 * c)), 4) /\
         nonoverlapping (word_sub stackpointer (word 76), 4) (word_add touched (word (4 * c)), 4) /\
         nonoverlapping (word_add uf (word (4 * c)), 4) (word_add touched (word (4 * c)), 4)`
        STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN
      TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
      TRY (REWRITE_TAC[bytes_loaded; tcalc_x86_eq_cc_close_mc; LENGTH] THEN
           CONV_TAC NUM_REDUCE_CONV THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o check (fun th ->
             can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th))) THEN
           REWRITE_TAC[bytes_loaded; tcalc_x86_eq_cc_close_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN
           EXPAND_DROP_TAC "uf1" THEN BETA_TAC THEN
           ASM_CASES_TAC `u:int32 = word c` THENL [
             ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
             TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32]);
             ASM_REWRITE_TAC[] THEN
             SUBGOAL_THEN `nonoverlapping (word_add uf (word (4 * val (u:int32))), 4) (word_add uf (word (4 * c)), 4) /\
                           nonoverlapping (word_add uf (word (4 * val (u:int32))), 4) (word_add touched (word (4 * c)), 4)`
               STRIP_ASSUME_TAC THENL
             [CONJ_TAC THENL
              [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap_uf:int64)` THEN
               ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(u:int32 = word c)` THEN
               REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC;
               NONOVERLAPPING_TAC]; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o SPEC `u:int32` o REWRITE_RULE[eq_uf_mem] o
               check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[]
           ] THEN NO_TAC) THEN
      REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN
      EXPAND_DROP_TAC "tch1" THEN BETA_TAC THEN
      ASM_CASES_TAC `u:int32 = word c` THENL [
        ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32];
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `nonoverlapping (word_add touched (word (4 * val (u:int32))), 4) (word_add uf (word (4 * c)), 4) /\
                      nonoverlapping (word_add touched (word (4 * val (u:int32))), 4) (word_add touched (word (4 * c)), 4)`
          STRIP_ASSUME_TAC THENL
        [CONJ_TAC THENL
         [NONOVERLAPPING_TAC;
          MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap_uf:int64)` THEN
          ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(u:int32 = word c)` THEN
          REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o
          check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN
        ASM_SIMP_TAC[]
      ];
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `uf:int64`; `cap_uf:int64`; `touched:int64`; `nnodes:int32`;
         `SUC c`; `uf1:int32->int32`; `tch1:int32->int32`; `stackpointer:int64`]) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th ->
        let dedup_th = TAUT `a /\ b /\ a /\ c <=> a /\ b /\ c` in
        REWRITE_TAC[SOME_FLAGS; CONJ_ASSOC; dedup_th] THEN
        MATCH_MP_TAC (MATCH_MP ENSURES_POST_WEAKEN (REWRITE_RULE[SOME_FLAGS; CONJ_ASSOC; dedup_th] th))) THEN
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [
        SUBGOAL_THEN
          `(\u:int32. if SUC c <= val u /\ val u < val (nnodes:int32) then u else uf1 u) =
           (\u:int32. if c <= val u /\ val u < val nnodes then u else uf_fn u)`
          (fun th -> ASM_REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:int32` THEN EXPAND_DROP_TAC "uf1" THEN BETA_TAC THEN
        ASM_CASES_TAC `u:int32 = word c` THENL [
          ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN TRY ASM_ARITH_TAC THEN
          COND_CASES_TAC THEN TRY ASM_ARITH_TAC;
          SUBGOAL_THEN `~(val (u:int32) = c)` ASSUME_TAC THENL
          [UNDISCH_TAC `~(u:int32 = word c)` THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(SUC c <= val (u:int32) /\ val u < val (nnodes:int32)) <=>
                        (c <= val u /\ val u < val nnodes)`
            (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC
        ];
        SUBGOAL_THEN
          `(\u:int32. if SUC c <= val u /\ val u < val (nnodes:int32) then (word 0:int32) else tch1 u) =
           (\u:int32. if c <= val u /\ val u < val nnodes then (word 0:int32) else tch_fn u)`
          (fun th -> ASM_REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:int32` THEN EXPAND_DROP_TAC "tch1" THEN BETA_TAC THEN
        ASM_CASES_TAC `u:int32 = word c` THENL [
          ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN TRY ASM_ARITH_TAC THEN
          COND_CASES_TAC THEN TRY ASM_ARITH_TAC;
          SUBGOAL_THEN `~(val (u:int32) = c)` ASSUME_TAC THENL
          [UNDISCH_TAC `~(u:int32 = word c)` THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `(SUC c <= val (u:int32) /\ val u < val (nnodes:int32)) <=>
                        (c <= val u /\ val u < val nnodes)`
            (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC
        ]
      ]
    ]
  ]);;

(* Phase 2: Scan VAR/LOCAL bindings loop [0x06f9 .. 0x0745) *)
let TCALC_X86_EQ_CC_SCAN_VARS_LOOP = prove
 (`!rem_n pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
    nnodes nargv capbind capenv neq_pairs cap_uf
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn
    t uf_fn tch_fn stackpointer.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     (rem_n = 0 ==> val nnodes <= t) /\ (0 < rem_n ==> t + rem_n = val nnodes) /\
     t < 2 EXP 32 /\ val nnodes <= val cap_uf /\ 4 * val cap_uf <= 2 EXP 64 /\
     ~(uf = word 0) /\ ~(active_apps = word 0) /\ ~(touched = word 0) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     (!u:int32. val u < val nnodes ==> val (df u) < val nnodes) /\
     eq_cc_nonoverlap pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
       nnodes nargv capbind capenv neq_pairs cap_uf stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x06f9) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word t /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s)
           (\s. let res = eq_cc_scan_vars_spec rem_n uf cap_uf df kind_fn t uf_fn tch_fn in
                read RIP s = word (pc + 0x0745) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                eq_uf_mem uf cap_uf (FST res) s /\
                eq_touched_mem touched cap_uf (SND res) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R14] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 56);
                       memory :> bytes (uf, 4 * val cap_uf);
                       memory :> bytes (touched, 4 * val cap_uf)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_scan_vars_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL [
    SUBGOAL_THEN `val (nnodes:int32) <= t /\ val (word t:int32) = t` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x06c)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 108 = pc + 1785`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; CMP32_CF_EQ; GSYM NOT_LE] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
    (* Inductive step: t < nnodes *)
    ABBREV_TAC `df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn` THEN
    ABBREV_TAC `tw:int32 = word t` THEN
    SUBGOAL_THEN `t + SUC rem_n = val (nnodes:int32) /\ t < val nnodes /\ val (tw:int32) = t /\
                  val (tw:int32) < val (nnodes:int32) /\
                  val (word t:int32) = t /\
                  word_zx (word_add (word t:int32) (word 1)):int64 = word (SUC t)`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `nnodes:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
      SUBGOAL_THEN `t + SUC rem_n = val (nnodes:int32)` ASSUME_TAC THENL
      [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_imp (concl th) && can (find_term ((=) `SUC rem_n`)) (concl th))) THEN
       REWRITE_TAC[LT_0]; ALL_TAC] THEN
      SUBGOAL_THEN `val (tw:int32) = t` ASSUME_TAC THENL
      [EXPAND_TAC "tw" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64; ADD1] THEN
        SUBGOAL_THEN `t MOD 2 EXP 32 = t /\ 1 MOD 2 EXP 32 = 1 /\ (t + 1) MOD 2 EXP 32 = t + 1 /\ (t + 1) MOD 2 EXP 64 = t + 1`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC
      ]; ALL_TAC
    ] THEN
    ABBREV_TAC `k:byte = (kind_fn:int32->byte) (tw:int32)` THEN
    ABBREV_TAC `dt:int32 = (df:int32->int32) (tw:int32)` THEN
    ABBREV_TAC `uf1 = (if (k:byte = word 3 \/ k = word 4) /\ ~(dt:int32 = tw) then FST (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn tw dt)) else uf_fn)` THEN
    ABBREV_TAC `tch1 = (if (k:byte = word 3 \/ k = word 4) /\ ~(dt:int32 = tw) then SND (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn tw dt)) else tch_fn)` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x06f9`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = uf /\ read R13 s = active_apps /\
          read R14 s = word (SUC t) /\
          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
          eq_uf_mem uf cap_uf uf1 s /\
          eq_touched_mem touched cap_uf tch1 s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `k:byte = word 3 \/ k = word 4` THENL [
        (* VAR or LOCAL: enter 0x071b -> call deref -> compare -> maybe call uf_union -> inc r14d -> jmp 0x06f9 *)
        ENSURES_SEQUENCE_TAC `pc + 0x0726`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = word t /\
              read RAX s = word_zx dt /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_uf_mem uf cap_uf uf_fn s /\
              eq_touched_mem touched cap_uf tch_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x0028`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 96) /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0726) /\
                read RDI s = vm /\ read ESI s = tw /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word t /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                STRIP_ASSUME_TAC d THEN
                STRIP_ASSUME_TAC (MP (SPEC `tw:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (tw:int32) < val (nnodes:int32)`))
              else fail()) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            ABBREV_TAC `pc_cc = pc + 0x068d` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x06c)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 108 = pc + 1785`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; CMP32_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--9) THEN
            (FIRST_ASSUM DISJ_CASES_TAC THENL [
              RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; EQ_WORD_SUB_ZX_BYTE_3;
                              ASSUME `kind_fn (tw:int32) = (k:byte)`; ASSUME `val (tw:int32) = t`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (10--12);
              SUBGOAL_THEN `~(k:byte = word 3)` ASSUME_TAC THENL
              [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; EQ_WORD_SUB_ZX_BYTE_3;
                              ASSUME `kind_fn (tw:int32) = (k:byte)`; ASSUME `val (tw:int32) = t`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (10--11) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (12--14)
            ]) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
            REWRITE_TAC (stack_frame_rews `144`) THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 153 = pc + 1830`] THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC ESI THEN EXPAND_TAC "tw" THEN REFL_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
                 REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `144`;
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                           `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                           `bind_fn:num->int32`; `env_fn:num->int32`; `tw:int32`;
                           `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0726):int64`]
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
                  PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem;
                                   eq_uf_mem; eq_touched_mem; READ_COMPONENT_COMPOSE] THEN
                  PURE_REWRITE_TAC[th] THEN
                  PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                   GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem;
                                   GSYM eq_cc_view_mem; GSYM eq_touched_mem] THEN
                  PURE_REWRITE_TAC[GSYM eq_uf_mem]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
            ]
          ];
          (* At 0x0726: compare eax (= dt) vs r14d (= tw) *)
          ASM_CASES_TAC `dt:int32 = tw` THENL [
            (* dt = tw: skip union, inc r14d, jmp 0x06f9 *)
            SUBGOAL_THEN `uf1 = uf_fn /\ tch1 = tch_fn` STRIP_ASSUME_TAC THENL
            [MAP_EVERY UNABBREV_TAC ["uf1"; "tch1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
            ABBREV_TAC `pc_cc = pc + 0x068d` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x099)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 153 = pc + 1830`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                            ASSUME `dt:int32 = tw`; ASSUME `val (tw:int32) = t`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--4) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
            (* dt != tw: call uf_union(uf, cap_uf, tw, dt, touched), then inc r14d, jmp 0x06f9 *)
            SUBGOAL_THEN `uf1 = FST (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn tw dt)) /\
                          tch1 = SND (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn tw dt))`
              STRIP_ASSUME_TAC THENL
            [MAP_EVERY UNABBREV_TAC ["uf1"; "tch1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN `val (tw:int32) < val (cap_uf:int64) /\ val (dt:int32) < val cap_uf`
              STRIP_ASSUME_TAC THENL
            [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
             SUBGOAL_THEN `val (dt:int32) < val (nnodes:int32)` MP_TAC THENL
             [EXPAND_TAC "dt" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_ARITH_TAC]; ALL_TAC] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0740`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R12 s = uf /\ read R13 s = active_apps /\
                  read R14 s = word t /\
                  read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                  eq_uf_mem uf cap_uf uf1 s /\
                  eq_touched_mem touched cap_uf tch1 s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x0108`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 96) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0740) /\
                    read RDI s = uf /\ read RSI s = cap_uf /\ read EDX s = tw /\
                    read ECX s = dt /\ read R8 s = touched /\
                    read RBX s = vm /\ read RBP s = eqv /\
                    read R12 s = uf /\ read R13 s = active_apps /\
                    read R14 s = word t /\
                    read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                    eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                    eq_uf_mem uf cap_uf uf_fn s /\
                    eq_touched_mem touched cap_uf tch_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
                    STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
                  else fail()) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                ABBREV_TAC `pc_cc = pc + 0x068d` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x099)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 153 = pc + 1830`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                                ASSUME `~(dt:int32 = tw)`; ASSUME `val (tw:int32) = t`] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--8) THEN
                ENSURES_FINAL_STATE_TAC THEN
                ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                REWRITE_TAC (stack_frame_rews `144`) THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 179 = pc + 1856`] THEN NO_TAC) THEN
                TRY (PRESERVE_REG32_TAC EDX THEN EXPAND_TAC "tw" THEN REFL_TAC) THEN
                TRY (PRESERVE_REG32_TAC ECX THEN REFL_TAC) THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
                     REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `144`;
                MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap_uf:int64`; `touched:int64`;
                               `uf_fn:int32->int32`; `tch_fn:int32->int32`; `tw:int32`; `dt:int32`;
                               `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0740):int64`;
                               `vm:int64`; `eqv:int64`; `uf:int64`; `active_apps:int64`]
                              TCALC_X86_EQ_UF_UNION_CORRECT) THEN
                ANTS_TAC THENL [
                  RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
                  ALL_TAC
                ] THEN
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  REWRITE_TAC[SOME_FLAGS] THEN
                  SUBGOAL_THEN `~(touched:int64 = word 0)` (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
                  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                  REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  NORM_STACK_ASSUMS_TAC THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                  REWRITE_TAC (stack_frame_rews `144`) THEN
                  ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; LET_DEF; LET_END_DEF] THEN
                       REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  ASM_MESON_TAC[]
                ]
              ];
              (* 0x0740: inc r14d; jmp 0x06f9 *)
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
              ABBREV_TAC `pc_cc = pc + 0x068d` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x0b3)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 179 = pc + 1856`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
              REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
            ]
          ]
        ];
        (* Neither VAR nor LOCAL: skip straight to 0x0740 *)
        SUBGOAL_THEN `~(k:byte = word 3) /\ ~(k = word 4) /\ uf1 = uf_fn /\ tch1 = tch_fn`
          STRIP_ASSUME_TAC THENL
        [MAP_EVERY UNABBREV_TAC ["uf1"; "tch1"] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
            let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
            STRIP_ASSUME_TAC d THEN
            STRIP_ASSUME_TAC (MP (SPEC `tw:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (tw:int32) < val (nnodes:int32)`))
          else fail()) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x06c)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 108 = pc + 1785`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; CMP32_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--9) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; EQ_WORD_SUB_ZX_BYTE_3;
                        ASSUME `kind_fn (tw:int32) = (k:byte)`; ASSUME `val (tw:int32) = t`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (10--11) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (12--13) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
      ];
      (* Inductive call for rem *)
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
         `SUC t`; `uf1:int32->int32`; `tch1:int32->int32`; `stackpointer:int64`]) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
      ANTS_TAC THENL [
        MP_TAC (ISPEC `nnodes:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
        DISCH_THEN (fun th ->
        let dedup_th = TAUT `a /\ b /\ a /\ c <=> a /\ b /\ c` in
        REWRITE_TAC[SOME_FLAGS; CONJ_ASSOC; dedup_th] THEN
        MATCH_MP_TAC (MATCH_MP ENSURES_POST_WEAKEN (REWRITE_RULE[SOME_FLAGS; CONJ_ASSOC; dedup_th] th))) THEN
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXPAND_TAC ["uf1"; "tch1"; "k"; "dt"; "tw"] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* Phase 3: Union bubble equality pairs loop [0x0748 .. 0x078c) *)
let TCALC_X86_EQ_CC_EQ_PAIRS_LOOP = prove
 (`!rem_n pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
    nnodes nargv capbind capenv neq_pairs cap_uf
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn
    eqp_l eqp_r idx uf_fn tch_fn stackpointer.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     idx + rem_n = val neq_pairs /\ val nnodes <= val cap_uf /\ 4 * val cap_uf <= 2 EXP 64 /\
     8 * val neq_pairs <= 2 EXP 64 /\
     ~(uf = word 0) /\ ~(active_apps = word 0) /\ ~(touched = word 0) /\
     (!i. i < val neq_pairs ==> val (eqp_l i) < val nnodes /\ val (eqp_r i) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     (!u:int32. val u < val nnodes ==> val (df u) < val nnodes) /\
     eq_cc_nonoverlap pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
       nnodes nargv capbind capenv neq_pairs cap_uf stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0748) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word idx /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s)
           (\s. let res = eq_cc_eq_pairs_spec rem_n uf cap_uf df eqp_l eqp_r idx uf_fn tch_fn in
                read RIP s = word (pc + 0x078c) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                eq_uf_mem uf cap_uf (FST res) s /\
                eq_touched_mem touched cap_uf (SND res) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 56);
                       memory :> bytes (uf, 4 * val cap_uf);
                       memory :> bytes (touched, 4 * val cap_uf)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_eq_pairs_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL [
    SUBGOAL_THEN `val (word idx:int64) = idx /\ idx = val (neq_pairs:int64)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `neq_pairs:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
    FIRST_ASSUM (fun th ->
      if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
        STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
      else fail()) THEN
    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x0bb)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 187 = pc + 1864`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
    (* Inductive step: idx < val neq_pairs *)
    ABBREV_TAC `df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn` THEN
    ABBREV_TAC `pl:int32 = eqp_l (idx:num)` THEN
    ABBREV_TAC `pr:int32 = eqp_r (idx:num)` THEN
    ABBREV_TAC `dl_v:int32 = (df:int32->int32) (pl:int32)` THEN
    ABBREV_TAC `dr:int32 = (df:int32->int32) (pr:int32)` THEN
    ABBREV_TAC `uf1 = FST (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn dl_v dr))` THEN
    ABBREV_TAC `tch1 = SND (SND (eq_uf_union_spec uf cap_uf uf_fn tch_fn dl_v dr))` THEN
    SUBGOAL_THEN `idx < val (neq_pairs:int64) /\ val (word idx:int64) = idx /\
                  val (pl:int32) < val (nnodes:int32) /\ val (pr:int32) < val nnodes /\
                  val (dl_v:int32) < val (cap_uf:int64) /\ val (dr:int32) < val cap_uf /\
                  word_add (word idx:int64) (word 1) = word (SUC idx)`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `neq_pairs:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
      SUBGOAL_THEN `idx < val (neq_pairs:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val (pl:int32) < val (nnodes:int32) /\ val (pr:int32) < val nnodes` STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_DROP_TAC ["pl"; "pr"] THEN
       FIRST_X_ASSUM (MATCH_MP_TAC o check (fun th -> is_forall (concl th) && can (find_term ((=) `eqp_l:num->int32`)) (concl th))) THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `val (dl_v:int32) < val (nnodes:int32) /\ val (dr:int32) < val nnodes` STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["dl_v"; "dr"] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[ADD1; WORD_ADD]
      ]; ALL_TAC
    ] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0748`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = uf /\ read R13 s = active_apps /\
          read R14 s = word (SUC idx) /\
          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
          eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
          eq_uf_mem uf cap_uf uf1 s /\
          eq_touched_mem touched cap_uf tch1 s` THEN
    CONJ_TAC THENL [
      (* 1. deref(pl) -> 0x075e; 2. deref(pr) -> 0x0772; 3. uf_union(dl, dr) -> 0x0787; 4. inc r14, jmp 0x0748 *)
      ENSURES_SEQUENCE_TAC `pc + 0x0772`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = uf /\ read R13 s = active_apps /\
            read R14 s = word idx /\ read R15 s = word_zx dl_v /\ read RAX s = word_zx dr /\
            read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
            eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
            eq_uf_mem uf cap_uf uf_fn s /\
            eq_touched_mem touched cap_uf tch_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x075e`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = word idx /\ read RAX s = word_zx dl_v /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
              eq_uf_mem uf cap_uf uf_fn s /\
              eq_touched_mem touched cap_uf tch_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x0028`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 96) /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x075e) /\
                read RDI s = vm /\ read ESI s = pl /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word idx /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
                STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
              else fail()) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_pairs_ro_mem`)) (concl th) then
                STRIP_ASSUME_TAC (MP (SPEC `idx:num` (REWRITE_RULE[eq_pairs_ro_mem] th)) (ASSUME `idx < val (neq_pairs:int64)`))
              else fail()) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            ABBREV_TAC `pc_cc = pc + 0x068d` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x0bb)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 187 = pc + 1864`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--6) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
            REWRITE_TAC (stack_frame_rews `144`) THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 209 = pc + 1886`] THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC ESI THEN EXPAND_TAC "pl" THEN REFL_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; eq_pairs_ro_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
                 REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `144`;
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                           `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                           `bind_fn:num->int32`; `env_fn:num->int32`; `pl:int32`;
                           `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x075e):int64`]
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
                  PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem;
                                   eq_pairs_ro_mem; eq_uf_mem; eq_touched_mem; READ_COMPONENT_COMPOSE] THEN
                  PURE_REWRITE_TAC[th] THEN
                  PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                   GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem;
                                   GSYM eq_cc_view_mem; GSYM eq_pairs_ro_mem; GSYM eq_touched_mem] THEN
                  PURE_REWRITE_TAC[GSYM eq_uf_mem]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
            ]
          ];
          (* 0x075e: save dl -> r15d, load pr -> esi, call deref -> 0x0772 *)
          ENSURES_SEQUENCE_TAC `pc + 0x0028`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 96) /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0772) /\
                read RDI s = vm /\ read ESI s = pr /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word idx /\ read R15 s = word_zx dl_v /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
                STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
              else fail()) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_pairs_ro_mem`)) (concl th) then
                STRIP_ASSUME_TAC (MP (SPEC `idx:num` (REWRITE_RULE[eq_pairs_ro_mem] th)) (ASSUME `idx < val (neq_pairs:int64)`))
              else fail()) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            SUBGOAL_THEN `word_add (word_add (eq_pairs:int64) (word (8 * idx))) (word 4) = word_add eq_pairs (word (8 * idx + 4))`
              ASSUME_TAC THENL [REWRITE_TAC[EQ_WORD_ADD_4_MUL_8]; ALL_TAC] THEN
            ABBREV_TAC `pc_cc = pc + 0x068d` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x0d1)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 209 = pc + 1886`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--5) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
            REWRITE_TAC (stack_frame_rews `144`) THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 229 = pc + 1906`] THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC ESI THEN EXPAND_TAC "pr" THEN REFL_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; eq_pairs_ro_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
                 REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `144`;
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                           `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                           `bind_fn:num->int32`; `env_fn:num->int32`; `pr:int32`;
                           `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0772):int64`]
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
                  PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem;
                                   eq_pairs_ro_mem; eq_uf_mem; eq_touched_mem; READ_COMPONENT_COMPOSE] THEN
                  PURE_REWRITE_TAC[th] THEN
                  PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                   GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem;
                                   GSYM eq_cc_view_mem; GSYM eq_pairs_ro_mem; GSYM eq_touched_mem] THEN
                  PURE_REWRITE_TAC[GSYM eq_uf_mem]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
            ]
          ]
        ];
        (* 0x0772: call uf_union(dl, dr) -> 0x0787 -> inc r14; jmp 0x0748 *)
        ENSURES_SEQUENCE_TAC `pc + 0x0787`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = word idx /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
              eq_uf_mem uf cap_uf uf1 s /\
              eq_touched_mem touched cap_uf tch1 s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x0108`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 96) /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0787) /\
                read RDI s = uf /\ read RSI s = cap_uf /\ read EDX s = dl_v /\
                read ECX s = dr /\ read R8 s = touched /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word idx /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
                STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
              else fail()) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            ABBREV_TAC `pc_cc = pc + 0x068d` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x0e5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 229 = pc + 1906`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--6) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
            REWRITE_TAC (stack_frame_rews `144`) THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 250 = pc + 1927`] THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC EDX THEN REFL_TAC) THEN
            TRY (PRESERVE_REG32_TAC ECX THEN REFL_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; eq_pairs_ro_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
                 REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `144`;
            MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap_uf:int64`; `touched:int64`;
                           `uf_fn:int32->int32`; `tch_fn:int32->int32`; `dl_v:int32`; `dr:int32`;
                           `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0787):int64`;
                           `vm:int64`; `eqv:int64`; `uf:int64`; `active_apps:int64`]
                          TCALC_X86_EQ_UF_UNION_CORRECT) THEN
            ANTS_TAC THENL [
              RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
              ALL_TAC
            ] THEN
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN
              SUBGOAL_THEN `~(touched:int64 = word 0)` (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
              REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
              REWRITE_TAC (stack_frame_rews `144`) THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; eq_pairs_ro_mem; LET_DEF; LET_END_DEF] THEN
                   REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              ASM_MESON_TAC[]
            ]
          ];
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
          ABBREV_TAC `pc_cc = pc + 0x068d` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x0fa)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 250 = pc + 1927`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
          ENSURES_FINAL_STATE_TAC THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
        ]
      ];
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
         `eqp_l:num->int32`; `eqp_r:num->int32`; `SUC idx`;
         `uf1:int32->int32`; `tch1:int32->int32`; `stackpointer:int64`]) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th ->
        let dedup_th = TAUT `a /\ b /\ a /\ c <=> a /\ b /\ c` in
        REWRITE_TAC[SOME_FLAGS; CONJ_ASSOC; dedup_th] THEN
        MATCH_MP_TAC (MATCH_MP ENSURES_POST_WEAKEN (REWRITE_RULE[SOME_FLAGS; CONJ_ASSOC; dedup_th] th))) THEN
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
    ]
  ]);;

(* Phase 4a inner loop: active APP argument touched check [0x07d0 .. 0x07fb / 0x080b) *)
let TCALC_X86_EQ_CC_ACT_ARG_LOOP = prove
 (`!rem_n pc vm eqv nodes argv eq_pairs uf active_apps touched
    nnodes nargv neq_pairs cap_uf
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    uf_fn tch_fn (nargs:int32) args_base k r14v r15v stackpointer.
     k + rem_n = val nargs /\ val args_base + val nargs <= nargv /\ nargv < 2 EXP 32 /\
     val nnodes <= val cap_uf /\ 4 * val cap_uf <= 2 EXP 64 /\
     ~(uf = word 0) /\ ~(active_apps = word 0) /\ ~(touched = word 0) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 144), 152) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (vm, 232) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (eqv, 96) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (nodes, 40 * val nnodes) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (argv, 4 * nargv) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (uf, 4 * val cap_uf) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (touched, 4 * val cap_uf)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x07d0) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = r14v /\ read R15 s = r15v /\
                read R11 s = word_zx nargs /\ read R10 s = word_zx args_base /\
                read R9 s = word k /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s)
           (\s. let hit = eq_cc_act_arg_spec rem_n uf cap_uf argv_fn uf_fn tch_fn args_base k in
                read RIP s = word (if hit then pc + 0x07fb else pc + 0x080b) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = r14v /\ read R15 s = r15v)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 96), 8)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_act_arg_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL [
    SUBGOAL_THEN `val (word k:int32) = k /\ k = val (nargs:int32)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x143)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 323 = pc + 2000`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; LE_REFL] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
    (* Inductive step: k < val nargs *)
    ABBREV_TAC `aidx:int32 = word (val (args_base:int32) + k)` THEN
    ABBREV_TAC `arg:int32 = (argv_fn:int32->int32) (aidx:int32)` THEN
    ABBREV_TAC `ra:int32 = eq_uf_find_spec uf cap_uf uf_fn arg` THEN
    SUBGOAL_THEN `k < val (nargs:int32) /\ val (word k:int32) = k /\
                  val (aidx:int32) = val args_base + k /\ val aidx < nargv /\
                  val (arg:int32) < val (nnodes:int32) /\ val (ra:int32) < val (cap_uf:int64) /\
                  word_subword (word_add (word_zx args_base:int64) (word k)) (0, 32):int32 = aidx /\
                  word_zx (word_add (word k:int32) (word 1)):int64 = word (SUC k)`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
      SUBGOAL_THEN `val (aidx:int32) = val (args_base:int32) + k` ASSUME_TAC THENL
      [EXPAND_TAC "aidx" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val (arg:int32) < val (nnodes:int32)` ASSUME_TAC THENL
      [EXPAND_TAC "arg" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val (ra:int32) < val (cap_uf:int64)` ASSUME_TAC THENL
      [EXPAND_TAC "ra" THEN MATCH_MP_TAC EQ_UF_FIND_IN_BOUNDS THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        EXPAND_TAC "aidx" THEN REWRITE_TAC[GSYM VAL_EQ; WORD_SUBWORD_ZX32; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
        SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ (val (args_base:int32) + k) MOD 2 EXP 64 = val args_base + k /\ (val args_base + k) MOD 2 EXP 32 = val args_base + k`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64; ADD1] THEN
        SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1 /\ (k + 1) MOD 2 EXP 64 = k + 1`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC
      ]; ALL_TAC
    ] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x07ec`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = uf /\ read R13 s = active_apps /\
          read R14 s = r14v /\ read R15 s = r15v /\
          read R11 s = word_zx nargs /\ read R10 s = word_zx args_base /\
          read R9 s = word k /\ read RAX s = word_zx ra /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
          eq_uf_mem uf cap_uf uf_fn s /\
          eq_touched_mem touched cap_uf tch_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x00dd`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 96) /\
            read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x07ec) /\
            read RDI s = uf /\ read RSI s = cap_uf /\ read EDX s = arg /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = uf /\ read R13 s = active_apps /\
            read R14 s = r14v /\ read R15 s = r15v /\
            read R11 s = word_zx nargs /\ read R10 s = word_zx args_base /\
            read R9 s = word k /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
            eq_uf_mem uf cap_uf uf_fn s /\
            eq_touched_mem touched cap_uf tch_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
            let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
            STRIP_ASSUME_TAC d THEN
            ASSUME_TAC (MP (SPEC `aidx:int32` (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (aidx:int32) < nargv`))
          else fail()) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
            STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
          else fail()) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x143)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 323 = pc + 2000`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--8) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
        REWRITE_TAC (stack_frame_rews `144`) THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 351 = pc + 2028`] THEN NO_TAC) THEN
        TRY (PRESERVE_REG32_TAC EDX THEN EXPAND_TAC "arg" THEN REFL_TAC) THEN
        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `144`;
        MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap_uf:int64`; `uf_fn:int32->int32`; `arg:int32`;
                       `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x07ec):int64`]
                      TCALC_X86_EQ_UF_FIND_CORRECT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `read memory s1 = read memory s0`
            (fun th -> ASSUME_TAC th THEN
              PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_cc_view_mem;
                               eq_uf_mem; eq_touched_mem; READ_COMPONENT_COMPOSE] THEN
              PURE_REWRITE_TAC[th] THEN
              PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                               GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_cc_view_mem;
                               GSYM eq_touched_mem] THEN
              PURE_REWRITE_TAC[GSYM eq_uf_mem]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
        ]
      ];
      (* At 0x07ec: test touched[ra] <> 0 *)
      ASM_CASES_TAC `(tch_fn:int32->int32) (ra:int32) = word 0` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x07d0`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = r14v /\ read R15 s = r15v /\
              read R11 s = word_zx nargs /\ read R10 s = word_zx args_base /\
              read R9 s = word (SUC k) /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_uf_mem uf cap_uf uf_fn s /\
              eq_touched_mem touched cap_uf tch_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
              STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
            else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_touched_mem`)) (concl th) then
              ASSUME_TAC (MP (SPEC `ra:int32` (MP (REWRITE_RULE[eq_touched_mem] th) (ASSUME `~(touched:int64 = word 0)`))) (ASSUME `val (ra:int32) < val (cap_uf:int64)`))
            else fail()) THEN
          ABBREV_TAC `pc_cc = pc + 0x068d` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x15f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 351 = pc + 2028`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--3) THEN
          RESOLVE_RIP_TAC[VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (4--5) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`; `eq_pairs:int64`;
             `uf:int64`; `active_apps:int64`; `touched:int64`;
             `nnodes:int32`; `nargv:num`; `neq_pairs:int64`; `cap_uf:int64`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
             `val_fn:int32->int64`; `argv_fn:int32->int32`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
             `nargs:int32`; `args_base:int32`; `SUC k`; `r14v:int64`; `r15v:int64`; `stackpointer:int64`]) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
        ];
        (* Hit! Jump to 0x07fb *)
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
            STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
          else fail()) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_touched_mem`)) (concl th) then
            ASSUME_TAC (MP (SPEC `ra:int32` (MP (REWRITE_RULE[eq_touched_mem] th) (ASSUME `~(touched:int64 = word 0)`))) (ASSUME `val (ra:int32) < val (cap_uf:int64)`))
          else fail()) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x15f)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 351 = pc + 2028`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
        ENSURES_FINAL_STATE_TAC THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* Phase 4a outer loop: collect active APP nodes [0x07a2 .. 0x0810) *)
let TCALC_X86_EQ_CC_ACT_COLLECT_LOOP = prove
 (`!rem_n pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
    nnodes nargv capbind capenv neq_pairs cap_uf
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    uf_fn tch_fn t napps act_fn stackpointer.
     (rem_n = 0 ==> val nnodes <= t) /\ (0 < rem_n ==> t + rem_n = val nnodes) /\
     t < 2 EXP 32 /\ napps + rem_n <= val cap_uf /\
     val nnodes <= val cap_uf /\ 4 * val cap_uf <= 2 EXP 64 /\ nargv < 2 EXP 32 /\
     ~(uf = word 0) /\ ~(active_apps = word 0) /\ ~(touched = word 0) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 0 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     eq_cc_nonoverlap pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
       nnodes nargv capbind capenv neq_pairs cap_uf stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x07a2) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word t /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s /\
                eq_active_mem active_apps napps act_fn s)
           (\s. let res = eq_cc_act_collect_spec rem_n uf cap_uf kind_fn nargs_fn args_fn argv_fn
                            uf_fn tch_fn t napps act_fn in
                read RIP s = word (pc + 0x0810) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word (FST res) /\
                eq_active_mem active_apps (FST res) (SND res) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 96), 8);
                       memory :> bytes (active_apps, 4 * val cap_uf)] ,,
            MAYCHANGE [memory :> bytes64 (word_sub stackpointer (word 88))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_act_collect_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL [
    SUBGOAL_THEN `val (nnodes:int32) <= t /\ val (word t:int32) = t` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x115)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 277 = pc + 1954`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; CMP32_CF_EQ; GSYM NOT_LE] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
    (* Inductive step: t < nnodes *)
    ABBREV_TAC `tw:int32 = word t` THEN
    SUBGOAL_THEN `t + SUC rem_n = val (nnodes:int32) /\ t < val nnodes /\ val (tw:int32) = t /\
                  val (tw:int32) < val (nnodes:int32) /\
                  val (word t:int32) = t /\ napps < val (cap_uf:int64) /\
                  val (word napps:int64) = napps /\
                  word_add (word napps:int64) (word 1) = word (SUC napps) /\
                  word_zx (word_add (word t:int32) (word 1)):int64 = word (SUC t)`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `nnodes:int32` VAL_BOUND) THEN MP_TAC (ISPEC `cap_uf:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `t + SUC rem_n = val (nnodes:int32)` ASSUME_TAC THENL
      [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_imp (concl th) && can (find_term ((=) `SUC rem_n`)) (concl th))) THEN
       REWRITE_TAC[LT_0]; ALL_TAC] THEN
      SUBGOAL_THEN `val (tw:int32) = t` ASSUME_TAC THENL
      [EXPAND_TAC "tw" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[ADD1; WORD_ADD];
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64; ADD1] THEN
        SUBGOAL_THEN `t MOD 2 EXP 32 = t /\ 1 MOD 2 EXP 32 = 1 /\ (t + 1) MOD 2 EXP 32 = t + 1 /\ (t + 1) MOD 2 EXP 64 = t + 1`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC
      ]; ALL_TAC
    ] THEN
    ABBREV_TAC `push = ((kind_fn:int32->byte) (tw:int32) = word 0 /\ ~((nargs_fn:int32->int32) tw = word 0) /\
                        eq_cc_act_arg_spec (val (nargs_fn tw)) uf cap_uf argv_fn uf_fn tch_fn (args_fn tw) 0)` THEN
    ABBREV_TAC `napps1 = (if push then SUC napps else napps)` THEN
    ABBREV_TAC `act1:num->int32 = (if push then (\idx:num. if idx = napps then (tw:int32) else act_fn idx) else act_fn)` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x07a2`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = uf /\ read R13 s = active_apps /\
          read R14 s = word (SUC t) /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps1 /\
          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
          eq_uf_mem uf cap_uf uf_fn s /\
          eq_touched_mem touched cap_uf tch_fn s /\
          eq_active_mem active_apps napps1 act1 s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `kind_fn (tw:int32) = (word 0:byte) /\ ~(nargs_fn tw = word 0)` THENL [
        POP_ASSUM STRIP_ASSUME_TAC THEN
        SUBGOAL_THEN `val ((args_fn:int32->int32) (tw:int32)) + val ((nargs_fn:int32->int32) tw) <= nargv` ASSUME_TAC THENL
        [FIRST_X_ASSUM (MP_TAC o SPEC `tw:int32` o check (fun th ->
           is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th))) THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x07d0`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = word t /\
              read R15 s = word_add nodes (word (40 * t)) /\
              read R11 s = word_zx (nargs_fn tw) /\
              read R10 s = word_zx (args_fn tw) /\
              read R9 s = word 0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_uf_mem uf cap_uf uf_fn s /\
              eq_touched_mem touched cap_uf tch_fn s /\
              eq_active_mem active_apps napps act_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC d THEN
              STRIP_ASSUME_TAC (MP (SPEC `tw:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (tw:int32) < val (nnodes:int32)`))
            else fail()) THEN
          ABBREV_TAC `pc_cc = pc + 0x068d` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x115)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 277 = pc + 1954`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; CMP32_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--9) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR;
                          VAL_WORD_SUB_EQ_0; VAL_WORD_0; WORD_ZX_8_32_EQ_0; ASSUME `val (tw:int32) = t`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (10--12) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (13--14) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[EQ_NODE40_ADDR; WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
          (* Run ACT_ARG_LOOP, then either push at 0x07fb or skip at 0x080b *)
          ENSURES_SEQUENCE_TAC `if push then pc + 0x07fb else pc + 0x080b`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word t /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s /\
                eq_active_mem active_apps napps act_fn s` THEN
          CONJ_TAC THENL [
            MP_TAC (SPECL [`val ((nargs_fn:int32->int32) (tw:int32))`; `pc:num`; `vm:int64`; `eqv:int64`;
                           `nodes:int64`; `argv:int64`; `eq_pairs:int64`;
                           `uf:int64`; `active_apps:int64`; `touched:int64`;
                           `nnodes:int32`; `nargv:num`; `neq_pairs:int64`; `cap_uf:int64`;
                           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                           `val_fn:int32->int64`; `argv_fn:int32->int32`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
                           `(nargs_fn:int32->int32) (tw:int32)`; `(args_fn:int32->int32) (tw:int32)`; `0`;
                           `word t:int64`; `word_add nodes (word (40 * t)):int64`; `stackpointer:int64`]
                          TCALC_X86_EQ_CC_ACT_ARG_LOOP) THEN
            ANTS_TAC THENL [
              RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ASM_REWRITE_TAC[ADD_CLAUSES];
              ALL_TAC
            ] THEN
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
              REWRITE_TAC (stack_frame_rews `144`) THEN
              SUBGOAL_THEN `eq_cc_act_arg_spec (val (nargs_fn (tw:int32))) uf cap_uf argv_fn uf_fn tch_fn (args_fn tw) 0 <=> push`
                (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
              [EXPAND_DROP_TAC "push" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
              REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
            ];
            ASM_CASES_TAC `push:bool` THENL [
              (* Push tw at 0x07fb..0x080e *)
              SUBGOAL_THEN `napps1 = SUC napps /\ act1 = (\idx:num. if idx = napps then (tw:int32) else act_fn idx)`
                STRIP_ASSUME_TAC THENL
              [MAP_EVERY UNABBREV_TAC ["napps1"; "act1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ABBREV_TAC `pc_cc = pc + 0x068d` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x16e)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 366 = pc + 2043`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--6) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
              REWRITE_TAC (stack_frame_rews `144`) THEN
              SUBGOAL_THEN
                `nonoverlapping (word (pc + 0x068d), 772) (word_add active_apps (word (4 * napps)), 4) /\
                 nonoverlapping (word pc, 5475) (word_add active_apps (word (4 * napps)), 4) /\
                 nonoverlapping (word_sub stackpointer (word 76), 4) (word_add active_apps (word (4 * napps)), 4) /\
                 nonoverlapping (word_sub stackpointer (word 88), 8) (word_add active_apps (word (4 * napps)), 4)`
                STRIP_ASSUME_TAC THENL
              [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
                   REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              (fun (_, w as gl) ->
                if is_comb w && fst (strip_comb w) = `eq_active_mem` then
                  (REWRITE_TAC[eq_active_mem] THEN X_GEN_TAC `idx:num` THEN DISCH_TAC THEN
                   TRY (EXPAND_TAC "act1") THEN BETA_TAC THEN
                   ASM_CASES_TAC `idx:num = napps` THENL [
                     ASM_REWRITE_TAC[] THEN
                     EXPAND_TAC "tw" THEN REWRITE_TAC[WORD_ZX_64_32_SUBWORD; WORD_SUBWORD_WORD_32];
                     ASM_REWRITE_TAC[] THEN
                     SUBGOAL_THEN `nonoverlapping (word_add active_apps (word (4 * idx)), 4) (word_add active_apps (word (4 * napps)), 4) /\
                                   nonoverlapping (word_add active_apps (word (4 * idx)), 4) (word_add (word_sub stackpointer (word 144)) (word 56), 8)`
                       STRIP_ASSUME_TAC THENL
                     [CONJ_TAC THENL
                      [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (cap_uf:int64)` THEN ASM_ARITH_TAC;
                       NONOVERLAPPING_TAC]; ALL_TAC] THEN
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                     FIRST_ASSUM (MP_TAC o SPEC `idx:num` o REWRITE_RULE[eq_active_mem] o
                       check (fun th -> is_comb (concl th) && fst (strip_comb (concl th)) = `eq_active_mem`)) THEN
                     ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]
                   ]) gl
                else ALL_TAC gl) THEN
              STACK_MAYCHANGE_TAC `144`;
              (* Not pushed: at 0x080b inc r14d; jmp 0x07a2 *)
              SUBGOAL_THEN `napps1 = napps /\ (act1:num->int32) = act_fn` STRIP_ASSUME_TAC THENL
              [MAP_EVERY UNABBREV_TAC ["napps1"; "act1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
              ABBREV_TAC `pc_cc = pc + 0x068d` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x17e)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 382 = pc + 2059`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
              REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
            ]
          ]
        ];
        (* Not APP or nargs = 0 -> skip straight to 0x080b *)
        SUBGOAL_THEN `push = F /\ napps1 = napps /\ (act1:num->int32) = act_fn` STRIP_ASSUME_TAC THENL
        [SUBGOAL_THEN `~push` (fun h -> MAP_EVERY UNABBREV_TAC ["napps1"; "act1"] THEN ASM_REWRITE_TAC[h]) THEN
         EXPAND_TAC "push" THEN ASM_MESON_TAC[]; ALL_TAC] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
            let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
            STRIP_ASSUME_TAC d THEN
            STRIP_ASSUME_TAC (MP (SPEC `tw:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (tw:int32) < val (nnodes:int32)`))
          else fail()) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x115)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 277 = pc + 1954`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; CMP32_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--9) THEN
        ASM_CASES_TAC `kind_fn (tw:int32) = (word 0:byte)` THENL [
          SUBGOAL_THEN `nargs_fn (tw:int32) = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR;
                          VAL_WORD_SUB_EQ_0; VAL_WORD_0; WORD_ZX_8_32_EQ_0; ASSUME `val (tw:int32) = t`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (10--12) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (13--14) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
          RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR;
                          VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; ASSUME `val (tw:int32) = t`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (10--11) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
        ]
      ];
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
         `SUC t`; `napps1:num`; `act1:num->int32`; `stackpointer:int64`]) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        MAP_EVERY EXPAND_TAC ["napps1"] THEN
        MP_TAC (ISPEC `nnodes:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
        COND_CASES_TAC THEN ASM_ARITH_TAC;
        DISCH_THEN (fun th ->
        let dedup_th = TAUT `a /\ b /\ a /\ c <=> a /\ b /\ c` in
        REWRITE_TAC[SOME_FLAGS; CONJ_ASSOC; dedup_th] THEN
        MATCH_MP_TAC (MATCH_MP ENSURES_POST_WEAKEN (REWRITE_RULE[SOME_FLAGS; CONJ_ASSOC; dedup_th] th))) THEN
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY EXPAND_TAC ["napps1"; "act1"; "push"; "tw"] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* Phase 4b innermost loop: pairwise argument congruence check [0x08bd .. 0x091e / 0x0953) *)
let TCALC_X86_EQ_CC_CONG_ARGS_LOOP = prove
 (`!rem_n pc vm eqv nodes argv eq_pairs uf active_apps touched
    nnodes nargv neq_pairs cap_uf
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    uf_fn (nargs:int32) args_u args_v k (u:int32) (v:int32) stackpointer.
     k + rem_n = val nargs /\ val args_u + val nargs <= nargv /\ val args_v + val nargs <= nargv /\
     nargv < 2 EXP 32 /\ val nnodes <= val cap_uf /\ 4 * val cap_uf <= 2 EXP 64 /\
     ~(uf = word 0) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 144), 152) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (vm, 232) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (eqv, 96) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (nodes, 40 * val nnodes) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (argv, 4 * nargv) /\
     nonoverlapping (word_sub stackpointer (word 144), 152) (uf, 4 * val cap_uf)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x08bd) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word_zx u /\ read R15 s = word_zx v /\
                read R8 s = word_zx nargs /\ read R9 s = word_zx args_u /\
                read R10 s = word_zx args_v /\ read R11 s = word k /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s)
           (\s. let ok = eq_cc_cong_args_spec rem_n uf cap_uf argv_fn uf_fn args_u args_v k in
                read RIP s = word (if ok then pc + 0x091e else pc + 0x0953) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word_zx u /\ read R15 s = word_zx v)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 56)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_cong_args_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL [
    SUBGOAL_THEN `val (word k:int32) = k /\ k = val (nargs:int32)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x230)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 560 = pc + 2237`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; LE_REFL] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
    (* Inductive step: k < val nargs *)
    ABBREV_TAC `iu:int32 = word (val (args_u:int32) + k)` THEN
    ABBREV_TAC `iv:int32 = word (val (args_v:int32) + k)` THEN
    ABBREV_TAC `au:int32 = (argv_fn:int32->int32) (iu:int32)` THEN
    ABBREV_TAC `av:int32 = (argv_fn:int32->int32) (iv:int32)` THEN
    ABBREV_TAC `ru:int32 = eq_uf_find_spec uf cap_uf uf_fn au` THEN
    ABBREV_TAC `rv:int32 = eq_uf_find_spec uf cap_uf uf_fn av` THEN
    SUBGOAL_THEN `k < val (nargs:int32) /\ val (word k:int32) = k /\
                  val (iu:int32) = val args_u + k /\ val iu < nargv /\
                  val (iv:int32) = val args_v + k /\ val iv < nargv /\
                  word_subword (word_add (word_zx args_u:int64) (word k)) (0, 32):int32 = iu /\
                  word_subword (word_add (word_zx args_v:int64) (word k)) (0, 32):int32 = iv /\
                  word_zx (word_add (word k:int32) (word 1)):int64 = word (SUC k)`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
      SUBGOAL_THEN `val (iu:int32) = val (args_u:int32) + k /\ val (iv:int32) = val (args_v:int32) + k`
        STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [EXPAND_TAC "iu"; EXPAND_TAC "iv"] THEN
       REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        EXPAND_TAC "iu" THEN REWRITE_TAC[GSYM VAL_EQ; WORD_SUBWORD_ZX32; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
        SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ (val (args_u:int32) + k) MOD 2 EXP 64 = val args_u + k /\ (val args_u + k) MOD 2 EXP 32 = val args_u + k`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        EXPAND_TAC "iv" THEN REWRITE_TAC[GSYM VAL_EQ; WORD_SUBWORD_ZX32; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
        SUBGOAL_THEN `k MOD 2 EXP 64 = k /\ (val (args_v:int32) + k) MOD 2 EXP 64 = val args_v + k /\ (val args_v + k) MOD 2 EXP 32 = val args_v + k`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64; ADD1] THEN
        SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1 /\ (k + 1) MOD 2 EXP 64 = k + 1`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC
      ]; ALL_TAC
    ] THEN
    (* Call uf_find(au) -> 0x08e1 -> call uf_find(av) -> 0x0908 -> pop & compare *)
    ENSURES_SEQUENCE_TAC `pc + 0x0908`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 136) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = uf /\ read R13 s = active_apps /\
          read R14 s = word_zx u /\ read R15 s = word_zx v /\
          read RAX s = word_zx rv /\
          read (memory :> bytes64 (word_sub stackpointer (word 128))) s = word_zx ru /\
          read (memory :> bytes64 (word_sub stackpointer (word 120))) s = word k /\
          read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word_zx args_v /\
          read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word_zx args_u /\
          read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word_zx nargs /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
          eq_uf_mem uf cap_uf uf_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x08e1`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 120) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = uf /\ read R13 s = active_apps /\
            read R14 s = word_zx u /\ read R15 s = word_zx v /\
            read RAX s = word_zx ru /\
            read (memory :> bytes64 (word_sub stackpointer (word 120))) s = word k /\
            read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word_zx args_v /\
            read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word_zx args_u /\
            read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word_zx nargs /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
            eq_uf_mem uf cap_uf uf_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x00dd`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 128) /\
              read (memory :> bytes64 (word_sub stackpointer (word 128))) s = word (pc + 0x08e1) /\
              read RDI s = uf /\ read RSI s = cap_uf /\ read EDX s = au /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = word_zx u /\ read R15 s = word_zx v /\
              read (memory :> bytes64 (word_sub stackpointer (word 120))) s = word k /\
              read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word_zx args_v /\
              read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word_zx args_u /\
              read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word_zx nargs /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_uf_mem uf cap_uf uf_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC d THEN
              ASSUME_TAC (MP (SPEC `iu:int32` (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (iu:int32) < nargv`))
            else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
              STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
            else fail()) THEN
          ABBREV_TAC `pc_cc = pc + 0x068d` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x230)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 560 = pc + 2237`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--12) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
          REWRITE_TAC (stack_frame_rews `144`) THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 596 = pc + 2273`] THEN NO_TAC) THEN
          TRY (PRESERVE_REG32_TAC EDX THEN EXPAND_TAC "au" THEN REFL_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `144`;
          MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap_uf:int64`; `uf_fn:int32->int32`; `au:int32`;
                         `word_sub (stackpointer:int64) (word 128)`; `word (pc + 0x08e1):int64`]
                        TCALC_X86_EQ_UF_FIND_CORRECT) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s1 = read memory s0`
              (fun th -> ASSUME_TAC th THEN
                PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem;
                                 READ_COMPONENT_COMPOSE] THEN
                PURE_REWRITE_TAC[th] THEN
                PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                 GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_cc_view_mem; GSYM eq_uf_mem]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
          ]
        ];
        (* 0x08e1..0x0903 -> call uf_find(av) -> 0x0908 *)
        ENSURES_SEQUENCE_TAC `pc + 0x00dd`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 144) /\
              read (memory :> bytes64 (word_sub stackpointer (word 144))) s = word (pc + 0x0908) /\
              read RDI s = uf /\ read RSI s = cap_uf /\ read EDX s = av /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = word_zx u /\ read R15 s = word_zx v /\
              read (memory :> bytes64 (word_sub stackpointer (word 128))) s = word_zx ru /\
              read (memory :> bytes64 (word_sub stackpointer (word 120))) s = word k /\
              read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word_zx args_v /\
              read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word_zx args_u /\
              read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word_zx nargs /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_uf_mem uf cap_uf uf_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC d THEN
              ASSUME_TAC (MP (SPEC `iv:int32` (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (iv:int32) < nargv`))
            else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
              STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
            else fail()) THEN
          ABBREV_TAC `pc_cc = pc + 0x068d` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x254)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 596 = pc + 2273`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--11) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
          REWRITE_TAC (stack_frame_rews `144`) THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 635 = pc + 2312`] THEN NO_TAC) THEN
          TRY (PRESERVE_REG32_TAC EDX THEN EXPAND_TAC "av" THEN REFL_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `144`;
          MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap_uf:int64`; `uf_fn:int32->int32`; `av:int32`;
                         `word_sub (stackpointer:int64) (word 144)`; `word (pc + 0x0908):int64`]
                        TCALC_X86_EQ_UF_FIND_CORRECT) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s1 = read memory s0`
              (fun th -> ASSUME_TAC th THEN
                PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem;
                                 READ_COMPONENT_COMPOSE] THEN
                PURE_REWRITE_TAC[th] THEN
                PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                 GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_cc_view_mem; GSYM eq_uf_mem]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
          ]
        ]
      ];
      (* 0x0908: pop regs, cmp %ecx(=ru), %eax(=rv) *)
      ASM_CASES_TAC `ru:int32 = rv` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x08bd`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = word_zx u /\ read R15 s = word_zx v /\
              read R8 s = word_zx nargs /\ read R9 s = word_zx args_u /\
              read R10 s = word_zx args_v /\ read R11 s = word (SUC k) /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_uf_mem uf cap_uf uf_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
          ABBREV_TAC `pc_cc = pc + 0x068d` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x27b)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 635 = pc + 2312`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--8) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (9--10) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32] THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`; `eq_pairs:int64`;
             `uf:int64`; `active_apps:int64`; `touched:int64`;
             `nnodes:int32`; `nargv:num`; `neq_pairs:int64`; `cap_uf:int64`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
             `val_fn:int32->int64`; `argv_fn:int32->int32`; `uf_fn:int32->int32`;
             `nargs:int32`; `args_u:int32`; `args_v:int32`; `SUC k`; `u:int32`; `v:int32`; `stackpointer:int64`]) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
        ];
        (* Mismatch -> jump to 0x0953 *)
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x27b)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 635 = pc + 2312`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--8) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* Phase 4b inner j-loop [0x084d .. 0x095d) *)
let TCALC_X86_EQ_CC_J_LOOP = prove
 (`!rem_n pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
    nnodes nargv capbind capenv neq_pairs cap_uf
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    napps act_fn u j changed ru uf_fn tch_fn stackpointer.
     j + rem_n = napps /\ napps <= val cap_uf /\ val nnodes <= val cap_uf /\
     4 * val cap_uf <= 2 EXP 64 /\ nargv < 2 EXP 32 /\
     ~(uf = word 0) /\ ~(active_apps = word 0) /\ ~(touched = word 0) /\
     val u < val nnodes /\ kind_fn u = word 0 /\
     (!idx. idx < napps ==> val (act_fn idx) < val nnodes /\ kind_fn (act_fn idx) = word 0) /\
     (!w:int32. val w < val nnodes /\ kind_fn w = word 0 ==> val (args_fn w) + val (nargs_fn w) <= nargv) /\
     (!k:int32. val k < nargv ==> val (argv_fn k) < val nnodes) /\
     eq_cc_nonoverlap pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
       nnodes nargv capbind capenv neq_pairs cap_uf stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x084d) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word_zx u /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s /\
                eq_active_mem active_apps napps act_fn s)
           (\s. let res = eq_cc_j_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
                            act_fn u j changed ru uf_fn tch_fn in
                read RIP s = word (pc + 0x095d) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if FST res then word 1 else word 0) /\
                eq_uf_mem uf cap_uf (FST (SND (SND res))) s /\
                eq_touched_mem touched cap_uf (SND (SND (SND res))) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 56);
                       memory :> bytes (uf, 4 * val cap_uf);
                       memory :> bytes (touched, 4 * val cap_uf)] ,,
            MAYCHANGE [memory :> bytes32 (word_sub stackpointer (word 80));
                       memory :> bytes32 (word_sub stackpointer (word 56))] ,,
            MAYCHANGE [memory :> bytes64 (word_sub stackpointer (word 64))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_j_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL [
    SUBGOAL_THEN `val (word j:int64) = j /\ val (word napps:int64) = napps /\ j = napps` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `cap_uf:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
     REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x1c0)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 448 = pc + 2125`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
    (* Inductive step: j < napps *)
    ABBREV_TAC `v:int32 = (act_fn:num->int32) (j:num)` THEN
    ABBREV_TAC `rv:int32 = eq_uf_find_spec uf cap_uf uf_fn v` THEN
    SUBGOAL_THEN `j < napps /\ val (word j:int64) = j /\ val (word napps:int64) = napps /\
                  val (v:int32) < val (nnodes:int32) /\ kind_fn v = (word 0:byte) /\
                  val (u:int32) < val (cap_uf:int64) /\ val v < val cap_uf /\
                  val ((args_fn:int32->int32) u) + val ((nargs_fn:int32->int32) u) <= nargv /\
                  val (args_fn v) + val (nargs_fn v) <= nargv /\
                  word_add (word j:int64) (word 1) = word (SUC j)`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `cap_uf:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
      SUBGOAL_THEN `j < napps` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val (v:int32) < val (nnodes:int32) /\ kind_fn v = (word 0:byte)` STRIP_ASSUME_TAC THENL
      [EXPAND_DROP_TAC "v" THEN
       FIRST_X_ASSUM (MATCH_MP_TAC o check (fun th -> is_forall (concl th) && can (find_term ((=) `act_fn:num->int32`)) (concl th))) THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM (MATCH_MP_TAC o check (fun th -> is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th))) THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM (MATCH_MP_TAC o check (fun th -> is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th))) THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ADD1; WORD_ADD]
      ]; ALL_TAC
    ] THEN
    ABBREV_TAC `same_cong = (~(rv:int32 = ru) /\ (val_fn:int32->int64) u = val_fn v /\ (nargs_fn:int32->int32) u = nargs_fn v /\
                             eq_cc_cong_args_spec (val ((nargs_fn:int32->int32) u)) uf cap_uf argv_fn uf_fn (args_fn u) (args_fn v) 0)` THEN
    ABBREV_TAC `un = eq_uf_union_spec uf cap_uf uf_fn tch_fn u v` THEN
    ABBREV_TAC `ch1 = (if same_cong /\ ~(FST (un:int64#(int32->int32)#(int32->int32)) = word 0) then T else changed)` THEN
    ABBREV_TAC `ru1 = (if same_cong /\ ~(FST (un:int64#(int32->int32)#(int32->int32)) = word 0) then eq_uf_find_spec uf cap_uf (FST (SND un)) u else ru)` THEN
    ABBREV_TAC `uf1 = (if same_cong then FST (SND (un:int64#(int32->int32)#(int32->int32))) else uf_fn)` THEN
    ABBREV_TAC `tch1 = (if same_cong then SND (SND (un:int64#(int32->int32)#(int32->int32))) else tch_fn)` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x084d`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = uf /\ read R13 s = active_apps /\
          read R14 s = word_zx u /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
          read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if ch1 then word 1 else word 0) /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (SUC j) /\
          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru1 /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
          eq_uf_mem uf cap_uf uf1 s /\
          eq_touched_mem touched cap_uf tch1 s /\
          eq_active_mem active_apps napps act_fn s` THEN
    CONJ_TAC THENL [
      (* Reach 0x0953 (.Lcc_j_next), then incq 0x18(%rsp); jmp 0x084d *)
      ENSURES_SEQUENCE_TAC `pc + 0x0953`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = uf /\ read R13 s = active_apps /\
            read R14 s = word_zx u /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
            read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if ch1 then word 1 else word 0) /\
            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru1 /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
            eq_uf_mem uf cap_uf uf1 s /\
            eq_touched_mem touched cap_uf tch1 s /\
            eq_active_mem active_apps napps act_fn s` THEN
      CONJ_TAC THENL [
        (* First call uf_find(v) -> 0x0870 *)
        ENSURES_SEQUENCE_TAC `pc + 0x0870`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = word_zx u /\ read R15 s = word_zx v /\
              read RAX s = word_zx rv /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_uf_mem uf cap_uf uf_fn s /\
              eq_touched_mem touched cap_uf tch_fn s /\
              eq_active_mem active_apps napps act_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x00dd`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 96) /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0870) /\
                read RDI s = uf /\ read RSI s = cap_uf /\ read EDX s = v /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word_zx u /\ read R15 s = word_zx v /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s /\
                eq_active_mem active_apps napps act_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
                STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
              else fail()) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_active_mem`)) (concl th) then
                ASSUME_TAC (MP (SPEC `j:num` (REWRITE_RULE[eq_active_mem] th)) (ASSUME `j < napps`))
              else fail()) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            ABBREV_TAC `pc_cc = pc + 0x068d` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x1c0)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 448 = pc + 2125`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--3) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (4--8) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
            REWRITE_TAC (stack_frame_rews `144`) THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 483 = pc + 2160`] THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC EDX THEN EXPAND_TAC "v" THEN REFL_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
                 REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `144`;
            MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap_uf:int64`; `uf_fn:int32->int32`; `v:int32`;
                           `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0870):int64`]
                          TCALC_X86_EQ_UF_FIND_CORRECT) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `read memory s1 = read memory s0`
                (fun th -> ASSUME_TAC th THEN
                  PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_cc_view_mem;
                                   eq_uf_mem; eq_touched_mem; eq_active_mem; READ_COMPONENT_COMPOSE] THEN
                  PURE_REWRITE_TAC[th] THEN
                  PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                   GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_cc_view_mem;
                                   GSYM eq_touched_mem; GSYM eq_active_mem] THEN
                  PURE_REWRITE_TAC[GSYM eq_uf_mem]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
            ]
          ];
          (* At 0x0870: check rv != ru, val_fn u = val_fn v, nargs_fn u = nargs_fn v *)
          ASM_CASES_TAC `~(rv:int32 = ru) /\ (val_fn:int32->int64) (u:int32) = val_fn (v:int32) /\ (nargs_fn:int32->int32) u = nargs_fn v` THENL [
            POP_ASSUM STRIP_ASSUME_TAC THEN
            (* Reach 0x08bd -> CONG_ARGS_LOOP -> if same_cong then 0x091e else 0x0953 *)
            ENSURES_SEQUENCE_TAC `pc + 0x08bd`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R12 s = uf /\ read R13 s = active_apps /\
                  read R14 s = word_zx u /\ read R15 s = word_zx v /\
                  read R8 s = word_zx (nargs_fn u) /\ read R9 s = word_zx (args_fn u) /\
                  read R10 s = word_zx (args_fn v) /\ read R11 s = word 0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                  eq_uf_mem uf cap_uf uf_fn s /\
                  eq_touched_mem touched cap_uf tch_fn s /\
                  eq_active_mem active_apps napps act_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                  let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC d THEN
                  STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (u:int32) < val (nnodes:int32)`)) THEN
                  STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (v:int32) < val (nnodes:int32)`))
                else fail()) THEN
              ABBREV_TAC `pc_cc = pc + 0x068d` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x1e3)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 483 = pc + 2160`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--13) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (14--16) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (17--19) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[EQ_NODE40_ADDR; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
              (* Run CONG_ARGS_LOOP *)
              ENSURES_SEQUENCE_TAC `if same_cong then pc + 0x091e else pc + 0x0953`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 88) /\
                    read RBX s = vm /\ read RBP s = eqv /\
                    read R12 s = uf /\ read R13 s = active_apps /\
                    read R14 s = word_zx u /\ read R15 s = word_zx v /\
                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                    read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                    eq_uf_mem uf cap_uf uf_fn s /\
                    eq_touched_mem touched cap_uf tch_fn s /\
                    eq_active_mem active_apps napps act_fn s` THEN
              CONJ_TAC THENL [
                MP_TAC (SPECL [`val ((nargs_fn:int32->int32) (u:int32))`; `pc:num`; `vm:int64`; `eqv:int64`;
                               `nodes:int64`; `argv:int64`; `eq_pairs:int64`;
                               `uf:int64`; `active_apps:int64`; `touched:int64`;
                               `nnodes:int32`; `nargv:num`; `neq_pairs:int64`; `cap_uf:int64`;
                               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                               `val_fn:int32->int64`; `argv_fn:int32->int32`; `uf_fn:int32->int32`;
                               `(nargs_fn:int32->int32) (u:int32)`; `(args_fn:int32->int32) (u:int32)`; `(args_fn:int32->int32) (v:int32)`; `0`;
                               `u:int32`; `v:int32`; `stackpointer:int64`]
                              TCALC_X86_EQ_CC_CONG_ARGS_LOOP) THEN
                ANTS_TAC THENL [
                  RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                  ASM_REWRITE_TAC[ADD_CLAUSES];
                  ALL_TAC
                ] THEN
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                  REWRITE_TAC (stack_frame_rews `144`) THEN
                  SUBGOAL_THEN `eq_cc_cong_args_spec (val ((nargs_fn:int32->int32) (u:int32))) uf cap_uf argv_fn uf_fn (args_fn u) (args_fn v) 0 <=> same_cong`
                    (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
                  [EXPAND_DROP_TAC "same_cong" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                  ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
                  REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
                ];
                ASM_CASES_TAC `same_cong:bool` THENL [
                  (* Congruence match at 0x091e: call uf_union(u, v) -> 0x0934 *)
                  ASM_REWRITE_TAC[] THEN
                  SUBGOAL_THEN `uf1 = FST (SND (un:int64#(int32->int32)#(int32->int32))) /\
                                tch1 = SND (SND (un:int64#(int32->int32)#(int32->int32)))`
                    STRIP_ASSUME_TAC THENL
                  [MAP_EVERY UNABBREV_TAC ["uf1"; "tch1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x0934`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 88) /\
                        read RBX s = vm /\ read RBP s = eqv /\
                        read R12 s = uf /\ read R13 s = active_apps /\
                        read R14 s = word_zx u /\
                        read RAX s = FST un /\
                        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                        read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru /\
                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                        eq_uf_mem uf cap_uf uf1 s /\
                        eq_touched_mem touched cap_uf tch1 s /\
                        eq_active_mem active_apps napps act_fn s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc + 0x0108`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 96) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0934) /\
                          read RDI s = uf /\ read RSI s = cap_uf /\ read EDX s = u /\
                          read ECX s = v /\ read R8 s = touched /\
                          read RBX s = vm /\ read RBP s = eqv /\
                          read R12 s = uf /\ read R13 s = active_apps /\
                          read R14 s = word_zx u /\
                          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                          read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
                          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru /\
                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                          eq_uf_mem uf cap_uf uf_fn s /\
                          eq_touched_mem touched cap_uf tch_fn s /\
                          eq_active_mem active_apps napps act_fn s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
                      FIRST_ASSUM (fun th ->
                        if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
                          STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
                        else fail()) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      ABBREV_TAC `pc_cc = pc + 0x068d` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x291)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 657 = pc + 2334`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--6) THEN
                      ENSURES_FINAL_STATE_TAC THEN
                      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                      REWRITE_TAC (stack_frame_rews `144`) THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 679 = pc + 2356`] THEN NO_TAC) THEN
                      TRY (PRESERVE_REG32_TAC EDX THEN REFL_TAC) THEN
                      TRY (PRESERVE_REG32_TAC ECX THEN REFL_TAC) THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
                           REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `144`;
                      MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap_uf:int64`; `touched:int64`;
                                     `uf_fn:int32->int32`; `tch_fn:int32->int32`; `u:int32`; `v:int32`;
                                     `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0934):int64`;
                                     `vm:int64`; `eqv:int64`; `uf:int64`; `active_apps:int64`]
                                    TCALC_X86_EQ_UF_UNION_CORRECT) THEN
                      ANTS_TAC THENL [
                        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
                        ALL_TAC
                      ] THEN
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                        REWRITE_TAC[SOME_FLAGS] THEN
                        SUBGOAL_THEN `~(touched:int64 = word 0)` (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                        REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        NORM_STACK_ASSUMS_TAC THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                        REWRITE_TAC (stack_frame_rews `144`) THEN
                        ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
                             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        ASM_MESON_TAC[]
                      ]
                    ];
                    (* At 0x0934: test %eax, %eax; Note FST un is either word 0 or word 1 *)
                    SUBGOAL_THEN `FST (un:int64#(int32->int32)#(int32->int32)) = word 0 \/ FST un = word 1`
                      ASSUME_TAC THENL
                    [EXPAND_TAC "un" THEN REWRITE_TAC[eq_uf_union_spec; LET_DEF; LET_END_DEF] THEN
                     REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST];
                     FIRST_X_ASSUM DISJ_CASES_TAC] THENL [
                      (* FST un = word 0 -> jump 0x0953 *)
                      SUBGOAL_THEN `(ch1:bool) = changed /\ (ru1:int32) = ru` STRIP_ASSUME_TAC THENL
                      [MAP_EVERY UNABBREV_TAC ["ch1"; "ru1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
                      ABBREV_TAC `pc_cc = pc + 0x068d` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x2a7)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 679 = pc + 2356`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                      ENSURES_FINAL_STATE_TAC THEN
                      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
                      (* FST un = word 1 -> changed:=1, call uf_find(u), store ru1, fall through to 0x0953 *)
                      SUBGOAL_THEN `~(FST (un:int64#(int32->int32)#(int32->int32)) = word 0) /\
                                    ch1 = T /\ ru1 = eq_uf_find_spec uf cap_uf uf1 u`
                        STRIP_ASSUME_TAC THENL
                      [SUBGOAL_THEN `~(FST (un:int64#(int32->int32)#(int32->int32)) = word 0)` ASSUME_TAC THENL
                       [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
                       REPEAT CONJ_TAC THENL
                       [FIRST_ASSUM ACCEPT_TAC;
                        UNABBREV_TAC "ch1" THEN ASM_REWRITE_TAC[];
                        UNABBREV_TAC "ru1" THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x094f`
                       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                            read RSP s = word_sub stackpointer (word 88) /\
                            read RBX s = vm /\ read RBP s = eqv /\
                            read R12 s = uf /\ read R13 s = active_apps /\
                            read R14 s = word_zx u /\
                            read RAX s = word_zx ru1 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                            read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 1 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
                            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                            eq_uf_mem uf cap_uf uf1 s /\
                            eq_touched_mem touched cap_uf tch1 s /\
                            eq_active_mem active_apps napps act_fn s` THEN
                      CONJ_TAC THENL [
                        ENSURES_SEQUENCE_TAC `pc + 0x00dd`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 96) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x094f) /\
                              read RDI s = uf /\ read RSI s = cap_uf /\ read EDX s = u /\
                              read RBX s = vm /\ read RBP s = eqv /\
                              read R12 s = uf /\ read R13 s = active_apps /\
                              read R14 s = word_zx u /\
                              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 1 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word j /\
                              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                              eq_uf_mem uf cap_uf uf1 s /\
                              eq_touched_mem touched cap_uf tch1 s /\
                              eq_active_mem active_apps napps act_fn s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
                          FIRST_ASSUM (fun th ->
                            if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
                              STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
                            else fail()) THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                          ABBREV_TAC `pc_cc = pc + 0x068d` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x2a7)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 679 = pc + 2356`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--7) THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                          REWRITE_TAC (stack_frame_rews `144`) THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                          TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
                          TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 706 = pc + 2383`] THEN NO_TAC) THEN
                          TRY (PRESERVE_REG32_TAC EDX THEN REFL_TAC) THEN
                          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
                               REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          STACK_MAYCHANGE_TAC `144`;
                          MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap_uf:int64`; `uf1:int32->int32`; `u:int32`;
                                         `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x094f):int64`]
                                        TCALC_X86_EQ_UF_FIND_CORRECT) THEN
                          ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                          REPEAT CONJ_TAC THENL [
                            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                            MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
                            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                            NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                            SUBGOAL_THEN `read memory s1 = read memory s0`
                              (fun th -> ASSUME_TAC th THEN
                                PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_cc_view_mem;
                                                 eq_uf_mem; eq_touched_mem; eq_active_mem; READ_COMPONENT_COMPOSE] THEN
                                PURE_REWRITE_TAC[th] THEN
                                PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                                 GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_cc_view_mem;
                                                 GSYM eq_touched_mem; GSYM eq_active_mem] THEN
                                PURE_REWRITE_TAC[GSYM eq_uf_mem; ETA_AX]) THENL
                            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[ETA_AX]]
                          ]
                        ];
                        (* 0x094f: mov %eax, 0x20(%rsp) -> 0x0953 *)
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x2c2)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 706 = pc + 2383`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC [1] THEN
                        ENSURES_FINAL_STATE_TAC THEN
                        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                        REWRITE_TAC (stack_frame_rews `144`) THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
                             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `144`
                      ]
                    ]
                  ];
                  (* same_cong = F: already at 0x0953! *)
                  SUBGOAL_THEN `(ch1:bool) = changed /\ (ru1:int32) = ru /\ (uf1:int32->int32) = uf_fn /\ (tch1:int32->int32) = tch_fn` STRIP_ASSUME_TAC THENL
                  [MAP_EVERY UNABBREV_TAC ["ch1"; "ru1"; "uf1"; "tch1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                  ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
                ]
              ]
            ];
            (* Early reject at 0x0870 (rv = ru or val mismatch or nargs mismatch) -> 0x0953 *)
            SUBGOAL_THEN `same_cong = F /\ (ch1:bool) = changed /\ (ru1:int32) = ru /\ (uf1:int32->int32) = uf_fn /\ (tch1:int32->int32) = tch_fn`
              STRIP_ASSUME_TAC THENL
            [SUBGOAL_THEN `~same_cong` (fun h -> MAP_EVERY UNABBREV_TAC ["ch1"; "ru1"; "uf1"; "tch1"] THEN ASM_REWRITE_TAC[h]) THEN
             EXPAND_TAC "same_cong" THEN ASM_MESON_TAC[]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                STRIP_ASSUME_TAC d THEN
                STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (u:int32) < val (nnodes:int32)`)) THEN
                STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (v:int32) < val (nnodes:int32)`))
              else fail()) THEN
            ABBREV_TAC `pc_cc = pc + 0x068d` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x1e3)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 483 = pc + 2160`]; ALL_TAC] THEN
            ASM_CASES_TAC `rv:int32 = ru` THENL [
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              ENSURES_FINAL_STATE_TAC THEN
              REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
              ASM_CASES_TAC `(val_fn:int32->int64) (u:int32) = val_fn (v:int32)` THENL [
                SUBGOAL_THEN `~((nargs_fn:int32->int32) (u:int32) = nargs_fn (v:int32))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--13) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (14--16) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN
                REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
                X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (3--13) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN
                REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
              ]
            ]
          ]
        ];
        (* 0x0953: incq 0x18(%rsp); jmp 0x084d *)
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x2c6)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 710 = pc + 2387`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
        REWRITE_TAC (stack_frame_rews `144`) THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `144`
      ];
      (* Inductive call for rem *)
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `napps:num`; `act_fn:num->int32`; `u:int32`; `SUC j`;
         `ch1:bool`; `ru1:int32`; `uf1:int32->int32`; `tch1:int32->int32`; `stackpointer:int64`]) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th ->
        let dedup_th = TAUT `a /\ b /\ a /\ c <=> a /\ b /\ c` in
        REWRITE_TAC[SOME_FLAGS; CONJ_ASSOC; dedup_th] THEN
        MATCH_MP_TAC (MATCH_MP ENSURES_POST_WEAKEN (REWRITE_RULE[SOME_FLAGS; CONJ_ASSOC; dedup_th] th))) THEN
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC ["ch1"; "ru1"; "uf1"; "tch1"; "un"; "same_cong"; "rv"; "v"] THEN
      REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[])
    ]
  ]);;

(* Phase 4b outer i-loop [0x0819 .. 0x0967) *)
let TCALC_X86_EQ_CC_I_LOOP = prove
 (`!rem_n pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
    nnodes nargv capbind capenv neq_pairs cap_uf
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    napps act_fn i changed uf_fn tch_fn stackpointer.
     i + rem_n = napps /\ napps <= val cap_uf /\ val nnodes <= val cap_uf /\
     4 * val cap_uf <= 2 EXP 64 /\ nargv < 2 EXP 32 /\
     ~(uf = word 0) /\ ~(active_apps = word 0) /\ ~(touched = word 0) /\
     (!idx. idx < napps ==> val (act_fn idx) < val nnodes /\ kind_fn (act_fn idx) = word 0) /\
     (!w:int32. val w < val nnodes /\ kind_fn w = word 0 ==> val (args_fn w) + val (nargs_fn w) <= nargv) /\
     (!k:int32. val k < nargv ==> val (argv_fn k) < val nnodes) /\
     eq_cc_nonoverlap pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
       nnodes nargv capbind capenv neq_pairs cap_uf stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0819) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word i /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s /\
                eq_active_mem active_apps napps act_fn s)
           (\s. let res = eq_cc_i_loop_spec rem_n uf cap_uf val_fn nargs_fn args_fn argv_fn
                            napps act_fn i changed uf_fn tch_fn in
                read RIP s = word (pc + 0x0967) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if FST res then word 1 else word 0) /\
                eq_uf_mem uf cap_uf (FST (SND res)) s /\
                eq_touched_mem touched cap_uf (SND (SND res)) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 56);
                       memory :> bytes (uf, 4 * val cap_uf);
                       memory :> bytes (touched, 4 * val cap_uf)] ,,
            MAYCHANGE [memory :> bytes32 (word_sub stackpointer (word 80));
                       memory :> bytes32 (word_sub stackpointer (word 56))] ,,
            MAYCHANGE [memory :> bytes64 (word_sub stackpointer (word 72));
                       memory :> bytes64 (word_sub stackpointer (word 64))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_i_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THENL [
    SUBGOAL_THEN `val (word i:int64) = i /\ val (word napps:int64) = napps /\ i = napps` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `cap_uf:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
     REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x18c)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 396 = pc + 2073`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    ENSURES_FINAL_STATE_TAC THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
    (* Inductive step: i < napps *)
    ABBREV_TAC `u:int32 = (act_fn:num->int32) (i:num)` THEN
    ABBREV_TAC `ru:int32 = eq_uf_find_spec uf cap_uf uf_fn u` THEN
    ABBREV_TAC `jr = eq_cc_j_loop_spec (napps - SUC i) uf cap_uf val_fn nargs_fn args_fn argv_fn
                       act_fn u (SUC i) changed ru uf_fn tch_fn` THEN
    ABBREV_TAC `ch1 = FST (jr:bool#int32#(int32->int32)#(int32->int32))` THEN
    ABBREV_TAC `uf1 = FST (SND (SND (jr:bool#int32#(int32->int32)#(int32->int32))))` THEN
    ABBREV_TAC `tch1 = SND (SND (SND (jr:bool#int32#(int32->int32)#(int32->int32))))` THEN
    SUBGOAL_THEN `i < napps /\ val (word i:int64) = i /\ val (word napps:int64) = napps /\
                  val (u:int32) < val (nnodes:int32) /\ kind_fn u = (word 0:byte) /\
                  word_add (word i:int64) (word 1) = word (SUC i)`
      STRIP_ASSUME_TAC THENL [
      MP_TAC (ISPEC `cap_uf:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
      SUBGOAL_THEN `i < napps` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_ARITH_TAC THEN NO_TAC) THENL [
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
        EXPAND_DROP_TAC "u" THEN
        FIRST_X_ASSUM (MP_TAC o SPEC `i:num` o check (fun th -> is_forall (concl th) && can (find_term ((=) `act_fn:num->int32`)) (concl th))) THEN
        ASM_SIMP_TAC[];
        EXPAND_DROP_TAC "u" THEN
        FIRST_X_ASSUM (MP_TAC o SPEC `i:num` o check (fun th -> is_forall (concl th) && can (find_term ((=) `act_fn:num->int32`)) (concl th))) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[ADD1; WORD_ADD]
      ]; ALL_TAC
    ] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0819`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = uf /\ read R13 s = active_apps /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
          read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if ch1 then word 1 else word 0) /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word (SUC i) /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
          eq_uf_mem uf cap_uf uf1 s /\
          eq_touched_mem touched cap_uf tch1 s /\
          eq_active_mem active_apps napps act_fn s` THEN
    CONJ_TAC THENL [
      (* 0x0819 -> call uf_find(u) -> 0x083c -> store ru, j=i+1 -> 0x084d -> J_LOOP -> 0x095d -> inc i -> 0x0819 *)
      ENSURES_SEQUENCE_TAC `pc + 0x095d`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = uf /\ read R13 s = active_apps /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
            read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if ch1 then word 1 else word 0) /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word i /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
            eq_uf_mem uf cap_uf uf1 s /\
            eq_touched_mem touched cap_uf tch1 s /\
            eq_active_mem active_apps napps act_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x084d`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = uf /\ read R13 s = active_apps /\
              read R14 s = word_zx u /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word i /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (SUC i) /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = ru /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_uf_mem uf cap_uf uf_fn s /\
              eq_touched_mem touched cap_uf tch_fn s /\
              eq_active_mem active_apps napps act_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x083c`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read R14 s = word_zx u /\ read RAX s = word_zx ru /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word i /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s /\
                eq_active_mem active_apps napps act_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x00dd`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 96) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x083c) /\
                  read RDI s = uf /\ read RSI s = cap_uf /\ read EDX s = u /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R12 s = uf /\ read R13 s = active_apps /\
                  read R14 s = word_zx u /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if changed then word 1 else word 0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word i /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                  eq_uf_mem uf cap_uf uf_fn s /\
                  eq_touched_mem touched cap_uf tch_fn s /\
                  eq_active_mem active_apps napps act_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
                  STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th)
                else fail()) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `eq_active_mem`)) (concl th) then
                  ASSUME_TAC (MP (SPEC `i:num` (REWRITE_RULE[eq_active_mem] th)) (ASSUME `i < napps`))
                else fail()) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ABBREV_TAC `pc_cc = pc + 0x068d` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x18c)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 396 = pc + 2073`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--3) THEN
              RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (4--8) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
              REWRITE_TAC (stack_frame_rews `144`) THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 431 = pc + 2108`] THEN NO_TAC) THEN
              TRY (PRESERVE_REG32_TAC EDX THEN EXPAND_TAC "u" THEN REFL_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
                   REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `144`;
              MP_TAC (SPECL [`pc:num`; `uf:int64`; `cap_uf:int64`; `uf_fn:int32->int32`; `u:int32`;
                             `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x083c):int64`]
                            TCALC_X86_EQ_UF_FIND_CORRECT) THEN
              ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC BYTES_LOADED_EQ_UF_FIND THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s1 = read memory s0`
                  (fun th -> ASSUME_TAC th THEN
                    PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_cc_view_mem;
                                     eq_uf_mem; eq_touched_mem; eq_active_mem; READ_COMPONENT_COMPOSE] THEN
                    PURE_REWRITE_TAC[th] THEN
                    PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE;
                                     GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_cc_view_mem;
                                     GSYM eq_touched_mem; GSYM eq_active_mem] THEN
                    PURE_REWRITE_TAC[GSYM eq_uf_mem]) THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
              ]
            ];
            (* 0x083c..0x084d: store ru, j = i + 1 *)
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            ABBREV_TAC `pc_cc = pc + 0x068d` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x1af)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 431 = pc + 2108`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--4) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
            REWRITE_TAC (stack_frame_rews `144`) THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
                 REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `144`
          ];
          (* Invoke J_LOOP *)
          MP_TAC (SPECL [`napps - SUC i`; `pc:num`; `vm:int64`; `eqv:int64`;
                         `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                         `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                         `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                         `neq_pairs:int64`; `cap_uf:int64`;
                         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                         `val_fn:int32->int64`; `argv_fn:int32->int32`;
                         `napps:num`; `act_fn:num->int32`; `u:int32`; `SUC i`;
                         `changed:bool`; `ru:int32`; `uf_fn:int32->int32`; `tch_fn:int32->int32`; `stackpointer:int64`]
                        TCALC_X86_EQ_CC_J_LOOP) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
            REWRITE_TAC (stack_frame_rews `144`) THEN
            ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
                 REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            ASM_MESON_TAC[]
          ]
        ];
        (* 0x095d: incq 0x10(%rsp); jmp 0x0819 *)
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x2d0)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 720 = pc + 2397`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
        REWRITE_TAC (stack_frame_rews `144`) THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `144`
      ];
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `napps:num`; `act_fn:num->int32`; `SUC i`; `ch1:bool`; `uf1:int32->int32`; `tch1:int32->int32`; `stackpointer:int64`]) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun th ->
        let dedup_th = TAUT `a /\ b /\ a /\ c <=> a /\ b /\ c` in
        REWRITE_TAC[SOME_FLAGS; CONJ_ASSOC; dedup_th] THEN
        MATCH_MP_TAC (MATCH_MP ENSURES_POST_WEAKEN (REWRITE_RULE[SOME_FLAGS; CONJ_ASSOC; dedup_th] th))) THEN
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
    ]
  ]);;

(* Phase 4: Outer congruence fixed-point loop [0x078c .. 0x0972) *)
let TCALC_X86_EQ_CC_FP_LOOP = prove
 (`!nsteps pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
    nnodes nargv capbind capenv neq_pairs cap_uf
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    uf_fn tch_fn act_fn stackpointer.
     val nnodes <= val cap_uf /\ 4 * val cap_uf <= 2 EXP 64 /\ nargv < 2 EXP 32 /\
     ~(uf = word 0) /\ ~(active_apps = word 0) /\ ~(touched = word 0) /\
     (!w:int32. val w < val nnodes /\ kind_fn w = word 0 ==> val (args_fn w) + val (nargs_fn w) <= nargv) /\
     (!k:int32. val k < nargv ==> val (argv_fn k) < val nnodes) /\
     eq_cc_nonoverlap pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
       nnodes nargv capbind capenv neq_pairs cap_uf stackpointer /\
     eq_cc_fp_halts nsteps uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn uf_fn tch_fn act_fn
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x078c) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = uf /\ read R13 s = active_apps /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                eq_touched_mem touched cap_uf tch_fn s)
           (\s. let res = eq_cc_fp_spec nsteps uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn
                            uf_fn tch_fn act_fn in
                read RIP s = word (pc + 0x0972) /\
                read RSP s = word_sub stackpointer (word 88) /\
                eq_uf_mem uf cap_uf (FST res) s /\
                eq_touched_mem touched cap_uf (SND res) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 56);
                       memory :> bytes (uf, 4 * val cap_uf);
                       memory :> bytes (active_apps, 4 * val cap_uf);
                       memory :> bytes (touched, 4 * val cap_uf)] ,,
            MAYCHANGE [memory :> bytes64 (word_sub stackpointer (word 88));
                       memory :> bytes64 (word_sub stackpointer (word 72));
                       memory :> bytes64 (word_sub stackpointer (word 64))] ,,
            MAYCHANGE [memory :> bytes32 (word_sub stackpointer (word 80));
                       memory :> bytes32 (word_sub stackpointer (word 56))] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_fp_halts; eq_cc_fp_spec; eq_cc_fp_pass_spec; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `col = eq_cc_act_collect_spec (val (nnodes:int32) - 1) uf cap_uf kind_fn nargs_fn args_fn argv_fn uf_fn tch_fn 1 0 act_fn` THEN
  ABBREV_TAC `napps = FST (col:num#(num->int32))` THEN
  ABBREV_TAC `act1 = SND (col:num#(num->int32))` THEN
  ABBREV_TAC `il = eq_cc_i_loop_spec napps uf cap_uf val_fn nargs_fn args_fn argv_fn napps act1 0 F uf_fn tch_fn` THEN
  ABBREV_TAC `ch_v = FST (il:bool#(int32->int32)#(int32->int32))` THEN
  ABBREV_TAC `uf1 = FST (SND (il:bool#(int32->int32)#(int32->int32)))` THEN
  ABBREV_TAC `tch1 = SND (SND (il:bool#(int32->int32)#(int32->int32)))` THEN
  MAP_EVERY (fun v ->
    FIRST_X_ASSUM (fun h ->
      if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
      then RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h
      else fail())) ["col"; "napps"; "act1"; "il"; "ch_v"; "uf1"; "tch1"] THEN
  SUBGOAL_THEN `napps <= val (cap_uf:int64) /\
                (!idx. idx < napps ==> val ((act1:num->int32) idx) < val (nnodes:int32) /\ (kind_fn:int32->byte) (act1 idx) = word 0)`
    STRIP_ASSUME_TAC THENL [
    MP_TAC (SPECL [`val (nnodes:int32) - 1`; `uf:int64`; `cap_uf:int64`;
                   `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`;
                   `uf_fn:int32->int32`; `tch_fn:int32->int32`; `1`; `0`; `act_fn:num->int32`; `nnodes:int32`]
                  EQ_CC_ACT_COLLECT_BOUNDS) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_CASES_TAC `val (nnodes:int32) = 0` THENL [
      ASM_REWRITE_TAC[SUB_0; eq_cc_act_collect_spec] THEN DISCH_THEN (K ALL_TAC) THEN
      MAP_EVERY EXPAND_DROP_TAC ["napps"; "col"] THEN ASM_REWRITE_TAC[SUB_0; eq_cc_act_collect_spec; FST; LE_0; LT];
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY (REWRITE_TAC[LT] THEN NO_TAC) THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]
    ]; ALL_TAC
  ] THEN
  (* Sequence: 0x078c -> 0x07a2 -> ACT_COLLECT -> 0x0810 -> 0x0819 -> I_LOOP -> 0x0967 -> branch *)
  ENSURES_SEQUENCE_TAC `pc + 0x0967`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 88) /\
        read RBX s = vm /\ read RBP s = eqv /\
        read R12 s = uf /\ read R13 s = active_apps /\
        read (memory :> bytes32 (word_sub stackpointer (word 80))) s = (if ch_v then word 1 else word 0) /\
        read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
        eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
        eq_uf_mem uf cap_uf uf1 s /\
        eq_touched_mem touched cap_uf tch1 s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x0810`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = uf /\ read R13 s = active_apps /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
          read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 0 /\
          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
          eq_uf_mem uf cap_uf uf_fn s /\
          eq_touched_mem touched cap_uf tch_fn s /\
          eq_active_mem active_apps napps act1 s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x07a2`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = uf /\ read R13 s = active_apps /\
            read R14 s = word 1 /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word 0 /\
            read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 0 /\
            read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
            eq_uf_mem uf cap_uf uf_fn s /\
            eq_touched_mem touched cap_uf tch_fn s /\
            eq_active_mem active_apps 0 act_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x0ff)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 255 = pc + 1932`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--3) THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
        REWRITE_TAC (stack_frame_rews `144`) THEN
        ASM_REWRITE_TAC[eq_active_mem; LT] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `144`;
        MP_TAC (SPECL [`val (nnodes:int32) - 1`; `pc:num`; `vm:int64`; `eqv:int64`;
                       `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                       `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                       `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                       `neq_pairs:int64`; `cap_uf:int64`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                       `val_fn:int32->int64`; `argv_fn:int32->int32`;
                       `uf_fn:int32->int32`; `tch_fn:int32->int32`; `1`; `0`; `act_fn:num->int32`; `stackpointer:int64`]
                      TCALC_X86_EQ_CC_ACT_COLLECT_LOOP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
          REWRITE_TAC (stack_frame_rews `144`) THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          ASM_MESON_TAC[]
        ]
      ];
      (* 0x0810: movq $0, 0x10(%rsp) -> 0x0819 -> I_LOOP -> 0x0967 *)
      ENSURES_SEQUENCE_TAC `pc + 0x0819`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = uf /\ read R13 s = active_apps /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word napps /\
            read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 0 /\
            read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
            eq_uf_mem uf cap_uf uf_fn s /\
            eq_touched_mem touched cap_uf tch_fn s /\
            eq_active_mem active_apps napps act1 s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x183)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 387 = pc + 2064`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC [1] THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
        REWRITE_TAC (stack_frame_rews `144`) THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; eq_uf_mem; eq_touched_mem; eq_active_mem; LET_DEF; LET_END_DEF] THEN
             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `144`;
        MP_TAC (SPECL [`napps:num`; `pc:num`; `vm:int64`; `eqv:int64`;
                       `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                       `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                       `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                       `neq_pairs:int64`; `cap_uf:int64`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                       `val_fn:int32->int64`; `argv_fn:int32->int32`;
                       `napps:num`; `act1:num->int32`; `0`; `F`; `uf_fn:int32->int32`; `tch_fn:int32->int32`; `stackpointer:int64`]
                      TCALC_X86_EQ_CC_I_LOOP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
          REWRITE_TAC (stack_frame_rews `144`) THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          ASM_MESON_TAC[]
        ]
      ]
    ];
    (* At 0x0967: cmpl $0, 0x8(%rsp); jne 0x078c *)
    ASM_CASES_TAC `ch_v:bool` THENL [
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x078c`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = uf /\ read R13 s = active_apps /\
            read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
            eq_uf_mem uf cap_uf uf1 s /\
            eq_touched_mem touched cap_uf tch1 s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x2da)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 730 = pc + 2407`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1; VAL_WORD_0; ARITH_RULE `~(1 = 0)`] THEN
        ENSURES_FINAL_STATE_TAC THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
           `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
           `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `uf1:int32->int32`; `tch1:int32->int32`; `act1:num->int32`; `stackpointer:int64`]) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
        ANTS_TAC THENL
        [FIRST_X_ASSUM (DISJ_CASES_THEN2 (fun h -> MP_TAC h THEN ASM_REWRITE_TAC[]) ACCEPT_TAC o
           check (fun th -> is_disj (concl th) && can (find_term ((=) `eq_cc_fp_halts`)) (concl th)));
         IH_ENSURES_TAC]
      ];
      (* ch = F: fall through to 0x0972! *)
      ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
      ABBREV_TAC `pc_cc = pc + 0x068d` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x2da)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 730 = pc + 2407`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
      ENSURES_FINAL_STATE_TAC THEN
      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[FST; SND]
    ]
  ]);;

(* ========================================================================= *)
(* Top-level theorem: TCALC_X86_EQ_CC_CLOSE_CORRECT (Slice 14, 772 bytes)    *)
(* ========================================================================= *)

let TCALC_X86_EQ_CC_CLOSE_CORRECT = prove
 (`!fp_steps pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
    nnodes nargv capbind capenv neq_pairs cap_uf
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn
    eqp_l eqp_r uf_fn tch_fn act_fn
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     let ok <=> ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0) in
     4 * val cap_uf <= 2 EXP 64 /\ 8 * val neq_pairs <= 2 EXP 64 /\ nargv < 2 EXP 32 /\
     (!i. i < val neq_pairs ==> val (eqp_l i) < val nnodes /\ val (eqp_r i) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     (!u:int32. val u < val nnodes ==> val (df u) < val nnodes) /\
     (!w:int32. val w < val nnodes /\ kind_fn w = word 0 ==> val (args_fn w) + val (nargs_fn w) <= nargv) /\
     (!k:int32. val k < nargv ==> val (argv_fn k) < val nnodes) /\
     eq_cc_nonoverlap pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
       nnodes nargv capbind capenv neq_pairs cap_uf stackpointer /\
     eq_cc_close_halts fp_steps uf cap_uf active_apps touched nnodes neq_pairs df
       kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x068d) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                (ok ==> eq_uf_mem uf cap_uf uf_fn s /\ eq_touched_mem touched cap_uf tch_fn s))
           (\s. let res = eq_cc_close_spec fp_steps uf cap_uf active_apps touched nnodes neq_pairs df
                            kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                (ok ==> eq_uf_mem uf cap_uf (FST (SND res)) s /\
                        eq_touched_mem touched cap_uf (SND (SND res)) s))
           (eq_cc_write_frame stackpointer uf active_apps touched cap_uf ok)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_cc_close_spec; eq_cc_close_halts; eq_cc_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
  STRIP_TAC THEN
  ABBREV_TAC `df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn` THEN
  POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
  let CC_EPILOGUE_DISCHARGE rv_tm =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; rv_tm]
                  TCALC_X86_EQ_CC_CLOSE_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_EQ_CC_CLOSE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s1 = read memory s0`
        (fun th -> ASSUME_TAC th THEN
          PURE_REWRITE_TAC[eq_uf_mem; eq_touched_mem; READ_COMPONENT_COMPOSE] THEN
          PURE_REWRITE_TAC[th] THEN
          PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
          PURE_REWRITE_TAC[GSYM eq_touched_mem] THEN PURE_REWRITE_TAC[GSYM eq_uf_mem; ETA_AX]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[ETA_AX]]
    ] in
  ASM_CASES_TAC `uf:int64 = word 0` THENL [
    (* uf == NULL -> TC_NEED_UF *)
    ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
    FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th) else fail()) THEN
    FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th) else fail()) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--14) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (15--23) THEN
    ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
    REWRITE_TAC (stack_frame_rews `144`) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `144`;
    ASM_CASES_TAC `val (cap_uf:int64) < val (nnodes:int32)` THENL [
      (* cap_uf < nnodes -> TC_NEED_UF *)
      SUBGOAL_THEN `~(val (nnodes:int32) <= val (cap_uf:int64))` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
      FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th) else fail()) THEN
      FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th) else fail()) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      ABBREV_TAC `pc_cc = pc + 0x068d` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--14) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (15--16) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; VAL_WORD_ZX_32_64] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (17--25) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
      REWRITE_TAC (stack_frame_rews `144`) THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `144`;
      ASM_CASES_TAC `active_apps:int64 = word 0` THENL [
        (* active_apps == NULL -> TC_NEED_UF *)
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
        FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th) else fail()) THEN
        FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th) else fail()) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        ABBREV_TAC `pc_cc = pc + 0x068d` THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--14) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (15--16) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; VAL_WORD_ZX_32_64] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (17--19) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (20--28) THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
        REWRITE_TAC (stack_frame_rews `144`) THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `144`;
        ASM_CASES_TAC `touched:int64 = word 0` THENL [
          (* touched == NULL -> TC_NEED_UF *)
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
          FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th) else fail()) THEN
          FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th) else fail()) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          ABBREV_TAC `pc_cc = pc + 0x068d` THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--14) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (15--16) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; VAL_WORD_ZX_32_64] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (17--19) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (20--22) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (23--31) THEN
          ENSURES_FINAL_STATE_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
          REWRITE_TAC (stack_frame_rews `144`) THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `144`;
          (* All buffers valid: run Init -> ScanVars -> EqPairs -> FP -> Epilogue *)
          SUBGOAL_THEN `val (nnodes:int32) <= val (cap_uf:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          ABBREV_TAC `uf0 = eq_cc_init_uf nnodes uf_fn` THEN
          ABBREV_TAC `tch0 = eq_cc_init_tch nnodes tch_fn` THEN
          ABBREV_TAC `sv = eq_cc_scan_vars_spec (val (nnodes:int32) - 1) uf cap_uf df kind_fn 1 uf0 tch0` THEN
          ABBREV_TAC `ep = eq_cc_eq_pairs_spec (val (neq_pairs:int64)) uf cap_uf df eqp_l eqp_r 0 (FST sv) (SND sv)` THEN
          ABBREV_TAC `fp = eq_cc_fp_spec fp_steps uf cap_uf nnodes kind_fn val_fn nargs_fn args_fn argv_fn (FST ep) (SND ep) act_fn` THEN
          MAP_EVERY (fun v ->
            FIRST_X_ASSUM (fun h ->
              if is_eq (concl h) && is_var (rhs (concl h)) && fst (dest_var (rhs (concl h))) = v
              then RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h
              else fail())) ["uf0"; "tch0"; "sv"; "ep"; "fp"] THEN
          FIRST_X_ASSUM (fun h ->
            if is_cond (concl h) && can (find_term ((=) `eq_cc_fp_halts`)) (concl h)
            then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
            else fail()) THEN
          FIRST_ASSUM (fun h ->
            if can (find_term ((=) `eq_cc_nonoverlap`)) (concl h) then
              MP_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF] h) THEN
              ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC
            else fail()) THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0982`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RAX s = word 1 /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_uf_mem uf cap_uf (FST fp) s /\
                eq_touched_mem touched cap_uf (SND fp) s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x0972`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  eq_uf_mem uf cap_uf (FST fp) s /\
                  eq_touched_mem touched cap_uf (SND fp) s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x078c`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 88) /\
                    read RBX s = vm /\ read RBP s = eqv /\
                    read R12 s = uf /\ read R13 s = active_apps /\
                    read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                    eq_uf_mem uf cap_uf (FST ep) s /\
                    eq_touched_mem touched cap_uf (SND ep) s` THEN
              CONJ_TAC THENL [
                ENSURES_SEQUENCE_TAC `pc + 0x0745`
                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RSP s = word_sub stackpointer (word 88) /\
                      read RBX s = vm /\ read RBP s = eqv /\
                      read R12 s = uf /\ read R13 s = active_apps /\
                      read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                      eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                      eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                      eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                      eq_uf_mem uf cap_uf (FST sv) s /\
                      eq_touched_mem touched cap_uf (SND sv) s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0x06f3`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 88) /\
                        read RBX s = vm /\ read RBP s = eqv /\
                        read R12 s = uf /\ read R13 s = active_apps /\
                        read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                        eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                        eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                        eq_uf_mem uf cap_uf uf0 s /\
                        eq_touched_mem touched cap_uf tch0 s` THEN
                  CONJ_TAC THENL [
                    (* Prologue [0x068d .. 0x06de) -> INIT_LOOP -> 0x06f3 *)
                    ENSURES_SEQUENCE_TAC `pc + 0x06de`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 88) /\
                          read RBX s = vm /\ read RBP s = eqv /\
                          read R12 s = uf /\ read R13 s = active_apps /\
                          read RDX s = touched /\ read RCX s = word 0 /\
                          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                          eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                          eq_uf_mem uf cap_uf uf_fn s /\
                          eq_touched_mem touched cap_uf tch_fn s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
                      FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th) else fail()) THEN
                      FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_cc_view_mem] th) else fail()) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      ABBREV_TAC `pc_cc = pc + 0x068d` THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--14) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (15--16) THEN
                      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; VAL_WORD_ZX_32_64] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (17--19) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (20--22) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC [23] THEN
                      ENSURES_FINAL_STATE_TAC THEN
                      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                      REWRITE_TAC (stack_frame_rews `144`) THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; eq_pairs_ro_mem; eq_uf_mem; eq_touched_mem; LET_DEF; LET_END_DEF] THEN
                           REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `144`;
                      MP_TAC (SPECL [`val (nnodes:int32)`; `pc:num`; `uf:int64`; `cap_uf:int64`; `touched:int64`;
                                     `nnodes:int32`; `0`; `uf_fn:int32->int32`; `tch_fn:int32->int32`; `stackpointer:int64`]
                                    TCALC_X86_EQ_CC_INIT_LOOP) THEN
                      ANTS_TAC THENL [
                        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                        ASM_REWRITE_TAC[ADD_CLAUSES];
                        ALL_TAC
                      ] THEN
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                        MATCH_MP_TAC BYTES_LOADED_EQ_CC_CLOSE THEN ASM_REWRITE_TAC[];
                        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF; ADD_CLAUSES]) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                        REWRITE_TAC (stack_frame_rews `144`) THEN
                        SUBGOAL_THEN
                          `(\u:int32. if 0 <= val u /\ val u < val (nnodes:int32) then u else uf_fn u) = uf0 /\
                           (\u:int32. if 0 <= val u /\ val u < val nnodes then word 0 else tch_fn u) = tch0`
                          STRIP_ASSUME_TAC THENL
                        [MAP_EVERY EXPAND_TAC ["uf0"; "tch0"] THEN
                         REWRITE_TAC[FUN_EQ_THM; eq_cc_init_uf; eq_cc_init_tch; LE_0]; ALL_TAC] THEN
                        ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; eq_pairs_ro_mem; LET_DEF; LET_END_DEF] THEN
                             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        ASM_MESON_TAC[]
                      ]
                    ];
                    (* 0x06f3: mov $1, %r14d -> 0x06f9 -> SCAN_VARS -> 0x0745 *)
                    ENSURES_SEQUENCE_TAC `pc + 0x06f9`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 88) /\
                          read RBX s = vm /\ read RBP s = eqv /\
                          read R12 s = uf /\ read R13 s = active_apps /\
                          read R14 s = word 1 /\
                          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                          eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                          eq_uf_mem uf cap_uf uf0 s /\
                          eq_touched_mem touched cap_uf tch0 s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
                      ABBREV_TAC `pc_cc = pc + 0x068d` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x066)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 102 = pc + 1779`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC [1] THEN
                      ENSURES_FINAL_STATE_TAC THEN
                      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
                      MP_TAC (SPECL [`val (nnodes:int32) - 1`; `pc:num`; `vm:int64`; `eqv:int64`;
                                     `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                     `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                                     `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                                     `neq_pairs:int64`; `cap_uf:int64`;
                                     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                                     `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
                                     `1`; `uf0:int32->int32`; `tch0:int32->int32`; `stackpointer:int64`]
                                    TCALC_X86_EQ_CC_SCAN_VARS_LOOP) THEN
                      ANTS_TAC THENL [ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_ARITH_TAC; ALL_TAC] THEN
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                        REWRITE_TAC (stack_frame_rews `144`) THEN
                        ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_dag_ro_mem; eq_bind_env_mem; eq_cc_view_mem; eq_pairs_ro_mem; LET_DEF; LET_END_DEF] THEN
                             REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        ASM_MESON_TAC[]
                      ]
                    ]
                  ];
                  (* 0x0745: xor %r14d, %r14d -> 0x0748 -> EQ_PAIRS -> 0x078c *)
                  ENSURES_SEQUENCE_TAC `pc + 0x0748`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 88) /\
                        read RBX s = vm /\ read RBP s = eqv /\
                        read R12 s = uf /\ read R13 s = active_apps /\
                        read R14 s = word 0 /\
                        read (memory :> bytes32 (word_sub stackpointer (word 76))) s = nnodes /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                        eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                        eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                        eq_uf_mem uf cap_uf (FST sv) s /\
                        eq_touched_mem touched cap_uf (SND sv) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
                    ABBREV_TAC `pc_cc = pc + 0x068d` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x0b8)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 184 = pc + 1861`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC [1] THEN
                    ENSURES_FINAL_STATE_TAC THEN
                    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[];
                    MP_TAC (SPECL [`val (neq_pairs:int64)`; `pc:num`; `vm:int64`; `eqv:int64`;
                                   `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                   `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                                   `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                                   `neq_pairs:int64`; `cap_uf:int64`;
                                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                                   `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
                                   `eqp_l:num->int32`; `eqp_r:num->int32`; `0`;
                                   `FST (sv:(int32->int32)#(int32->int32))`; `SND (sv:(int32->int32)#(int32->int32))`;
                                   `stackpointer:int64`]
                                  TCALC_X86_EQ_CC_EQ_PAIRS_LOOP) THEN
                    ANTS_TAC THENL [ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ADD_CLAUSES]; ALL_TAC] THEN
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                      REWRITE_TAC (stack_frame_rews `144`) THEN
                      ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_dag_ro_mem; eq_cc_view_mem; LET_DEF; LET_END_DEF] THEN
                           REPEAT STRIP_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      ASM_MESON_TAC[]
                    ]
                  ]
                ];
                (* 0x078c: FP_LOOP -> 0x0972 *)
                MP_TAC (SPECL [`fp_steps:num`; `pc:num`; `vm:int64`; `eqv:int64`;
                               `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                               `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                               `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                               `neq_pairs:int64`; `cap_uf:int64`;
                               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                               `val_fn:int32->int64`; `argv_fn:int32->int32`;
                               `FST (ep:(int32->int32)#(int32->int32))`; `SND (ep:(int32->int32)#(int32->int32))`;
                               `act_fn:num->int32`; `stackpointer:int64`]
                              TCALC_X86_EQ_CC_FP_LOOP) THEN
                ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
                  REWRITE_TAC (stack_frame_rews `144`) THEN
                  ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  ASM_MESON_TAC[]
                ]
              ];
              (* 0x0972: mov $1, %rax; jmp 0x0982 *)
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_CC_CLOSE) THEN
              ABBREV_TAC `pc_cc = pc + 0x068d` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_cc + 0x2e5)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cc" THEN REWRITE_TAC[ARITH_RULE `(pc + 1677) + 741 = pc + 2418`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_CC_CLOSE_EXEC (1--2) THEN
              ENSURES_FINAL_STATE_TAC THEN
              REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_cc" THEN WORD_PC_TAC THEN NO_TAC) THEN ASM_REWRITE_TAC[]
            ];
            CC_EPILOGUE_DISCHARGE `word 1:int64`
          ]
        ]
      ]
    ]
  ]);;

let () = Printf.printf "[PROVED] eq_cc (cc_close 772B + decr forest + congruence fixpoint)\n%!";;
