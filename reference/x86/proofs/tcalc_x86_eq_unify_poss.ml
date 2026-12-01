(* ========================================================================= *)
(* HOL Light machine-code verification of rational-tree DAG unification and  *)
(* tentative possibility probing in build/tcalc_x86_eq.o:                    *)
(*   - Slice 16: tcalc_x86_eq_unify_rational    [0x0b61 .. 0x0e48) (743B)    *)
(*   - Slice 18: tcalc_x86_eq_possible_rational [0x0ed9 .. 0x0f46) (109B)    *)
(* Composes fuel_tick, deref, undo, pairs_begin, pairs_add, bind_first,      *)
(* bind_node, acyclic, cc_equiv, cc_close, and separated_rational.           *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Slice 16: tcalc_x86_eq_unify_rational [0x0b61 .. 0x0e48) (743 bytes)      *)
(* ========================================================================= *)

let tcalc_x86_eq_unify_rational_mc =
  assert_elf_slice "tcalc_x86_eq_unify_rational_mc" tcalc_x86_core_object 0x0b61
[
  0x53;                                     (* 0x0b61 (+0x000): push   %rbx *)
  0x55;                                     (* 0x0b62 (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x0b63 (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x0b65 (+0x004): push   %r13 *)
  0x41; 0x56;                               (* 0x0b67 (+0x006): push   %r14 *)
  0x41; 0x57;                               (* 0x0b69 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                   (* 0x0b6b (+0x00a): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0x0b6f (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                         (* 0x0b72 (+0x011): mov    %rsi,%rbp *)
  0x41; 0x89; 0xd4;                         (* 0x0b75 (+0x014): mov    %edx,%r12d *)
  0x41; 0x89; 0xcd;                         (* 0x0b78 (+0x017): mov    %ecx,%r13d *)
  0x48; 0x8b; 0x43; 0x70;                   (* 0x0b7b (+0x01a): mov    0x70(%rbx),%rax *)
  0x48; 0x89; 0x04; 0x24;                   (* 0x0b7f (+0x01e): mov    %rax,(%rsp) *)
  0x48; 0x83; 0xbb; 0x80; 0x00; 0x00; 0x00; 0x02; (* 0x0b83 (+0x022): cmpq   $0x2,0x80(%rbx) *)
  0x0f; 0x82; 0x4e; 0x02; 0x00; 0x00;       (* 0x0b8b (+0x02a): jb     0xddf (+0x27e) *)
  0x48; 0x89; 0xdf;                         (* 0x0b91 (+0x030): mov    %rbx,%rdi *)
  0xe8; 0xee; 0xf5; 0xff; 0xff;             (* 0x0b94 (+0x033): call   0x0187 (.Leq_pairs_begin) *)
  0x48; 0x8b; 0x43; 0x30;                   (* 0x0b99 (+0x038): mov    0x30(%rbx),%rax *)
  0x44; 0x89; 0x20;                         (* 0x0b9d (+0x03c): mov    %r12d,(%rax) *)
  0x44; 0x89; 0x68; 0x04;                   (* 0x0ba0 (+0x03f): mov    %r13d,0x4(%rax) *)
  0x49; 0xc7; 0xc6; 0x02; 0x00; 0x00; 0x00; (* 0x0ba4 (+0x043): mov    $0x2,%r14 *)
  0x4d; 0x85; 0xf6;                         (* 0x0bab (+0x04a): test   %r14,%r14 *)
  0x0f; 0x84; 0x05; 0x02; 0x00; 0x00;       (* 0x0bae (+0x04d): je     0xdb9 (+0x258) *)
  0x48; 0x89; 0xdf;                         (* 0x0bb4 (+0x053): mov    %rbx,%rdi *)
  0xe8; 0x44; 0xf4; 0xff; 0xff;             (* 0x0bb7 (+0x056): call   0x0000 (.Leq_fuel_tick) *)
  0x85; 0xc0;                               (* 0x0bbc (+0x05b): test   %eax,%eax *)
  0x0f; 0x84; 0x2d; 0x02; 0x00; 0x00;       (* 0x0bbe (+0x05d): je     0xdf1 (+0x290) *)
  0x49; 0x83; 0xee; 0x02;                   (* 0x0bc4 (+0x063): sub    $0x2,%r14 *)
  0x48; 0x8b; 0x43; 0x30;                   (* 0x0bc8 (+0x067): mov    0x30(%rbx),%rax *)
  0x42; 0x8b; 0x34; 0xb0;                   (* 0x0bcc (+0x06b): mov    (%rax,%r14,4),%esi *)
  0x46; 0x8b; 0x7c; 0xb0; 0x04;             (* 0x0bd0 (+0x06f): mov    0x4(%rax,%r14,4),%r15d *)
  0x48; 0x89; 0xdf;                         (* 0x0bd5 (+0x074): mov    %rbx,%rdi *)
  0xe8; 0x4b; 0xf4; 0xff; 0xff;             (* 0x0bd8 (+0x077): call   0x0028 (.Leq_deref) *)
  0x41; 0x89; 0xc4;                         (* 0x0bdd (+0x07c): mov    %eax,%r12d *)
  0x48; 0x89; 0xdf;                         (* 0x0be0 (+0x07f): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                         (* 0x0be3 (+0x082): mov    %r15d,%esi *)
  0xe8; 0x3d; 0xf4; 0xff; 0xff;             (* 0x0be6 (+0x085): call   0x0028 (.Leq_deref) *)
  0x41; 0x89; 0xc5;                         (* 0x0beb (+0x08a): mov    %eax,%r13d *)
  0x45; 0x39; 0xec;                         (* 0x0bee (+0x08d): cmp    %r13d,%r12d *)
  0x74; 0xb8;                               (* 0x0bf1 (+0x090): je     0xbab (+0x04a) *)
  0x48; 0x85; 0xed;                         (* 0x0bf3 (+0x092): test   %rbp,%rbp *)
  0x74; 0x19;                               (* 0x0bf6 (+0x095): je     0xc11 (+0x0b0) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x0bf8 (+0x097): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x13;                               (* 0x0bfc (+0x09b): je     0xc11 (+0x0b0) *)
  0x48; 0x89; 0xef;                         (* 0x0bfe (+0x09d): mov    %rbp,%rdi *)
  0x44; 0x89; 0xe6;                         (* 0x0c01 (+0x0a0): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                         (* 0x0c04 (+0x0a3): mov    %r13d,%edx *)
  0xe8; 0x1c; 0xfa; 0xff; 0xff;             (* 0x0c07 (+0x0a6): call   0x0628 (tcalc_x86_eq_cc_equiv) *)
  0x48; 0x85; 0xc0;                         (* 0x0c0c (+0x0ab): test   %rax,%rax *)
  0x75; 0x9a;                               (* 0x0c0f (+0x0ae): jne    0xbab (+0x04a) *)
  0x44; 0x89; 0xe0;                         (* 0x0c11 (+0x0b0): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x04; 0x80;                   (* 0x0c14 (+0x0b3): lea    (%rax,%rax,4),%r8 *)
  0x49; 0xc1; 0xe0; 0x03;                   (* 0x0c18 (+0x0b7): shl    $0x3,%r8 *)
  0x4c; 0x03; 0x03;                         (* 0x0c1c (+0x0bb): add    (%rbx),%r8 *)
  0x44; 0x89; 0xe8;                         (* 0x0c1f (+0x0be): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x0c; 0x80;                   (* 0x0c22 (+0x0c1): lea    (%rax,%rax,4),%r9 *)
  0x49; 0xc1; 0xe1; 0x03;                   (* 0x0c26 (+0x0c5): shl    $0x3,%r9 *)
  0x4c; 0x03; 0x0b;                         (* 0x0c2a (+0x0c9): add    (%rbx),%r9 *)
  0x41; 0x0f; 0xb6; 0x40; 0x01;             (* 0x0c2d (+0x0cc): movzbl 0x1(%r8),%eax *)
  0x41; 0x0a; 0x41; 0x01;                   (* 0x0c32 (+0x0d1): or     0x1(%r9),%al *)
  0xa8; 0x10;                               (* 0x0c36 (+0x0d5): test   $0x10,%al *)
  0x0f; 0x85; 0xbc; 0x01; 0x00; 0x00;       (* 0x0c38 (+0x0d7): jne    0xdfa (+0x299) *)
  0x41; 0x0f; 0xb6; 0x08;                   (* 0x0c3e (+0x0dd): movzbl (%r8),%ecx *)
  0x41; 0x0f; 0xb6; 0x11;                   (* 0x0c42 (+0x0e1): movzbl (%r9),%edx *)
  0x45; 0x31; 0xd2;                         (* 0x0c46 (+0x0e5): xor    %r10d,%r10d *)
  0x83; 0xf9; 0x03;                         (* 0x0c49 (+0x0e8): cmp    $0x3,%ecx *)
  0x74; 0x05;                               (* 0x0c4c (+0x0eb): je     0xc53 (+0x0f2) *)
  0x83; 0xf9; 0x04;                         (* 0x0c4e (+0x0ed): cmp    $0x4,%ecx *)
  0x75; 0x06;                               (* 0x0c51 (+0x0f0): jne    0xc59 (+0x0f8) *)
  0x41; 0xba; 0x01; 0x00; 0x00; 0x00;       (* 0x0c53 (+0x0f2): mov    $0x1,%r10d *)
  0x45; 0x31; 0xdb;                         (* 0x0c59 (+0x0f8): xor    %r11d,%r11d *)
  0x83; 0xfa; 0x03;                         (* 0x0c5c (+0x0fb): cmp    $0x3,%edx *)
  0x74; 0x05;                               (* 0x0c5f (+0x0fe): je     0xc66 (+0x105) *)
  0x83; 0xfa; 0x04;                         (* 0x0c61 (+0x100): cmp    $0x4,%edx *)
  0x75; 0x06;                               (* 0x0c64 (+0x103): jne    0xc6c (+0x10b) *)
  0x41; 0xbb; 0x01; 0x00; 0x00; 0x00;       (* 0x0c66 (+0x105): mov    $0x1,%r11d *)
  0x45; 0x85; 0xd2;                         (* 0x0c6c (+0x10b): test   %r10d,%r10d *)
  0x74; 0x4f;                               (* 0x0c6f (+0x10e): je     0xcc0 (+0x15f) *)
  0x45; 0x85; 0xdb;                         (* 0x0c71 (+0x110): test   %r11d,%r11d *)
  0x74; 0x2e;                               (* 0x0c74 (+0x113): je     0xca4 (+0x143) *)
  0x48; 0x89; 0xdf;                         (* 0x0c76 (+0x115): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                         (* 0x0c79 (+0x118): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                         (* 0x0c7c (+0x11b): mov    %r13d,%edx *)
  0xe8; 0xc5; 0xf5; 0xff; 0xff;             (* 0x0c7f (+0x11e): call   0x0249 (.Leq_bind_first) *)
  0x85; 0xc0;                               (* 0x0c84 (+0x123): test   %eax,%eax *)
  0x75; 0x1c;                               (* 0x0c86 (+0x125): jne    0xca4 (+0x143) *)
  0x48; 0x89; 0xdf;                         (* 0x0c88 (+0x127): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                         (* 0x0c8b (+0x12a): mov    %r13d,%esi *)
  0x44; 0x89; 0xe2;                         (* 0x0c8e (+0x12d): mov    %r12d,%edx *)
  0xe8; 0xf5; 0xf5; 0xff; 0xff;             (* 0x0c91 (+0x130): call   0x028b (.Leq_bind_node) *)
  0x48; 0x85; 0xc0;                         (* 0x0c96 (+0x135): test   %rax,%rax *)
  0x0f; 0x88; 0x66; 0x01; 0x00; 0x00;       (* 0x0c99 (+0x138): js     0xe05 (+0x2a4) *)
  0xe9; 0x07; 0xff; 0xff; 0xff;             (* 0x0c9f (+0x13e): jmp    0xbab (+0x04a) *)
  0x48; 0x89; 0xdf;                         (* 0x0ca4 (+0x143): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                         (* 0x0ca7 (+0x146): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                         (* 0x0caa (+0x149): mov    %r13d,%edx *)
  0xe8; 0xd9; 0xf5; 0xff; 0xff;             (* 0x0cad (+0x14c): call   0x028b (.Leq_bind_node) *)
  0x48; 0x85; 0xc0;                         (* 0x0cb2 (+0x151): test   %rax,%rax *)
  0x0f; 0x88; 0x4a; 0x01; 0x00; 0x00;       (* 0x0cb5 (+0x154): js     0xe05 (+0x2a4) *)
  0xe9; 0xeb; 0xfe; 0xff; 0xff;             (* 0x0cbb (+0x15a): jmp    0xbab (+0x04a) *)
  0x45; 0x85; 0xdb;                         (* 0x0cc0 (+0x15f): test   %r11d,%r11d *)
  0x75; 0xc3;                               (* 0x0cc3 (+0x162): jne    0xc88 (+0x127) *)
  0x39; 0xd1;                               (* 0x0cc5 (+0x164): cmp    %edx,%ecx *)
  0x0f; 0x85; 0xb8; 0x00; 0x00; 0x00;       (* 0x0cc7 (+0x166): jne    0xd85 (+0x224) *)
  0x83; 0xf9; 0x00;                         (* 0x0ccd (+0x16c): cmp    $0x0,%ecx *)
  0x74; 0x09;                               (* 0x0cd0 (+0x16f): je     0xcdb (+0x17a) *)
  0x83; 0xf9; 0x08;                         (* 0x0cd2 (+0x171): cmp    $0x8,%ecx *)
  0x0f; 0x85; 0xaa; 0x00; 0x00; 0x00;       (* 0x0cd5 (+0x174): jne    0xd85 (+0x224) *)
  0x49; 0x8b; 0x40; 0x18;                   (* 0x0cdb (+0x17a): mov    0x18(%r8),%rax *)
  0x49; 0x3b; 0x41; 0x18;                   (* 0x0cdf (+0x17e): cmp    0x18(%r9),%rax *)
  0x0f; 0x85; 0x9c; 0x00; 0x00; 0x00;       (* 0x0ce3 (+0x182): jne    0xd85 (+0x224) *)
  0x41; 0x8b; 0x48; 0x04;                   (* 0x0ce9 (+0x188): mov    0x4(%r8),%ecx *)
  0x41; 0x3b; 0x49; 0x04;                   (* 0x0ced (+0x18c): cmp    0x4(%r9),%ecx *)
  0x0f; 0x85; 0x8e; 0x00; 0x00; 0x00;       (* 0x0cf1 (+0x190): jne    0xd85 (+0x224) *)
  0x48; 0x89; 0xdf;                         (* 0x0cf7 (+0x196): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                         (* 0x0cfa (+0x199): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                         (* 0x0cfd (+0x19c): mov    %r13d,%edx *)
  0xe8; 0xc0; 0xf4; 0xff; 0xff;             (* 0x0d00 (+0x19f): call   0x01c5 (.Leq_pairs_add) *)
  0x48; 0x85; 0xc0;                         (* 0x0d05 (+0x1a4): test   %rax,%rax *)
  0x0f; 0x88; 0xf7; 0x00; 0x00; 0x00;       (* 0x0d08 (+0x1a7): js     0xe05 (+0x2a4) *)
  0x0f; 0x84; 0x97; 0xfe; 0xff; 0xff;       (* 0x0d0e (+0x1ad): je     0xbab (+0x04a) *)
  0x44; 0x89; 0xe0;                         (* 0x0d14 (+0x1b3): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x04; 0x80;                   (* 0x0d17 (+0x1b6): lea    (%rax,%rax,4),%r8 *)
  0x49; 0xc1; 0xe0; 0x03;                   (* 0x0d1b (+0x1ba): shl    $0x3,%r8 *)
  0x4c; 0x03; 0x03;                         (* 0x0d1f (+0x1be): add    (%rbx),%r8 *)
  0x44; 0x89; 0xe8;                         (* 0x0d22 (+0x1c1): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x0c; 0x80;                   (* 0x0d25 (+0x1c4): lea    (%rax,%rax,4),%r9 *)
  0x49; 0xc1; 0xe1; 0x03;                   (* 0x0d29 (+0x1c8): shl    $0x3,%r9 *)
  0x4c; 0x03; 0x0b;                         (* 0x0d2d (+0x1cc): add    (%rbx),%r9 *)
  0x41; 0x8b; 0x48; 0x04;                   (* 0x0d30 (+0x1cf): mov    0x4(%r8),%ecx *)
  0x85; 0xc9;                               (* 0x0d34 (+0x1d3): test   %ecx,%ecx *)
  0x0f; 0x84; 0x6f; 0xfe; 0xff; 0xff;       (* 0x0d36 (+0x1d5): je     0xbab (+0x04a) *)
  0x49; 0x8d; 0x04; 0x4e;                   (* 0x0d3c (+0x1db): lea    (%r14,%rcx,2),%rax *)
  0x48; 0x3b; 0x83; 0x80; 0x00; 0x00; 0x00; (* 0x0d40 (+0x1df): cmp    0x80(%rbx),%rax *)
  0x0f; 0x87; 0x9b; 0x00; 0x00; 0x00;       (* 0x0d47 (+0x1e6): ja     0xde8 (+0x287) *)
  0x45; 0x8b; 0x50; 0x08;                   (* 0x0d4d (+0x1ec): mov    0x8(%r8),%r10d *)
  0x45; 0x8b; 0x59; 0x08;                   (* 0x0d51 (+0x1f0): mov    0x8(%r9),%r11d *)
  0x48; 0x8b; 0x53; 0x08;                   (* 0x0d55 (+0x1f4): mov    0x8(%rbx),%rdx *)
  0x48; 0x8b; 0x73; 0x30;                   (* 0x0d59 (+0x1f8): mov    0x30(%rbx),%rsi *)
  0x31; 0xff;                               (* 0x0d5d (+0x1fc): xor    %edi,%edi *)
  0x41; 0x8d; 0x04; 0x3a;                   (* 0x0d5f (+0x1fe): lea    (%r10,%rdi,1),%eax *)
  0x8b; 0x04; 0x82;                         (* 0x0d63 (+0x202): mov    (%rdx,%rax,4),%eax *)
  0x42; 0x89; 0x04; 0xb6;                   (* 0x0d66 (+0x205): mov    %eax,(%rsi,%r14,4) *)
  0x41; 0x8d; 0x04; 0x3b;                   (* 0x0d6a (+0x209): lea    (%r11,%rdi,1),%eax *)
  0x8b; 0x04; 0x82;                         (* 0x0d6e (+0x20d): mov    (%rdx,%rax,4),%eax *)
  0x42; 0x89; 0x44; 0xb6; 0x04;             (* 0x0d71 (+0x210): mov    %eax,0x4(%rsi,%r14,4) *)
  0x49; 0x83; 0xc6; 0x02;                   (* 0x0d76 (+0x215): add    $0x2,%r14 *)
  0xff; 0xc7;                               (* 0x0d7a (+0x219): inc    %edi *)
  0x39; 0xcf;                               (* 0x0d7c (+0x21b): cmp    %ecx,%edi *)
  0x72; 0xdf;                               (* 0x0d7e (+0x21d): jb     0xd5f (+0x1fe) *)
  0xe9; 0x26; 0xfe; 0xff; 0xff;             (* 0x0d80 (+0x21f): jmp    0xbab (+0x04a) *)
  0x48; 0x85; 0xed;                         (* 0x0d85 (+0x224): test   %rbp,%rbp *)
  0x74; 0x79;                               (* 0x0d88 (+0x227): je     0xe03 (+0x2a2) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x0d8a (+0x229): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x73;                               (* 0x0d8e (+0x22d): je     0xe03 (+0x2a2) *)
  0x48; 0x89; 0xdf;                         (* 0x0d90 (+0x22f): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0d93 (+0x232): mov    %rbp,%rsi *)
  0xe8; 0xf2; 0xf8; 0xff; 0xff;             (* 0x0d96 (+0x235): call   0x068d (tcalc_x86_eq_cc_close) *)
  0x48; 0x85; 0xc0;                         (* 0x0d9b (+0x23a): test   %rax,%rax *)
  0x78; 0x65;                               (* 0x0d9e (+0x23d): js     0xe05 (+0x2a4) *)
  0x48; 0x89; 0xef;                         (* 0x0da0 (+0x23f): mov    %rbp,%rdi *)
  0x44; 0x89; 0xe6;                         (* 0x0da3 (+0x242): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                         (* 0x0da6 (+0x245): mov    %r13d,%edx *)
  0xe8; 0x7a; 0xf8; 0xff; 0xff;             (* 0x0da9 (+0x248): call   0x0628 (tcalc_x86_eq_cc_equiv) *)
  0x48; 0x85; 0xc0;                         (* 0x0dae (+0x24d): test   %rax,%rax *)
  0x0f; 0x85; 0xf4; 0xfd; 0xff; 0xff;       (* 0x0db1 (+0x250): jne    0xbab (+0x04a) *)
  0xeb; 0x4a;                               (* 0x0db7 (+0x256): jmp    0xe03 (+0x2a2) *)
  0x48; 0x85; 0xed;                         (* 0x0db9 (+0x258): test   %rbp,%rbp *)
  0x74; 0x18;                               (* 0x0dbc (+0x25b): je     0xdd6 (+0x275) *)
  0x83; 0x7d; 0x28; 0x00;                   (* 0x0dbe (+0x25d): cmpl   $0x0,0x28(%rbp) *)
  0x75; 0x12;                               (* 0x0dc2 (+0x261): jne    0xdd6 (+0x275) *)
  0x48; 0x89; 0xdf;                         (* 0x0dc4 (+0x263): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x34; 0x24;                   (* 0x0dc7 (+0x266): mov    (%rsp),%rsi *)
  0xe8; 0x48; 0xf6; 0xff; 0xff;             (* 0x0dcb (+0x26a): call   0x0418 (.Leq_acyclic) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x0dd0 (+0x26f): cmp    $0x1,%rax *)
  0x75; 0x2f;                               (* 0x0dd4 (+0x273): jne    0xe05 (+0x2a4) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x0dd6 (+0x275): mov    $0x1,%rax *)
  0xeb; 0x5a;                               (* 0x0ddd (+0x27c): jmp    0xe39 (+0x2d8) *)
  0x48; 0xc7; 0xc0; 0xfd; 0xff; 0xff; 0xff; (* 0x0ddf (+0x27e): mov    $-3,%rax *)
  0xeb; 0x51;                               (* 0x0de6 (+0x285): jmp    0xe39 (+0x2d8) *)
  0x48; 0xc7; 0xc0; 0xfd; 0xff; 0xff; 0xff; (* 0x0de8 (+0x287): mov    $-3,%rax *)
  0xeb; 0x14;                               (* 0x0def (+0x28e): jmp    0xe05 (+0x2a4) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* 0x0df1 (+0x290): mov    $-2,%rax *)
  0xeb; 0x0b;                               (* 0x0df8 (+0x297): jmp    0xe05 (+0x2a4) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 0x0dfa (+0x299): mov    $-7,%rax *)
  0xeb; 0x02;                               (* 0x0e01 (+0x2a0): jmp    0xe05 (+0x2a4) *)
  0x31; 0xc0;                               (* 0x0e03 (+0x2a2): xor    %eax,%eax *)
  0x48; 0x89; 0x44; 0x24; 0x08;             (* 0x0e05 (+0x2a4): mov    %rax,0x8(%rsp) *)
  0x48; 0x89; 0xdf;                         (* 0x0e0a (+0x2a9): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x34; 0x24;                   (* 0x0e0d (+0x2ac): mov    (%rsp),%rsi *)
  0xe8; 0x85; 0xf2; 0xff; 0xff;             (* 0x0e11 (+0x2b0): call   0x009b (.Leq_undo) *)
  0x48; 0x85; 0xed;                         (* 0x0e16 (+0x2b5): test   %rbp,%rbp *)
  0x74; 0x19;                               (* 0x0e19 (+0x2b8): je     0xe34 (+0x2d3) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x0e1b (+0x2ba): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x13;                               (* 0x0e1f (+0x2be): je     0xe34 (+0x2d3) *)
  0x48; 0x83; 0x7c; 0x24; 0x08; 0xee;       (* 0x0e21 (+0x2c0): cmpq   $-18,0x8(%rsp) *)
  0x74; 0x0b;                               (* 0x0e27 (+0x2c6): je     0xe34 (+0x2d3) *)
  0x48; 0x89; 0xdf;                         (* 0x0e29 (+0x2c8): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0e2c (+0x2cb): mov    %rbp,%rsi *)
  0xe8; 0x59; 0xf8; 0xff; 0xff;             (* 0x0e2f (+0x2ce): call   0x068d (tcalc_x86_eq_cc_close) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;             (* 0x0e34 (+0x2d3): mov    0x8(%rsp),%rax *)
  0x48; 0x83; 0xc4; 0x18;                   (* 0x0e39 (+0x2d8): add    $0x18,%rsp *)
  0x41; 0x5f;                               (* 0x0e3d (+0x2dc): pop    %r15 *)
  0x41; 0x5e;                               (* 0x0e3f (+0x2de): pop    %r14 *)
  0x41; 0x5d;                               (* 0x0e41 (+0x2e0): pop    %r13 *)
  0x41; 0x5c;                               (* 0x0e43 (+0x2e2): pop    %r12 *)
  0x5d;                                     (* 0x0e45 (+0x2e4): pop    %rbp *)
  0x5b;                                     (* 0x0e46 (+0x2e5): pop    %rbx *)
  0xc3                                      (* 0x0e47 (+0x2e6): ret *)
];;

let TCALC_X86_EQ_UNIFY_RATIONAL_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_unify_rational_mc;;
let BYTES_LOADED_EQ_UNIFY_RATIONAL =
  prove_eq_slice_loaded 0x0b61 tcalc_x86_eq_unify_rational_mc;;

(* Trail well-formedness & binding bounds invariant preserved by bind_node and undo. *)
let eq_trail_wf = new_definition
 `eq_trail_wf (capbind:int32) (capenv:int32) (nnodes:int32) (ntrail:num)
              (trail_slot:num->int32) (trail_old:num->int32)
              (bind_fn:num->int32) (env_fn:num->int32) <=>
    (!i. i < ntrail
         ==> (~bit 31 (trail_slot i) ==> val (trail_slot i) < val capbind) /\
             (bit 31 (trail_slot i) ==> val (word_and (trail_slot i) (word 0x7fffffff)) < val capenv) /\
             (~(trail_old i = word 0) ==> val (trail_old i) < val nnodes)) /\
    (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
    (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes)`;;

let EQ_BIND_NODE_PRESERVES_WF = prove
 (`!kind_fn val_fn nnodes capbind capenv ntrail captrail
    trail_slot trail_old bind_fn env_fn vterm val_t.
     eq_trail_wf capbind capenv nnodes ntrail trail_slot trail_old bind_fn env_fn /\
     val vterm < val nnodes /\ val val_t < val nnodes /\
     (kind_fn vterm = word 3 \/ kind_fn vterm = word 4) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 3
                ==> val (word_zx (val_fn u):int32) < val capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 4
                ==> val (word_zx (val_fn u):int32) < val capenv /\ ~bit 31 (word_zx (val_fn u):int32))
     ==> let res = eq_bind_node_spec kind_fn val_fn ntrail captrail trail_slot trail_old bind_fn env_fn vterm val_t in
         let nt1 = FST (SND res) in
         let ts1 = FST (SND (SND res)) in
         let to1 = FST (SND (SND (SND res))) in
         let b1 = FST (SND (SND (SND (SND res)))) in
         let e1 = SND (SND (SND (SND (SND res)))) in
         ntrail <= nt1 /\ nt1 <= captrail \/
         (captrail <= ntrail /\ nt1 = ntrail) /\
         eq_trail_wf capbind capenv nnodes nt1 ts1 to1 b1 e1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_bind_node_spec; eq_trail_wf; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_CASES_TAC `captrail <= ntrail` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[] THEN TRY DISJ1_TAC THEN
    ASM_CASES_TAC `(kind_fn:int32->byte) (vterm:int32) = word 3` THEN
    ASM_REWRITE_TAC[FST; SND] THEN SAFE_ARITH_TAC
  ]);;

let EQ_BIND_NODE_WF_EXACT = prove
 (`!kind_fn val_fn nnodes capbind capenv ntrail captrail
    trail_slot trail_old bind_fn env_fn vterm val_t.
     eq_trail_wf capbind capenv nnodes ntrail trail_slot trail_old bind_fn env_fn /\
     val vterm < val nnodes /\ val val_t < val nnodes /\
     (kind_fn vterm = word 3 \/ kind_fn vterm = word 4) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 3
                ==> val (word_zx (val_fn u):int32) < val capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 4
                ==> val (word_zx (val_fn u):int32) < val capenv /\ ~bit 31 (word_zx (val_fn u):int32))
     ==> let res = eq_bind_node_spec kind_fn val_fn ntrail captrail trail_slot trail_old bind_fn env_fn vterm val_t in
         let nt1 = FST (SND res) in
         let ts1 = FST (SND (SND res)) in
         let to1 = FST (SND (SND (SND res))) in
         let b1 = FST (SND (SND (SND (SND res)))) in
         let e1 = SND (SND (SND (SND (SND res)))) in
         ntrail <= nt1 /\ (nt1 <= captrail \/ nt1 = ntrail) /\
         eq_trail_wf capbind capenv nnodes nt1 ts1 to1 b1 e1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_bind_node_spec; eq_trail_wf; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_CASES_TAC `captrail <= ntrail` THENL [
    ASM_REWRITE_TAC[FST; SND; LE_REFL];
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `idx:int32 = word_zx (val_fn (vterm:int32):int64)` THEN
    ASM_CASES_TAC `(kind_fn:int32->byte) (vterm:int32) = word 3` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN
      SUBGOAL_THEN `val (idx:int32) < val (capbind:int32) /\ ~bit 31 idx` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "idx" THEN
       FIRST_ASSUM (fun h -> if is_forall (concl h) && can (find_term ((=) `word 3:byte`)) (concl h)
                             then MATCH_MP_TAC h THEN ASM_REWRITE_TAC[] else fail()); ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY SAFE_ARITH_TAC THENL [
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
        ASM_CASES_TAC `i:num = ntrail` THENL [
          ASM_SIMP_TAC[];
          ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `i < ntrail` ASSUME_TAC THENL [SAFE_ARITH_TAC; ASM_SIMP_TAC[]]
        ];
        X_GEN_TAC `i:num` THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]
      ];
      SUBGOAL_THEN `(kind_fn:int32->byte) (vterm:int32) = word 4` ASSUME_TAC THENL
      [UNDISCH_TAC `(kind_fn:int32->byte) (vterm:int32) = word 3 \/ kind_fn vterm = word 4` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      SUBGOAL_THEN `val (idx:int32) < val (capenv:int32) /\ ~bit 31 idx` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "idx" THEN
       FIRST_ASSUM (fun h -> if is_forall (concl h) && can (find_term ((=) `word 4:byte`)) (concl h)
                             then MATCH_MP_TAC h THEN ASM_REWRITE_TAC[] else fail()); ALL_TAC] THEN
      SUBGOAL_THEN `bit 31 (word_or (idx:int32) (word 0x80000000)) /\
                    word_and (word_or idx (word 0x80000000)) (word 0x7fffffff) = idx`
        STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
       SUBGOAL_THEN `word_and (idx:int32) (word 0x80000000) = word 0` MP_TAC THENL
       [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN
        MP_TAC (SPECL [`idx:int32`; `31`] TESTL_BIT) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
        SPEC_TAC (`idx:int32`, `w:int32`) THEN CONV_TAC WORD_BLAST]; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY SAFE_ARITH_TAC THENL [
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
        ASM_CASES_TAC `i:num = ntrail` THENL [
          ASM_SIMP_TAC[];
          ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `i < ntrail` ASSUME_TAC THENL [SAFE_ARITH_TAC; ASM_SIMP_TAC[]]
        ];
        X_GEN_TAC `i:num` THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]
      ]
    ]
  ]);;

let EQ_UNDO_PRESERVES_WF = prove
 (`!k capbind capenv nnodes mark ts to bind_fn env_fn.
     eq_trail_wf capbind capenv nnodes (mark + k) ts to bind_fn env_fn
     ==> eq_trail_wf capbind capenv nnodes mark ts to
           (eq_undo_bind_rec ts to mark k bind_fn) (eq_undo_env_rec ts to mark k env_fn)`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; eq_trail_wf; eq_undo_bind_rec; eq_undo_env_rec];
    ALL_TAC
  ] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; eq_trail_wf; eq_undo_bind_rec; eq_undo_env_rec; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `mark + k < SUC (mark + k)` ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(to (mark + k):int32 = word 0) ==> val (to (mark + k):int32) < val (nnodes:int32)` ASSUME_TAC THENL
  [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM (MP_TAC o SPECL
    [`capbind:int32`; `capenv:int32`; `nnodes:int32`; `mark:num`;
     `ts:num->int32`; `to:num->int32`;
     `if ~bit 31 ((ts:num->int32) (mark + k)) then (\u. if u = val (ts (mark + k)) then (to:num->int32) (mark + k) else bind_fn u) else (bind_fn:num->int32)`;
     `if bit 31 ((ts:num->int32) (mark + k)) then (\u. if u = val (word_and (ts (mark + k)) (word 0x7fffffff)) then (to:num->int32) (mark + k) else (env_fn:num->int32) u) else env_fn`]) THEN
  REWRITE_TAC[eq_trail_wf] THEN ANTS_TAC THENL [
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_ASSUM (fun th -> MATCH_MP_TAC th THEN SAFE_ARITH_TAC);
      COND_CASES_TAC THENL [X_GEN_TAC `i:num` THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
      COND_CASES_TAC THENL [X_GEN_TAC `i:num` THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]
    ];
    SIMP_TAC[]
  ]);;

let EQ_UNDO_SPEC_PRESERVES_WF = prove
 (`!capbind capenv nnodes mark ntrail ts to bind_fn env_fn.
     mark <= ntrail /\ eq_trail_wf capbind capenv nnodes ntrail ts to bind_fn env_fn
     ==> eq_trail_wf capbind capenv nnodes mark ts to
           (eq_undo_bind_spec ts to mark ntrail bind_fn)
           (eq_undo_env_spec ts to mark ntrail env_fn)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. ntrail = mark + k` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
  [EXISTS_TAC `ntrail - mark` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `eq_undo_bind_spec ts to mark (mark + k) bind_fn = eq_undo_bind_rec ts to mark k bind_fn /\
                eq_undo_env_spec ts to mark (mark + k) env_fn = eq_undo_env_rec ts to mark k env_fn`
    (fun th -> REWRITE_TAC[th]) THENL
  [REWRITE_TAC[FUN_EQ_THM; eq_undo_bind_spec; eq_undo_env_spec; ADD_SUB2]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_UNDO_PRESERVES_WF THEN ASM_REWRITE_TAC[]);;

let EQ_TRAIL_MEM = new_definition
 `eq_trail_mem (vm:int64) (trail_p:int64) (ntrail:num) (captrail:num)
               (trail_slot:num->int32) (trail_old:num->int32) (s:x86state) <=>
    read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
    read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
    read (memory :> bytes64 (word_add vm (word 120))) s = word captrail /\
    (!i. i < ntrail
         ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
             read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i)`;;

let eq_trail_mem = EQ_TRAIL_MEM;;
let () = ro_mem_defs := EQ_TRAIL_MEM :: !ro_mem_defs;;

(* Pure recursive specification of rollback-and-return (.Lur_rb_err, +0x2a4) *)
let eq_unify_rollback_spec = new_definition
 `eq_unify_rollback_spec (cc_steps:num) (eqv:int64) (bubble_en:int32)
                         (uf:int64) (cap_uf:int64) (active_apps:int64) (touched:int64)
                         (nnodes:int32) (neq_pairs:int64)
                         (kind_fn:int32->byte) (val_fn:int32->int64)
                         (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
                         (bind_p:int64) (env_p:int64) (capbind:int32) (capenv:int32)
                         (eqp_l:num->int32) (eqp_r:num->int32) (act_fn:num->int32)
                         (mark:num) (ntrail:num) (ts:num->int32) (to:num->int32)
                         (bind_fn:num->int32) (env_fn:num->int32)
                         (uf_fn:int32->int32) (tch_fn:int32->int32) (rc:int64) =
    let nt1 = MIN ntrail mark in
    let b1 = eq_undo_bind_spec ts to mark ntrail bind_fn in
    let e1 = eq_undo_env_spec ts to mark ntrail env_fn in
    if ~(eqv = word 0) /\ ~(bubble_en = word 0) /\ ~(rc = word 0xffffffffffffffee) then
      let df1 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv b1 e1 in
      let cc = eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df1
                 kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn in
      (rc, nt1, b1, e1, FST (SND cc), SND (SND cc))
    else
      (rc, nt1, b1, e1, uf_fn, tch_fn)`;;

let eq_unify_rollback_halts = new_definition
 `eq_unify_rollback_halts (cc_steps:num) (eqv:int64) (bubble_en:int32)
                          (uf:int64) (cap_uf:int64) (active_apps:int64) (touched:int64)
                          (nnodes:int32) (neq_pairs:int64)
                          (kind_fn:int32->byte) (val_fn:int32->int64)
                          (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
                          (bind_p:int64) (env_p:int64) (capbind:int32) (capenv:int32)
                          (eqp_l:num->int32) (eqp_r:num->int32) (act_fn:num->int32)
                          (mark:num) (ntrail:num) (ts:num->int32) (to:num->int32)
                          (bind_fn:num->int32) (env_fn:num->int32)
                          (uf_fn:int32->int32) (tch_fn:int32->int32) (rc:int64) <=>
    (~(eqv = word 0) /\ ~(bubble_en = word 0) /\ ~(rc = word 0xffffffffffffffee)
     ==> let b1 = eq_undo_bind_spec ts to mark ntrail bind_fn in
         let e1 = eq_undo_env_spec ts to mark ntrail env_fn in
         let df1 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv b1 e1 in
         eq_cc_close_halts cc_steps uf cap_uf active_apps touched nnodes neq_pairs df1
           kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn)`;;

(* Pure recursive specification of tcalc_x86_eq_unify_rational loop (.Lur_loop) *)
let eq_unify_rational_loop_spec = new_recursive_definition num_RECURSION
 `(eq_unify_rational_loop_spec 0 cc_steps dfs_steps eqv (rational_en:int32) bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
      ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn =
      (word 0xfffffffffffffffe:int64, ntrail, ts, to, bind_fn, env_fn, gen, pkey_fn, pgen_fn, seengen, seen_fn, fuel, uf_fn, tch_fn)) /\
  (eq_unify_rational_loop_spec (SUC nsteps) cc_steps dfs_steps eqv rational_en bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
      ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn =
      let rb = (\rc0 nt0 ts0 to0 b0 e0 g0 pk0 pg0 sg0 sn0 fl0 uf0 tc0.
        let r = eq_unify_rollback_spec cc_steps eqv bubble_en uf cap_uf active_apps touched
                  nnodes neq_pairs kind_fn val_fn nargs_fn args_fn argv_fn
                  bind_p env_p capbind capenv eqp_l eqp_r act_fn
                  mark nt0 ts0 to0 b0 e0 uf0 tc0 rc0 in
        (FST r, FST (SND r), ts0, to0, FST (SND (SND r)), FST (SND (SND (SND r))),
         g0, pk0, pg0, sg0, sn0, fl0, FST (SND (SND (SND (SND r)))), SND (SND (SND (SND (SND r)))))) in
      let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
      match ps with
      | [] ->
          if ~(eqv = word 0) /\ rational_en = word 0 then
            let ac = eq_acyclic_spec df kind_fn flags_fn nargs_fn args_fn argv_fn
                       bind_fn env_fn ts to dfs_steps capwork fuel_en mark ntrail seengen fuel seen_fn in
            let arc = FST ac in
            let sg1 = FST (SND ac) in
            let fl1 = FST (SND (SND ac)) in
            let sn1 = SND (SND (SND ac)) in
            if arc = word 1 then
              (word 1:int64, ntrail, ts, to, bind_fn, env_fn, gen, pkey_fn, pgen_fn, sg1, sn1, fl1, uf_fn, tch_fn)
            else
              rb arc ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn sg1 sn1 fl1 uf_fn tch_fn
          else
            (word 1:int64, ntrail, ts, to, bind_fn, env_fn, gen, pkey_fn, pgen_fn, seengen, seen_fn, fuel, uf_fn, tch_fn)
      | CONS p rest ->
          if ~(fuel_en = word 0) /\ fuel = word 0 then
            rb (word 0xfffffffffffffffe) ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn
          else
            let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
            let x = df (FST p) in
            let y = df (SND p) in
            if x = y then
              eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                uf cap_uf active_apps touched nnodes neq_pairs
                kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                rest ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf_fn tch_fn
            else if ~(eqv = word 0) /\ ~(bubble_en = word 0) /\ eq_cc_equiv_spec bubble_en uf cap_uf uf_fn x y then
              eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                uf cap_uf active_apps touched nnodes neq_pairs
                kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                rest ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf_fn tch_fn
            else if ~(word_and (word_or (flags_fn x) (flags_fn y)) (word 16:byte) = word 0) then
              rb (word 0xfffffffffffffff9) ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf_fn tch_fn
            else
              let xvar <=> kind_fn x = word 3 \/ kind_fn x = word 4 in
              let yvar <=> kind_fn y = word 3 \/ kind_fn y = word 4 in
              if xvar \/ yvar then
                let bind_x_first = if xvar /\ yvar then eq_bind_first_spec kind_fn val_fn x y else xvar in
                let vt = if bind_x_first then x else y in
                let vv = if bind_x_first then y else x in
                let br = eq_bind_node_spec kind_fn val_fn ntrail captrail ts to bind_fn env_fn vt vv in
                let brc = FST br in
                let nt1 = FST (SND br) in
                let ts1 = FST (SND (SND br)) in
                let to1 = FST (SND (SND (SND br))) in
                let b1 = FST (SND (SND (SND (SND br)))) in
                let e1 = SND (SND (SND (SND (SND br)))) in
                if ival brc < &0 then
                  rb brc nt1 ts1 to1 b1 e1 gen pkey_fn pgen_fn seengen seen_fn fuel1 uf_fn tch_fn
                else
                  eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                    uf cap_uf active_apps touched nnodes neq_pairs
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                    rest nt1 ts1 to1 b1 e1 gen pkey_fn pgen_fn seengen seen_fn fuel1 uf_fn tch_fn
              else if kind_fn x = kind_fn y /\ (kind_fn x = word 0 \/ kind_fn x = word 8) /\
                      val_fn x = val_fn y /\ nargs_fn x = nargs_fn y then
                let pr = eq_pairs_add_spec mask pkey_fn pgen_fn gen x y in
                let prc = FST pr in
                let pkey1 = FST (SND pr) in
                let pgen1 = SND (SND pr) in
                if ival prc < &0 then
                  rb prc ntrail ts to bind_fn env_fn gen pkey1 pgen1 seengen seen_fn fuel1 uf_fn tch_fn
                else if prc = word 0 then
                  eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                    uf cap_uf active_apps touched nnodes neq_pairs
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                    rest ntrail ts to bind_fn env_fn gen pkey1 pgen1 seengen seen_fn fuel1 uf_fn tch_fn
                else if val (nargs_fn x) = 0 then
                  eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                    uf cap_uf active_apps touched nnodes neq_pairs
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                    rest ntrail ts to bind_fn env_fn gen pkey1 pgen1 seengen seen_fn fuel1 uf_fn tch_fn
                else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn x) then
                  rb (word 0xfffffffffffffffd) ntrail ts to bind_fn env_fn gen pkey1 pgen1 seengen seen_fn fuel1 uf_fn tch_fn
                else
                  let ps' = eq_push_child_pairs_rec (val (nargs_fn x)) argv_fn (args_fn x) (args_fn y) 0 rest in
                  eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                    uf cap_uf active_apps touched nnodes neq_pairs
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                    ps' ntrail ts to bind_fn env_fn gen pkey1 pgen1 seengen seen_fn fuel1 uf_fn tch_fn
              else if ~(eqv = word 0) /\ ~(bubble_en = word 0) then
                let cc = eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df
                           kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn in
                let crc = FST cc in
                let uf1 = FST (SND cc) in
                let tch1 = SND (SND cc) in
                if ival crc < &0 then
                  rb crc ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf1 tch1
                else if eq_cc_equiv_spec bubble_en uf cap_uf uf1 x y then
                  eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                    uf cap_uf active_apps touched nnodes neq_pairs
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                    rest ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf1 tch1
                else
                  rb (word 0) ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf1 tch1
              else
                rb (word 0) ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf_fn tch_fn)`;;

let eq_unify_rational_loop_halts = new_recursive_definition num_RECURSION
 `(eq_unify_rational_loop_halts 0 cc_steps dfs_steps eqv (rational_en:int32) bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
      ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn <=> F) /\
  (eq_unify_rational_loop_halts (SUC nsteps) cc_steps dfs_steps eqv rational_en bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
      ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn <=>
      let rbh = (\rc0 nt0 ts0 to0 b0 e0 uf0 tc0.
        eq_unify_rollback_halts cc_steps eqv bubble_en uf cap_uf active_apps touched
          nnodes neq_pairs kind_fn val_fn nargs_fn args_fn argv_fn
          bind_p env_p capbind capenv eqp_l eqp_r act_fn
          mark nt0 ts0 to0 b0 e0 uf0 tc0 rc0) in
      let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
      match ps with
      | [] ->
          if ~(eqv = word 0) /\ rational_en = word 0 then
            eq_acyclic_halts df kind_fn flags_fn nargs_fn args_fn argv_fn
              bind_fn env_fn ts to dfs_steps capwork fuel_en mark ntrail seengen fuel seen_fn /\
            (let ac = eq_acyclic_spec df kind_fn flags_fn nargs_fn args_fn argv_fn
                        bind_fn env_fn ts to dfs_steps capwork fuel_en mark ntrail seengen fuel seen_fn in
             ~(FST ac = word 1) ==> rbh (FST ac) ntrail ts to bind_fn env_fn uf_fn tch_fn)
          else T
      | CONS p rest ->
          if ~(fuel_en = word 0) /\ fuel = word 0 then
            rbh (word 0xfffffffffffffffe) ntrail ts to bind_fn env_fn uf_fn tch_fn
          else
            let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
            let x = df (FST p) in
            let y = df (SND p) in
            if x = y then
              eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
                uf cap_uf active_apps touched nnodes neq_pairs
                kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                rest ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf_fn tch_fn
            else if ~(eqv = word 0) /\ ~(bubble_en = word 0) /\ eq_cc_equiv_spec bubble_en uf cap_uf uf_fn x y then
              eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
                uf cap_uf active_apps touched nnodes neq_pairs
                kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                rest ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf_fn tch_fn
            else if ~(word_and (word_or (flags_fn x) (flags_fn y)) (word 16:byte) = word 0) then
              rbh (word 0xfffffffffffffff9) ntrail ts to bind_fn env_fn uf_fn tch_fn
            else
              let xvar <=> kind_fn x = word 3 \/ kind_fn x = word 4 in
              let yvar <=> kind_fn y = word 3 \/ kind_fn y = word 4 in
              if xvar \/ yvar then
                let bind_x_first = if xvar /\ yvar then eq_bind_first_spec kind_fn val_fn x y else xvar in
                let vt = if bind_x_first then x else y in
                let vv = if bind_x_first then y else x in
                let br = eq_bind_node_spec kind_fn val_fn ntrail captrail ts to bind_fn env_fn vt vv in
                let brc = FST br in
                let nt1 = FST (SND br) in
                let ts1 = FST (SND (SND br)) in
                let to1 = FST (SND (SND (SND br))) in
                let b1 = FST (SND (SND (SND (SND br)))) in
                let e1 = SND (SND (SND (SND (SND br)))) in
                if ival brc < &0 then
                  rbh brc nt1 ts1 to1 b1 e1 uf_fn tch_fn
                else
                  eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
                    uf cap_uf active_apps touched nnodes neq_pairs
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                    rest nt1 ts1 to1 b1 e1 gen pkey_fn pgen_fn seengen seen_fn fuel1 uf_fn tch_fn
              else if kind_fn x = kind_fn y /\ (kind_fn x = word 0 \/ kind_fn x = word 8) /\
                      val_fn x = val_fn y /\ nargs_fn x = nargs_fn y then
                let pr = eq_pairs_add_spec mask pkey_fn pgen_fn gen x y in
                let prc = FST pr in
                let pkey1 = FST (SND pr) in
                let pgen1 = SND (SND pr) in
                if ival prc < &0 then
                  rbh prc ntrail ts to bind_fn env_fn uf_fn tch_fn
                else if prc = word 0 then
                  eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
                    uf cap_uf active_apps touched nnodes neq_pairs
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                    rest ntrail ts to bind_fn env_fn gen pkey1 pgen1 seengen seen_fn fuel1 uf_fn tch_fn
                else if val (nargs_fn x) = 0 then
                  eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
                    uf cap_uf active_apps touched nnodes neq_pairs
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                    rest ntrail ts to bind_fn env_fn gen pkey1 pgen1 seengen seen_fn fuel1 uf_fn tch_fn
                else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn x) then
                  rbh (word 0xfffffffffffffffd) ntrail ts to bind_fn env_fn uf_fn tch_fn
                else
                  let ps' = eq_push_child_pairs_rec (val (nargs_fn x)) argv_fn (args_fn x) (args_fn y) 0 rest in
                  eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
                    uf cap_uf active_apps touched nnodes neq_pairs
                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                    ps' ntrail ts to bind_fn env_fn gen pkey1 pgen1 seengen seen_fn fuel1 uf_fn tch_fn
              else if ~(eqv = word 0) /\ ~(bubble_en = word 0) then
                eq_cc_close_halts cc_steps uf cap_uf active_apps touched nnodes neq_pairs df
                  kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn /\
                (let cc = eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df
                            kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn in
                 let crc = FST cc in
                 let uf1 = FST (SND cc) in
                 let tch1 = SND (SND cc) in
                 if ival crc < &0 then
                   rbh crc ntrail ts to bind_fn env_fn uf1 tch1
                 else if eq_cc_equiv_spec bubble_en uf cap_uf uf1 x y then
                   eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
                     uf cap_uf active_apps touched nnodes neq_pairs
                     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                     rest ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel1 uf1 tch1
                 else
                   rbh (word 0) ntrail ts to bind_fn env_fn uf1 tch1)
              else
                rbh (word 0) ntrail ts to bind_fn env_fn uf_fn tch_fn)`;;

let eq_unify_rational_spec = new_definition
 `eq_unify_rational_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
      ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b =
    if val capwork < 2 then
      (word 0xfffffffffffffffd:int64, ntrail, ts, to, bind_fn, env_fn, gen, pkey_fn, pgen_fn, seengen, seen_fn, fuel, uf_fn, tch_fn)
    else
      let g1 = eq_pairs_begin_gen gen in
      let pg1 = eq_pairs_begin_pgen gen mask pgen_fn in
      eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
        uf cap_uf active_apps touched nnodes neq_pairs
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn ntrail
        [(a, b)] ntrail ts to bind_fn env_fn g1 pkey_fn pg1 seengen seen_fn fuel uf_fn tch_fn`;;

let eq_unify_rational_halts = new_definition
 `eq_unify_rational_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
      ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b <=>
    (2 <= val capwork ==>
      eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
        uf cap_uf active_apps touched nnodes neq_pairs
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn ntrail
        [(a, b)] ntrail ts to bind_fn env_fn (eq_pairs_begin_gen gen) pkey_fn (eq_pairs_begin_pgen gen mask pgen_fn)
        seengen seen_fn fuel uf_fn tch_fn)`;;

(* Pure mathematical soundness: every non-admit exit of unify_rational leaves
   trail height, bindings, and local env restored to entry state. *)
let EQ_UNIFY_RATIONAL_LOOP_PRESERVES_WF_AND_ROLLBACK = prove
 (`!nargv nsteps cc_steps dfs_steps eqv rational_en bubble_en
    uf cap_uf active_apps touched nnodes neq_pairs
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
    ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn
    b0 e0.
     mark <= ntrail /\ ntrail <= captrail /\ nargv <= 2 EXP 32 /\
     eq_trail_wf capbind capenv nnodes ntrail ts to bind_fn env_fn /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 3
                ==> val (word_zx (val_fn u):int32) < val capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 4
                ==> val (word_zx (val_fn u):int32) < val capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     ALL (\(x,y). val x < val nnodes /\ val y < val nnodes) ps /\
     (!v. eq_undo_bind_spec ts to mark ntrail bind_fn v = b0 v) /\
     (!v. eq_undo_env_spec ts to mark ntrail env_fn v = e0 v) /\
     eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
       uf cap_uf active_apps touched nnodes neq_pairs
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
       ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn
     ==> let r = eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                   uf cap_uf active_apps touched nnodes neq_pairs
                   kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                   ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn in
         let rc = FST r in
         let nt' = FST (SND r) in
         let ts' = FST (SND (SND r)) in
         let to' = FST (SND (SND (SND r))) in
         let b' = FST (SND (SND (SND (SND r)))) in
         let e' = FST (SND (SND (SND (SND (SND r))))) in
         mark <= nt' /\ nt' <= captrail /\
         eq_trail_wf capbind capenv nnodes nt' ts' to' b' e' /\
         (!v. eq_undo_bind_spec ts' to' mark nt' b' v = b0 v) /\
         (!v. eq_undo_env_spec ts' to' mark nt' e' v = e0 v) /\
         (~(rc = word 1) ==> nt' = mark /\ (!v. b' v = b0 v) /\ (!v. e' v = e0 v))`,
  GEN_TAC THEN INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[eq_unify_rational_loop_halts];
    ALL_TAC
  ] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_unify_rational_loop_halts; eq_unify_rational_loop_spec; LET_DEF; LET_END_DEF; BETA_THM] THEN
  STRIP_TAC THEN
  let SIMP_HALTS_TAC =
    TRY (FIRST_X_ASSUM (fun h ->
      if not (is_forall (concl h)) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_unify_rational_loop_halts")) (concl h) &&
         not (is_comb (concl h) && fst (strip_comb (concl h)) = `eq_unify_rational_loop_halts`)
      then MP_TAC h THEN ASM_REWRITE_TAC[FST; SND] THEN TRY (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))
      else fail())) in
  let DISCHARGE_RB =
    REWRITE_TAC[eq_unify_rollback_spec; LET_DEF; LET_END_DEF; FST; SND] THEN
    REPEAT (COND_CASES_TAC THEN REWRITE_TAC[FST; SND]) THEN
    SUBGOAL_THEN `MIN ntrail mark = mark`
      (fun th -> REWRITE_TAC[th] THEN ASM_SIMP_TAC[LE_REFL; EQ_UNDO_BIND_EMPTY; EQ_UNDO_ENV_EMPTY; EQ_UNDO_SPEC_PRESERVES_WF]) THEN
    ASM_ARITH_TAC in
  let is_loop_ih h =
    is_forall (concl h) &&
    can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_unify_rational_loop_spec")) (concl h) in
  let IH_STEP =
    SIMP_HALTS_TAC THEN
    FIRST_X_ASSUM (fun ih ->
      if is_loop_ih ih then
        MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] ih) THEN ASM_REWRITE_TAC[]
      else fail()) in
  let IH_PUSH_STEP =
    SIMP_HALTS_TAC THEN
    FIRST_X_ASSUM (fun ih ->
      if is_loop_ih ih then
        MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] ih) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `val ((args_fn:int32->int32) x) + val ((nargs_fn:int32->int32) y) <= nargv /\
                      val (args_fn y) + val (nargs_fn y) <= nargv` STRIP_ASSUME_TAC THENL
        [FIRST_ASSUM (fun h ->
           if is_forall (concl h) && can (find_term ((=) `args_fn:int32->int32`)) (concl h) then
             FIRST_ASSUM (fun hc ->
               if is_conj (concl hc) && can (find_term ((=) `nargs_fn:int32->int32`)) (concl hc) then
                 let [h1; h2; _; h4] = CONJUNCTS hc in
                 CONJ_TAC THENL
                 [REWRITE_TAC[GSYM h4] THEN MATCH_MP_TAC h THEN ASM_REWRITE_TAC[];
                  MATCH_MP_TAC h THEN REWRITE_TAC[GSYM h1; h2] THEN ASM_REWRITE_TAC[]]
               else fail())
           else fail()); ALL_TAC] THEN
        SUBGOAL_THEN `!rem_n k qs. val ((args_fn:int32->int32) x) + k + rem_n <= nargv /\
                                   val (args_fn y) + k + rem_n <= nargv /\
                                   ALL (\(a:int32,b:int32). val a < val (nnodes:int32) /\ val b < val nnodes) qs
                                   ==> ALL (\(a:int32,b:int32). val a < val nnodes /\ val b < val nnodes)
                                         (eq_push_child_pairs_rec rem_n argv_fn (args_fn x) (args_fn y) k qs)`
          (fun h -> MATCH_MP_TAC h THEN ASM_REWRITE_TAC[ADD_CLAUSES]) THEN
        INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_push_child_pairs_rec] THENL [
          SIMP_TAC[];
          STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          REWRITE_TAC[ALL] THEN CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN
          SUBGOAL_THEN `val (word (val ((args_fn:int32->int32) x) + k):int32) = val (args_fn x) + k /\
                        val (word (val (args_fn y) + k):int32) = val (args_fn y) + k` STRIP_ASSUME_TAC THENL
          [CONJ_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
          REPEAT CONJ_TAC THENL
          [ASM_ARITH_TAC;
           ASM_ARITH_TAC;
           FIRST_ASSUM (fun h -> if is_forall (concl h) && can (find_term ((=) `argv_fn:int32->int32`)) (concl h)
                                 then MATCH_MP_TAC h THEN ASM_ARITH_TAC else fail());
           FIRST_ASSUM (fun h -> if is_forall (concl h) && can (find_term ((=) `argv_fn:int32->int32`)) (concl h)
                                 then MATCH_MP_TAC h THEN ASM_ARITH_TAC else fail());
           ASM_REWRITE_TAC[]]
        ]
      else fail()) in
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `p:int32#int32` (X_CHOOSE_THEN `rest:(int32#int32)list` SUBST_ALL_TAC))
    (ISPEC `ps:(int32#int32)list` list_CASES) THENL [
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL [
      COND_CASES_TAC THENL [
        REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[];
        DISCHARGE_RB
      ];
      REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[]
    ];
    X_CHOOSE_THEN `p1:int32` (X_CHOOSE_THEN `p2:int32` SUBST_ALL_TAC) (ISPEC `p:int32#int32` PAIR_SURJECTIVE) THEN
    RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV GEN_BETA_CONV) o REWRITE_RULE[ALL; FST; SND]) THEN
    REPEAT (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC o check (fun th -> is_conj (concl th) && can (find_term ((=) `p1:int32`)) (concl th)))) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    COND_CASES_TAC THENL [DISCHARGE_RB; ALL_TAC] THEN
    SIMP_HALTS_TAC THEN
    SUBGOAL_THEN
      `val (eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn (p1:int32)) < val (nnodes:int32) /\
       val (eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn (p2:int32)) < val (nnodes:int32)`
      STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN
     FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o
       check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th))) THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `x:int32 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn (p1:int32)` THEN
    ABBREV_TAC `y:int32 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn (p2:int32)` THEN
    COND_CASES_TAC THENL [IH_STEP; ALL_TAC] THEN SIMP_HALTS_TAC THEN
    COND_CASES_TAC THENL [IH_STEP; ALL_TAC] THEN SIMP_HALTS_TAC THEN
    COND_CASES_TAC THENL [DISCHARGE_RB; ALL_TAC] THEN SIMP_HALTS_TAC THEN
    COND_CASES_TAC THENL [
      (* Variable binding branch *)
      SIMP_HALTS_TAC THEN
      ABBREV_TAC `vt:int32 = if (if (kind_fn (x:int32) = word 3 \/ kind_fn x = word 4) /\ (kind_fn (y:int32) = word 3 \/ kind_fn y = word 4)
                                 then eq_bind_first_spec kind_fn val_fn x y else kind_fn x = word 3 \/ kind_fn x = word 4)
                             then x else y` THEN
      ABBREV_TAC `vv:int32 = if (if (kind_fn (x:int32) = word 3 \/ kind_fn x = word 4) /\ (kind_fn (y:int32) = word 3 \/ kind_fn y = word 4)
                                 then eq_bind_first_spec kind_fn val_fn x y else kind_fn x = word 3 \/ kind_fn x = word 4)
                             then y else x` THEN
      SUBGOAL_THEN `val (vt:int32) < val (nnodes:int32) /\ val (vv:int32) < val (nnodes:int32) /\
                    ((kind_fn:int32->byte) vt = word 3 \/ kind_fn vt = word 4)` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
      [MAP_EVERY UNABBREV_TAC ["vt"; "vv"] THEN
       FIRST_ASSUM (fun h ->
         if is_disj (concl h) && can (find_term ((=) `word 3:byte`)) (concl h)
         then DISJ_CASES_TAC h else fail()) THENL
       [ASM_CASES_TAC `(kind_fn:int32->byte) (y:int32) = word 3 \/ kind_fn y = word 4`;
        ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = word 3 \/ kind_fn x = word 4`] THEN
       ASM_REWRITE_TAC[] THEN
       ASM_CASES_TAC `eq_bind_first_spec kind_fn val_fn (x:int32) (y:int32)` THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`; `nnodes:int32`; `capbind:int32`; `capenv:int32`;
                     `ntrail:num`; `captrail:num`; `ts:num->int32`; `to:num->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
                     `vt:int32`; `vv:int32`] EQ_BIND_NODE_WF_EXACT) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      ABBREV_TAC `br:int64#num#(num->int32)#(num->int32)#(num->int32)#(num->int32) =
                  eq_bind_node_spec kind_fn val_fn ntrail captrail ts to bind_fn env_fn vt vv` THEN
      SUBGOAL_THEN `FST (SND (br:int64#num#(num->int32)#(num->int32)#(num->int32)#(num->int32))) <= captrail` ASSUME_TAC THENL
      [FIRST_X_ASSUM (fun h -> if is_disj (concl h) && can (find_term ((=) `captrail:num`)) (concl h)
                               then DISJ_CASES_TAC h THEN ASM_ARITH_TAC else fail()); ALL_TAC] THEN
      SUBGOAL_THEN
        `(!v. eq_undo_bind_spec (FST (SND (SND (br:int64#num#(num->int32)#(num->int32)#(num->int32)#(num->int32)))))
                (FST (SND (SND (SND br)))) mark (FST (SND br))
                (FST (SND (SND (SND (SND br))))) v = b0 v) /\
         (!v. eq_undo_env_spec (FST (SND (SND br))) (FST (SND (SND (SND br)))) mark (FST (SND br))
                (SND (SND (SND (SND (SND br))))) v = e0 v)`
        STRIP_ASSUME_TAC THENL
      [UNABBREV_TAC "br" THEN REWRITE_TAC[eq_bind_node_spec; LET_DEF; LET_END_DEF] THEN
       COND_CASES_TAC THENL [ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
       SUBGOAL_THEN `?k. ntrail = mark + k` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
       [EXISTS_TAC `ntrail - mark` THEN ASM_ARITH_TAC; ALL_TAC] THEN
       REWRITE_TAC[ARITH_RULE `SUC (mark + k) = mark + SUC k`] THEN
       ABBREV_TAC `idx:int32 = word_zx (val_fn (vt:int32):int64)` THEN
       SUBGOAL_THEN `val (idx:int32) < 2 EXP 31 /\ word (val (idx:int32)):int32 = idx` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
        [SUBGOAL_THEN `~bit 31 (idx:int32)` MP_TAC THENL
         [UNABBREV_TAC "idx" THEN
          DISJ_CASES_TAC (ASSUME `(kind_fn:int32->byte) (vt:int32) = word 3 \/ kind_fn vt = word 4`) THEN
          FIRST_ASSUM (fun h -> if is_forall (concl h) && can (find_term ((=) `val_fn:int32->int64`)) (concl h)
                                then MP_TAC (SPEC `vt:int32` h) THEN ASM_SIMP_TAC[] THEN NO_TAC else fail()); ALL_TAC] THEN
         REWRITE_TAC[BIT_VAL] THEN MP_TAC (ISPEC `idx:int32` VAL_BOUND) THEN
         MP_TAC (SPECL [`val (idx:int32)`; `2 EXP 31`] DIVISION) THEN
         REWRITE_TAC[DIMINDEX_32; ARITH_RULE `~(2 EXP 31 = 0)`] THEN
         STRIP_TAC THEN DISCH_TAC THEN
         SUBGOAL_THEN `val (idx:int32) DIV 2 EXP 31 = 0 \/ val idx DIV 2 EXP 31 = 1`
           DISJ_CASES_TAC THENL
         [ASM_ARITH_TAC;
          DISCH_TAC THEN ASM_ARITH_TAC;
          ASM_REWRITE_TAC[ARITH_RULE `ODD 1`]];
         REWRITE_TAC[WORD_VAL]]; ALL_TAC] THEN
       COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THENL [
         MP_TAC (SPECL [`ts:num->int32`; `to:num->int32`; `mark:num`; `k:num`; `bind_fn:num->int32`; `env_fn:num->int32`;
                        `val (idx:int32)`; `vv:int32`] EQ_UNDO_CANCEL_FRAME) THEN
         ASM_REWRITE_TAC[LET_DEF; LET_END_DEF];
         MP_TAC (SPECL [`ts:num->int32`; `to:num->int32`; `mark:num`; `k:num`; `bind_fn:num->int32`; `env_fn:num->int32`;
                        `val (idx:int32)`; `vv:int32`] EQ_UNDO_CANCEL_LOCAL) THEN
         ASM_REWRITE_TAC[LET_DEF; LET_END_DEF]
       ]; ALL_TAC] THEN
      COND_CASES_TAC THENL [
        SUBGOAL_THEN `MIN (FST (SND (br:int64#num#(num->int32)#(num->int32)#(num->int32)#(num->int32)))) mark = mark`
          ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[eq_unify_rollback_spec; LET_DEF; LET_END_DEF; FST; SND] THEN
        REPEAT (COND_CASES_TAC THEN REWRITE_TAC[FST; SND]) THEN
        ASM_SIMP_TAC[LE_REFL; EQ_UNDO_BIND_EMPTY; EQ_UNDO_ENV_EMPTY] THEN
        (CONJ_TAC THENL
         [ASM_ARITH_TAC;
          MATCH_MP_TAC EQ_UNDO_SPEC_PRESERVES_WF THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);
        SIMP_HALTS_TAC THEN
        FIRST_X_ASSUM (fun ih ->
          if is_loop_ih ih then
            MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] ih) THEN ASM_REWRITE_TAC[]
          else fail()) THEN
        REPEAT CONJ_TAC THEN ASM_ARITH_TAC
      ];
      (* Non-variable branches: rigid-rigid, CC, fail *)
      SIMP_HALTS_TAC THEN
      COND_CASES_TAC THENL [
        SIMP_HALTS_TAC THEN
        COND_CASES_TAC THENL [DISCHARGE_RB; ALL_TAC] THEN SIMP_HALTS_TAC THEN
        COND_CASES_TAC THENL [IH_STEP; ALL_TAC] THEN SIMP_HALTS_TAC THEN
        COND_CASES_TAC THENL [IH_STEP; ALL_TAC] THEN SIMP_HALTS_TAC THEN
        COND_CASES_TAC THENL [DISCHARGE_RB; IH_PUSH_STEP];
        SIMP_HALTS_TAC THEN
        COND_CASES_TAC THENL [
          SIMP_HALTS_TAC THEN
          COND_CASES_TAC THENL [DISCHARGE_RB; ALL_TAC] THEN SIMP_HALTS_TAC THEN
          COND_CASES_TAC THENL [IH_STEP; DISCHARGE_RB];
          DISCHARGE_RB
        ]
      ]
    ]
  ]);;

let EQ_UNIFY_RATIONAL_SOUND_ROLLBACK = prove
 (`!nsteps cc_steps dfs_steps eqv rational_en bubble_en
    uf cap_uf active_apps touched nnodes neq_pairs
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
    ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b.
     ntrail <= captrail /\
     val a < val nnodes /\ val b < val nnodes /\
     eq_trail_wf capbind capenv nnodes ntrail ts to bind_fn env_fn /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 3
                ==> val (word_zx (val_fn u):int32) < val capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 4
                ==> val (word_zx (val_fn u):int32) < val capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= 2 EXP 32) /\
     (!j:int32. val (argv_fn j) < val nnodes) /\
     eq_unify_rational_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
       uf cap_uf active_apps touched nnodes neq_pairs
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
       ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b
     ==> let r = eq_unify_rational_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                   uf cap_uf active_apps touched nnodes neq_pairs
                   kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
                   ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b in
         let rc = FST r in
         let nt' = FST (SND r) in
         let ts' = FST (SND (SND r)) in
         let to' = FST (SND (SND (SND r))) in
         let b' = FST (SND (SND (SND (SND r)))) in
         let e' = FST (SND (SND (SND (SND (SND r))))) in
         ntrail <= nt' /\ nt' <= captrail /\
         eq_trail_wf capbind capenv nnodes nt' ts' to' b' e' /\
         (!v. eq_undo_bind_spec ts' to' ntrail nt' b' v = bind_fn v) /\
         (!v. eq_undo_env_spec ts' to' ntrail nt' e' v = env_fn v) /\
         (~(rc = word 1) ==> nt' = ntrail /\ (!v. b' v = bind_fn v) /\ (!v. e' v = env_fn v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_unify_rational_spec; eq_unify_rational_halts; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_CASES_TAC `val (capwork:int64) < 2` THENL [
    ASM_SIMP_TAC[FST; SND; LE_REFL; EQ_UNDO_BIND_EMPTY; EQ_UNDO_ENV_EMPTY];
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] (SPEC `2 EXP 32` EQ_UNIFY_RATIONAL_LOOP_PRESERVES_WF_AND_ROLLBACK)) THEN
    REWRITE_TAC[ALL] THEN CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_SIMP_TAC[LE_REFL; EQ_UNDO_BIND_EMPTY; EQ_UNDO_ENV_EMPTY; ARITH_RULE `~(x < 2) ==> 2 <= x`]
  ]);;


let EQ_CC_CLOSE_NOT_OK = prove
 (`!fp_steps uf cap_uf active_apps touched nnodes neq_pairs df
    kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn.
     ~(~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
     ==> eq_cc_close_spec fp_steps uf cap_uf active_apps touched nnodes neq_pairs df
           kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn =
         (word 0xffffffffffffffee:int64, uf_fn, tch_fn)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_cc_close_spec] THEN
  SUBGOAL_THEN `uf:int64 = word 0 \/ val (cap_uf:int64) < val (nnodes:int32) \/ active_apps:int64 = word 0 \/ touched:int64 = word 0`
    (fun h -> REWRITE_TAC[h]) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[DE_MORGAN_THM; NOT_LE]);;

let EQ_UNIFY_ROLLBACK_NOT_CC_OK = prove
 (`!cc_steps eqv bubble_en uf cap_uf active_apps touched nnodes neq_pairs
    kind_fn val_fn nargs_fn args_fn argv_fn bind_p env_p capbind capenv
    eqp_l eqp_r act_fn mark ntrail ts to bind_fn env_fn uf_fn tch_fn rc.
     ~(~(eqv = word 0) /\ ~(bubble_en = word 0) /\ ~(uf = word 0) /\
       val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
     ==> let r = eq_unify_rollback_spec cc_steps eqv bubble_en uf cap_uf active_apps touched
                   nnodes neq_pairs kind_fn val_fn nargs_fn args_fn argv_fn
                   bind_p env_p capbind capenv eqp_l eqp_r act_fn
                   mark ntrail ts to bind_fn env_fn uf_fn tch_fn rc in
         FST (SND (SND (SND (SND r)))) = uf_fn /\
         SND (SND (SND (SND (SND r)))) = tch_fn`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_unify_rollback_spec; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN `~(~(uf:int64 = word 0) /\ val (nnodes:int32) <= val (cap_uf:int64) /\ ~(active_apps:int64 = word 0) /\ ~(touched:int64 = word 0))`
    (fun h -> SIMP_TAC[MATCH_MP EQ_CC_CLOSE_NOT_OK h; FST; SND]) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN ITAUT_TAC);;

let EQ_UNIFY_RATIONAL_LOOP_NOT_CC_OK = prove
 (`!nsteps cc_steps dfs_steps eqv rational_en bubble_en
    uf cap_uf active_apps touched nnodes neq_pairs
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
    ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn.
     ~(~(eqv = word 0) /\ ~(bubble_en = word 0) /\ ~(uf = word 0) /\
       val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
     ==> let r = eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                   uf cap_uf active_apps touched nnodes neq_pairs
                   kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                   ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn in
         FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND r)))))))))))) = uf_fn /\
         SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND r)))))))))))) = tch_fn`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[eq_unify_rational_loop_spec; LET_DEF; LET_END_DEF; BETA_THM; FST; SND] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `p:int32#int32` (X_CHOOSE_THEN `rest:(int32#int32)list` SUBST_ALL_TAC))
    (ISPEC `ps:(int32#int32)list` list_CASES) THEN
  REWRITE_TAC[FST; SND] THEN
  (ASM_CASES_TAC `~(uf:int64 = word 0) /\ val (nnodes:int32) <= val (cap_uf:int64) /\ ~(active_apps:int64 = word 0) /\ ~(touched:int64 = word 0)` THENL [
    SUBGOAL_THEN `~(~(eqv:int64 = word 0) /\ ~(bubble_en:int32 = word 0))` (fun h -> REWRITE_TAC[h]) THENL
    [REPEAT (POP_ASSUM MP_TAC) THEN ITAUT_TAC; ALL_TAC];
    POP_ASSUM (fun h -> REWRITE_TAC[MATCH_MP EQ_CC_CLOSE_NOT_OK h; FST; SND])
  ]) THEN
  REPEAT (COND_CASES_TAC THEN REWRITE_TAC[FST; SND]) THEN
  TRY (MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] EQ_UNIFY_ROLLBACK_NOT_CC_OK) THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  FIRST_ASSUM (fun ih -> MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] ih) THEN ASM_REWRITE_TAC[]));;

let EQ_UNIFY_RATIONAL_NOT_CC_OK = prove
 (`!nsteps cc_steps dfs_steps eqv rational_en bubble_en
    uf cap_uf active_apps touched nnodes neq_pairs
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
    ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b.
     ~(~(eqv = word 0) /\ ~(bubble_en = word 0) /\ ~(uf = word 0) /\
       val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
     ==> let r = eq_unify_rational_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                   uf cap_uf active_apps touched nnodes neq_pairs
                   kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
                   ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b in
         FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND r)))))))))))) = uf_fn /\
         SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND r)))))))))))) = tch_fn`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_unify_rational_spec; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN
  MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] EQ_UNIFY_RATIONAL_LOOP_NOT_CC_OK) THEN
  ASM_REWRITE_TAC[]);;

(* Write frame and nonoverlapping bundle for tcalc_x86_eq_unify_rational. *)
let eq_unify_write_frame = new_definition
 `eq_unify_write_frame (stackpointer:int64) (vm:int64)
                       (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                       (work:int64) (pairs:int64) (uf:int64) (active_apps:int64) (touched:int64)
                       (nnodes:int32) (capbind:int32) (capenv:int32) (captrail:num)
                       (capwork:int64) (mask:int64) (cap_uf:int64) (cc_ok:bool) =
    (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11;
                RBX; RBP; R12; R13; R14; R15] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 224), 224);
                memory :> bytes (bind_p, 4 * val capbind);
                memory :> bytes (env_p, 4 * val capenv);
                memory :> bytes (trail_p, 8 * captrail);
                memory :> bytes (seen, 4 * val (nnodes:int32));
                memory :> bytes (work, 4 * val (capwork:int64));
                memory :> bytes (pairs, 16 * (val (mask:int64) + 1));
                memory :> bytes (uf, if cc_ok then 4 * val (cap_uf:int64) else 0);
                memory :> bytes (active_apps, if cc_ok then 4 * val (cap_uf:int64) else 0);
                memory :> bytes (touched, if cc_ok then 4 * val (cap_uf:int64) else 0)] ,,
     MAYCHANGE [memory :> bytes64 (word_add vm (word 112));
                memory :> bytes64 (word_add vm (word 144))] ,,
     MAYCHANGE [memory :> bytes32 (word_add vm (word 168));
                memory :> bytes32 (word_add vm (word 172))] ,,
     MAYCHANGE [events])`;;

let eq_unify_nonoverlap = new_definition
 `eq_unify_nonoverlap (pc:num) (vm:int64) (eqv:int64) (nodes:int64) (argv:int64)
                      (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                      (work:int64) (pairs:int64) (eq_pairs:int64)
                      (uf:int64) (active_apps:int64) (touched:int64)
                      (nnodes:int32) (nargv:num) (capbind:int32) (capenv:int32) (captrail:num)
                      (capwork:int64) (mask:int64) (neq_pairs:int64) (cap_uf:int64)
                      (stackpointer:int64) <=>
    let code_r = (word pc, 5475) in
    let sp_r = (word_sub stackpointer (word 224), 232) in
    let vm_r = (vm, 232) in
    let eqv_r = (eqv, 96) in
    let nodes_r = (nodes, 40 * val (nnodes:int32)) in
    let argv_r = (argv, 4 * nargv) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let trail_r = (trail_p, 8 * captrail) in
    let seen_r = (seen, 4 * val (nnodes:int32)) in
    let work_r = (work, 4 * val (capwork:int64)) in
    let pairs_r = (pairs, 16 * (val (mask:int64) + 1)) in
    let eqp_r = (eq_pairs, 8 * val (neq_pairs:int64)) in
    let uf_r = (uf, 4 * val (cap_uf:int64)) in
    let act_r = (active_apps, 4 * val (cap_uf:int64)) in
    let tch_r = (touched, 4 * val (cap_uf:int64)) in
    eq_acyclic_nonoverlap pc vm nodes argv bind_p env_p trail_p work seen
      nnodes nargv capbind capenv captrail capwork (word_sub stackpointer (word 80)) /\
    nonoverlapping code_r sp_r /\ nonoverlapping code_r vm_r /\
    nonoverlapping code_r bind_r /\ nonoverlapping code_r env_r /\
    nonoverlapping code_r trail_r /\ nonoverlapping code_r seen_r /\
    nonoverlapping code_r work_r /\ nonoverlapping code_r pairs_r /\
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r nodes_r /\ nonoverlapping sp_r argv_r /\
    nonoverlapping sp_r bind_r /\ nonoverlapping sp_r env_r /\ nonoverlapping sp_r trail_r /\
    nonoverlapping sp_r seen_r /\ nonoverlapping sp_r work_r /\ nonoverlapping sp_r pairs_r /\
    nonoverlapping vm_r nodes_r /\ nonoverlapping vm_r argv_r /\
    nonoverlapping vm_r bind_r /\ nonoverlapping vm_r env_r /\ nonoverlapping vm_r trail_r /\
    nonoverlapping vm_r seen_r /\ nonoverlapping vm_r work_r /\ nonoverlapping vm_r pairs_r /\
    nonoverlapping nodes_r bind_r /\ nonoverlapping nodes_r env_r /\ nonoverlapping nodes_r trail_r /\
    nonoverlapping nodes_r seen_r /\ nonoverlapping nodes_r work_r /\ nonoverlapping nodes_r pairs_r /\
    nonoverlapping argv_r bind_r /\ nonoverlapping argv_r env_r /\ nonoverlapping argv_r trail_r /\
    nonoverlapping argv_r seen_r /\ nonoverlapping argv_r work_r /\ nonoverlapping argv_r pairs_r /\
    nonoverlapping bind_r env_r /\ nonoverlapping bind_r trail_r /\ nonoverlapping bind_r seen_r /\
    nonoverlapping bind_r work_r /\ nonoverlapping bind_r pairs_r /\
    nonoverlapping env_r trail_r /\ nonoverlapping env_r seen_r /\
    nonoverlapping env_r work_r /\ nonoverlapping env_r pairs_r /\
    nonoverlapping trail_r seen_r /\ nonoverlapping trail_r work_r /\ nonoverlapping trail_r pairs_r /\
    nonoverlapping seen_r work_r /\ nonoverlapping seen_r pairs_r /\
    nonoverlapping work_r pairs_r /\
    (~(eqv = word 0) ==>
       eq_cc_nonoverlap pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
         nnodes nargv capbind capenv neq_pairs cap_uf (word_sub stackpointer (word 80)) /\
       nonoverlapping sp_r eqv_r /\ nonoverlapping vm_r eqv_r /\
       nonoverlapping bind_r eqv_r /\ nonoverlapping env_r eqv_r /\ nonoverlapping trail_r eqv_r /\
       nonoverlapping seen_r eqv_r /\ nonoverlapping work_r eqv_r /\ nonoverlapping pairs_r eqv_r /\
       nonoverlapping sp_r eqp_r /\ nonoverlapping vm_r eqp_r /\
       nonoverlapping bind_r eqp_r /\ nonoverlapping env_r eqp_r /\ nonoverlapping trail_r eqp_r /\
       nonoverlapping seen_r eqp_r /\ nonoverlapping work_r eqp_r /\ nonoverlapping pairs_r eqp_r /\
       nonoverlapping sp_r uf_r /\ nonoverlapping vm_r uf_r /\
       nonoverlapping bind_r uf_r /\ nonoverlapping env_r uf_r /\ nonoverlapping trail_r uf_r /\
       nonoverlapping seen_r uf_r /\ nonoverlapping work_r uf_r /\ nonoverlapping pairs_r uf_r /\
       (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0) ==>
          nonoverlapping code_r uf_r /\ nonoverlapping code_r act_r /\ nonoverlapping code_r tch_r /\
          nonoverlapping sp_r act_r /\ nonoverlapping sp_r tch_r /\
          nonoverlapping vm_r act_r /\ nonoverlapping vm_r tch_r /\
          nonoverlapping trail_r act_r /\ nonoverlapping trail_r tch_r /\
          nonoverlapping seen_r act_r /\ nonoverlapping seen_r tch_r /\
          nonoverlapping work_r act_r /\ nonoverlapping work_r tch_r /\
          nonoverlapping pairs_r act_r /\ nonoverlapping pairs_r tch_r))`;;

(* Deterministically unpack guarded nonoverlap implications whose antecedents
   already hold in asl, and discharge pure nonoverlap/membership subgoals
   before falling back to FAST_ASM_MESON_TAC. *)
let eq_extra_nov_names : string list ref = ref [];;
let eq_extra_nov_defs : thm list ref = ref [];;

let UNIFY_UNPACK_NONOVERLAP_TAC : tactic =
  let packed_nov_names =
    ["eq_cc_nonoverlap"; "eq_unify_nonoverlap";
     "eq_sep_nonoverlap"; "eq_acyclic_nonoverlap"] in
  let has_halts_suffix n =
    let l = String.length n in l >= 6 && String.sub n (l - 6) 6 = "_halts" in
  let is_nov_name n =
    n = "nonoverlapping" || mem n packed_nov_names || mem n !eq_extra_nov_names ||
    has_halts_suffix n in
  let has_nov_const tm =
    can (find_term (fun t -> is_const t && is_nov_name (fst (dest_const t)))) tm in
  let is_packed_nov tm =
    let h = fst (strip_comb tm) in
    is_const h && (mem (fst (dest_const h)) packed_nov_names ||
                   mem (fst (dest_const h)) !eq_extra_nov_names) in
  let base_nov_defs =
    [eq_cc_nonoverlap; eq_unify_nonoverlap;
     eq_sep_nonoverlap; eq_acyclic_nonoverlap; LET_DEF; LET_END_DEF] in
  let rec prove_conj asl_map tm =
    try List.assoc tm asl_map
    with Not_found ->
      if is_conj tm then
        let a, b = dest_conj tm in
        CONJ (prove_conj asl_map a) (prove_conj asl_map b)
      else raise Not_found in
  let rec uniq_fresh asl_map seen acc = function
    | [] -> List.rev acc
    | th :: rest ->
        let c = concl th in
        if List.mem_assoc c asl_map || List.mem c seen then
          uniq_fresh asl_map seen acc rest
        else
          uniq_fresh asl_map (c :: seen) (th :: acc) rest in
  let step (asl, w as gl) =
    let nov_defs = !eq_extra_nov_defs @ base_nov_defs in
    let asl_map = map (fun (_, th) -> concl th, th) asl in
    let rec find_fireable = function
      | [] -> None
      | (_, th) :: rest ->
          let c = concl th in
          if is_conj c && has_nov_const c then
            let fresh = uniq_fresh asl_map [] [] (CONJUNCTS th) in
            if fresh = [] then find_fireable rest else Some fresh
          else if is_packed_nov c then
            let one_step =
              if !eq_extra_nov_defs <> [] then
                CONJUNCTS (REWRITE_RULE (!eq_extra_nov_defs @ [LET_DEF; LET_END_DEF]) th)
              else [] in
            let unfolded = CONJUNCTS (REWRITE_RULE nov_defs th) in
            let fresh = uniq_fresh asl_map [] [] (one_step @ unfolded) in
            if fresh = [] then find_fireable rest else Some fresh
          else if is_imp c && has_nov_const (rand c) then
            (try
               let ant_th = prove_conj asl_map (lhand c) in
               let con_th = MP th ant_th in
               let folded = CONJUNCTS con_th in
               let unfolded = CONJUNCTS (REWRITE_RULE nov_defs con_th) in
               let fresh = uniq_fresh asl_map [] [] (folded @ unfolded) in
               if fresh = [] then find_fireable rest else Some fresh
             with Not_found | Failure _ -> find_fireable rest)
          else find_fireable rest in
    match find_fireable asl with
    | None -> failwith "no_fireable"
    | Some fresh -> MAP_EVERY ASSUME_TAC fresh gl in
  REPEAT step;;

let SIMP_HALTS_ASSUM_TAC : tactic =
  let has_halts_suffix n =
    let l = String.length n in l >= 6 && String.sub n (l - 6) 6 = "_halts" in
  let is_halts_term tm =
    can (find_term (fun t -> is_const t && has_halts_suffix (fst (dest_const t)))) tm in
  let flip_vars =
    ["fuel1"; "x"; "y"; "vt"; "vv"; "bind_x_first"; "xvar"; "yvar"; "ps'";
     "a0"; "b0"; "df"; "df1"; "df_u"; "ac"; "arc"; "br"; "brc";
     "nt1"; "ts1"; "to1"; "b1"; "e1"; "pr"; "prc"; "pkey1"; "pgen1";
     "cc1"; "crc"; "uf1"; "tch1"; "ur"; "urc"; "cc_pre"; "prc_cc"; "uf2"; "tc2"] in
  let is_skip_rw c =
    eq_term_has_x86state c || is_halts_term c || is_forall c || is_exists c ||
    can (find_term (fun t -> is_const t &&
      let n = fst (dest_const t) in
      n = "nonoverlapping" ||
      (let l = String.length n in l >= 11 && String.sub n (l - 11) 11 = "_nonoverlap") ||
      mem n ["bytes_loaded"; "ensures"; "eventually"; "MAYCHANGE"; "ASSIGNS"; "maychange"; "eq_trail_wf"])) c in
  fun (asl, _ as gl) ->
    let halts_ths = mapfilter (fun (_, th) ->
      if is_halts_term (concl th) && not (eq_term_has_x86state (concl th)) then th else fail()) asl in
    if halts_ths = [] then ALL_TAC gl
    else
      let rws = mapfilter (fun (_, th) ->
        let c = concl th in
        if is_skip_rw c then fail()
        else if is_eq c && is_var (lhs c) && not (is_var (rhs c)) && not (is_const (rhs c)) &&
                not (free_in (lhs c) (rhs c)) && mem (fst (dest_var (lhs c))) flip_vars
        then SYM th
        else th) asl in
      let existing = map (fun (_, th) -> concl th) asl in
      let fresh = itlist (fun th acc ->
        let th' = REWRITE_RULE (FST :: SND :: BETA_THM :: LET_DEF :: LET_END_DEF :: rws) th in
        let cs = filter (fun h ->
          let ch = concl h in
          not (ch = `T`) && not (mem ch existing) && not (exists (fun x -> concl x = ch) acc)) (CONJUNCTS th') in
        cs @ acc) halts_ths [] in
      if fresh = [] then ALL_TAC gl
      else MAP_EVERY ASSUME_TAC fresh gl;;

let eq_unify_orig_ASM_MESON_TAC = ASM_MESON_TAC;;
let eq_unify_orig_NONOVERLAPPING_TAC = NONOVERLAPPING_TAC;;
let eq_unify_orig_PRESERVE_READ_BY_MAYCHANGE_TAC = PRESERVE_READ_BY_MAYCHANGE_TAC;;

let ASM_MESON_TAC =
  let raw = ASM_MESON_TAC in
  let raw_nov = NONOVERLAPPING_TAC in
  let nov_const = `nonoverlapping:(int64#num)->(int64#num)->bool` in
  let has_halts_suffix n =
    let l = String.length n in l >= 6 && String.sub n (l - 6) 6 = "_halts" in
  let goal_wants_halts (_, w) =
    can (find_term (fun t -> is_const t && has_halts_suffix (fst (dest_const t)))) w in
  let abbrev_match_tac (asl, w as gl) =
    let abbrevs = mapfilter (fun (_, th) ->
      let c = concl th in
      if is_eq c && is_var (rhs c) && not (is_var (lhs c)) && not (is_const (lhs c)) &&
         not (free_in (rhs c) (lhs c)) then th else fail()) asl in
    if abbrevs = [] then failwith "no_abbrevs"
    else
      (PURE_REWRITE_TAC abbrevs THEN
       FIRST_ASSUM (fun th -> ACCEPT_TAC (PURE_REWRITE_RULE abbrevs th))) gl in
  let solve_nov_atom (asl, w as gl) =
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     abbrev_match_tac ORELSE
     (fun g ->
        if is_comb w && fst (strip_comb w) = nov_const then
          let (_, gls, _) as res = raw_nov g in
          if gls = [] then res else failwith "not_solved"
        else failwith "not_nov")) gl in
  fun ths gl ->
    let prep =
      if goal_wants_halts gl then SIMP_HALTS_ASSUM_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC
      else UNIFY_UNPACK_NONOVERLAP_TAC in
    let fast_neg_tac =
      FIRST_ASSUM (fun th ->
        let c = concl th in
        if is_neg c && not (eq_term_has_x86state c) then
          MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC
        else fail()) in
    (prep THEN
     ((REPEAT (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
       (if goal_wants_halts gl then SIMP_HALTS_ASSUM_TAC else ALL_TAC) THEN
       UNIFY_UNPACK_NONOVERLAP_TAC THEN
       REPEAT CONJ_TAC THEN solve_nov_atom) ORELSE
      fast_neg_tac ORELSE
      (REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) ORELSE
      raw ths)) gl;;

let NONOVERLAPPING_TAC =
  let raw = NONOVERLAPPING_TAC in
  let nov_const = `nonoverlapping:(int64#num)->(int64#num)->bool` in
  fun (_, w as gl) ->
    try raw gl
    with Failure msg ->
      if is_comb w && fst (strip_comb w) = nov_const then
        (UNIFY_UNPACK_NONOVERLAP_TAC THEN raw) gl
      else failwith msg;;

let PRESERVE_READ_BY_MAYCHANGE_TAC =
  let raw = PRESERVE_READ_BY_MAYCHANGE_TAC in
  fun (_, w as gl) ->
    try raw gl
    with Failure msg ->
      if is_eq w && can (find_term (fun t -> is_const t && fst (dest_const t) = "read")) (lhs w) then
        (UNIFY_UNPACK_NONOVERLAP_TAC THEN raw) gl
      else failwith msg;;

let FINISH_MEM_EQ_PC_TAC pc_var : tactic =
  NORM_STACK_ASSUMS_TAC THEN
  TRY (FIRST_ASSUM (fun h_nt ->
    if concl h_nt = `nt_u:num = ntrail` then
      RULE_ASSUM_TAC (fun th -> if can (find_term ((=) `eq_trail_mem`)) (concl th) then REWRITE_RULE[h_nt] th else th)
    else fail())) THEN
  ASM_REWRITE_TAC[WORD_ZX_8_32_64; WORD_ZX_32_64_32; WORD_ZX_8_64_32;
                  WORD_ZX_8_64_8; WORD_SUBWORD_ZX32; WORD_SUBWORD_ZX8] THEN
  REPEAT CONJ_TAC THEN
  TRY (EXPAND_TAC pc_var THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
  TRY (REPEAT STRIP_TAC THEN
       TRY (FIRST_ASSUM (fun th ->
         if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th)
         then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`))
         else fail())) THEN
       ASM_SIMP_TAC[] THEN NO_TAC) THEN
  ASM_MESON_TAC[];;

let EQ_MEM_CONG_THMS = prove
 (`!s1 s0. read memory s1 = read memory s0 ==>
     (!a l. bytes_loaded s0 a l <=> bytes_loaded s1 a l) /\
     (!vm nds av nn na kf ff nf af vf avf.
        eq_dag_ro_mem vm nds av nn na kf ff nf af vf avf s0 <=>
        eq_dag_ro_mem vm nds av nn na kf ff nf af vf avf s1) /\
     (!vm bp ep cb ce bf ef.
        eq_bind_env_mem vm bp ep cb ce bf ef s0 <=>
        eq_bind_env_mem vm bp ep cb ce bf ef s1) /\
     (!vm tp nt ct ts to_.
        eq_trail_mem vm tp nt ct ts to_ s0 <=>
        eq_trail_mem vm tp nt ct ts to_ s1) /\
     (!w ps. eq_work_pairs_mem w ps s0 <=> eq_work_pairs_mem w ps s1) /\
     (!p m pk pg. eq_pairs_mem p m pk pg s0 <=> eq_pairs_mem p m pk pg s1) /\
     (!sn nn sf. eq_seen_mem sn nn sf s0 <=> eq_seen_mem sn nn sf s1) /\
     (!eqv uf c ep nep aa t.
        eq_cc_view_mem eqv uf c ep nep aa t s0 <=>
        eq_cc_view_mem eqv uf c ep nep aa t s1) /\
     (!ep nep l r. eq_pairs_ro_mem ep nep l r s0 <=> eq_pairs_ro_mem ep nep l r s1) /\
     (!ds nds l r lv. eq_ds_ro_mem ds nds l r lv s0 <=> eq_ds_ro_mem ds nds l r lv s1) /\
     (!tl ntl l r. eq_told_ro_mem tl ntl l r s0 <=> eq_told_ro_mem tl ntl l r s1) /\
     (!uf c f. eq_uf_mem uf c f s0 <=> eq_uf_mem uf c f s1) /\
     (!t c f. eq_touched_mem t c f s0 <=> eq_touched_mem t c f s1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_trail_mem;
              eq_work_pairs_mem; eq_pairs_mem; eq_seen_mem; eq_cc_view_mem;
              eq_pairs_ro_mem; eq_ds_ro_mem; eq_told_ro_mem; eq_uf_mem;
              eq_touched_mem; READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[]);;

let FORWARD_MEM_EQ_TAC s_tm : tactic =
  let mem_pred_names =
    ["memory"; "bytes_loaded"; "eq_dag_ro_mem"; "eq_bind_env_mem"; "eq_trail_mem";
     "eq_work_pairs_mem"; "eq_pairs_mem"; "eq_seen_mem"; "eq_cc_view_mem";
     "eq_pairs_ro_mem"; "eq_ds_ro_mem"; "eq_told_ro_mem"; "eq_uf_mem";
     "eq_touched_mem"] in
  SUBGOAL_THEN (mk_eq (mk_comb (`read memory`, s_tm), `read memory s0`))
    (fun th ->
       let sth = SYM th in
       let congs = CONJUNCTS (MATCH_MP EQ_MEM_CONG_THMS th) in
       ASSUME_TAC th THEN
       RULE_ASSUM_TAC (fun h ->
         let c = concl h in
         if free_in `s0:x86state` c &&
            not (maychange_term c) &&
            not (c = concl th) &&
            can (find_term (fun t -> is_const t && mem (fst (dest_const t)) mem_pred_names)) c
         then
           let h1 = PURE_REWRITE_RULE congs h in
           if free_in `s0:x86state` (concl h1) then
             let h2 = PURE_REWRITE_RULE [READ_COMPONENT_COMPOSE] h1 in
             let h3 = PURE_REWRITE_RULE [sth] h2 in
             PURE_REWRITE_RULE [GSYM READ_COMPONENT_COMPOSE] h3
           else h1
         else h)) THENL
  [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC];;

let PRESERVE_EQ_CC_TAIL_TAC : tactic =
  (fun (_, w as gl) ->
     if is_imp w && lhand w = `~(eqv:int64 = word 0)` then
       (DISCH_TAC THEN
        TRY (FIRST_ASSUM (fun th ->
          if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th)
          then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`))
          else fail()))) gl
     else
       (TRY (FIRST_ASSUM (fun th ->
          if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th)
          then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`))
          else fail()))) gl) THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
       FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o
         check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th) &&
                          not (is_imp (concl th)))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
       FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o
         check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th) &&
                          not (is_imp (concl th)))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY ((fun (_, w as gl) ->
          if can (find_term ((=) `eq_uf_mem`)) w && not (can (find_term ((=) `eq_touched_mem`)) w) then
            (TRY DISCH_TAC THEN REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o
               check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th) &&
                                not (can (find_term ((=) `eq_cc_view_mem`)) (concl th)))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) gl
          else failwith "not_uf")) THEN
  TRY ((fun (_, w as gl) ->
          if can (find_term ((=) `eq_touched_mem`)) w && not (can (find_term ((=) `eq_uf_mem`)) w) then
            (REPEAT STRIP_TAC THEN
             UNIFY_UNPACK_NONOVERLAP_TAC THEN
             TRY (FIRST_X_ASSUM (fun th ->
               if is_neg (concl th) && can (find_term ((=) `cap_uf:int64`)) (concl th)
               then (MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC)
               else fail())) THEN
             REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN
             X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o
               check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th) &&
                                not (can (find_term ((=) `eq_cc_view_mem`)) (concl th)))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) gl
          else failwith "not_touched"));;

(* Drop huge induction-hypothesis and *_halts assumptions when stepping
   straight-line x86 code or proving step-3 memory preservation, where
   neither IH nor *_halts is ever used (gives ~100x faster symbolic steps). *)
let DROP_HUGE_FOR_STEPS_TAC : tactic =
  let has_halts_suffix n =
    let l = String.length n in l >= 6 && String.sub n (l - 6) 6 = "_halts" in
  let is_huge_irrel c =
    can (find_term (fun t -> is_const t &&
      (fst (dest_const t) = "ensures" || has_halts_suffix (fst (dest_const t))))) c in
  REPEAT (FIRST_X_ASSUM (fun th ->
    if is_huge_irrel (concl th) then ALL_TAC else fail()));;

let ENSURES_INIT_TAC =
  let raw = ENSURES_INIT_TAC in
  fun s -> DROP_HUGE_FOR_STEPS_TAC THEN raw s;;

let NORM_STACK_ASSUMS_TAC =
  let raw = NORM_STACK_ASSUMS_TAC in
  fun (asl, _ as gl) ->
    let has_s1 = exists (fun (_, th) -> free_in `s1:x86state` (concl th)) asl in
    if has_s1 then (DROP_HUGE_FOR_STEPS_TAC THEN raw) gl
    else raw gl;;

(* Shared epilogue for tcalc_x86_eq_unify_rational (+0x2d8 = pc + 0x0e39 -> ret). *)
let TCALC_X86_EQ_UNIFY_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0b61)) tcalc_x86_eq_unify_rational_mc /\
            read RIP s = word (pc + 0x0e39) /\
            read RSP s = word_sub stackpointer (word 72) /\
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
  ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x2d8)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 728 = pc + 3641`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY SAFE_MONOTONE_MAYCHANGE_TAC);;

(* Shared rollback-and-return sublemma (.Lur_rb_err, +0x2a4 = pc + 0x0e05 -> ret). *)
let TCALC_X86_EQ_UNIFY_RB_ERR = prove
 (`!cc_steps pc vm eqv nodes argv bind_p env_p trail_p seen work pairs eq_pairs
    uf active_apps touched nnodes nargv capbind capenv captrail capwork mask neq_pairs cap_uf
    bubble_en kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    eqp_l eqp_r act_fn mark ntrail ts to bind_fn env_fn
    gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn rc
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let cc_ok <=> ~(eqv = word 0) /\ ~(bubble_en = word 0) /\
                 ~(uf = word 0) /\ val nnodes <= val cap_uf /\
                 ~(active_apps = word 0) /\ ~(touched = word 0) in
     mark <= ntrail /\ ntrail <= captrail /\ captrail < 2 EXP 64 /\ 8 * captrail <= 2 EXP 64 /\
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\
     4 * val (cap_uf:int64) <= 2 EXP 64 /\ 8 * val (neq_pairs:int64) <= 2 EXP 64 /\ nargv < 2 EXP 32 /\
     ~(bind_p = word 0) /\ ~(env_p = word 0) /\
     eq_trail_wf capbind capenv nnodes ntrail ts to bind_fn env_fn /\
     (!i. i < val neq_pairs ==> val (eqp_l i) < val nnodes /\ val (eqp_r i) < val nnodes) /\
     (!w:int32. val w < val nnodes /\ kind_fn w = word 0 ==> val (args_fn w) + val (nargs_fn w) <= nargv) /\
     (!k:int32. val k < nargv ==> val (argv_fn k) < val nnodes) /\
     eq_unify_nonoverlap pc vm eqv nodes argv bind_p env_p trail_p seen work pairs eq_pairs
       uf active_apps touched nnodes nargv capbind capenv captrail capwork mask neq_pairs cap_uf stackpointer /\
     eq_unify_rollback_halts cc_steps eqv bubble_en uf cap_uf active_apps touched
       nnodes neq_pairs kind_fn val_fn nargs_fn args_fn argv_fn
       bind_p env_p capbind capenv eqp_l eqp_r act_fn mark ntrail ts to bind_fn env_fn uf_fn tch_fn rc
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0e05) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RAX s = rc /\ read RBX s = vm /\ read RBP s = eqv /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_trail_mem vm trail_p ntrail captrail ts to s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_seen_mem seen nnodes seen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                   eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                   (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
                    ==> eq_uf_mem uf cap_uf uf_fn s /\ eq_touched_mem touched cap_uf tch_fn s)))
           (\s. let r = eq_unify_rollback_spec cc_steps eqv bubble_en uf cap_uf active_apps touched
                          nnodes neq_pairs kind_fn val_fn nargs_fn args_fn argv_fn
                          bind_p env_p capbind capenv eqp_l eqp_r act_fn
                          mark ntrail ts to bind_fn env_fn uf_fn tch_fn rc in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST r /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                eq_bind_env_mem vm bind_p env_p capbind capenv (FST (SND (SND r))) (FST (SND (SND (SND r)))) s /\
                eq_trail_mem vm trail_p (FST (SND r)) captrail ts to s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_seen_mem seen nnodes seen_fn s /\
                (cc_ok ==> eq_uf_mem uf cap_uf (FST (SND (SND (SND (SND r))))) s /\
                           eq_touched_mem touched cap_uf (SND (SND (SND (SND (SND r))))) s))
           (eq_unify_write_frame stackpointer vm bind_p env_p trail_p seen work pairs uf active_apps touched
              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_unify_rollback_spec; eq_unify_rollback_halts; eq_unify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ABBREV_TAC `nt1 = MIN ntrail mark` THEN
  ABBREV_TAC `b1 = eq_undo_bind_spec ts to mark ntrail bind_fn` THEN
  ABBREV_TAC `e1 = eq_undo_env_spec ts to mark ntrail env_fn` THEN
  SUBGOAL_THEN `nt1 = mark /\ eq_trail_wf capbind capenv nnodes mark ts to b1 e1` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL [EXPAND_TAC "nt1" THEN ASM_ARITH_TAC;
                   MAP_EVERY EXPAND_TAC ["b1"; "e1"] THEN MATCH_MP_TAC EQ_UNDO_SPEC_PRESERVES_WF THEN ASM_REWRITE_TAC[]];
   ALL_TAC] THEN
  (* Step 1: save rc to [sp-64] and call .Leq_undo(vm, mark) -> pc + 0x0e16 *)
  ENSURES_SEQUENCE_TAC `pc + 0x0e16`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 72) /\
        read RBX s = vm /\ read RBP s = eqv /\
        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
        read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
        eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
        eq_trail_mem vm trail_p nt1 captrail ts to s /\
        eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
        eq_seen_mem seen nnodes seen_fn s /\
        (~(eqv = word 0) ==>
           read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
           eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
           eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
           (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
            ==> eq_uf_mem uf cap_uf uf_fn s /\ eq_touched_mem touched cap_uf tch_fn s))` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x009b`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 80) /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0e16) /\
          read RDI s = vm /\ read RSI s = word mark /\
          read RBX s = vm /\ read RBP s = eqv /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
          eq_trail_mem vm trail_p ntrail captrail ts to s /\
          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
          eq_seen_mem seen nnodes seen_fn s /\
          (~(eqv = word 0) ==>
             read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
             eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
             eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
             (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
              ==> eq_uf_mem uf cap_uf uf_fn s /\ eq_touched_mem touched cap_uf tch_fn s))` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x2a4)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 676 = pc + 3589`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
           TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o
             check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
           TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o
             check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN
           TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o
             check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
           SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o
             check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o
             check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 224), 232) (eqv:int64, 96) /\
                    nonoverlapping (word_sub stackpointer (word 224), 232) (eq_pairs:int64, 8 * val (neq_pairs:int64)) /\
                    nonoverlapping (word_sub stackpointer (word 224), 232) (uf:int64, 4 * val (cap_uf:int64))`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      TRY (FIRST_ASSUM (fun th ->
        if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
          STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`))
        else fail())) THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 224), 232) (touched:int64, 4 * val (cap_uf:int64))` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC] THEN
      TRY (FIRST_ASSUM (fun th ->
        if is_imp (concl th) && can (find_term ((=) `eq_uf_mem`)) (concl th) then
          STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`;
                                         ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th)
        else fail())) THEN
      CONJ_TAC THENL [
        REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
        REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
      ];
      (* Call TCALC_X86_EQ_UNDO_CORRECT *)
      RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      MP_TAC (SPECL
        [`pc:num`; `vm:int64`; `trail_p:int64`; `bind_p:int64`; `env_p:int64`;
         `mark:num`; `ntrail:num`; `val (capbind:int32)`; `val (capenv:int32)`;
         `ts:num->int32`; `to:num->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
         `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0e16):int64`] TCALC_X86_EQ_UNDO_CORRECT) THEN
      ANTS_TAC THENL [
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
        TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
        TRY (X_GEN_TAC `i:num` THEN STRIP_TAC THEN
             FIRST_ASSUM (MP_TAC o SPEC `i:num` o CONJUNCT1 o REWRITE_RULE[eq_trail_wf] o
               check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th) &&
                                can (find_term ((=) `bind_fn:num->int32`)) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        REWRITE_TAC (stack_frame_rews `224`) THEN NONOVERLAPPING_TAC;
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
      ] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (MATCH_MP_TAC BYTES_LOADED_EQ_UNDO THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
        SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
             TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
             TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN MAP_EVERY EXPAND_DROP_TAC ["b1"; "e1"] THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN
             TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
             TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN SUBGOAL_THEN `i < ntrail` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
             SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        DISCH_TAC THEN
        TRY (FIRST_ASSUM (fun th ->
          if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
            STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`))
          else fail())) THEN
        SUBGOAL_THEN
          `nonoverlapping (bind_p:int64, 4 * val (capbind:int32)) (eqv:int64, 96) /\
           nonoverlapping (env_p:int64, 4 * val (capenv:int32)) (eqv, 96) /\
           nonoverlapping (vm:int64, 232) (eqv, 96) /\
           nonoverlapping (bind_p, 4 * val capbind) (eq_pairs:int64, 8 * val (neq_pairs:int64)) /\
           nonoverlapping (env_p, 4 * val capenv) (eq_pairs, 8 * val (neq_pairs:int64)) /\
           nonoverlapping (vm, 232) (eq_pairs, 8 * val (neq_pairs:int64)) /\
           nonoverlapping (bind_p, 4 * val capbind) (uf:int64, 4 * val (cap_uf:int64)) /\
           nonoverlapping (env_p, 4 * val capenv) (uf, 4 * val (cap_uf:int64)) /\
           nonoverlapping (vm, 232) (uf, 4 * val (cap_uf:int64))`
          STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
          `nonoverlapping (bind_p:int64, 4 * val (capbind:int32)) (touched:int64, 4 * val (cap_uf:int64)) /\
           nonoverlapping (env_p:int64, 4 * val (capenv:int32)) (touched, 4 * val (cap_uf:int64)) /\
           nonoverlapping (vm:int64, 232) (touched, 4 * val (cap_uf:int64))`
          STRIP_ASSUME_TAC THENL
        [ASM_MESON_TAC[]; ALL_TAC] THEN
        TRY (FIRST_ASSUM (fun th ->
          if is_imp (concl th) && can (find_term ((=) `eq_uf_mem`)) (concl th) then
            STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`;
                                           ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th)
          else fail())) THEN
        CONJ_TAC THENL [
          REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
          REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
        ]
      ]
    ];
    (* Step 2: from pc + 0x0e16: optionally call cc_close, then reload rc and epilogue *)
    let RB_EPILOGUE_TAC uf_tm tch_tm =
      ENSURES_SEQUENCE_TAC `pc + 0x0e39`
       (subst [uf_tm, `uf_v:int32->int32`; tch_tm, `tch_v:int32->int32`]
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RAX s = rc /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
            eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
            eq_trail_mem vm trail_p nt1 captrail ts to s /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
            eq_seen_mem seen nnodes seen_fn s /\
            ((~(eqv = word 0) /\ ~(bubble_en = word 0) /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
             ==> eq_uf_mem uf cap_uf uf_v s /\ eq_touched_mem touched cap_uf tch_v s)`) in
    let FINISH_RB_EPILOGUE =
      MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; `rc:int64`]
                    TCALC_X86_EQ_UNIFY_EPILOGUE) THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC BYTES_LOADED_EQ_UNIFY_RATIONAL THEN ASM_REWRITE_TAC[];
        SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        FORWARD_MEM_EQ_TAC `s1:x86state` THEN
        TRY (FIRST_ASSUM (fun h -> if concl h = `nt1:num = mark` then RULE_ASSUM_TAC (fun a -> if can (find_term ((=) `eq_trail_mem`)) (concl a) then REWRITE_RULE[h] a else a) else fail())) THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]
      ] in
    ASM_CASES_TAC `~(eqv:int64 = word 0) /\ ~(bubble_en:int32 = word 0) /\ ~(rc:int64 = word 0xffffffffffffffee)` THENL [
      POP_ASSUM (fun h -> ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      ABBREV_TAC `df1 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv b1 e1` THEN
      ABBREV_TAC `cc1 = eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df1
                          kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0e34`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
            eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
            eq_trail_mem vm trail_p nt1 captrail ts to s /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
            eq_seen_mem seen nnodes seen_fn s /\
            (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
             ==> eq_uf_mem uf cap_uf (FST (SND cc1)) s /\ eq_touched_mem touched cap_uf (SND (SND cc1)) s)` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x068d`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 80) /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0e34) /\
              read RDI s = vm /\ read RSI s = eqv /\
              read RBX s = vm /\ read RBP s = eqv /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
              eq_trail_mem vm trail_p nt1 captrail ts to s /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
              eq_seen_mem seen nnodes seen_fn s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
              (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
               ==> eq_uf_mem uf cap_uf uf_fn s /\ eq_touched_mem touched cap_uf tch_fn s)` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          TRY (FIRST_ASSUM (fun th ->
            if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then
              STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`))
            else fail())) THEN
          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x2b5)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 693 = pc + 3606`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--9) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
               TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
               TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN
               TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
               SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          STRIP_TAC THEN
          SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 224), 232) (uf:int64, 4 * val (cap_uf:int64)) /\
                        nonoverlapping (word_sub stackpointer (word 224), 232) (touched:int64, 4 * val (cap_uf:int64))`
            STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          TRY (FIRST_ASSUM (fun th ->
            if is_imp (concl th) && can (find_term ((=) `eq_uf_mem`)) (concl th) then
              STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`;
                                             ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th)
            else fail())) THEN
          CONJ_TAC THENL [
            REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
            REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
          ];
          (* Call TCALC_X86_EQ_CC_CLOSE_CORRECT *)
          GHOST_INTRO_TAC `r12_c:int64` `read R12` THEN GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
          GHOST_INTRO_TAC `r14_c:int64` `read R14` THEN GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          MP_TAC (SPECL
            [`cc_steps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
             `bind_p:int64`; `env_p:int64`; `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
             `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
             `val_fn:int32->int64`; `argv_fn:int32->int32`; `b1:num->int32`; `e1:num->int32`;
             `eqp_l:num->int32`; `eqp_r:num->int32`; `uf_fn:int32->int32`; `tch_fn:int32->int32`; `act_fn:num->int32`;
             `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0e34):int64`;
             `vm:int64`; `eqv:int64`; `r12_c:int64`; `r13_c:int64`; `r14_c:int64`; `r15_c:int64`]
            TCALC_X86_EQ_CC_CLOSE_CORRECT) THEN
          ANTS_TAC THENL [
            ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o
              check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th) && can (find_term ((=) `b1:num->int32`)) (concl th))) THEN
            REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `u:int32` THEN DISCH_TAC THEN TRY (EXPAND_TAC "df1") THEN TRY (EXPAND_TAC "df") THEN TRY (EXPAND_TAC "df_u") THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY (X_GEN_TAC `w:int32` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_MESON_TAC[];
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
          ] THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[eq_cc_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
            REWRITE_TAC (stack_frame_rews `224`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_write_frame; SOME_FLAGS]) THEN
            NORM_STACK_ASSUMS_TAC THEN UNABBREV_TAC "cc1" THEN UNABBREV_TAC "df1" THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `~(uf:int64 = word 0) /\ val (nnodes:int32) <= val (cap_uf:int64) /\ ~(active_apps:int64 = word 0) /\ ~(touched:int64 = word 0)` THENL [
              POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
              UNIFY_UNPACK_NONOVERLAP_TAC THEN
              SUBGOAL_THEN
                `nonoverlapping (word pc:int64, 5475) (uf:int64, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (word pc, 5475) (active_apps:int64, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (word pc, 5475) (touched:int64, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (word_sub stackpointer (word 224), 232) (uf, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (word_sub stackpointer (word 224), 232) (active_apps, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (word_sub stackpointer (word 224), 232) (touched, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (vm:int64, 232) (uf, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (vm, 232) (active_apps, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (vm, 232) (touched, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (bind_p:int64, 4 * val (capbind:int32)) (uf, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (bind_p, 4 * val capbind) (active_apps, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (bind_p, 4 * val capbind) (touched, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (env_p:int64, 4 * val (capenv:int32)) (uf, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (env_p, 4 * val capenv) (active_apps, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (env_p, 4 * val capenv) (touched, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (trail_p:int64, 8 * captrail) (uf, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (trail_p, 8 * captrail) (active_apps, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (trail_p, 8 * captrail) (touched, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (seen:int64, 4 * val (nnodes:int32)) (uf, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (seen, 4 * val (nnodes:int32)) (active_apps, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (seen, 4 * val (nnodes:int32)) (touched, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (pairs:int64, 16 * (val (mask:int64) + 1)) (uf, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (pairs, 16 * (val (mask:int64) + 1)) (active_apps, 4 * val (cap_uf:int64)) /\
                 nonoverlapping (pairs, 16 * (val (mask:int64) + 1)) (touched, 4 * val (cap_uf:int64))`
                STRIP_ASSUME_TAC THENL
              [ASM_MESON_TAC[]; ALL_TAC] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
                   TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN
                   TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
                   SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
              POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
                   TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN
                   TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
                   SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              ASM_MESON_TAC[]
            ]
          ]
        ];
        (* Load rc from [sp-64] and run epilogue *)
        ENSURES_SEQUENCE_TAC `pc + 0x0e39`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 72) /\
              read RAX s = rc /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
              eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
              eq_trail_mem vm trail_p nt1 captrail ts to s /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
              eq_seen_mem seen nnodes seen_fn s /\
              (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
               ==> eq_uf_mem uf cap_uf (FST (SND cc1)) s /\ eq_touched_mem touched cap_uf (SND (SND cc1)) s)` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x2d3)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 723 = pc + 3636`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [1] THEN
          ENSURES_FINAL_STATE_TAC THEN
          FORWARD_MEM_EQ_TAC `s1:x86state` THEN
          FINISH_MEM_EQ_PC_TAC "pc_ur";
          FINISH_RB_EPILOGUE
        ]
      ];
      (* Skip cc_close: eqv = 0 \/ bubble_en = 0 \/ rc = -18 *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0e39`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RAX s = rc /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
            eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
            eq_trail_mem vm trail_p nt1 captrail ts to s /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
            eq_seen_mem seen nnodes seen_fn s /\
            ((~(eqv = word 0) /\ ~(bubble_en = word 0) /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
             ==> eq_uf_mem uf cap_uf uf_fn s /\ eq_touched_mem touched cap_uf tch_fn s)` THEN
      CONJ_TAC THENL [
        ASM_CASES_TAC `eqv:int64 = word 0` THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x2b5)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 693 = pc + 3606`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [3] THEN
          ENSURES_FINAL_STATE_TAC THEN
          FORWARD_MEM_EQ_TAC `s3:x86state` THEN
          FINISH_MEM_EQ_PC_TAC "pc_ur";
          ASM_CASES_TAC `bubble_en:int32 = word 0` THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
            TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
            ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x2b5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 693 = pc + 3606`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [5] THEN
            ENSURES_FINAL_STATE_TAC THEN
            FORWARD_MEM_EQ_TAC `s5:x86state` THEN
            FINISH_MEM_EQ_PC_TAC "pc_ur";
            SUBGOAL_THEN `rc:int64 = word 0xffffffffffffffee` ASSUME_TAC THENL
            [FIRST_ASSUM (fun th ->
               if is_neg (concl th) && can (find_term ((=) `rc:int64`)) (concl th) then
                 ACCEPT_TAC (REWRITE_RULE[ASSUME `~(eqv:int64 = word 0)`; ASSUME `~(bubble_en:int32 = word 0)`] th)
               else fail()); ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
            TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
            ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x2b5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 693 = pc + 3606`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [7] THEN
            ENSURES_FINAL_STATE_TAC THEN
            FORWARD_MEM_EQ_TAC `s7:x86state` THEN
            ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
          ]
        ];
        FINISH_RB_EPILOGUE
      ]
    ]
  ]);;

let EQ_CMP32_CF_WW = prove
 (`!a b. val (word a:int32) = a /\ val (word b:int32) = b
         ==> (((&a:int) - &b = &(val (word_sub (word a:int32) (word b)))) <=> b <= a)`,
  REPEAT STRIP_TAC THEN MP_TAC (SPECL [`word a:int32`; `word b:int32`] (CONJUNCT1 CMP32_CF_EQ)) THEN ASM_REWRITE_TAC[]);;

(* Child-pair push inner loop (.Lur_push, +0x1fe = pc + 0x0d5f -> pc + 0x0bab). *)
let TCALC_X86_EQ_UNIFY_PUSH_LOOP = prove
 (`!cnt pc work argv capwork nargv argv_fn args_x args_y n k ps.
     k + cnt = n /\ cnt > 0 /\ n < 2 EXP 32 /\
     val args_x + n <= nargv /\ val args_y + n <= nargv /\ nargv < 2 EXP 32 /\
     2 * LENGTH ps + 2 * cnt <= val capwork /\ 4 * val capwork <= 2 EXP 64 /\
     nonoverlapping (word (pc + 0x0b61), 743) (work, 4 * val (capwork:int64)) /\
     nonoverlapping (argv, 4 * nargv) (work, 4 * val (capwork:int64))
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0b61)) tcalc_x86_eq_unify_rational_mc /\
                read RIP s = word (pc + 0x0d5f) /\
                read RCX s = word n /\
                read RDI s = word k /\
                read R10 s = word_zx args_x /\
                read R11 s = word_zx args_y /\
                read RDX s = argv /\
                read RSI s = work /\
                read R14 s = word (2 * LENGTH ps) /\
                (!j:int32. val j < nargv ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
                eq_work_pairs_mem work ps s)
           (\s. read RIP s = word (pc + 0x0bab) /\
                read R14 s = word (2 * (LENGTH ps + cnt)) /\
                eq_work_pairs_mem work (eq_push_child_pairs_rec cnt argv_fn args_x args_y k ps) s)
           (MAYCHANGE [RIP; RAX; RDI; R14] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (work, 4 * val (capwork:int64))] ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN
  INDUCT_TAC THENL [REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_push_child_pairs_rec] THEN
  ABBREV_TAC `ix:int32 = word (val (args_x:int32) + k)` THEN
  ABBREV_TAC `iy:int32 = word (val (args_y:int32) + k)` THEN
  ABBREV_TAC `ax_v:int32 = (argv_fn:int32->int32) ix` THEN
  ABBREV_TAC `ay:int32 = (argv_fn:int32->int32) iy` THEN
  ABBREV_TAC `ps1 = CONS (ax_v:int32, ay:int32) ps` THEN
  SUBGOAL_THEN
    `val (word k:int64) = k /\ val (word n:int64) = n /\
     val (word (2 * LENGTH (ps:(int32#int32)list)):int64) = 2 * LENGTH ps /\
     val (ix:int32) = val args_x + k /\ val (iy:int32) = val args_y + k /\
     val (ix:int32) < nargv /\ val (iy:int32) < nargv /\
     word_zx (word_add (word_zx args_x:int64) (word (1 * k))):int32 = ix /\
     word_zx (word_add (word_zx args_y:int64) (word (1 * k))):int32 = iy /\
     word_add (word (2 * LENGTH ps):int64) (word 2) = word (2 * (LENGTH ps + 1)) /\
     word_add (word k:int32) (word 1) = word (SUC k) /\
     val (word (SUC k):int32) = SUC k /\ val (word n:int32) = n /\
     4 * (2 * LENGTH ps) = 8 * LENGTH ps /\
     word_add (word_add work (word (8 * LENGTH ps))) (word 4) =
       word_add work (word (8 * LENGTH ps + 4)) /\
     nonoverlapping (word_add work (word (8 * LENGTH ps)), 4)
                    (word_add work (word (8 * LENGTH ps + 4)), 4)`
    STRIP_ASSUME_TAC THENL
  [SUBGOAL_THEN `val (ix:int32) = val (args_x:int32) + k /\ val (iy:int32) = val (args_y:int32) + k` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "ix"; EXPAND_TAC "iy"] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
   REPEAT CONJ_TAC THEN
   TRY (ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
   TRY (REWRITE_TAC[VAL_WORD; DIMINDEX_64; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
   TRY (MAP_EVERY EXPAND_TAC ["ix"; "iy"] THEN
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64;
                    MULT_CLAUSES; MOD_MOD_EXP_MIN; ARITH_RULE `MIN 64 32 = 32`] THEN
        SUBGOAL_THEN `val (args_x:int32) MOD 2 EXP 64 = val args_x /\ val (args_y:int32) MOD 2 EXP 64 = val args_y /\
                      k MOD 2 EXP 64 = k` (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `args_x:int32` VAL_BOUND) THEN
        MP_TAC (ISPEC `args_y:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
   TRY (REWRITE_TAC[ADD1; WORD_ADD; ARITH_RULE `2 * (a + 1) = 2 * a + 2`] THEN CONV_TAC WORD_RULE THEN NO_TAC) THEN
   TRY (REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE THEN NO_TAC) THEN
   REWRITE_TAC[ARITH_RULE `8 * m = 4 * (2 * m)`; ARITH_RULE `8 * m + 4 = 4 * (2 * m + 1)`] THEN
   MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
   ALL_TAC] THEN
  ASM_CASES_TAC `cnt = 0` THENL [
    SUBST_ALL_TAC (ASSUME `cnt = 0`) THEN REWRITE_TAC[eq_push_child_pairs_rec] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (ix:int32))))) s0 = ax_v /\
                  read (memory :> bytes32 (word_add argv (word (4 * val (iy:int32))))) s0 = ay`
      STRIP_ASSUME_TAC THENL [MAP_EVERY EXPAND_TAC ["ax_v"; "ay"] THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x1fe)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 510 = pc + 3423`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--10) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_WORD_32; CMP32_CF_EQ; EQ_CMP32_CF_WW;
                    ARITH_RULE `k + SUC 0 = n ==> n <= SUC k`] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [11] THEN
    ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_WORD_32; VAL_WORD_ZX_32_64]) THEN
    ASM_REWRITE_TAC[ARITH_RULE `SUC 0 = 1`] THEN
    REPEAT CONJ_TAC THEN
    TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
    EXPAND_TAC "ps1" THEN MATCH_MP_TAC EQ_WORK_PAIRS_PUSH THEN
    REPEAT CONJ_TAC THENL [
      REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
        `nonoverlapping (word_add work (word (8 * j)), 4) (word_add work (word (8 * LENGTH (ps:(int32#int32)list))), 4) /\
         nonoverlapping (word_add work (word (8 * j)), 4) (word_add work (word (8 * LENGTH ps + 4)), 4) /\
         nonoverlapping (word_add work (word (8 * j + 4)), 4) (word_add work (word (8 * LENGTH ps)), 4) /\
         nonoverlapping (word_add work (word (8 * j + 4)), 4) (word_add work (word (8 * LENGTH ps + 4)), 4)`
        STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[ARITH_RULE `8 * m = 4 * (2 * m)`; ARITH_RULE `8 * m + 4 = 4 * (2 * m + 1)`] THEN
       REPEAT CONJ_TAC THEN MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN
       EXISTS_TAC `val (capwork:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]
    ];
    (* cnt > 0: loop back to 0x0d5f -> IH *)
    ENSURES_SEQUENCE_TAC `pc + 0x0d5f`
     `\s. bytes_loaded s (word (pc + 0x0b61)) tcalc_x86_eq_unify_rational_mc /\
          read RCX s = word n /\ read RDI s = word (SUC k) /\
          read R10 s = word_zx args_x /\ read R11 s = word_zx args_y /\
          read RDX s = argv /\ read RSI s = work /\
          read R14 s = word (2 * LENGTH ps1) /\
          (!j:int32. val j < nargv ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
          eq_work_pairs_mem work ps1 s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (ix:int32))))) s0 = ax_v /\
                    read (memory :> bytes32 (word_add argv (word (4 * val (iy:int32))))) s0 = ay`
        STRIP_ASSUME_TAC THENL [MAP_EVERY EXPAND_TAC ["ax_v"; "ay"] THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x1fe)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 510 = pc + 3423`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--10) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_WORD_32; CMP32_CF_EQ; EQ_CMP32_CF_WW;
                      ARITH_RULE `k + SUC cnt = n /\ ~(cnt = 0) ==> ~(n <= SUC k)`] THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_WORD_32; VAL_WORD_ZX_32_64]) THEN
      ASM_REWRITE_TAC[WORD_ZX_WORD_32] THEN
      REPEAT CONJ_TAC THEN
      TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "ps1" THEN REWRITE_TAC[LENGTH; ADD1] THEN REFL_TAC THEN NO_TAC) THEN
      TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
           SUBGOAL_THEN `SUC k MOD 2 EXP 32 = SUC k /\ SUC k MOD 2 EXP 64 = SUC k` (fun th -> REWRITE_TAC[th]) THEN
           CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
      TRY (REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_unify_rational_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th))) THEN
           REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_unify_rational_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (X_GEN_TAC `j:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
      EXPAND_TAC "ps1" THEN MATCH_MP_TAC EQ_WORK_PAIRS_PUSH THEN
      REPEAT CONJ_TAC THENL [
        REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add work (word (8 * j)), 4) (word_add work (word (8 * LENGTH (ps:(int32#int32)list))), 4) /\
           nonoverlapping (word_add work (word (8 * j)), 4) (word_add work (word (8 * LENGTH ps + 4)), 4) /\
           nonoverlapping (word_add work (word (8 * j + 4)), 4) (word_add work (word (8 * LENGTH ps)), 4) /\
           nonoverlapping (word_add work (word (8 * j + 4)), 4) (word_add work (word (8 * LENGTH ps + 4)), 4)`
          STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[ARITH_RULE `8 * m = 4 * (2 * m)`; ARITH_RULE `8 * m + 4 = 4 * (2 * m + 1)`] THEN
         REPEAT CONJ_TAC THEN MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN
         EXISTS_TAC `val (capwork:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]
      ];
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `work:int64`; `argv:int64`; `capwork:int64`; `nargv:num`;
         `argv_fn:int32->int32`; `args_x:int32`; `args_y:int32`; `n:num`; `SUC k`; `ps1:(int32#int32)list`]) THEN
      ANTS_TAC THENL [EXPAND_TAC "ps1" THEN REWRITE_TAC[LENGTH] THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      EXPAND_TAC "ps1" THEN REWRITE_TAC[LENGTH; ARITH_RULE `SUC a + b = a + SUC b`] THEN IH_ENSURES_TAC
    ]
  ]);;

(* Main loop theorem for tcalc_x86_eq_unify_rational (.Lur_loop, +0x04a = pc + 0x0bab -> ret). *)
let TCALC_X86_EQ_UNIFY_RATIONAL_LOOP = prove
 (`!nsteps cc_steps dfs_steps pc vm eqv nodes argv bind_p env_p trail_p seen work pairs eq_pairs
    uf active_apps touched nnodes nargv capbind capenv captrail capwork mask neq_pairs cap_uf
    fuel_en rational_en bubble_en kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    eqp_l eqp_r act_fn mark
    ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let cc_ok <=> ~(eqv = word 0) /\ ~(bubble_en = word 0) /\
                 ~(uf = word 0) /\ val nnodes <= val cap_uf /\
                 ~(active_apps = word 0) /\ ~(touched = word 0) in
     mark <= ntrail /\ ntrail <= captrail /\ captrail < 2 EXP 64 /\ 8 * captrail <= 2 EXP 64 /\
     val nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\
     4 * val capwork <= 2 EXP 64 /\ 4 * val nnodes <= 2 EXP 64 /\
     16 * (val (mask:int64) + 1) <= 2 EXP 64 /\ 4 * val (cap_uf:int64) <= 2 EXP 64 /\ 8 * val (neq_pairs:int64) <= 2 EXP 64 /\
     2 * LENGTH ps <= val capwork /\
     ~(bind_p = word 0) /\ ~(env_p = word 0) /\
     eq_trail_wf capbind capenv nnodes ntrail ts to bind_fn env_fn /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 3
                ==> val (word_zx (val_fn u):int32) < val capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 4
                ==> val (word_zx (val_fn u):int32) < val capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val neq_pairs ==> val (eqp_l i) < val nnodes /\ val (eqp_r i) < val nnodes) /\
     ALL (\(x,y). val x < val nnodes /\ val y < val nnodes) ps /\
     eq_unify_nonoverlap pc vm eqv nodes argv bind_p env_p trail_p seen work pairs eq_pairs
       uf active_apps touched nnodes nargv capbind capenv captrail capwork mask neq_pairs cap_uf stackpointer /\
     eq_unify_rational_loop_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
       uf cap_uf active_apps touched nnodes neq_pairs
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
       ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0bab) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R14 s = word (2 * LENGTH ps) /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_trail_mem vm trail_p ntrail captrail ts to s /\
                eq_work_pairs_mem work ps s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_seen_mem seen nnodes seen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                   eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                   (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                   (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                    ==> eq_touched_mem touched cap_uf tch_fn s)))
           (\s. let res = eq_unify_rational_loop_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                            uf cap_uf active_apps touched nnodes neq_pairs
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn mark
                            ps ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn in
                let rc = FST res in
                let nt' = FST (SND res) in
                let ts' = FST (SND (SND res)) in
                let to' = FST (SND (SND (SND res))) in
                let b' = FST (SND (SND (SND (SND res)))) in
                let e' = FST (SND (SND (SND (SND (SND res))))) in
                let g' = FST (SND (SND (SND (SND (SND (SND res)))))) in
                let pk' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
                let pg' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
                let sg' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
                let sn' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
                let fl' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                let uf' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                let tc' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = rc /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fl' /\
                read (memory :> bytes32 (word_add vm (word 168))) s = sg' /\
                read (memory :> bytes32 (word_add vm (word 172))) s = g' /\
                eq_bind_env_mem vm bind_p env_p capbind capenv b' e' s /\
                eq_trail_mem vm trail_p nt' captrail ts' to' s /\
                eq_pairs_mem pairs mask pk' pg' s /\
                eq_seen_mem seen nnodes sn' s /\
                (cc_ok ==> eq_uf_mem uf cap_uf uf' s /\ eq_touched_mem touched cap_uf tc' s))
           (eq_unify_write_frame stackpointer vm bind_p env_p trail_p seen work pairs uf active_apps touched
              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[eq_unify_rational_loop_halts; LET_DEF; LET_END_DEF];
    ALL_TAC
  ] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_unify_rational_loop_spec; eq_unify_rational_loop_halts; eq_unify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; BETA_THM] THEN
  STRIP_TAC THEN
  ABBREV_TAC `df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn` THEN
  let UR_EPILOGUE_DISCHARGE rv_tm =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; rv_tm]
                  TCALC_X86_EQ_UNIFY_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_EQ_UNIFY_RATIONAL THEN ASM_REWRITE_TAC[];
      SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      FORWARD_MEM_EQ_TAC `s1:x86state` THEN
      TRY (FIRST_ASSUM (fun h_nt ->
        if concl h_nt = `nt_u:num = ntrail` then
          RULE_ASSUM_TAC (fun th -> if free_in `s1:x86state` (concl th) && not (maychange_term (concl th)) then REWRITE_RULE[h_nt] th else th)
        else fail())) THEN
      TRY (FIRST_ASSUM (fun h_b ->
        if concl h_b = `bubble_en:int32 = word 0` then
          RULE_ASSUM_TAC (fun th -> if free_in `s1:x86state` (concl th) && not (maychange_term (concl th)) then REWRITE_RULE[h_b] th else th)
        else fail())) THEN
      ASM_REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]
    ] in
  let UR_RB_CALL nt_tm ts_tm to_tm b_tm e_tm g_tm pk_tm pg_tm sg_tm sn_tm fl_tm uf_tm tc_tm rc_tm =
    MP_TAC (SPECL
      [`cc_steps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
       `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`; `eq_pairs:int64`;
       `uf:int64`; `active_apps:int64`; `touched:int64`;
       `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:num`;
       `capwork:int64`; `mask:int64`; `neq_pairs:int64`; `cap_uf:int64`;
       `bubble_en:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
       `eqp_l:num->int32`; `eqp_r:num->int32`; `act_fn:num->int32`;
       `mark:num`; nt_tm; ts_tm; to_tm; b_tm; e_tm; g_tm; pk_tm; pg_tm; sg_tm; sn_tm; fl_tm; uf_tm; tc_tm; rc_tm;
       `stackpointer:int64`; `returnaddress:int64`;
       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
      TCALC_X86_EQ_UNIFY_RB_ERR) THEN
    REWRITE_TAC[eq_unify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    ANTS_TAC THENL
    [SIMP_HALTS_ASSUM_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN REPEAT CONJ_TAC THEN
     TRY (X_GEN_TAC `w:int32` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
     TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
     TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
     ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY DISCH_TAC THEN TRY (FIRST_ASSUM (fun h -> if is_imp (concl h) && can (find_term ((=) `eq_cc_view_mem`)) (concl h) then STRIP_ASSUME_TAC (MP h (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN TRY (MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]
    ] in
  let UR_IH_CALL ps_tm nt_tm ts_tm to_tm b_tm e_tm g_tm pk_tm pg_tm sg_tm sn_tm fl_tm uf_tm tc_tm =
    FIRST_X_ASSUM (MP_TAC o SPECL
      [`cc_steps:num`; `dfs_steps:num->num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
       `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`; `eq_pairs:int64`;
       `uf:int64`; `active_apps:int64`; `touched:int64`;
       `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:num`;
       `capwork:int64`; `mask:int64`; `neq_pairs:int64`; `cap_uf:int64`;
       `fuel_en:int32`; `rational_en:int32`; `bubble_en:int32`;
       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
       `eqp_l:num->int32`; `eqp_r:num->int32`; `act_fn:num->int32`; `mark:num`;
       ps_tm; nt_tm; ts_tm; to_tm; b_tm; e_tm; g_tm; pk_tm; pg_tm; sg_tm; sn_tm; fl_tm; uf_tm; tc_tm;
       `stackpointer:int64`; `returnaddress:int64`;
       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
    REWRITE_TAC[eq_unify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    ANTS_TAC THENL
    [SIMP_HALTS_ASSUM_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN REPEAT CONJ_TAC THEN
     TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
     TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
     ASM_MESON_TAC[]; IH_ENSURES_TAC] in
  let UR_MEM_EQ_TAC s_tm = FORWARD_MEM_EQ_TAC s_tm in
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `p:int32#int32` (X_CHOOSE_THEN `rest:(int32#int32)list` SUBST_ALL_TAC))
    (ISPEC `ps:(int32#int32)list` list_CASES) THENL [
    (* Case 1: ps = [] -> .Lur_true (+0x258) *)
    ASM_REWRITE_TAC[LENGTH; MULT_CLAUSES] THEN
    ASM_CASES_TAC `~(eqv:int64 = word 0) /\ rational_en:int32 = word 0` THENL [
      (* TR_PROFILE_FINITE: call .Leq_acyclic(vm, mark) *)
      POP_ASSUM (fun h -> ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `ac = eq_acyclic_spec df kind_fn flags_fn nargs_fn args_fn argv_fn
                         bind_fn env_fn ts to dfs_steps capwork fuel_en mark ntrail seengen fuel seen_fn` THEN
      ABBREV_TUPLE_TAC "ac" ["arc"; "sg1"; "fl1"; "sn1"] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0dd0`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RAX s = arc /\ read RBX s = vm /\ read RBP s = eqv /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
            read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_trail_mem vm trail_p ntrail captrail ts to s /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
            eq_seen_mem seen nnodes sn1 s /\
            (~(eqv = word 0) ==>
               read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
               eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
               eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
               (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

               (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0418`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 80) /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0dd0) /\
              read RDI s = vm /\ read RSI s = word mark /\
              read RBX s = vm /\ read RBP s = eqv /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_trail_mem vm trail_p ntrail captrail ts to s /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
              eq_seen_mem seen nnodes seen_fn s /\
              (~(eqv = word 0) ==>
                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                 eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                 eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                 (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                 (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                  ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          UNIFY_UNPACK_NONOVERLAP_TAC THEN
          TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x04a)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 74 = pc + 2987`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--9) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
               TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
               TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN
               TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
               SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          PRESERVE_EQ_CC_TAIL_TAC;
          (* Call TCALC_X86_EQ_ACYCLIC_CORRECT *)
          GHOST_INTRO_TAC `r12_c:int64` `read R12` THEN GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
          GHOST_INTRO_TAC `r14_c:int64` `read R14` THEN GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          MP_TAC (SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail_p:int64`; `work:int64`; `seen:int64`;
             `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `mark:num`; `ntrail:num`;
             `capwork:int64`; `fuel_en:int32`; `seengen:int32`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
             `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
             `ts:num->int32`; `to:num->int32`; `dfs_steps:num->num`; `fuel:int64`; `seen_fn:int32->int32`;
             `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0dd0):int64`;
             `vm:int64`; `eqv:int64`; `r12_c:int64`; `r13_c:int64`; `r14_c:int64`; `r15_c:int64`]
            TCALC_X86_EQ_ACYCLIC_CORRECT) THEN
          ANTS_TAC THENL [
            ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th))) THEN
            REPEAT CONJ_TAC THEN
            TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_acyclic_nonoverlap; LET_DEF; LET_END_DEF] THEN
                 FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_acyclic_nonoverlap; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_acyclic_nonoverlap`)) (concl th))) THEN
                 REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
            ASM_MESON_TAC[];
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
          ] THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
            REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
            REWRITE_TAC (stack_frame_rews `224`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_acyclic_write_frame; SOME_FLAGS]) THEN
            NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["arc"; "sg1"; "fl1"; "sn1"; "ac"; "df"] THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                 TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
                 TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN
                 TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
                 SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                 CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            PRESERVE_EQ_CC_TAIL_TAC
          ]
        ];
        (* Branch on arc = 1 vs arc != 1 *)
        ASM_CASES_TAC `arc:int64 = word 1` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0e39`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RAX s = word 1 /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
                read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_trail_mem vm trail_p ntrail captrail ts to s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_seen_mem seen nnodes sn1 s /\
                ((~(eqv = word 0) /\ ~(bubble_en = word 0) /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
                 ==> eq_uf_mem uf cap_uf uf_fn s /\ eq_touched_mem touched cap_uf tch_fn s)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
            ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x26f)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 623 = pc + 3536`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
            ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s4:x86state` THEN ASM_REWRITE_TAC[] THEN
            FINISH_MEM_EQ_PC_TAC "pc_ur";
            UR_EPILOGUE_DISCHARGE `word 1:int64`
          ];
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0e05`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RAX s = arc /\ read RBX s = vm /\ read RBP s = eqv /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
                read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_trail_mem vm trail_p ntrail captrail ts to s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_seen_mem seen nnodes sn1 s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                   eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                   (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                   (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                    ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
            ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x26f)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 623 = pc + 3536`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN ASM_REWRITE_TAC[] THEN
            FINISH_MEM_EQ_PC_TAC "pc_ur";
            SUBGOAL_THEN `eq_unify_rollback_halts cc_steps eqv bubble_en uf cap_uf active_apps touched
                            nnodes neq_pairs kind_fn val_fn nargs_fn args_fn argv_fn
                            bind_p env_p capbind capenv eqp_l eqp_r act_fn
                            mark ntrail ts to bind_fn env_fn uf_fn tch_fn arc` ASSUME_TAC THENL
            [ASM_MESON_TAC[]; ALL_TAC] THEN
            UR_RB_CALL `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
              `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `sg1:int32` `sn1:int32->int32` `fl1:int64`
              `uf_fn:int32->int32` `tch_fn:int32->int32` `arc:int64`
          ]
        ]
      ];
      (* Rational profile (or eqv = NULL): return 1 immediately *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0e39`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RAX s = word 1 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_trail_mem vm trail_p ntrail captrail ts to s /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
            eq_seen_mem seen nnodes seen_fn s /\
            ((~(eqv = word 0) /\ ~(bubble_en = word 0) /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
             ==> eq_uf_mem uf cap_uf uf_fn s /\ eq_touched_mem touched cap_uf tch_fn s)` THEN
      CONJ_TAC THENL [
        ASM_CASES_TAC `eqv:int64 = word 0` THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x04a)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 74 = pc + 2987`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
          ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s6:x86state` THEN ASM_REWRITE_TAC[] THEN
          FINISH_MEM_EQ_PC_TAC "pc_ur";
          SUBGOAL_THEN `~(rational_en:int32 = word 0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
          TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x04a)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 74 = pc + 2987`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--8) THEN
          ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s8:x86state` THEN ASM_REWRITE_TAC[] THEN
          FINISH_MEM_EQ_PC_TAC "pc_ur"
        ];
        UR_EPILOGUE_DISCHARGE `word 1:int64`
      ]
    ];
    (* Case 2: ps = CONS p rest *)
    RULE_ASSUM_TAC (REWRITE_RULE[ALL]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 * SUC (LENGTH (rest:(int32#int32)list)) <= val (capwork:int64) /\ 2 * LENGTH rest <= val capwork` STRIP_ASSUME_TAC THENL
    [FIRST_ASSUM (MP_TAC o REWRITE_RULE[LENGTH] o check (fun th -> is_comb (concl th) && can (find_term ((=) `capwork:int64`)) (concl th) && can (find_term ((=) `CONS:(int32#int32)->(int32#int32)list->(int32#int32)list`)) (concl th) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) && not (can (find_term (fun t -> is_const t && let n = fst (dest_const t) in String.length n >= 6 && String.sub n (String.length n - 6) 6 = "_halts")) (concl th)))) THEN ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `a0:int32 = FST (p:int32#int32)` THEN
    ABBREV_TAC `b0:int32 = SND (p:int32#int32)` THEN
    SUBGOAL_THEN `val (a0:int32) < val (nnodes:int32) /\ val (b0:int32) < val (nnodes:int32) /\
                  ~(word (2 * LENGTH (CONS (p:int32#int32) rest)):int64 = word 0) /\
                  word_sub (word (2 * LENGTH (CONS p rest)):int64) (word 2) = word (2 * LENGTH rest)`
      STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THENL [
       EXPAND_TAC "a0" THEN FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `p:int32#int32`)) (concl th) && can (find_term ((=) `nnodes:int32`)) (concl th))) THEN
       SPEC_TAC (`p:int32#int32`, `q:int32#int32`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN SIMP_TAC[FST; SND];
       EXPAND_TAC "b0" THEN FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `p:int32#int32`)) (concl th) && can (find_term ((=) `nnodes:int32`)) (concl th))) THEN
       SPEC_TAC (`p:int32#int32`, `q:int32#int32`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN SIMP_TAC[FST; SND];
       REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_64; LENGTH] THEN
       SUBGOAL_THEN `(2 * SUC (LENGTH (rest:(int32#int32)list))) MOD 2 EXP 64 = 2 * SUC (LENGTH rest)` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC; ARITH_TAC];
       REWRITE_TAC[LENGTH; ARITH_RULE `2 * SUC n = 2 * n + 2`; WORD_ADD] THEN CONV_TAC WORD_RULE
     ]; ALL_TAC] THEN
    (* Step 2A: call .Leq_fuel_tick -> pc + 0x0bbc *)
    ABBREV_TAC `ft_ok = ~(~(fuel_en:int32 = word 0) /\ fuel:int64 = word 0)` THEN
    ABBREV_TAC `fuel1:int64 = if ~(fuel_en:int32 = word 0) /\ ~(fuel:int64 = word 0) then word_sub fuel (word 1) else fuel` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0bbc`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 72) /\
          read EAX s = (if ft_ok then word 1 else word 0) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R14 s = word (2 * LENGTH (CONS p rest)) /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
          eq_trail_mem vm trail_p ntrail captrail ts to s /\
          eq_work_pairs_mem work (CONS p rest) s /\
          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
          eq_seen_mem seen nnodes seen_fn s /\
          (~(eqv = word 0) ==>
             read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
             read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
             eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
             eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
             (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

             (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

              ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc:num`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 80) /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0bbc) /\
            read RDI s = vm /\ read RBX s = vm /\ read RBP s = eqv /\
            read R14 s = word (2 * LENGTH (CONS p rest)) /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_trail_mem vm trail_p ntrail captrail ts to s /\
            eq_work_pairs_mem work (CONS p rest) s /\
            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
            eq_seen_mem seen nnodes seen_fn s /\
            (~(eqv = word 0) ==>
               read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
               read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
               eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
               eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
               (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

               (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x04a)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 74 = pc + 2987`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        PRESERVE_EQ_CC_TAIL_TAC;
        (* Call TCALC_X86_EQ_FUEL_TICK_CORRECT *)
        RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `fuel:int64`;
                       `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0bbc):int64`] TCALC_X86_EQ_FUEL_TICK_CORRECT) THEN
        ANTS_TAC THENL [REWRITE_TAC (stack_frame_rews `224`) THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_0] THEN
          MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EQ_FUEL_TICK) THEN ASM_REWRITE_TAC[];
          SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["ft_ok"; "fuel1"] THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (fun (_, w as gl) ->
            if is_eq w && lhs w = `read EAX s1` then
              (REWRITE_TAC[EAX; READ_COMPONENT_COMPOSE; bottom_32; bottomhalf; READ_SUBWORD; DIMINDEX_32; WORD_SUBWORD_ZX32] THEN
               ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC WORD_BLAST THEN NO_TAC) gl
            else failwith "not_eax") THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          PRESERVE_EQ_CC_TAIL_TAC
        ]
      ];
      (* Branch on budget exhaustion *)
      ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ fuel:int64 = word 0` THENL [
        POP_ASSUM (fun h -> ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
        SUBGOAL_THEN `~ft_ok /\ fuel1:int64 = fuel` STRIP_ASSUME_TAC THENL
        [MAP_EVERY UNABBREV_TAC ["ft_ok"; "fuel1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x0e05`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 72) /\
              read RAX s = word 0xfffffffffffffffe /\ read RBX s = vm /\ read RBP s = eqv /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_trail_mem vm trail_p ntrail captrail ts to s /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
              eq_seen_mem seen nnodes seen_fn s /\
              (~(eqv = word 0) ==>
                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                 eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                 eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                 (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                 (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                  ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
        CONJ_TAC THENL [
          GHOST_INTRO_TAC `rax_v:int64` `read RAX` THEN
          ENSURES_INIT_TAC "s0" THEN EXTRACT_REG32_TAC `read EAX s0` EAX `read RAX s0` THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x05b)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 91 = pc + 3004`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM32; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
          ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s4:x86state` THEN ASM_REWRITE_TAC[] THEN
          FINISH_MEM_EQ_PC_TAC "pc_ur";
          UR_RB_CALL `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
            `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel:int64`
            `uf_fn:int32->int32` `tch_fn:int32->int32` `word 0xfffffffffffffffe:int64`
        ];
        (* Fuel OK: pop (a0, b0), deref both -> x = df a0, y = df b0, reach pc + 0x0beb *)
        SUBGOAL_THEN `ft_ok /\ fuel1 = (if ~(fuel_en:int32 = word 0) then word_sub (fuel:int64) (word 1) else fuel)`
          STRIP_ASSUME_TAC THENL
        [MAP_EVERY UNABBREV_TAC ["ft_ok"; "fuel1"] THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `x:int32 = df (a0:int32)` THEN
        ABBREV_TAC `y:int32 = df (b0:int32)` THEN
        SUBGOAL_THEN `val (x:int32) < val (nnodes:int32) /\ val (y:int32) < val (nnodes:int32)` STRIP_ASSUME_TAC THENL
        [MAP_EVERY EXPAND_TAC ["x"; "y"; "df"] THEN
         FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th))) THEN
         CONJ_TAC THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        (* Step through pop + deref a0 + deref b0 to pc + 0x0bee (cmp %r13d, %r12d) *)
        ENSURES_SEQUENCE_TAC `pc + 0x0bee`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 72) /\
              read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = word_zx x /\ read R13 s = word_zx y /\
              read R14 s = word (2 * LENGTH rest) /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_trail_mem vm trail_p ntrail captrail ts to s /\
              eq_work_pairs_mem work rest s /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
              eq_seen_mem seen nnodes seen_fn s /\
              (~(eqv = word 0) ==>
                 read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                 eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                 eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                 (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                 (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                  ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
        CONJ_TAC THENL [
          (* Sub-step 1: deref a0 -> pc + 0x0bdd *)
          ENSURES_SEQUENCE_TAC `pc + 0x0bdd`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RAX s = word_zx x /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R14 s = word (2 * LENGTH rest) /\
                read R15 s = word_zx b0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_trail_mem vm trail_p ntrail captrail ts to s /\
                eq_work_pairs_mem work rest s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_seen_mem seen nnodes seen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                   eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                   (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                   (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                    ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x0028`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 80) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0bdd) /\
                  read RDI s = vm /\ read ESI s = a0 /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R14 s = word (2 * LENGTH rest) /\
                  read R15 s = word_zx b0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_trail_mem vm trail_p ntrail captrail ts to s /\
                  eq_work_pairs_mem work rest s /\
                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  eq_seen_mem seen nnodes seen_fn s /\
                  (~(eqv = word 0) ==>
                     read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                     eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                     eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                     (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                     (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                      ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
            CONJ_TAC THENL [
              GHOST_INTRO_TAC `rax_v:int64` `read RAX` THEN
              ENSURES_INIT_TAC "s0" THEN EXTRACT_REG32_TAC `read EAX s0` EAX `read RAX s0` THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              SUBGOAL_THEN `(p:int32#int32) = (a0, b0)` (fun hp ->
                FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_work_pairs_mem`)) (concl th) then
                  STRIP_ASSUME_TAC (MATCH_MP EQ_WORK_PAIRS_TOP_POP (REWRITE_RULE[hp] th))
                else fail())) THENL
              [MAP_EVERY EXPAND_TAC ["a0"; "b0"] THEN REWRITE_TAC[PAIR]; ALL_TAC] THEN
              SUBGOAL_THEN `val (word (2 * LENGTH (rest:(int32#int32)list)):int64) = 2 * LENGTH rest /\
                            4 * (2 * LENGTH rest) = 8 * LENGTH rest /\
                            word_add (word_add work (word (8 * LENGTH rest))) (word 4) =
                            word_add work (word (8 * LENGTH rest + 4)) /\
                            word_add (word_add work (word (4 * (2 * LENGTH rest)))) (word 4) =
                            word_add work (word (8 * LENGTH rest + 4))` STRIP_ASSUME_TAC THENL
              [REPEAT CONJ_TAC THENL [
                 REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
                 ARITH_TAC;
                 REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
                 REWRITE_TAC[WORD_ADD; ARITH_RULE `4 * (2 * n) = 8 * n`] THEN CONV_TAC WORD_RULE
               ]; ALL_TAC] THEN
              ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x05b)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 91 = pc + 3004`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--8) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th) && can (find_term ((=) `rest:(int32#int32)list`)) (concl th) && not (can (find_term ((=) `CONS:(int32#int32)->(int32#int32)list->(int32#int32)list`)) (concl th)))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              PRESERVE_EQ_CC_TAIL_TAC;
              (* Call TCALC_X86_EQ_DEREF_CORRECT for a0 *)
              MP_TAC (SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                 `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
                 `a0:int32`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0bdd):int64`] TCALC_X86_EQ_DEREF_CORRECT) THEN
              ANTS_TAC THENL [
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th))) THEN ASM_REWRITE_TAC[];
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
              ] THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC BYTES_LOADED_EQ_DEREF THEN ASM_REWRITE_TAC[];
                SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN FORWARD_MEM_EQ_TAC `s1:x86state` THEN
                EXPAND_TAC "x" THEN EXPAND_TAC "df" THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC)
              ]
            ];
            (* Sub-step 2: deref b0 -> pc + 0x0bee *)
            ENSURES_SEQUENCE_TAC `pc + 0x0beb`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 72) /\
                  read RAX s = word_zx y /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R12 s = word_zx x /\ read R14 s = word (2 * LENGTH rest) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_trail_mem vm trail_p ntrail captrail ts to s /\
                  eq_work_pairs_mem work rest s /\
                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  eq_seen_mem seen nnodes seen_fn s /\
                  (~(eqv = word 0) ==>
                     read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                     eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                     eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                     (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                     (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                      ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x0028`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 80) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0beb) /\
                    read RDI s = vm /\ read ESI s = b0 /\
                    read RBX s = vm /\ read RBP s = eqv /\
                    read R12 s = word_zx x /\ read R14 s = word (2 * LENGTH rest) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                    eq_trail_mem vm trail_p ntrail captrail ts to s /\
                    eq_work_pairs_mem work rest s /\
                    eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                    eq_seen_mem seen nnodes seen_fn s /\
                    (~(eqv = word 0) ==>
                       read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                       read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                       eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                       eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                       (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                       (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                        ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x07c)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 124 = pc + 3037`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--4) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                PRESERVE_EQ_CC_TAIL_TAC;
                MP_TAC (SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                   `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
                   `b0:int32`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0beb):int64`] TCALC_X86_EQ_DEREF_CORRECT) THEN
                ANTS_TAC THENL [
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th))) THEN ASM_REWRITE_TAC[];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                ] THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                  MATCH_MP_TAC BYTES_LOADED_EQ_DEREF THEN ASM_REWRITE_TAC[];
                  SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  NORM_STACK_ASSUMS_TAC THEN FORWARD_MEM_EQ_TAC `s1:x86state` THEN
                  EXPAND_TAC "y" THEN EXPAND_TAC "df" THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                ]
              ];
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
              ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x08a)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 138 = pc + 3051`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [1] THEN
              ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s1:x86state` THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
            ]
          ];
          (* At pc + 0x0bee: branch on x = y, cc_equiv, has_apply, vars, rigid-rigid, clash *)
          ASM_CASES_TAC `x:int32 = y` THENL [
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0bab`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 72) /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R14 s = word (2 * LENGTH rest) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_trail_mem vm trail_p ntrail captrail ts to s /\
                  eq_work_pairs_mem work rest s /\
                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  eq_seen_mem seen nnodes seen_fn s /\
                  (~(eqv = word 0) ==>
                     read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                     eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                     eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                     (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                     (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                      ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
              ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x08d)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 141 = pc + 3054`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
              UR_IH_CALL `rest:(int32#int32)list` `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                `uf_fn:int32->int32` `tch_fn:int32->int32`
            ];
            (* x != y: check optional cc_equiv -> either loop or reach .Lur_no_bub (pc + 0x0c11) *)
            ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `~(eqv:int64 = word 0) /\ ~(bubble_en:int32 = word 0) /\ eq_cc_equiv_spec bubble_en uf cap_uf uf_fn x y` THENL [
              POP_ASSUM (fun h -> ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
              ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x0bab`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 72) /\
                    read RBX s = vm /\ read RBP s = eqv /\
                    read R14 s = word (2 * LENGTH rest) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                    eq_trail_mem vm trail_p ntrail captrail ts to s /\
                    eq_work_pairs_mem work rest s /\
                    eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                    eq_seen_mem seen nnodes seen_fn s /\
                    (~(eqv = word 0) ==>
                       read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                       read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                       eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                       eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                       (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                       (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                        ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
              CONJ_TAC THENL [
                ENSURES_SEQUENCE_TAC `pc + 0x0c0c`
                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RSP s = word_sub stackpointer (word 72) /\
                      read RAX s = word 1 /\
                      read RBX s = vm /\ read RBP s = eqv /\
                      read R14 s = word (2 * LENGTH rest) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                      eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                      eq_trail_mem vm trail_p ntrail captrail ts to s /\
                      eq_work_pairs_mem work rest s /\
                      eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                      eq_seen_mem seen nnodes seen_fn s /\
                      (~(eqv = word 0) ==>
                         read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                         read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                         eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                         eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                         (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                         (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                          ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0x0628`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 80) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0c0c) /\
                        read RDI s = eqv /\ read ESI s = x /\ read EDX s = y /\
                        read RBX s = vm /\ read RBP s = eqv /\
                        read R14 s = word (2 * LENGTH rest) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                        eq_trail_mem vm trail_p ntrail captrail ts to s /\
                        eq_work_pairs_mem work rest s /\
                        eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                        eq_seen_mem seen nnodes seen_fn s /\
                        read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                        read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                        eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                        eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                        (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                        (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                         ==> eq_touched_mem touched cap_uf tch_fn s)` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                    UNIFY_UNPACK_NONOVERLAP_TAC THEN
                    TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
                    ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x08d)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 141 = pc + 3054`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--10) THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                    SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 224), 232) (eqv:int64, 96) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (eq_pairs:int64, 8 * val (neq_pairs:int64)) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (uf:int64, 4 * val (cap_uf:int64))` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
                    TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    PRESERVE_EQ_CC_TAIL_TAC;
                    (* Call TCALC_X86_EQ_CC_EQUIV_CORRECT *)
                    GHOST_INTRO_TAC `r12_c:int64` `read R12` THEN GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
                    MP_TAC (SPECL [`pc:num`; `eqv:int64`; `uf:int64`; `cap_uf:int64`; `bubble_en:int32`;
                                   `uf_fn:int32->int32`; `x:int32`; `y:int32`;
                                   `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0c0c):int64`;
                                   `vm:int64`; `eqv:int64`; `r12_c:int64`; `r13_c:int64`] TCALC_X86_EQ_CC_EQUIV_CORRECT) THEN
                    ANTS_TAC THENL [
                      RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      REWRITE_TAC (stack_frame_rews `224`) THEN REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN NONOVERLAPPING_TAC;
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                    ] THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN
                      ASM_SIMP_TAC[];
                      REWRITE_TAC (stack_frame_rews `224`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                      NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      PRESERVE_EQ_CC_TAIL_TAC
                    ]
                  ];
                  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                  ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x0ab)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 171 = pc + 3084`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                  ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                ];
                UR_IH_CALL `rest:(int32#int32)list` `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                  `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                  `uf_fn:int32->int32` `tch_fn:int32->int32`
              ];
              (* Not cc_equiv: reach .Lur_no_bub (pc + 0x0c11) *)
              ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x0c11`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 72) /\
                    read RBX s = vm /\ read RBP s = eqv /\
                    read R12 s = word_zx x /\ read R13 s = word_zx y /\
                    read R14 s = word (2 * LENGTH rest) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                    eq_trail_mem vm trail_p ntrail captrail ts to s /\
                    eq_work_pairs_mem work rest s /\
                    eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                    eq_seen_mem seen nnodes seen_fn s /\
                    (~(eqv = word 0) ==>
                       read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                       read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                       eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                       eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                       (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                       (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                        ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
              CONJ_TAC THENL [
                ASM_CASES_TAC `eqv:int64 = word 0` THENL [
                  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                  ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x08d)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 141 = pc + 3054`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s4:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                  ASM_CASES_TAC `bubble_en:int32 = word 0` THENL [
                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                    TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
                    ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x08d)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 141 = pc + 3054`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                    ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s6:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                    (* Call cc_equiv -> returns 0 -> falls through to 0x0c11 *)
                    SUBGOAL_THEN `~eq_cc_equiv_spec bubble_en uf cap_uf uf_fn x y` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x0c0c`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 72) /\
                          read RAX s = word 0 /\
                          read RBX s = vm /\ read RBP s = eqv /\
                          read R12 s = word_zx x /\ read R13 s = word_zx y /\
                          read R14 s = word (2 * LENGTH rest) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                          eq_trail_mem vm trail_p ntrail captrail ts to s /\
                          eq_work_pairs_mem work rest s /\
                          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                          eq_seen_mem seen nnodes seen_fn s /\
                          (~(eqv = word 0) ==>
                             read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                             read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                             eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                             eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                             (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                             (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                              ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                    CONJ_TAC THENL [
                      ENSURES_SEQUENCE_TAC `pc + 0x0628`
                       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                            read RSP s = word_sub stackpointer (word 80) /\
                            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0c0c) /\
                            read RDI s = eqv /\ read ESI s = x /\ read EDX s = y /\
                            read RBX s = vm /\ read RBP s = eqv /\
                            read R12 s = word_zx x /\ read R13 s = word_zx y /\
                            read R14 s = word (2 * LENGTH rest) /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                            read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                            eq_trail_mem vm trail_p ntrail captrail ts to s /\
                            eq_work_pairs_mem work rest s /\
                            eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                            eq_seen_mem seen nnodes seen_fn s /\
                            read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                            read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                            eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                            (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                            (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                             ==> eq_touched_mem touched cap_uf tch_fn s)` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                        TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
                        ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x08d)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 141 = pc + 3054`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--10) THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                        SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 224), 232) (eqv:int64, 96) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (eq_pairs:int64, 8 * val (neq_pairs:int64)) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (uf:int64, 4 * val (cap_uf:int64))` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
                        TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        PRESERVE_EQ_CC_TAIL_TAC;
                        MP_TAC (SPECL [`pc:num`; `eqv:int64`; `uf:int64`; `cap_uf:int64`; `bubble_en:int32`;
                                       `uf_fn:int32->int32`; `x:int32`; `y:int32`;
                                       `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0c0c):int64`;
                                       `vm:int64`; `eqv:int64`; `word_zx (x:int32):int64`; `word_zx (y:int32):int64`] TCALC_X86_EQ_CC_EQUIV_CORRECT) THEN
                        ANTS_TAC THENL [
                          RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                          REWRITE_TAC (stack_frame_rews `224`) THEN REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN NONOVERLAPPING_TAC;
                          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                        ] THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN
                          ASM_SIMP_TAC[];
                          REWRITE_TAC (stack_frame_rews `224`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                          NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                          ASM_REWRITE_TAC[] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          PRESERVE_EQ_CC_TAIL_TAC
                        ]
                      ];
                      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                      ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x0ab)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 171 = pc + 3084`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                      ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                    ]
                  ]
                ];
                (* At .Lur_no_bub (pc + 0x0c11): check FLAG_HAS_APPLY *)
                ASM_CASES_TAC `~(word_and (word_or (flags_fn (x:int32)) (flags_fn (y:int32))) (word 16:byte) = word 0)` THENL [
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x0e05`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 72) /\
                        read RAX s = word 0xfffffffffffffff9 /\ read RBX s = vm /\ read RBP s = eqv /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                        eq_trail_mem vm trail_p ntrail captrail ts to s /\
                        eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                        eq_seen_mem seen nnodes seen_fn s /\
                        (~(eqv = word 0) ==>
                           read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                           eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                           eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                           (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                           (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                            ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                    FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                      let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                      STRIP_ASSUME_TAC d THEN
                      STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                      STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`))
                    else fail()) THEN
                    ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x0b0)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 176 = pc + 3089`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--8) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--12) THEN
                    RESOLVE_RIP_TAC[EQ_BYTE_HAS_APPLY; VAL_EQ_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (13--14) THEN
                    ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s14:x86state` THEN ASM_REWRITE_TAC[] THEN
                    FINISH_MEM_EQ_PC_TAC "pc_ur";
                    UR_RB_CALL `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                      `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                      `uf_fn:int32->int32` `tch_fn:int32->int32` `word 0xfffffffffffffff9:int64`
                  ];
                  (* No @apply: step to 0x0c6c (.Lur_var_disp) with R10=xvar, R11=yvar *)
                  ASM_REWRITE_TAC[] THEN
                  ABBREV_TAC `xvar <=> kind_fn (x:int32) = word 3 \/ kind_fn x = word 4` THEN
                  ABBREV_TAC `yvar <=> kind_fn (y:int32) = word 3 \/ kind_fn y = word 4` THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x0c6c`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 72) /\
                        read RBX s = vm /\ read RBP s = eqv /\
                        read R12 s = word_zx x /\ read R13 s = word_zx y /\
                        read R14 s = word (2 * LENGTH rest) /\
                        read R8 s = word_add nodes (word (40 * val x)) /\
                        read R9 s = word_add nodes (word (40 * val y)) /\
                        read RCX s = word_zx (kind_fn x) /\ read RDX s = word_zx (kind_fn y) /\
                        read R10 s = (if xvar then word 1 else word 0) /\
                        read R11 s = (if yvar then word 1 else word 0) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                        eq_trail_mem vm trail_p ntrail captrail ts to s /\
                        eq_work_pairs_mem work rest s /\
                        eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                        eq_seen_mem seen nnodes seen_fn s /\
                        (~(eqv = word 0) ==>
                           read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                           read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                           eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                           eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                           (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                           (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                            ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc + 0x0c59`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 72) /\
                          read RBX s = vm /\ read RBP s = eqv /\
                          read R12 s = word_zx x /\ read R13 s = word_zx y /\
                          read R14 s = word (2 * LENGTH rest) /\
                          read R8 s = word_add nodes (word (40 * val x)) /\
                          read R9 s = word_add nodes (word (40 * val y)) /\
                          read RCX s = word_zx (kind_fn x) /\ read RDX s = word_zx (kind_fn y) /\
                          read R10 s = (if xvar then word 1 else word 0) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                          eq_trail_mem vm trail_p ntrail captrail ts to s /\
                          eq_work_pairs_mem work rest s /\
                          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                          eq_seen_mem seen nnodes seen_fn s /\
                          (~(eqv = word 0) ==>
                             read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                             read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                             eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                             eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                             (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                             (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                              ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                    CONJ_TAC THENL [
                      ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = word 3` THENL [
                        SUBGOAL_THEN `xvar:bool` ASSUME_TAC THENL [EXPAND_DROP_TAC "xvar" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                        FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                          let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in STRIP_ASSUME_TAC d THEN
                          STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                          STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`)) else fail()) THEN
                        ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x0b0)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 176 = pc + 3089`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--8) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--12) THEN
                        RESOLVE_RIP_TAC[EQ_BYTE_HAS_APPLY; VAL_WORD_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (13--17) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_3] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [18] THEN
                        ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s18:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                        ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = word 4` THENL [
                          SUBGOAL_THEN `xvar:bool` ASSUME_TAC THENL [EXPAND_DROP_TAC "xvar" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                          FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                            let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in STRIP_ASSUME_TAC d THEN
                            STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                            STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`)) else fail()) THEN
                          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x0b0)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 176 = pc + 3089`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--8) THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--12) THEN
                          RESOLVE_RIP_TAC[EQ_BYTE_HAS_APPLY; VAL_WORD_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (13--17) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_3] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (18--19) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [20] THEN
                          ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s20:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                          SUBGOAL_THEN `~xvar` ASSUME_TAC THENL [EXPAND_DROP_TAC "xvar" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                          FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                            let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in STRIP_ASSUME_TAC d THEN
                            STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                            STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`)) else fail()) THEN
                          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x0b0)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 176 = pc + 3089`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--8) THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--12) THEN
                          RESOLVE_RIP_TAC[EQ_BYTE_HAS_APPLY; VAL_WORD_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (13--17) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_3] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (18--19) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
                          ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s19:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                        ]
                      ];
                      (* Set R11 = yvar from pc + 0x0c59 to pc + 0x0c6c *)
                      ASM_CASES_TAC `(kind_fn:int32->byte) (y:int32) = word 3` THENL [
                        SUBGOAL_THEN `yvar:bool` ASSUME_TAC THENL [EXPAND_DROP_TAC "yvar" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                        ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x0f8)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 248 = pc + 3161`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--3) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_3] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [4] THEN
                        ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s4:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                        ASM_CASES_TAC `(kind_fn:int32->byte) (y:int32) = word 4` THENL [
                          SUBGOAL_THEN `yvar:bool` ASSUME_TAC THENL [EXPAND_DROP_TAC "yvar" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x0f8)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 248 = pc + 3161`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--3) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_3] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (4--5) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [6] THEN
                          ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s6:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                          SUBGOAL_THEN `~yvar` ASSUME_TAC THENL [EXPAND_DROP_TAC "yvar" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x0f8)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 248 = pc + 3161`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--3) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_3] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (4--5) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_4] THEN
                          ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s5:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                        ]
                      ]
                    ];
                    (* At .Lur_var_disp (pc + 0x0c6c): dispatch var-binding vs rigid-rigid *)
                    ASM_CASES_TAC `xvar \/ yvar` THENL [
                      ASM_REWRITE_TAC[] THEN
                      ABBREV_TAC `bind_x_first <=> if xvar /\ yvar then eq_bind_first_spec kind_fn val_fn x y else xvar` THEN
                      ABBREV_TAC `vt:int32 = if bind_x_first then x else y` THEN
                      ABBREV_TAC `vv:int32 = if bind_x_first then y else x` THEN
                      SUBGOAL_THEN `val (vt:int32) < val (nnodes:int32) /\ val (vv:int32) < val (nnodes:int32) /\
                                    ((kind_fn:int32->byte) vt = word 3 \/ kind_fn vt = word 4)` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
                      [MAP_EVERY UNABBREV_TAC ["vt"; "vv"; "bind_x_first"; "xvar"; "yvar"] THEN
                       FIRST_ASSUM (fun h ->
                         if is_disj (concl h) && can (find_term ((=) `word 3:byte`)) (concl h)
                         then DISJ_CASES_TAC h else fail()) THENL
                       [ASM_CASES_TAC `(kind_fn:int32->byte) (y:int32) = word 3 \/ kind_fn y = word 4`;
                        ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = word 3 \/ kind_fn x = word 4`] THEN
                       ASM_REWRITE_TAC[] THEN
                       ASM_CASES_TAC `eq_bind_first_spec kind_fn val_fn (x:int32) (y:int32)` THEN
                       ASM_REWRITE_TAC[]; ALL_TAC] THEN
                      ABBREV_TAC `br = eq_bind_node_spec kind_fn val_fn ntrail captrail ts to bind_fn env_fn vt vv` THEN
                      ABBREV_TUPLE_TAC "br" ["brc"; "nt1"; "ts1"; "to1"; "b1"; "e1"] THEN
                      MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`; `nnodes:int32`; `capbind:int32`; `capenv:int32`;
                                     `ntrail:num`; `captrail:num`; `ts:num->int32`; `to:num->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
                                     `vt:int32`; `vv:int32`] EQ_BIND_NODE_WF_EXACT) THEN
                      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
                      SUBGOAL_THEN `nt1 <= captrail` ASSUME_TAC THENL
                      [FIRST_X_ASSUM (fun h -> if is_disj (concl h) && can (find_term ((=) `captrail:num`)) (concl h)
                                               then DISJ_CASES_TAC h THEN SAFE_ARITH_TAC else fail()); ALL_TAC] THEN
                      (* Step through var dispatch + bind_node to either 0x0e05 (if brc < 0) or 0x0bab (else) *)
                      (let DO_BIND_NODE_AT call_off ret_off vt_tm vv_tm =
                        ENSURES_SEQUENCE_TAC ret_off
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 72) /\
                              read RAX s = brc /\ read RBX s = vm /\ read RBP s = eqv /\
                              read R14 s = word (2 * LENGTH rest) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                              eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
                              eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
                              eq_work_pairs_mem work rest s /\
                              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                              eq_seen_mem seen nnodes seen_fn s /\
                              (~(eqv = word 0) ==>
                                 read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                 eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                 eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                 (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                 (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                  ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                        CONJ_TAC THENL [
                          ENSURES_SEQUENCE_TAC `pc + 0x028b`
                           (subst [ret_off, `ret_off_v:num`; vt_tm, `vt_v:int32`; vv_tm, `vv_v:int32`]
                           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                read RSP s = word_sub stackpointer (word 80) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word ret_off_v /\
                                read RDI s = vm /\ read ESI s = vt_v /\ read EDX s = vv_v /\
                                read RBX s = vm /\ read RBP s = eqv /\
                                read R14 s = word (2 * LENGTH rest) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                eq_work_pairs_mem work rest s /\
                                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                eq_seen_mem seen nnodes seen_fn s /\
                                (~(eqv = word 0) ==>
                                   read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                   eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                   eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                   (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                   (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                    ==> eq_touched_mem touched cap_uf tch_fn s))`) THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                            RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                            ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                            SUBGOAL_THEN (mk_eq (`read RIP s0`, mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc_ur:num` call_off)))
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--4) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            PRESERVE_EQ_CC_TAIL_TAC;
                            (* Call TCALC_X86_EQ_BIND_NODE_CORRECT *)
                            RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                            MP_TAC (SPECL
                              [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `trail_p:int64`; `bind_p:int64`; `env_p:int64`;
                               `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `ntrail:num`; `captrail:num`;
                               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                               `val_fn:int32->int64`; `argv_fn:int32->int32`;
                               `ts:num->int32`; `to:num->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
                               vt_tm; vv_tm; `word_sub (stackpointer:int64) (word 80)`; mk_comb (`word:num->int64`, ret_off)]
                              TCALC_X86_EQ_BIND_NODE_CORRECT) THEN
                            ANTS_TAC THENL [
                              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                              TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
                              TRY (REWRITE_TAC (stack_frame_rews `224`) THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
                              ASM_MESON_TAC[];
                              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                            ] THEN
                            REPEAT CONJ_TAC THENL [
                              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                              CONJ_TAC THENL [MATCH_MP_TAC BYTES_LOADED_EQ_BIND_NODE THEN ASM_REWRITE_TAC[];
                                              FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[]];
                              SAFE_SUBSUMED_MAYCHANGE_TAC;
                              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                              NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["brc"; "nt1"; "ts1"; "to1"; "b1"; "e1"; "br"] THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              PRESERVE_EQ_CC_TAIL_TAC
                            ]
                          ];
                          (* After bind_node returns at ret_off: test rax; js 0xe05; jmp 0xbab *)
                          ASM_CASES_TAC `ival (brc:int64) < &0` THENL [
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x0e05`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
                                  read RAX s = brc /\ read RBX s = vm /\ read RBP s = eqv /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
                                  eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
                                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                  eq_seen_mem seen nnodes seen_fn s /\
                                  (~(eqv = word 0) ==>
                                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                     eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                     eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                     (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                     (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                      ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                              ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                              SUBGOAL_THEN (mk_eq (`read RIP s0`, mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc_ur:num` (if ret_off = `pc + 0x0cb2` then `0x151` else `0x135`))))
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                              ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN ASM_REWRITE_TAC[] THEN
                              FINISH_MEM_EQ_PC_TAC "pc_ur";
                              UR_RB_CALL `nt1:num` `ts1:num->int32` `to1:num->int32` `b1:num->int32` `e1:num->int32`
                                `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                `uf_fn:int32->int32` `tch_fn:int32->int32` `brc:int64`
                            ];
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x0bab`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
                                  read RBX s = vm /\ read RBP s = eqv /\
                                  read R14 s = word (2 * LENGTH rest) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
                                  eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
                                  eq_work_pairs_mem work rest s /\
                                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                  eq_seen_mem seen nnodes seen_fn s /\
                                  (~(eqv = word 0) ==>
                                     read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                     eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                     eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                     (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                     (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                      ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                              ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                              SUBGOAL_THEN (mk_eq (`read RIP s0`, mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc_ur:num` (if ret_off = `pc + 0x0cb2` then `0x151` else `0x135`))))
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [3] THEN
                              ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s3:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                              UR_IH_CALL `rest:(int32#int32)list` `nt1:num` `ts1:num->int32` `to1:num->int32` `b1:num->int32` `e1:num->int32`
                                `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                `uf_fn:int32->int32` `tch_fn:int32->int32`
                            ]
                          ]
                        ] in
                      (* Route from 0x0c6c to 0x0ca4 (if bind_x_first) or 0x0c88 (if ~bind_x_first) *)
                      ASM_CASES_TAC `bind_x_first:bool` THENL [
                        SUBGOAL_THEN `vt:int32 = x /\ vv:int32 = y` STRIP_ASSUME_TAC THENL [MAP_EVERY UNABBREV_TAC ["vt"; "vv"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x0ca4`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 72) /\
                              read RBX s = vm /\ read RBP s = eqv /\
                              read R12 s = word_zx x /\ read R13 s = word_zx y /\
                              read R14 s = word (2 * LENGTH rest) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                              eq_trail_mem vm trail_p ntrail captrail ts to s /\
                              eq_work_pairs_mem work rest s /\
                              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                              eq_seen_mem seen nnodes seen_fn s /\
                              (~(eqv = word 0) ==>
                                 read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                 eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                 eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                 (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                 (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                  ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                        CONJ_TAC THENL [
                          SUBGOAL_THEN `xvar:bool` ASSUME_TAC THENL [UNDISCH_TAC `bind_x_first:bool` THEN EXPAND_TAC "bind_x_first" THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
                          ASM_CASES_TAC `yvar:bool` THENL [
                            (* Both vars and bind_first = T *)
                            SUBGOAL_THEN `eq_bind_first_spec kind_fn val_fn x y` ASSUME_TAC THENL [UNDISCH_TAC `bind_x_first:bool` THEN EXPAND_DROP_TAC "bind_x_first" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x0c84`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
                                  read RAX s = word 1 /\
                                  read RBX s = vm /\ read RBP s = eqv /\
                                  read R12 s = word_zx x /\ read R13 s = word_zx y /\
                                  read R14 s = word (2 * LENGTH rest) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                  eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                  eq_work_pairs_mem work rest s /\
                                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                  eq_seen_mem seen nnodes seen_fn s /\
                                  (~(eqv = word 0) ==>
                                     read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                     eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                     eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                     (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                     (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                      ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                            CONJ_TAC THENL [
                              ENSURES_SEQUENCE_TAC `pc + 0x0249`
                               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                    read RSP s = word_sub stackpointer (word 80) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0c84) /\
                                    read RDI s = vm /\ read ESI s = x /\ read EDX s = y /\
                                    read RBX s = vm /\ read RBP s = eqv /\
                                    read R12 s = word_zx x /\ read R13 s = word_zx y /\
                                    read R14 s = word (2 * LENGTH rest) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                    read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                    eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                    eq_work_pairs_mem work rest s /\
                                    eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                    eq_seen_mem seen nnodes seen_fn s /\
                                    (~(eqv = word 0) ==>
                                       read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                       read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                       eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                       eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                       (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                       (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                        ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x10b)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 267 = pc + 3180`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--8) THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                PRESERVE_EQ_CC_TAIL_TAC;
                                MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `nnodes:int32`; `nargv:num`;
                                               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                                               `val_fn:int32->int64`; `argv_fn:int32->int32`; `x:int32`; `y:int32`;
                                               `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0c84):int64`] TCALC_X86_EQ_BIND_FIRST_CORRECT) THEN
                                ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                REPEAT CONJ_TAC THENL [
                                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                  MATCH_MP_TAC BYTES_LOADED_EQ_BIND_FIRST THEN ASM_REWRITE_TAC[];
                                  SAFE_SUBSUMED_MAYCHANGE_TAC;
                                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                  NORM_STACK_ASSUMS_TAC THEN FORWARD_MEM_EQ_TAC `s1:x86state` THEN
                                  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]
                                ]
                              ];
                              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                              ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x123)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 291 = pc + 3204`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                              ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                            ];
                            (* xvar /\ ~yvar -> jumps straight to 0x0ca4 *)
                            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                            ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x10b)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 267 = pc + 3180`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                            ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s4:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                          ];
                          DO_BIND_NODE_AT `0x143` `pc + 0x0cb2` `x:int32` `y:int32`
                        ];
                        (* ~bind_x_first: reach 0x0c88 and bind y -> x *)
                        SUBGOAL_THEN `vt:int32 = y /\ vv:int32 = x /\ yvar` STRIP_ASSUME_TAC THENL
                        [MAP_EVERY UNABBREV_TAC ["vt"; "vv"] THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~bind_x_first` THEN EXPAND_DROP_TAC "bind_x_first" THEN ASM_CASES_TAC `yvar:bool` THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `xvar \/ yvar` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x0c88`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 72) /\
                              read RBX s = vm /\ read RBP s = eqv /\
                              read R12 s = word_zx x /\ read R13 s = word_zx y /\
                              read R14 s = word (2 * LENGTH rest) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                              eq_trail_mem vm trail_p ntrail captrail ts to s /\
                              eq_work_pairs_mem work rest s /\
                              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                              eq_seen_mem seen nnodes seen_fn s /\
                              (~(eqv = word 0) ==>
                                 read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                 eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                 eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                 (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                 (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                  ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                        CONJ_TAC THENL [
                          ASM_CASES_TAC `xvar:bool` THENL [
                            (* Both vars and bind_first = F *)
                            SUBGOAL_THEN `~eq_bind_first_spec kind_fn val_fn x y` ASSUME_TAC THENL [UNDISCH_TAC `~bind_x_first` THEN EXPAND_DROP_TAC "bind_x_first" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x0c84`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
                                  read RAX s = word 0 /\
                                  read RBX s = vm /\ read RBP s = eqv /\
                                  read R12 s = word_zx x /\ read R13 s = word_zx y /\
                                  read R14 s = word (2 * LENGTH rest) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                  eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                  eq_work_pairs_mem work rest s /\
                                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                  eq_seen_mem seen nnodes seen_fn s /\
                                  (~(eqv = word 0) ==>
                                     read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                     eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                     eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                     (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                     (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                      ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                            CONJ_TAC THENL [
                              ENSURES_SEQUENCE_TAC `pc + 0x0249`
                               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                    read RSP s = word_sub stackpointer (word 80) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0c84) /\
                                    read RDI s = vm /\ read ESI s = x /\ read EDX s = y /\
                                    read RBX s = vm /\ read RBP s = eqv /\
                                    read R12 s = word_zx x /\ read R13 s = word_zx y /\
                                    read R14 s = word (2 * LENGTH rest) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                    read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                    eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                    eq_work_pairs_mem work rest s /\
                                    eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                    eq_seen_mem seen nnodes seen_fn s /\
                                    (~(eqv = word 0) ==>
                                       read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                       read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                       eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                       eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                       (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                       (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                        ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x10b)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 267 = pc + 3180`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--8) THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                PRESERVE_EQ_CC_TAIL_TAC;
                                MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `nnodes:int32`; `nargv:num`;
                                               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                                               `val_fn:int32->int64`; `argv_fn:int32->int32`; `x:int32`; `y:int32`;
                                               `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0c84):int64`] TCALC_X86_EQ_BIND_FIRST_CORRECT) THEN
                                ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                REPEAT CONJ_TAC THENL [
                                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                  MATCH_MP_TAC BYTES_LOADED_EQ_BIND_FIRST THEN ASM_REWRITE_TAC[];
                                  SAFE_SUBSUMED_MAYCHANGE_TAC;
                                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                  NORM_STACK_ASSUMS_TAC THEN FORWARD_MEM_EQ_TAC `s1:x86state` THEN
                                  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]
                                ]
                              ];
                              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                              ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x123)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 291 = pc + 3204`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                              ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                            ];
                            (* ~xvar /\ yvar -> jumps to 0x0cc0 -> jne 0x0c88 *)
                            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                            ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x10b)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 267 = pc + 3180`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                            ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s4:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                          ];
                          DO_BIND_NODE_AT `0x127` `pc + 0x0c96` `y:int32` `x:int32`
                        ]
                      ]);
                      (* Neither var: rigid-rigid match vs clash (.Lur_clash = pc + 0x0d85) *)
                      SUBGOAL_THEN `~xvar /\ ~yvar` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                      ASM_REWRITE_TAC[] THEN
                      ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = kind_fn (y:int32) /\ (kind_fn x = word 0 \/ kind_fn x = word 8) /\
                                     (val_fn:int32->int64) x = val_fn y /\ (nargs_fn:int32->int32) x = nargs_fn y` THENL [
                        (* Rigid-rigid match: call .Leq_pairs_add -> branch on rc *)
                        ASM_REWRITE_TAC[] THEN
                        POP_ASSUM (fun th ->
                          let c1, r1 = CONJ_PAIR th in
                          let c2, r2 = CONJ_PAIR r1 in
                          let c3, c4 = CONJ_PAIR r2 in
                          MAP_EVERY ASSUME_TAC [SYM c1; c2; SYM c3; SYM c4]) THEN
                        ABBREV_TAC `pr = eq_pairs_add_spec mask pkey_fn pgen_fn gen x y` THEN
                        ABBREV_TUPLE_TAC "pr" ["prc"; "pkey1"; "pgen1"] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x0d05`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 72) /\
                              read RAX s = prc /\
                              read RBX s = vm /\ read RBP s = eqv /\
                              read R12 s = word_zx x /\ read R13 s = word_zx y /\
                              read R14 s = word (2 * LENGTH rest) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                              eq_trail_mem vm trail_p ntrail captrail ts to s /\
                              eq_work_pairs_mem work rest s /\
                              eq_pairs_mem pairs mask pkey1 pgen1 s /\
                              eq_seen_mem seen nnodes seen_fn s /\
                              (~(eqv = word 0) ==>
                                 read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                 eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                 eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                 (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                 (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                  ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                        CONJ_TAC THENL [
                          ENSURES_SEQUENCE_TAC `pc + 0x01c5`
                           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                read RSP s = word_sub stackpointer (word 80) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0d05) /\
                                read RDI s = vm /\ read ESI s = x /\ read EDX s = y /\
                                read RBX s = vm /\ read RBP s = eqv /\
                                read R12 s = word_zx x /\ read R13 s = word_zx y /\
                                read R14 s = word (2 * LENGTH rest) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                eq_work_pairs_mem work rest s /\
                                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                eq_seen_mem seen nnodes seen_fn s /\
                                (~(eqv = word 0) ==>
                                   read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                   eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                   eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                   (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                   (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                    ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                            RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                            FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                              let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in STRIP_ASSUME_TAC d THEN
                              STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                              STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`)) else fail()) THEN
                            ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x10b)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 267 = pc + 3180`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            (ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = word 0` THENL [
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--8) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--11) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (12--14) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (15--18);
                              SUBGOAL_THEN `(kind_fn:int32->byte) (x:int32) = word 8` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--8) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--10) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_8] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (11--13) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (14--16) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (17--20)
                            ]) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                            PRESERVE_EQ_CC_TAIL_TAC;
                            (* Call TCALC_X86_EQ_PAIRS_ADD_CORRECT at pc + 0x01c5 *)
                            RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                            MP_TAC (SPECL [`pc + 0x01c5`; `vm:int64`; `pairs:int64`; `mask:int64`;
                                           `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `gen:int32`; `x:int32`; `y:int32`;
                                           `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0d05):int64`] TCALC_X86_EQ_PAIRS_ADD_CORRECT) THEN
                            ANTS_TAC THENL [
                              ASM_REWRITE_TAC[] THEN REWRITE_TAC (stack_frame_rews `224`) THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
                              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                            ] THEN
                            REPEAT CONJ_TAC THENL [
                              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                              MATCH_MP_TAC BYTES_LOADED_EQ_PAIRS_ADD THEN ASM_REWRITE_TAC[];
                              SAFE_SUBSUMED_MAYCHANGE_TAC;
                              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                              NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["prc"; "pkey1"; "pgen1"; "pr"] THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                              PRESERVE_EQ_CC_TAIL_TAC
                            ]
                          ];
                          (* Branch on prc after pairs_add (+0x1a4 = pc + 0x0d05) *)
                          ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x0e05`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
                                  read RAX s = prc /\ read RBX s = vm /\ read RBP s = eqv /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                  eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                  eq_pairs_mem pairs mask pkey1 pgen1 s /\
                                  eq_seen_mem seen nnodes seen_fn s /\
                                  (~(eqv = word 0) ==>
                                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                     eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                     eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                     (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                     (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                      ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                              ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x1a4)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 420 = pc + 3333`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                              ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN ASM_REWRITE_TAC[] THEN
                              FINISH_MEM_EQ_PC_TAC "pc_ur";
                              UR_RB_CALL `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                                `gen:int32` `pkey1:int64->int64` `pgen1:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                `uf_fn:int32->int32` `tch_fn:int32->int32` `prc:int64`
                            ];
                            ASM_REWRITE_TAC[] THEN
                            ASM_CASES_TAC `prc:int64 = word 0` THENL [
                              ASM_REWRITE_TAC[] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x0bab`
                               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                    read RSP s = word_sub stackpointer (word 72) /\
                                    read RBX s = vm /\ read RBP s = eqv /\
                                    read R14 s = word (2 * LENGTH rest) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                    read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                    eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                    eq_work_pairs_mem work rest s /\
                                    eq_pairs_mem pairs mask pkey1 pgen1 s /\
                                    eq_seen_mem seen nnodes seen_fn s /\
                                    (~(eqv = word 0) ==>
                                       read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                       read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                       eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                       eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                       (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                       (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                        ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x1a4)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 420 = pc + 3333`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [3] THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                                ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s3:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                                UR_IH_CALL `rest:(int32#int32)list` `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                                  `gen:int32` `pkey1:int64->int64` `pgen1:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                  `uf_fn:int32->int32` `tch_fn:int32->int32`
                              ];
                              (* prc > 0: check nargs == 0, check capwork, push children *)
                              ASM_REWRITE_TAC[] THEN
                              ASM_CASES_TAC `val (nargs_fn (x:int32):int32) = 0` THENL [
                                ASM_REWRITE_TAC[] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x0bab`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                      read RSP s = word_sub stackpointer (word 72) /\
                                      read RBX s = vm /\ read RBP s = eqv /\
                                      read R14 s = word (2 * LENGTH rest) /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                      read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                      eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                      eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                      eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                      eq_work_pairs_mem work rest s /\
                                      eq_pairs_mem pairs mask pkey1 pgen1 s /\
                                      eq_seen_mem seen nnodes seen_fn s /\
                                      (~(eqv = word 0) ==>
                                         read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                         read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                         eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                         eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                         (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                         (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                          ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                                CONJ_TAC THENL [
                                  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                  FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                                    let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in STRIP_ASSUME_TAC d THEN
                                    STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) else fail()) THEN
                                  ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x1a4)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 420 = pc + 3333`]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [3] THEN
                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (4--11) THEN
                                  RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (12--14) THEN
                                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32] THEN
                                  ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s14:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                                  UR_IH_CALL `rest:(int32#int32)list` `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                                    `gen:int32` `pkey1:int64->int64` `pgen1:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                    `uf_fn:int32->int32` `tch_fn:int32->int32`
                                ];
                                (* nargs > 0: check capwork overflow vs push children *)
                                ASM_REWRITE_TAC[] THEN
                                SUBGOAL_THEN `val (word_add (word (2 * LENGTH (rest:(int32#int32)list)):int64) (word (2 * val (word_zx ((nargs_fn:int32->int32) (x:int32)):int64)))) =
                                              2 * LENGTH rest + 2 * val (nargs_fn x)` ASSUME_TAC THENL
                                [REWRITE_TAC[VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
                                 MP_TAC (ISPEC `(nargs_fn:int32->int32) (x:int32)` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
                                 SUBGOAL_THEN `(2 * LENGTH (rest:(int32#int32)list)) MOD 2 EXP 64 = 2 * LENGTH rest /\ (2 * val ((nargs_fn:int32->int32) (x:int32))) MOD 2 EXP 64 = 2 * val (nargs_fn x)`
                                   (fun th -> REWRITE_TAC[th]) THENL
                                 [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
                                ASM_CASES_TAC `val (capwork:int64) < 2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (x:int32))` THENL [
                                  ASM_REWRITE_TAC[] THEN
                                  ENSURES_SEQUENCE_TAC `pc + 0x0e05`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                        read RSP s = word_sub stackpointer (word 72) /\
                                        read RAX s = word 0xfffffffffffffffd /\ read RBX s = vm /\ read RBP s = eqv /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                        read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                        eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                        eq_pairs_mem pairs mask pkey1 pgen1 s /\
                                        eq_seen_mem seen nnodes seen_fn s /\
                                        (~(eqv = word 0) ==>
                                           read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                           eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                           eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                           (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                           (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                            ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                    FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                                      let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in STRIP_ASSUME_TAC d THEN
                                      STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) else fail()) THEN
                                    ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x1a4)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 420 = pc + 3333`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [3] THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (4--11) THEN
                                    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (12--14) THEN
                                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (15--17) THEN
                                    RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (18--19) THEN
                                    ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s19:x86state` THEN ASM_REWRITE_TAC[] THEN
                                    FINISH_MEM_EQ_PC_TAC "pc_ur";
                                    UR_RB_CALL `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                                      `gen:int32` `pkey1:int64->int64` `pgen1:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                      `uf_fn:int32->int32` `tch_fn:int32->int32` `word 0xfffffffffffffffd:int64`
                                  ];
                                  (* Push children via TCALC_X86_EQ_UNIFY_PUSH_LOOP -> 0x0bab -> IH *)
                                  ASM_REWRITE_TAC[] THEN
                                  ABBREV_TAC `ps' = eq_push_child_pairs_rec (val ((nargs_fn:int32->int32) (x:int32))) argv_fn (args_fn x) (args_fn y) 0 rest` THEN
                                  SUBGOAL_THEN `LENGTH (ps':(int32#int32)list) = LENGTH rest + val ((nargs_fn:int32->int32) x) /\
                                                ALL (\(u,v). val u < val (nnodes:int32) /\ val v < val nnodes) ps'` STRIP_ASSUME_TAC THENL
                                  [EXPAND_TAC "ps'" THEN
                                   SUBGOAL_THEN `val ((args_fn:int32->int32) (x:int32)) + val ((nargs_fn:int32->int32) x) <= nargv /\ val (args_fn (y:int32)) + val (nargs_fn x) <= nargv` STRIP_ASSUME_TAC THENL
                                   [FIRST_ASSUM (fun h ->
                                      if is_forall (concl h) && can (find_term ((=) `nargv:num`)) (concl h) && can (find_term ((=) `word 8:byte`)) (concl h) then
                                        CONJ_TAC THENL [
                                          MATCH_MP_TAC h THEN ASM_REWRITE_TAC[];
                                          REWRITE_TAC[GSYM (ASSUME `(nargs_fn:int32->int32) (y:int32) = nargs_fn (x:int32)`)] THEN
                                          MATCH_MP_TAC h THEN ASM_REWRITE_TAC[]
                                        ]
                                      else fail()); ALL_TAC] THEN
                                   CONJ_TAC THENL [
                                     SPEC_TAC (`rest:(int32#int32)list`, `qs:(int32#int32)list`) THEN SPEC_TAC (`0`, `k0:num`) THEN
                                     SPEC_TAC (`val ((nargs_fn:int32->int32) (x:int32))`, `cnt0:num`) THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
                                     REWRITE_TAC[eq_push_child_pairs_rec; ADD_CLAUSES] THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
                                     SUBGOAL_THEN `(\(u,v). val (u:int32) < val (nnodes:int32) /\ val (v:int32) < val nnodes) = (\p. val (FST p) < val nnodes /\ val (SND p) < val nnodes)`
                                       (fun eq_th -> REWRITE_TAC[eq_th] THEN MATCH_MP_TAC EQ_PUSH_CHILD_PAIRS_IN_BOUNDS THEN EXISTS_TAC `nargv:num` THEN REWRITE_TAC[GSYM eq_th; ADD_CLAUSES] THEN ASM_REWRITE_TAC[]) THEN
                                     REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND]
                                   ]; ALL_TAC] THEN
                                  ENSURES_SEQUENCE_TAC `pc + 0x0bab`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                        read RSP s = word_sub stackpointer (word 72) /\
                                        read RBX s = vm /\ read RBP s = eqv /\
                                        read R14 s = word (2 * LENGTH ps') /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                        read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                        eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                        eq_work_pairs_mem work ps' s /\
                                        eq_pairs_mem pairs mask pkey1 pgen1 s /\
                                        eq_seen_mem seen nnodes seen_fn s /\
                                        (~(eqv = word 0) ==>
                                           read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                           read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                           eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                           eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                           (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                           (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                            ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_SEQUENCE_TAC `pc + 0x0d5f`
                                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                          read RSP s = word_sub stackpointer (word 72) /\
                                          read RBX s = vm /\ read RBP s = eqv /\
                                          read RCX s = word (val (nargs_fn x)) /\
                                          read RDI s = word 0 /\
                                          read R10 s = word_zx (args_fn x) /\
                                          read R11 s = word_zx (args_fn y) /\
                                          read RDX s = argv /\ read RSI s = work /\
                                          read R14 s = word (2 * LENGTH rest) /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                                          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                          eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                          eq_work_pairs_mem work rest s /\
                                          eq_pairs_mem pairs mask pkey1 pgen1 s /\
                                          eq_seen_mem seen nnodes seen_fn s /\
                                          (~(eqv = word 0) ==>
                                             read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                             read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                             eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                             eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                             (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                             (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                              ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                                    CONJ_TAC THENL [
                                      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                      FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                                        let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in STRIP_ASSUME_TAC d THEN
                                        STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                                        STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`)) else fail()) THEN
                                      ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                      SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x1a4)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 420 = pc + 3333`]; ALL_TAC] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [3] THEN
                                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (4--11) THEN
                                      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (12--14) THEN
                                      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (15--17) THEN
                                      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (18--22) THEN
                                      ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s22:x86state` THEN
                                      ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD] THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                                      (* Invoke TCALC_X86_EQ_UNIFY_PUSH_LOOP *)
                                      RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                      MP_TAC (SPECL
                                        [`val ((nargs_fn:int32->int32) (x:int32))`; `pc:num`; `work:int64`; `argv:int64`; `capwork:int64`; `nargv:num`;
                                         `argv_fn:int32->int32`; `args_fn (x:int32):int32`; `args_fn (y:int32):int32`;
                                         `val ((nargs_fn:int32->int32) (x:int32))`; `0`; `rest:(int32#int32)list`]
                                        TCALC_X86_EQ_UNIFY_PUSH_LOOP) THEN
                                      ANTS_TAC THENL [
                                        MP_TAC (ISPEC `(nargs_fn:int32->int32) (x:int32)` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
                                        MP_TAC (ISPEC `(nargs_fn:int32->int32) (x:int32)` VAL_EQ_0) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
                                        SUBGOAL_THEN `val ((args_fn:int32->int32) (x:int32)) + val ((nargs_fn:int32->int32) x) <= nargv /\ val (args_fn (y:int32)) + val (nargs_fn x) <= nargv` STRIP_ASSUME_TAC THENL
                                        [FIRST_ASSUM (fun h ->
                                           if is_forall (concl h) && can (find_term ((=) `nargv:num`)) (concl h) && can (find_term ((=) `word 8:byte`)) (concl h) then
                                             CONJ_TAC THENL [
                                               MATCH_MP_TAC h THEN ASM_REWRITE_TAC[];
                                               REWRITE_TAC[GSYM (ASSUME `(nargs_fn:int32->int32) (y:int32) = nargs_fn (x:int32)`)] THEN
                                               MATCH_MP_TAC h THEN ASM_REWRITE_TAC[]
                                             ]
                                           else fail()); ALL_TAC] THEN
                                        ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN NONOVERLAPPING_TAC;
                                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                                      ] THEN
                                      REPEAT CONJ_TAC THENL [
                                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [
                                          MATCH_MP_TAC BYTES_LOADED_EQ_UNIFY_RATIONAL THEN ASM_REWRITE_TAC[];
                                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
                                        ];
                                        SAFE_SUBSUMED_MAYCHANGE_TAC;
                                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                        NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                                        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                        TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                        TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                        TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                        TRY (EXPAND_TAC "ps'" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                        TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                        TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                        PRESERVE_EQ_CC_TAIL_TAC
                                      ]
                                    ];
                                    UR_IH_CALL `ps':(int32#int32)list` `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                                      `gen:int32` `pkey1:int64->int64` `pgen1:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                      `uf_fn:int32->int32` `tch_fn:int32->int32`
                                  ]
                                ]
                              ]
                            ]
                          ]
                        ];
                        (* Clash: reach .Lur_clash (pc + 0x0d85) -> optional lazy CC refresh *)
                        ASM_REWRITE_TAC[] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x0d85`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 72) /\
                              read RBX s = vm /\ read RBP s = eqv /\
                              read R12 s = word_zx x /\ read R13 s = word_zx y /\
                              read R14 s = word (2 * LENGTH rest) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                              eq_trail_mem vm trail_p ntrail captrail ts to s /\
                              eq_work_pairs_mem work rest s /\
                              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                              eq_seen_mem seen nnodes seen_fn s /\
                              (~(eqv = word 0) ==>
                                 read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                 eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                 eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                 (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                 (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                  ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                          FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                            let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in STRIP_ASSUME_TAC d THEN
                            STRIP_ASSUME_TAC (MP (SPEC `x:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (x:int32) < val (nnodes:int32)`)) THEN
                            STRIP_ASSUME_TAC (MP (SPEC `y:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (y:int32) < val (nnodes:int32)`)) else fail()) THEN
                          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x10b)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 267 = pc + 3180`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                          ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = kind_fn (y:int32)` THENL [
                            POP_ASSUM (ASSUME_TAC o SYM) THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = word 0 \/ kind_fn x = word 8` THENL [
                              (ASM_CASES_TAC `(kind_fn:int32->byte) (x:int32) = word 0` THENL [
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--8) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_0] THEN
                                ASM_CASES_TAC `(val_fn:int32->int64) (x:int32) = val_fn (y:int32)` THENL [
                                  SUBGOAL_THEN `~((nargs_fn:int32->int32) (x:int32) = nargs_fn (y:int32))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--11) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (12--14) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s14:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--11) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s11:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                                ];
                                SUBGOAL_THEN `(kind_fn:int32->byte) (x:int32) = word 8` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--8) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--10) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_8] THEN
                                ASM_CASES_TAC `(val_fn:int32->int64) (x:int32) = val_fn (y:int32)` THENL [
                                  SUBGOAL_THEN `~((nargs_fn:int32->int32) (x:int32) = nargs_fn (y:int32))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (11--13) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (14--16) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s16:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (11--13) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s13:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                                ]
                              ]);
                              SUBGOAL_THEN `~((kind_fn:int32->byte) (x:int32) = word 0) /\ ~(kind_fn x = word 8)` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (7--8) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (9--10) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; EQ_WORD_SUB_ZX_BYTE_8] THEN
                              ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s10:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                            ];
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--6) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s6:x86state` THEN ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_ur"
                          ];
                          (* At .Lur_clash (pc + 0x0d85): if eqv != 0 /\ bubble_en != 0 -> lazy cc_close + cc_equiv *)
                          ASM_CASES_TAC `~(eqv:int64 = word 0) /\ ~(bubble_en:int32 = word 0)` THENL [
                            POP_ASSUM (fun h -> ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
                            ASM_REWRITE_TAC[] THEN
                            ABBREV_TAC `cc1 = eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df
                                                kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf_fn tch_fn act_fn` THEN
                            ABBREV_TUPLE_TAC "cc1" ["crc"; "uf1"; "tch1"] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x0d9b`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
                                  read RAX s = crc /\
                                  read RBX s = vm /\ read RBP s = eqv /\
                                  read R12 s = word_zx x /\ read R13 s = word_zx y /\
                                  read R14 s = word (2 * LENGTH rest) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                  eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                  eq_work_pairs_mem work rest s /\
                                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                  eq_seen_mem seen nnodes seen_fn s /\
                                  read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                  read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                  eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                  eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                  (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf1 s) /\

                                  (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                   ==> eq_touched_mem touched cap_uf tch1 s)` THEN
                            CONJ_TAC THENL [
                              ENSURES_SEQUENCE_TAC `pc + 0x068d`
                               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                    read RSP s = word_sub stackpointer (word 80) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0d9b) /\
                                    read RDI s = vm /\ read RSI s = eqv /\
                                    read RBX s = vm /\ read RBP s = eqv /\
                                    read R12 s = word_zx x /\ read R13 s = word_zx y /\
                                    read R14 s = word (2 * LENGTH rest) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                    read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                    eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                    eq_work_pairs_mem work rest s /\
                                    eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                    eq_seen_mem seen nnodes seen_fn s /\
                                    read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                    read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                    eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                    eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                    (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                    (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                     ==> eq_touched_mem touched cap_uf tch_fn s)` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                UNIFY_UNPACK_NONOVERLAP_TAC THEN
                                TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
                                ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x224)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 548 = pc + 3461`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (5--7) THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 224), 232) (eqv:int64, 96) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (eq_pairs:int64, 8 * val (neq_pairs:int64)) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (uf:int64, 4 * val (cap_uf:int64))` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                PRESERVE_EQ_CC_TAIL_TAC;
                                GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
                                RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                MP_TAC (SPECL
                                  [`cc_steps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
                                   `bind_p:int64`; `env_p:int64`; `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                                   `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
                                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                                   `val_fn:int32->int64`; `argv_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
                                   `eqp_l:num->int32`; `eqp_r:num->int32`; `uf_fn:int32->int32`; `tch_fn:int32->int32`; `act_fn:num->int32`;
                                   `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0d9b):int64`;
                                   `vm:int64`; `eqv:int64`; `word_zx (x:int32):int64`; `word_zx (y:int32):int64`; `word (2 * LENGTH (rest:(int32#int32)list)):int64`; `r15_c:int64`]
                                  TCALC_X86_EQ_CC_CLOSE_CORRECT) THEN
                                ANTS_TAC THENL [
                                  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th))) THEN
                                  REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `u:int32` THEN DISCH_TAC THEN TRY (EXPAND_TAC "df1") THEN TRY (EXPAND_TAC "df") THEN TRY (EXPAND_TAC "df_u") THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY (X_GEN_TAC `w:int32` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_MESON_TAC[];
                                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                                ] THEN
                                REPEAT CONJ_TAC THENL [
                                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
                                  REWRITE_TAC[eq_cc_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
                                  REWRITE_TAC (stack_frame_rews `224`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                                  NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_write_frame; SOME_FLAGS]) THEN
                                  NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["crc"; "uf1"; "tch1"; "cc1"; "df"] THEN ASM_REWRITE_TAC[] THEN
                                  ASM_CASES_TAC `~(uf:int64 = word 0) /\ val (nnodes:int32) <= val (cap_uf:int64) /\ ~(active_apps:int64 = word 0) /\ ~(touched:int64 = word 0)` THENL [
                                    POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
                                    UNIFY_UNPACK_NONOVERLAP_TAC THEN
                                    SUBGOAL_THEN
                                      `nonoverlapping (word pc:int64, 5475) (uf:int64, 4 * val (cap_uf:int64)) /\ nonoverlapping (word pc, 5475) (active_apps:int64, 4 * val (cap_uf:int64)) /\ nonoverlapping (word pc, 5475) (touched:int64, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (word_sub stackpointer (word 224), 232) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (vm:int64, 232) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (vm, 232) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (vm, 232) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (eqv:int64, 96) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (eqv, 96) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (eqv, 96) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (nodes:int64, 40 * val (nnodes:int32)) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (nodes, 40 * val (nnodes:int32)) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (nodes, 40 * val (nnodes:int32)) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (argv:int64, 4 * nargv) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (argv, 4 * nargv) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (argv, 4 * nargv) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (bind_p:int64, 4 * val (capbind:int32)) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (bind_p, 4 * val capbind) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (bind_p, 4 * val capbind) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (env_p:int64, 4 * val (capenv:int32)) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (env_p, 4 * val capenv) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (env_p, 4 * val capenv) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (trail_p:int64, 8 * captrail) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (trail_p, 8 * captrail) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (trail_p, 8 * captrail) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (work:int64, 4 * val (capwork:int64)) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (work, 4 * val (capwork:int64)) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (work, 4 * val (capwork:int64)) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (pairs:int64, 16 * (val (mask:int64) + 1)) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (pairs, 16 * (val (mask:int64) + 1)) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (pairs, 16 * (val (mask:int64) + 1)) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (seen:int64, 4 * val (nnodes:int32)) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (seen, 4 * val (nnodes:int32)) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (seen, 4 * val (nnodes:int32)) (touched, 4 * val (cap_uf:int64)) /\
                                       nonoverlapping (eq_pairs:int64, 8 * val (neq_pairs:int64)) (uf, 4 * val (cap_uf:int64)) /\ nonoverlapping (eq_pairs, 8 * val (neq_pairs:int64)) (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping (eq_pairs, 8 * val (neq_pairs:int64)) (touched, 4 * val (cap_uf:int64))`
                                      STRIP_ASSUME_TAC THENL
                                    [ASM_MESON_TAC[]; ALL_TAC] THEN
                                    ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                                    POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
                                    REWRITE_TAC[MATCH_MP EQ_CC_CLOSE_NOT_OK (ASSUME `~(~(uf:int64 = word 0) /\ val (nnodes:int32) <= val (cap_uf:int64) /\ ~(active_apps:int64 = word 0) /\ ~(touched:int64 = word 0))`)] THEN
                                    REWRITE_TAC[FST; SND] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    PRESERVE_EQ_CC_TAIL_TAC
                                  ]
                                ]
                              ];
                              (* After cc_close at 0x0d9b: if crc < 0 -> rb_err, else cc_equiv(eqv, x, y) *)
                              ASM_CASES_TAC `ival (crc:int64) < &0` THENL [
                                ASM_REWRITE_TAC[] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x0e05`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                      read RSP s = word_sub stackpointer (word 72) /\
                                      read RAX s = crc /\ read RBX s = vm /\ read RBP s = eqv /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                      read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                      eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                      eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                      eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                      eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                      eq_seen_mem seen nnodes seen_fn s /\
                                      (~(eqv = word 0) ==>
                                         read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                         eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                         eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                         (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf1 s) /\

                                         (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                          ==> eq_touched_mem touched cap_uf tch1 s))` THEN
                                CONJ_TAC THENL [
                                  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                  ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x23a)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 570 = pc + 3483`]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                                  ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN ASM_REWRITE_TAC[] THEN
                                  FINISH_MEM_EQ_PC_TAC "pc_ur";
                                  UR_RB_CALL `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                                    `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                    `uf1:int32->int32` `tch1:int32->int32` `crc:int64`
                                ];
                                (* crc >= 0: call cc_equiv(eqv, x, y) -> if equiv then IH else rb(0) *)
                                ASM_REWRITE_TAC[] THEN
                                ABBREV_TAC `eq_hit <=> eq_cc_equiv_spec bubble_en uf cap_uf uf1 x y` THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x0dae`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                      read RSP s = word_sub stackpointer (word 72) /\
                                      read RAX s = (if eq_hit then word 1 else word 0) /\
                                      read RBX s = vm /\ read RBP s = eqv /\
                                      read R14 s = word (2 * LENGTH rest) /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                      read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                      eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                      eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                      eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                      eq_work_pairs_mem work rest s /\
                                      eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                      eq_seen_mem seen nnodes seen_fn s /\
                                      (~(eqv = word 0) ==>
                                         read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                         read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                         eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                         eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                         (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf1 s) /\

                                         (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                          ==> eq_touched_mem touched cap_uf tch1 s))` THEN
                                CONJ_TAC THENL [
                                  ENSURES_SEQUENCE_TAC `pc + 0x0628`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                        read RSP s = word_sub stackpointer (word 80) /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0dae) /\
                                        read RDI s = eqv /\ read ESI s = x /\ read EDX s = y /\
                                        read RBX s = vm /\ read RBP s = eqv /\
                                        read R14 s = word (2 * LENGTH rest) /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                        read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                        eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                        eq_work_pairs_mem work rest s /\
                                        eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                        eq_seen_mem seen nnodes seen_fn s /\
                                        read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                        read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                        eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                        eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                        (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf1 s) /\

                                        (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                         ==> eq_touched_mem touched cap_uf tch1 s)` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                    RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                    UNIFY_UNPACK_NONOVERLAP_TAC THEN
                                    ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x23a)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 570 = pc + 3483`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--6) THEN
                                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                                    SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 224), 232) (eqv:int64, 96) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (eq_pairs:int64, 8 * val (neq_pairs:int64)) /\ nonoverlapping (word_sub stackpointer (word 224), 232) (uf:int64, 4 * val (cap_uf:int64))` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                    TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    PRESERVE_EQ_CC_TAIL_TAC;
                                    (* Call TCALC_X86_EQ_CC_EQUIV_CORRECT *)
                                    GHOST_INTRO_TAC `r12_c:int64` `read R12` THEN GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
                                    MP_TAC (SPECL [`pc:num`; `eqv:int64`; `uf:int64`; `cap_uf:int64`; `bubble_en:int32`;
                                                   `uf1:int32->int32`; `x:int32`; `y:int32`;
                                                   `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0dae):int64`;
                                                   `vm:int64`; `eqv:int64`; `r12_c:int64`; `r13_c:int64`] TCALC_X86_EQ_CC_EQUIV_CORRECT) THEN
                                    ANTS_TAC THENL [
                                      RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                      REWRITE_TAC (stack_frame_rews `224`) THEN REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN NONOVERLAPPING_TAC;
                                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                                    ] THEN
                                    REPEAT CONJ_TAC THENL [
                                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN
                                      ASM_SIMP_TAC[];
                                      REWRITE_TAC (stack_frame_rews `224`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                      NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                      EXPAND_TAC "eq_hit" THEN ASM_REWRITE_TAC[] THEN
                                      REPEAT CONJ_TAC THEN
                                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                      TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                      TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                      TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                      TRY (REWRITE_TAC[eq_work_pairs_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_work_pairs_mem] o check (fun th -> can (find_term ((=) `eq_work_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                      TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                      TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                      PRESERVE_EQ_CC_TAIL_TAC
                                    ]
                                  ];
                                  ASM_CASES_TAC `eq_hit:bool` THENL [
                                    ASM_REWRITE_TAC[] THEN
                                    ENSURES_SEQUENCE_TAC `pc + 0x0bab`
                                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                          read RSP s = word_sub stackpointer (word 72) /\
                                          read RBX s = vm /\ read RBP s = eqv /\
                                          read R14 s = word (2 * LENGTH rest) /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                                          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                          eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                          eq_work_pairs_mem work rest s /\
                                          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                          eq_seen_mem seen nnodes seen_fn s /\
                                          (~(eqv = word 0) ==>
                                             read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                                             read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                             eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                             eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                             (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf1 s) /\

                                             (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                              ==> eq_touched_mem touched cap_uf tch1 s))` THEN
                                    CONJ_TAC THENL [
                                      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                      ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                      SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x24d)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 589 = pc + 3502`]; ALL_TAC] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                      ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s2:x86state` THEN FINISH_MEM_EQ_PC_TAC "pc_ur";
                                      UR_IH_CALL `rest:(int32#int32)list` `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                                        `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                        `uf1:int32->int32` `tch1:int32->int32`
                                    ];
                                    ASM_REWRITE_TAC[] THEN
                                    ENSURES_SEQUENCE_TAC `pc + 0x0e05`
                                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                          read RSP s = word_sub stackpointer (word 72) /\
                                          read RAX s = word 0 /\ read RBX s = vm /\ read RBP s = eqv /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                          eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                          eq_seen_mem seen nnodes seen_fn s /\
                                          (~(eqv = word 0) ==>
                                             read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                             eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                             eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                             (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf1 s) /\

                                             (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                              ==> eq_touched_mem touched cap_uf tch1 s))` THEN
                                    CONJ_TAC THENL [
                                      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                      ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                      SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x24d)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 589 = pc + 3502`]; ALL_TAC] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                                      ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s4:x86state` THEN ASM_REWRITE_TAC[] THEN
                                      FINISH_MEM_EQ_PC_TAC "pc_ur";
                                      UR_RB_CALL `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                                        `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                        `uf1:int32->int32` `tch1:int32->int32` `word 0:int64`
                                    ]
                                  ]
                                ]
                              ]
                            ];
                            (* No bubble_en -> xor eax,eax -> rb_err(0) *)
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x0e05`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
                                  read RAX s = word 0 /\ read RBX s = vm /\ read RBP s = eqv /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                  eq_trail_mem vm trail_p ntrail captrail ts to s /\
                                  eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                                  eq_seen_mem seen nnodes seen_fn s /\
                                  (~(eqv = word 0) ==>
                                     read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                                     eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                                     eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                                     (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                                     (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                                      ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
                            CONJ_TAC THENL [
                              ASM_CASES_TAC `eqv:int64 = word 0` THENL [
                                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x224)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 548 = pc + 3461`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [3] THEN
                                ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s3:x86state` THEN ASM_REWRITE_TAC[] THEN
                                FINISH_MEM_EQ_PC_TAC "pc_ur";
                                SUBGOAL_THEN `bubble_en:int32 = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
                                TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
                                ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x224)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 548 = pc + 3461`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (3--4) THEN
                                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC [5] THEN
                                ENSURES_FINAL_STATE_TAC THEN UR_MEM_EQ_TAC `s5:x86state` THEN ASM_REWRITE_TAC[] THEN
                                FINISH_MEM_EQ_PC_TAC "pc_ur"
                              ];
                              UR_RB_CALL `ntrail:num` `ts:num->int32` `to:num->int32` `bind_fn:num->int32` `env_fn:num->int32`
                                `gen:int32` `pkey_fn:int64->int64` `pgen_fn:int64->int32` `seengen:int32` `seen_fn:int32->int32` `fuel1:int64`
                                `uf_fn:int32->int32` `tch_fn:int32->int32` `word 0:int64`
                            ]
                          ]
                        ]
                      ]
                    ]
                  ]
                ]
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

(* Top-level theorem for Slice 16: tcalc_x86_eq_unify_rational (off=0x0b61, 743B). *)
let TCALC_X86_EQ_UNIFY_RATIONAL_CORRECT = prove
 (`!nsteps cc_steps dfs_steps pc vm eqv nodes argv bind_p env_p trail_p seen work pairs eq_pairs
    uf active_apps touched nnodes nargv capbind capenv captrail capwork mask neq_pairs cap_uf
    fuel_en rational_en bubble_en kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    eqp_l eqp_r act_fn
    ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let cc_ok <=> ~(eqv = word 0) /\ ~(bubble_en = word 0) /\
                 ~(uf = word 0) /\ val nnodes <= val cap_uf /\
                 ~(active_apps = word 0) /\ ~(touched = word 0) in
     ntrail <= captrail /\ captrail < 2 EXP 64 /\ 8 * captrail <= 2 EXP 64 /\
     val a < val nnodes /\ val b < val nnodes /\
     val nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\
     4 * val capwork <= 2 EXP 64 /\ 4 * val nnodes <= 2 EXP 64 /\
     16 * (val (mask:int64) + 1) <= 2 EXP 64 /\ 4 * val (cap_uf:int64) <= 2 EXP 64 /\ 8 * val (neq_pairs:int64) <= 2 EXP 64 /\
     ~(bind_p = word 0) /\ ~(env_p = word 0) /\
     eq_trail_wf capbind capenv nnodes ntrail ts to bind_fn env_fn /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 3
                ==> val (word_zx (val_fn u):int32) < val capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 4
                ==> val (word_zx (val_fn u):int32) < val capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val neq_pairs ==> val (eqp_l i) < val nnodes /\ val (eqp_r i) < val nnodes) /\
     eq_unify_nonoverlap pc vm eqv nodes argv bind_p env_p trail_p seen work pairs eq_pairs
       uf active_apps touched nnodes nargv capbind capenv captrail capwork mask neq_pairs cap_uf stackpointer /\
     eq_unify_rational_halts nsteps cc_steps dfs_steps eqv rational_en bubble_en
       uf cap_uf active_apps touched nnodes neq_pairs
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
       ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0b61) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_trail_mem vm trail_p ntrail captrail ts to s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_seen_mem seen nnodes seen_fn s /\
                (~(eqv = word 0) ==>
                   read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                   read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                   eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                   eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                   (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                   (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                    ==> eq_touched_mem touched cap_uf tch_fn s)))
           (\s. let res = eq_unify_rational_spec nsteps cc_steps dfs_steps eqv rational_en bubble_en
                            uf cap_uf active_apps touched nnodes neq_pairs
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
                            ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b in
                let rc = FST res in
                let nt' = FST (SND res) in
                let ts' = FST (SND (SND res)) in
                let to' = FST (SND (SND (SND res))) in
                let b' = FST (SND (SND (SND (SND res)))) in
                let e' = FST (SND (SND (SND (SND (SND res))))) in
                let g' = FST (SND (SND (SND (SND (SND (SND res)))))) in
                let pk' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
                let pg' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
                let sg' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
                let sn' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
                let fl' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                let uf' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                let tc' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = rc /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fl' /\
                read (memory :> bytes32 (word_add vm (word 168))) s = sg' /\
                read (memory :> bytes32 (word_add vm (word 172))) s = g' /\
                eq_bind_env_mem vm bind_p env_p capbind capenv b' e' s /\
                eq_trail_mem vm trail_p nt' captrail ts' to' s /\
                eq_pairs_mem pairs mask pk' pg' s /\
                eq_seen_mem seen nnodes sn' s /\
                (cc_ok ==> eq_uf_mem uf cap_uf uf' s /\ eq_touched_mem touched cap_uf tc' s))
           (eq_unify_write_frame stackpointer vm bind_p env_p trail_p seen work pairs uf active_apps touched
              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_unify_rational_spec; eq_unify_rational_halts; eq_unify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val (capwork:int64) < 2` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN
    GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN GHOST_INTRO_TAC `rcx_v:int64` `read RCX` THEN
    ENSURES_INIT_TAC "s0" THEN
    EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
    EXTRACT_REG32_TAC `read ECX s0` ECX `read RCX s0` THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN
    ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--15) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `2 MOD 2 EXP 64 = 2`; ARITH_RULE `val (capwork:int64) < 2 ==> ~(2 <= val capwork)`] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (16--25) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    STRIP_TAC THEN
    TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_cc_view_mem`)) (concl th) then STRIP_ASSUME_TAC (MP th (ASSUME `~(eqv:int64 = word 0)`)) else fail())) THEN
    CONJ_TAC THENL [
      REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th) && not (can (find_term ((=) `eq_cc_view_mem`)) (concl th)))) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th) && not (can (find_term ((=) `eq_cc_view_mem`)) (concl th)))) THEN ASM_SIMP_TAC[]
    ];
    (* 2 <= val capwork: call pairs_begin, seed work[0..1] = (a,b), enter loop *)
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 <= val (capwork:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `g1 = eq_pairs_begin_gen gen` THEN
    ABBREV_TAC `pg1 = eq_pairs_begin_pgen gen mask pgen_fn` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0bab`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 72) /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R14 s = word (2 * LENGTH [(a, b)]) /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word ntrail /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 172))) s = g1 /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
          eq_trail_mem vm trail_p ntrail captrail ts to s /\
          eq_work_pairs_mem work [(a, b)] s /\
          eq_pairs_mem pairs mask pkey_fn pg1 s /\
          eq_seen_mem seen nnodes seen_fn s /\
          (~(eqv = word 0) ==>
             read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
             read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
             eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
             eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
             (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

             (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

              ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x0b99`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = word_zx a /\ read R13 s = word_zx b /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word ntrail /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = g1 /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_trail_mem vm trail_p ntrail captrail ts to s /\
            eq_pairs_mem pairs mask pkey_fn pg1 s /\
            eq_seen_mem seen nnodes seen_fn s /\
            (~(eqv = word 0) ==>
               read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
               read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
               eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
               eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
               (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

               (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0187`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 80) /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0b99) /\
              read RDI s = vm /\ read RBX s = vm /\ read RBP s = eqv /\
              read R12 s = word_zx a /\ read R13 s = word_zx b /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word ntrail /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_trail_mem vm trail_p ntrail captrail ts to s /\
              eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
              eq_seen_mem seen nnodes seen_fn s /\
              (~(eqv = word 0) ==>
                 read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                 read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                 eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                 eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                 (~(uf = word 0) ==> eq_uf_mem uf cap_uf uf_fn s) /\

                 (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)

                  ==> eq_touched_mem touched cap_uf tch_fn s))` THEN
        CONJ_TAC THENL [
          GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN GHOST_INTRO_TAC `rcx_v:int64` `read RCX` THEN
          ENSURES_INIT_TAC "s0" THEN
          EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
          EXTRACT_REG32_TAC `read ECX s0` ECX `read RCX s0` THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--15) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `2 MOD 2 EXP 64 = 2`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (16--17) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (STACK_MAYCHANGE_TAC `224` THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          PRESERVE_EQ_CC_TAIL_TAC;
          (* Call TCALC_X86_EQ_PAIRS_BEGIN_CORRECT *)
          RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          MP_TAC (SPECL [`pc:num`; `vm:int64`; `pairs:int64`; `mask:int64`; `gen:int32`;
                         `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                         `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0b99):int64`] TCALC_X86_EQ_PAIRS_BEGIN_CORRECT) THEN
          ANTS_TAC THENL [
            ASM_REWRITE_TAC[] THEN REWRITE_TAC (stack_frame_rews `224`) THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
          ] THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC BYTES_LOADED_EQ_PAIRS_BEGIN THEN ASM_REWRITE_TAC[];
            SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["g1"; "pg1"] THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            PRESERVE_EQ_CC_TAIL_TAC
          ]
        ];
        (* Seed work[0]=a, work[1]=b, r14=2 -> pc + 0x0bab *)
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_UNIFY_RATIONAL) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        ABBREV_TAC `pc_ur = pc + 0x0b61` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ur + 0x038)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ur" THEN REWRITE_TAC[ARITH_RULE `(pc + 2913) + 56 = pc + 2969`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_UNIFY_RATIONAL_EXEC (1--4) THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
        ASM_REWRITE_TAC[LENGTH; ARITH_RULE `2 * SUC 0 = 2`] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ur" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_work_pairs_mem; LENGTH; REVERSE; APPEND; EL; HD; FST; SND] THEN
             X_GEN_TAC `j:num` THEN DISCH_TAC THEN SUBGOAL_THEN `j = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
             REWRITE_TAC[ARITH_RULE `8 * 0 = 0`; ARITH_RULE `8 * 0 + 4 = 4`; WORD_ADD_0; EL; HD; FST; SND] THEN
             ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        PRESERVE_EQ_CC_TAIL_TAC
      ];
      (* Invoke TCALC_X86_EQ_UNIFY_RATIONAL_LOOP *)
      MP_TAC (SPECL
        [`nsteps:num`; `cc_steps:num`; `dfs_steps:num->num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
         `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`; `eq_pairs:int64`;
         `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:num`;
         `capwork:int64`; `mask:int64`; `neq_pairs:int64`; `cap_uf:int64`;
         `fuel_en:int32`; `rational_en:int32`; `bubble_en:int32`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`; `eqp_l:num->int32`; `eqp_r:num->int32`; `act_fn:num->int32`;
         `ntrail:num`; `[(a:int32, b:int32)]`; `ntrail:num`; `ts:num->int32`; `to:num->int32`;
         `bind_fn:num->int32`; `env_fn:num->int32`; `g1:int32`; `pkey_fn:int64->int64`; `pg1:int64->int32`;
         `seengen:int32`; `seen_fn:int32->int32`; `fuel:int64`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
         `stackpointer:int64`; `returnaddress:int64`;
         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
        TCALC_X86_EQ_UNIFY_RATIONAL_LOOP) THEN
      REWRITE_TAC[eq_unify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; LENGTH; ALL; LE_REFL] THEN
      CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN
      ANTS_TAC THENL [
        MAP_EVERY UNABBREV_TAC ["g1"; "pg1"] THEN ASM_SIMP_TAC[ARITH_RULE `2 * SUC 0 = 2`];
        MAP_EVERY EXPAND_TAC ["g1"; "pg1"] THEN
        DISCH_THEN (fun th ->
          ACCEPT_TAC th ORELSE
          (MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th) THEN
           REPEAT CONJ_TAC THENL [
             X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
             ASM_REWRITE_TAC[] THEN TRY (MATCH_ACCEPT_TAC SUBSUMED_REFL) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
             MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
           ]))
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 18: tcalc_x86_eq_possible_rational [0x0ed9 .. 0x0f46) (109 bytes)   *)
(* ========================================================================= *)

let tcalc_x86_eq_possible_rational_mc =
  assert_elf_slice "tcalc_x86_eq_possible_rational_mc" tcalc_x86_core_object 0x0ed9
[
  0x53;                                     (* 0x0ed9 (+0x000): push   %rbx *)
  0x55;                                     (* 0x0eda (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x0edb (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x0edd (+0x004): push   %r13 *)
  0x48; 0x83; 0xec; 0x08;                   (* 0x0edf (+0x006): sub    $0x8,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0x0ee3 (+0x00a): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                         (* 0x0ee6 (+0x00d): mov    %rsi,%rbp *)
  0x4c; 0x8b; 0x63; 0x70;                   (* 0x0ee9 (+0x010): mov    0x70(%rbx),%r12 *)
  0xe8; 0x6f; 0xfc; 0xff; 0xff;             (* 0x0eed (+0x014): call   0x0b61 (tcalc_x86_eq_unify_rational) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x0ef2 (+0x019): cmp    $0x1,%rax *)
  0x75; 0x43;                               (* 0x0ef6 (+0x01d): jne    0xf3b (+0x062) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x0ef8 (+0x01f): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x10;                               (* 0x0efc (+0x023): je     0xf0e (+0x035) *)
  0x48; 0x89; 0xdf;                         (* 0x0efe (+0x025): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0f01 (+0x028): mov    %rbp,%rsi *)
  0xe8; 0x84; 0xf7; 0xff; 0xff;             (* 0x0f04 (+0x02b): call   0x068d (tcalc_x86_eq_cc_close) *)
  0x48; 0x85; 0xc0;                         (* 0x0f09 (+0x030): test   %rax,%rax *)
  0x78; 0x0b;                               (* 0x0f0c (+0x033): js     0xf19 (+0x040) *)
  0x48; 0x89; 0xdf;                         (* 0x0f0e (+0x035): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0f11 (+0x038): mov    %rbp,%rsi *)
  0xe8; 0x2f; 0xff; 0xff; 0xff;             (* 0x0f14 (+0x03b): call   0x0e48 (tcalc_x86_eq_separated_rational) *)
  0x49; 0x89; 0xc5;                         (* 0x0f19 (+0x040): mov    %rax,%r13 *)
  0x48; 0x89; 0xdf;                         (* 0x0f1c (+0x043): mov    %rbx,%rdi *)
  0x4c; 0x89; 0xe6;                         (* 0x0f1f (+0x046): mov    %r12,%rsi *)
  0xe8; 0x74; 0xf1; 0xff; 0xff;             (* 0x0f22 (+0x049): call   0x009b (.Leq_undo) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x0f27 (+0x04e): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x0b;                               (* 0x0f2b (+0x052): je     0xf38 (+0x05f) *)
  0x48; 0x89; 0xdf;                         (* 0x0f2d (+0x054): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0f30 (+0x057): mov    %rbp,%rsi *)
  0xe8; 0x55; 0xf7; 0xff; 0xff;             (* 0x0f33 (+0x05a): call   0x068d (tcalc_x86_eq_cc_close) *)
  0x4c; 0x89; 0xe8;                         (* 0x0f38 (+0x05f): mov    %r13,%rax *)
  0x48; 0x83; 0xc4; 0x08;                   (* 0x0f3b (+0x062): add    $0x8,%rsp *)
  0x41; 0x5d;                               (* 0x0f3f (+0x066): pop    %r13 *)
  0x41; 0x5c;                               (* 0x0f41 (+0x068): pop    %r12 *)
  0x5d;                                     (* 0x0f43 (+0x06a): pop    %rbp *)
  0x5b;                                     (* 0x0f44 (+0x06b): pop    %rbx *)
  0xc3                                      (* 0x0f45 (+0x06c): ret *)
];;

let TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_possible_rational_mc;;
let BYTES_LOADED_EQ_POSSIBLE_RATIONAL =
  prove_eq_slice_loaded 0x0ed9 tcalc_x86_eq_possible_rational_mc;;

(* Pure specification of tcalc_x86_eq_possible_rational (tentative unify + cc + separated + undo + cc). *)
let eq_possible_rational_spec = new_definition
 `eq_possible_rational_spec u_steps cc_steps dfs_steps sep_steps eqv rational_en bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
      nds ds_l ds_r ds_live ntold told_l told_r
      ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b =
    let ur = eq_unify_rational_spec u_steps cc_steps dfs_steps eqv rational_en bubble_en
               uf cap_uf active_apps touched nnodes neq_pairs
               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
               bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
               ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b in
    let urc = FST ur in
    let nt1 = FST (SND ur) in
    let ts1 = FST (SND (SND ur)) in
    let to1 = FST (SND (SND (SND ur))) in
    let b1 = FST (SND (SND (SND (SND ur)))) in
    let e1 = FST (SND (SND (SND (SND (SND ur))))) in
    let g1 = FST (SND (SND (SND (SND (SND (SND ur)))))) in
    let pk1 = FST (SND (SND (SND (SND (SND (SND (SND ur))))))) in
    let pg1 = FST (SND (SND (SND (SND (SND (SND (SND (SND ur)))))))) in
    let sg1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND ur))))))))) in
    let sn1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ur)))))))))) in
    let fl1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ur))))))))))) in
    let uf1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ur)))))))))))) in
    let tc1 = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ur)))))))))))) in
    if ~(urc = word 1) then
      (urc, nt1, ts1, to1, b1, e1, g1, pk1, pg1, sg1, sn1, fl1, uf1, tc1)
    else
      let df1 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv b1 e1 in
      let cc_pre =
        if ~(bubble_en = word 0) then
          eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df1
            kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf1 tc1 act_fn
        else (word 1:int64, uf1, tc1) in
      let prc_cc = FST cc_pre in
      let uf2 = FST (SND cc_pre) in
      let tc2 = SND (SND cc_pre) in
      let sep_out =
        if ival prc_cc < &0 then (prc_cc, g1, pk1, pg1, fl1)
        else
          eq_separated_rational_spec sep_steps df1 eqv bubble_en uf cap_uf uf2
            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
            capwork fuel_en mask nds ds_l ds_r ds_live ntold told_l told_r g1 pk1 pg1 fl1 in
      let res_rc = FST sep_out in
      let g2 = FST (SND sep_out) in
      let pk2 = FST (SND (SND sep_out)) in
      let pg2 = FST (SND (SND (SND sep_out))) in
      let fl2 = SND (SND (SND (SND sep_out))) in
      let nt_u = MIN nt1 ntrail in
      let b_u = eq_undo_bind_spec ts1 to1 ntrail nt1 b1 in
      let e_u = eq_undo_env_spec ts1 to1 ntrail nt1 e1 in
      let df_u = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv b_u e_u in
      let cc_post =
        if ~(bubble_en = word 0) then
          eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df_u
            kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf2 tc2 act_fn
        else (word 1:int64, uf2, tc2) in
      (res_rc, nt_u, ts1, to1, b_u, e_u, g2, pk2, pg2, sg1, sn1, fl2, FST (SND cc_post), SND (SND cc_post))`;;

let eq_possible_rational_halts = new_definition
 `eq_possible_rational_halts u_steps cc_steps dfs_steps sep_steps eqv rational_en bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
      nds ds_l ds_r ds_live ntold told_l told_r
      ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b <=>
    eq_unify_rational_halts u_steps cc_steps dfs_steps eqv rational_en bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs
      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
      ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b /\
    (let ur = eq_unify_rational_spec u_steps cc_steps dfs_steps eqv rational_en bubble_en
                uf cap_uf active_apps touched nnodes neq_pairs
                kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
                ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b in
     FST ur = word 1 ==>
       let nt1 = FST (SND ur) in
       let ts1 = FST (SND (SND ur)) in
       let to1 = FST (SND (SND (SND ur))) in
       let b1 = FST (SND (SND (SND (SND ur)))) in
       let e1 = FST (SND (SND (SND (SND (SND ur))))) in
       let g1 = FST (SND (SND (SND (SND (SND (SND ur)))))) in
       let pk1 = FST (SND (SND (SND (SND (SND (SND (SND ur))))))) in
       let pg1 = FST (SND (SND (SND (SND (SND (SND (SND (SND ur)))))))) in
       let fl1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ur))))))))))) in
       let uf1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ur)))))))))))) in
       let tc1 = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ur)))))))))))) in
       let df1 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv b1 e1 in
       let cc_pre =
         if ~(bubble_en = word 0) then
           eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df1
             kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf1 tc1 act_fn
         else (word 1:int64, uf1, tc1) in
       let b_u = eq_undo_bind_spec ts1 to1 ntrail nt1 b1 in
       let e_u = eq_undo_env_spec ts1 to1 ntrail nt1 e1 in
       let df_u = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv b_u e_u in
       (~(bubble_en = word 0) ==>
          eq_cc_close_halts cc_steps uf cap_uf active_apps touched nnodes neq_pairs df1
            kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf1 tc1 act_fn /\
          eq_cc_close_halts cc_steps uf cap_uf active_apps touched nnodes neq_pairs df_u
            kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r (FST (SND cc_pre)) (SND (SND cc_pre)) act_fn) /\
       (~(ival (FST cc_pre) < &0) ==>
          eq_separated_rational_halts sep_steps df1 eqv bubble_en uf cap_uf (FST (SND cc_pre))
            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
            capwork fuel_en mask nds ds_l ds_r ds_live ntold told_l told_r g1 pk1 pg1 fl1))`;;

(* Pure mathematical guarantee: possible_rational NEVER leaks bindings or trail height. *)
let EQ_POSSIBLE_RATIONAL_RESTORES_BINDINGS = prove
 (`!u_steps cc_steps dfs_steps sep_steps eqv rational_en bubble_en
    uf cap_uf active_apps touched nnodes neq_pairs
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
    nds ds_l ds_r ds_live ntold told_l told_r
    ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b.
     ntrail <= captrail /\ val a < val nnodes /\ val b < val nnodes /\
     eq_trail_wf capbind capenv nnodes ntrail ts to bind_fn env_fn /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 3
                ==> val (word_zx (val_fn u):int32) < val capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 4
                ==> val (word_zx (val_fn u):int32) < val capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= 2 EXP 32) /\
     (!j:int32. val (argv_fn j) < val nnodes) /\
     eq_possible_rational_halts u_steps cc_steps dfs_steps sep_steps eqv rational_en bubble_en
       uf cap_uf active_apps touched nnodes neq_pairs
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
       nds ds_l ds_r ds_live ntold told_l told_r
       ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b
     ==> let r = eq_possible_rational_spec u_steps cc_steps dfs_steps sep_steps eqv rational_en bubble_en
                   uf cap_uf active_apps touched nnodes neq_pairs
                   kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
                   nds ds_l ds_r ds_live ntold told_l told_r
                   ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b in
         FST (SND r) = ntrail /\
         (!v. FST (SND (SND (SND (SND r)))) v = bind_fn v) /\
         (!v. FST (SND (SND (SND (SND (SND r))))) v = env_fn v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_possible_rational_spec; eq_possible_rational_halts; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  MP_TAC (SPECL
    [`u_steps:num`; `cc_steps:num`; `dfs_steps:num->num`; `eqv:int64`; `rational_en:int32`; `bubble_en:int32`;
     `uf:int64`; `cap_uf:int64`; `active_apps:int64`; `touched:int64`; `nnodes:int32`; `neq_pairs:int64`;
     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
     `val_fn:int32->int64`; `argv_fn:int32->int32`;
     `bind_p:int64`; `env_p:int64`; `capbind:int32`; `capenv:int32`; `captrail:num`;
     `capwork:int64`; `fuel_en:int32`; `mask:int64`; `eqp_l:num->int32`; `eqp_r:num->int32`; `act_fn:num->int32`;
     `ntrail:num`; `ts:num->int32`; `to:num->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
     `gen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
     `seengen:int32`; `seen_fn:int32->int32`; `fuel:int64`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
     `a:int32`; `b:int32`] EQ_UNIFY_RATIONAL_SOUND_ROLLBACK) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THENL [
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `MIN (FST (SND (eq_unify_rational_spec u_steps cc_steps dfs_steps eqv rational_en bubble_en
      uf cap_uf active_apps touched nnodes neq_pairs kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
      ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b))) ntrail = ntrail`
      (fun th -> ASM_REWRITE_TAC[th]) THEN ASM_ARITH_TAC
  ]);;

let eq_possible_write_frame = new_definition
 `eq_possible_write_frame (stackpointer:int64) (vm:int64)
                          (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                          (work:int64) (pairs:int64) (uf:int64) (active_apps:int64) (touched:int64)
                          (nnodes:int32) (capbind:int32) (capenv:int32) (captrail:num)
                          (capwork:int64) (mask:int64) (cap_uf:int64) (cc_ok:bool) =
    (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11;
                RBX; RBP; R12; R13; R14; R15] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 272), 272);
                memory :> bytes (bind_p, 4 * val capbind);
                memory :> bytes (env_p, 4 * val capenv);
                memory :> bytes (trail_p, 8 * captrail);
                memory :> bytes (seen, 4 * val (nnodes:int32));
                memory :> bytes (work, 4 * val (capwork:int64));
                memory :> bytes (pairs, 16 * (val (mask:int64) + 1));
                memory :> bytes (uf, if cc_ok then 4 * val (cap_uf:int64) else 0);
                memory :> bytes (active_apps, if cc_ok then 4 * val (cap_uf:int64) else 0);
                memory :> bytes (touched, if cc_ok then 4 * val (cap_uf:int64) else 0)] ,,
     MAYCHANGE [memory :> bytes64 (word_add vm (word 112));
                memory :> bytes64 (word_add vm (word 144))] ,,
     MAYCHANGE [memory :> bytes32 (word_add vm (word 168));
                memory :> bytes32 (word_add vm (word 172))] ,,
     MAYCHANGE [events])`;;

let eq_possible_nonoverlap = new_definition
 `eq_possible_nonoverlap (pc:num) (vm:int64) (eqv:int64) (nodes:int64) (argv:int64)
                         (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                         (work:int64) (pairs:int64) (eq_pairs:int64)
                         (uf:int64) (active_apps:int64) (touched:int64) (ds:int64) (told:int64)
                         (nnodes:int32) (nargv:num) (capbind:int32) (capenv:int32) (captrail:num)
                         (capwork:int64) (mask:int64) (neq_pairs:int64) (cap_uf:int64)
                         (nds:int64) (ntold:int64) (stackpointer:int64) <=>
    let sp_r = (word_sub stackpointer (word 272), 280) in
    let ds_r = (ds, 16 * val nds) in
    let told_r = (told, 8 * val ntold) in
    eq_unify_nonoverlap pc vm eqv nodes argv bind_p env_p trail_p seen work pairs eq_pairs
      uf active_apps touched nnodes nargv capbind capenv captrail capwork mask neq_pairs cap_uf
      (word_sub stackpointer (word 48)) /\
    eq_cc_nonoverlap pc vm eqv nodes argv bind_p env_p eq_pairs uf active_apps touched
      nnodes nargv capbind capenv neq_pairs cap_uf (word_sub stackpointer (word 48)) /\
    eq_sep_nonoverlap pc vm eqv nodes argv bind_p env_p work pairs uf ds told
      nnodes nargv capbind capenv capwork mask cap_uf nds ntold (word_sub stackpointer (word 48)) /\
    nonoverlapping (word pc, 5475) sp_r /\
    nonoverlapping sp_r (vm, 232) /\ nonoverlapping sp_r (eqv, 96) /\
    nonoverlapping sp_r (nodes, 40 * val (nnodes:int32)) /\ nonoverlapping sp_r (argv, 4 * nargv) /\
    nonoverlapping sp_r (bind_p, 4 * val capbind) /\ nonoverlapping sp_r (env_p, 4 * val capenv) /\
    nonoverlapping sp_r (trail_p, 8 * captrail) /\ nonoverlapping sp_r (seen, 4 * val (nnodes:int32)) /\
    nonoverlapping sp_r (work, 4 * val (capwork:int64)) /\ nonoverlapping sp_r (pairs, 16 * (val (mask:int64) + 1)) /\
    nonoverlapping sp_r (eq_pairs, 8 * val (neq_pairs:int64)) /\ nonoverlapping sp_r (uf, 4 * val (cap_uf:int64)) /\
    nonoverlapping sp_r ds_r /\ nonoverlapping sp_r told_r /\
    nonoverlapping (bind_p, 4 * val capbind) ds_r /\ nonoverlapping (env_p, 4 * val capenv) ds_r /\
    nonoverlapping (trail_p, 8 * captrail) ds_r /\ nonoverlapping (seen, 4 * val (nnodes:int32)) ds_r /\
    nonoverlapping (bind_p, 4 * val capbind) told_r /\ nonoverlapping (env_p, 4 * val capenv) told_r /\
    nonoverlapping (trail_p, 8 * captrail) told_r /\ nonoverlapping (seen, 4 * val (nnodes:int32)) told_r /\
    (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0) ==>
       nonoverlapping sp_r (active_apps, 4 * val (cap_uf:int64)) /\ nonoverlapping sp_r (touched, 4 * val (cap_uf:int64)) /\
       nonoverlapping (uf, 4 * val (cap_uf:int64)) ds_r /\ nonoverlapping (active_apps, 4 * val (cap_uf:int64)) ds_r /\
       nonoverlapping (touched, 4 * val (cap_uf:int64)) ds_r /\
       nonoverlapping (uf, 4 * val (cap_uf:int64)) told_r /\ nonoverlapping (active_apps, 4 * val (cap_uf:int64)) told_r /\
       nonoverlapping (touched, 4 * val (cap_uf:int64)) told_r)`;;

eq_extra_nov_names := "eq_possible_nonoverlap" :: !eq_extra_nov_names;;
eq_extra_nov_defs := eq_possible_nonoverlap :: !eq_extra_nov_defs;;

let TCALC_X86_EQ_POSSIBLE_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0ed9)) tcalc_x86_eq_possible_rational_mc /\
            read RIP s = word (pc + 0x0f3b) /\
            read RSP s = word_sub stackpointer (word 40) /\
            read RAX s = rv /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = rv /\
            read RBX s = rbx0 /\ read RBP s = rbp0 /\
            read R12 s = r12_0 /\ read R13 s = r13_0)
       (MAYCHANGE [RIP; RSP; RBX; RBP; R12; R13] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x062)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 98 = pc + 3899`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY SAFE_MONOTONE_MAYCHANGE_TAC);;

(* Top-level theorem for Slice 18: tcalc_x86_eq_possible_rational (off=0x0ed9, 109B). *)
let TCALC_X86_EQ_POSSIBLE_RATIONAL_CORRECT = prove
 (`!u_steps cc_steps dfs_steps sep_steps pc vm eqv nodes argv bind_p env_p trail_p seen work pairs eq_pairs
    uf active_apps touched ds told
    nnodes nargv capbind capenv captrail capwork mask neq_pairs cap_uf nds ntold
    fuel_en rational_en bubble_en kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    eqp_l eqp_r act_fn ds_l ds_r ds_live told_l told_r
    ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let cc_ok <=> ~(bubble_en = word 0) /\
                 ~(uf = word 0) /\ val nnodes <= val cap_uf /\
                 ~(active_apps = word 0) /\ ~(touched = word 0) in
     ~(eqv = word 0) /\
     ntrail <= captrail /\ captrail < 2 EXP 64 /\ 8 * captrail <= 2 EXP 64 /\
     val a < val nnodes /\ val b < val nnodes /\
     val nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\
     4 * val capwork <= 2 EXP 64 /\ 4 * val nnodes <= 2 EXP 64 /\
     16 * (val (mask:int64) + 1) <= 2 EXP 64 /\ 4 * val (cap_uf:int64) <= 2 EXP 64 /\ 8 * val (neq_pairs:int64) <= 2 EXP 64 /\
     16 * val nds <= 2 EXP 64 /\ 8 * val ntold <= 2 EXP 64 /\
     ~(bind_p = word 0) /\ ~(env_p = word 0) /\
     eq_trail_wf capbind capenv nnodes ntrail ts to bind_fn env_fn /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 3
                ==> val (word_zx (val_fn u):int32) < val capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 4
                ==> val (word_zx (val_fn u):int32) < val capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val neq_pairs ==> val (eqp_l i) < val nnodes /\ val (eqp_r i) < val nnodes) /\
     (!i. i < val nds /\ ~(ds_live i = word 0) ==> val (ds_l i) < val nnodes /\ val (ds_r i) < val nnodes) /\
     (!i. i < val ntold ==> val (told_l i) < val nnodes /\ val (told_r i) < val nnodes) /\
     eq_possible_nonoverlap pc vm eqv nodes argv bind_p env_p trail_p seen work pairs eq_pairs
       uf active_apps touched ds told nnodes nargv capbind capenv captrail capwork mask neq_pairs cap_uf nds ntold stackpointer /\
     eq_possible_rational_halts u_steps cc_steps dfs_steps sep_steps eqv rational_en bubble_en
       uf cap_uf active_apps touched nnodes neq_pairs
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
       nds ds_l ds_r ds_live ntold told_l told_r
       ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0ed9) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 56))) s = told /\
                read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 136))) s = ntold /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes64 (word_add eqv (word 32))) s = nds /\
                read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_trail_mem vm trail_p ntrail captrail ts to s /\
                eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
                eq_seen_mem seen nnodes seen_fn s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
                eq_told_ro_mem told ntold told_l told_r s /\
                eq_uf_mem uf cap_uf uf_fn s /\
                (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
                 ==> eq_touched_mem touched cap_uf tch_fn s))
           (\s. let res = eq_possible_rational_spec u_steps cc_steps dfs_steps sep_steps eqv rational_en bubble_en
                            uf cap_uf active_apps touched nnodes neq_pairs
                            kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
                            nds ds_l ds_r ds_live ntold told_l told_r
                            ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b in
                let rc = FST res in
                let nt' = FST (SND res) in
                let ts' = FST (SND (SND res)) in
                let to' = FST (SND (SND (SND res))) in
                let b' = FST (SND (SND (SND (SND res)))) in
                let e' = FST (SND (SND (SND (SND (SND res))))) in
                let g' = FST (SND (SND (SND (SND (SND (SND res)))))) in
                let pk' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
                let pg' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
                let sg' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
                let sn' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
                let fl' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                let uf' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                let tc' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = rc /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fl' /\
                read (memory :> bytes32 (word_add vm (word 168))) s = sg' /\
                read (memory :> bytes32 (word_add vm (word 172))) s = g' /\
                eq_bind_env_mem vm bind_p env_p capbind capenv b' e' s /\
                eq_trail_mem vm trail_p nt' captrail ts' to' s /\
                eq_pairs_mem pairs mask pk' pg' s /\
                eq_seen_mem seen nnodes sn' s /\
                (cc_ok ==> eq_uf_mem uf cap_uf uf' s /\ eq_touched_mem touched cap_uf tc' s))
           (eq_possible_write_frame stackpointer vm bind_p env_p trail_p seen work pairs uf active_apps touched
              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_possible_rational_spec; eq_possible_rational_halts; eq_possible_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ABBREV_TAC `ur = eq_unify_rational_spec u_steps cc_steps dfs_steps eqv rational_en bubble_en
                     uf cap_uf active_apps touched nnodes neq_pairs
                     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     bind_p env_p capbind capenv captrail capwork fuel_en mask eqp_l eqp_r act_fn
                     ntrail ts to bind_fn env_fn gen pkey_fn pgen_fn seengen seen_fn fuel uf_fn tch_fn a b` THEN
  ABBREV_TUPLE_TAC "ur" ["urc"; "nt1"; "ts1"; "to1"; "b1"; "e1"; "g1"; "pk1"; "pg1"; "sg1"; "sn1"; "fl1"; "uf1"; "tc1"] THEN
  (let has_sep_halts t = can (find_term (fun c -> is_const c && fst (dest_const c) = "eq_separated_rational_halts")) t in
   FIRST_ASSUM (fun h_ur ->
     if is_eq (concl h_ur) && rhs (concl h_ur) = `ur:int64#num#(num->int32)#(num->int32)#(num->int32)#(num->int32)#int32#(int64->int64)#(int64->int32)#int32#(int32->int32)#int64#(int32->int32)#(int32->int32)` then
       RULE_ASSUM_TAC (fun th -> if is_imp (concl th) && has_sep_halts (concl th) then REWRITE_RULE[h_ur] th else th)
     else fail()) THEN
   (fun (asl, _ as gl) ->
     let ab_ths = mapfilter (fun (_, th) ->
       if is_eq (concl th) && is_var (rhs (concl th)) &&
          mem (fst (dest_var (rhs (concl th)))) ["urc"; "nt1"; "ts1"; "to1"; "b1"; "e1"; "g1"; "pk1"; "pg1"; "sg1"; "sn1"; "fl1"; "uf1"; "tc1"]
       then th else fail()) asl in
     RULE_ASSUM_TAC (fun h -> if is_imp (concl h) && has_sep_halts (concl h) then REWRITE_RULE ab_ths h else h) gl) THEN
   SUBGOAL_THEN `SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (ur:int64#num#(num->int32)#(num->int32)#(num->int32)#(num->int32)#int32#(int64->int64)#(int64->int32)#int32#(int32->int32)#int64#(int32->int32)#(int32->int32))))))))))))) = (uf1, tc1)`
     (fun h_pair ->
       REWRITE_TAC[h_pair] THEN
       RULE_ASSUM_TAC (fun h -> if is_imp (concl h) && has_sep_halts (concl h) then REWRITE_RULE[h_pair] h else h)) THENL
   [MAP_EVERY EXPAND_TAC ["uf1"; "tc1"] THEN REWRITE_TAC[PAIR]; ALL_TAC]) THEN
  let PR_EPILOGUE_DISCHARGE rv_tm =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; rv_tm]
                  TCALC_X86_EQ_POSSIBLE_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_EQ_POSSIBLE_RATIONAL THEN ASM_REWRITE_TAC[];
      SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      FORWARD_MEM_EQ_TAC `s1:x86state` THEN
      TRY (FIRST_ASSUM (fun h_nt ->
        if concl h_nt = `nt_u:num = ntrail` then
          RULE_ASSUM_TAC (fun th -> if free_in `s1:x86state` (concl th) && not (maychange_term (concl th)) then REWRITE_RULE[h_nt] th else th)
        else fail())) THEN
      TRY (FIRST_ASSUM (fun h_b ->
        if concl h_b = `bubble_en:int32 = word 0` then
          RULE_ASSUM_TAC (fun th -> if free_in `s1:x86state` (concl th) && not (maychange_term (concl th)) then REWRITE_RULE[h_b] th else th)
        else fail())) THEN
      ASM_REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]
    ] in
  (* Step 1: prologue + call unify_rational -> pc + 0x0ef2 *)
  ENSURES_SEQUENCE_TAC `pc + 0x0ef2`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 40) /\
        read RAX s = urc /\ read RBX s = vm /\ read RBP s = eqv /\
        read R12 s = word ntrail /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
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
        read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
        read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
        read (memory :> bytes32 (word_add vm (word 172))) s = g1 /\
        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
        read (memory :> bytes64 (word_add eqv (word 32))) s = nds /\
        read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
        eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
        eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
        eq_pairs_mem pairs mask pk1 pg1 s /\
        eq_seen_mem seen nnodes sn1 s /\
        eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
        eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
        eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
        eq_told_ro_mem told ntold told_l told_r s /\
        eq_uf_mem uf cap_uf uf1 s /\
        ((~(bubble_en = word 0) /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
         ==> eq_touched_mem touched cap_uf tc1 s) /\
        ((bubble_en = word 0 /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
         ==> eq_touched_mem touched cap_uf tch_fn s)` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x0b61`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 48) /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0ef2) /\
          read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
          read RBX s = vm /\ read RBP s = eqv /\
          read R12 s = word ntrail /\ read R13 s = r13_0 /\
          read R14 s = r14_0 /\ read R15 s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 56))) s = told /\
          read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 136))) s = ntold /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 172))) s = gen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes64 (word_add eqv (word 32))) s = nds /\
          read (memory :> bytes32 (word_add eqv (word 40))) s = rational_en /\
          read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
          eq_trail_mem vm trail_p ntrail captrail ts to s /\
          eq_pairs_mem pairs mask pkey_fn pgen_fn s /\
          eq_seen_mem seen nnodes seen_fn s /\
          eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
          eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
          eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
          eq_told_ro_mem told ntold told_l told_r s /\
          eq_uf_mem uf cap_uf uf_fn s /\
          (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
           ==> eq_touched_mem touched cap_uf tch_fn s)` THEN
    CONJ_TAC THENL [
      GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN GHOST_INTRO_TAC `rcx_v:int64` `read RCX` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
      EXTRACT_REG32_TAC `read ECX s0` ECX `read RCX s0` THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--9) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_pr" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN TRY (PRESERVE_REG32_TAC ECX THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (STACK_MAYCHANGE_TAC `272` THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_ds_ro_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_ds_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_ds_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_told_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_told_ro_mem] o check (fun th -> can (find_term ((=) `eq_told_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      STRIP_TAC THEN SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 272), 280) (touched:int64, 4 * val (cap_uf:int64))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_touched_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`; ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th) else fail())) THEN
      REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
      (* Call TCALC_X86_EQ_UNIFY_RATIONAL_CORRECT *)
      RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      MP_TAC (SPECL
        [`u_steps:num`; `cc_steps:num`; `dfs_steps:num->num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
         `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`; `eq_pairs:int64`;
         `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:num`;
         `capwork:int64`; `mask:int64`; `neq_pairs:int64`; `cap_uf:int64`;
         `fuel_en:int32`; `rational_en:int32`; `bubble_en:int32`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`; `eqp_l:num->int32`; `eqp_r:num->int32`; `act_fn:num->int32`;
         `ntrail:num`; `ts:num->int32`; `to:num->int32`; `bind_fn:num->int32`; `env_fn:num->int32`;
         `gen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
         `seengen:int32`; `seen_fn:int32->int32`; `fuel:int64`; `uf_fn:int32->int32`; `tch_fn:int32->int32`;
         `a:int32`; `b:int32`;
         `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0ef2):int64`;
         `vm:int64`; `eqv:int64`; `word ntrail:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
        TCALC_X86_EQ_UNIFY_RATIONAL_CORRECT) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[eq_unify_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
        REWRITE_TAC (stack_frame_rews `272`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
        NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_write_frame; SOME_FLAGS]) THEN
        NORM_STACK_ASSUMS_TAC THEN
        MAP_EVERY EXPAND_TAC ["urc"; "nt1"; "ts1"; "to1"; "b1"; "e1"; "g1"; "pk1"; "pg1"; "sg1"; "sn1"; "fl1"; "uf1"; "tc1"; "ur"] THEN
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `~(bubble_en:int32 = word 0) /\ ~(uf:int64 = word 0) /\ val (nnodes:int32) <= val (cap_uf:int64) /\ ~(active_apps:int64 = word 0) /\ ~(touched:int64 = word 0)` THENL [
          POP_ASSUM (fun h ->
            let h_eqv = ASSUME `~(eqv:int64 = word 0)` in
            RULE_ASSUM_TAC (fun th -> if concl th = `~(eqv:int64 = word 0)` then th else REWRITE_RULE[h_eqv; h] th) THEN
            ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; eq_cc_nonoverlap; eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_ds_ro_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_ds_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_ds_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_told_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_told_ro_mem] o check (fun th -> can (find_term ((=) `eq_told_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          ASM_MESON_TAC[];
          POP_ASSUM (fun h ->
            let h_eqv = ASSUME `~(eqv:int64 = word 0)` in
            RULE_ASSUM_TAC (fun th -> if concl th = `~(eqv:int64 = word 0)` then th else REWRITE_RULE[h_eqv; h] th) THEN
            ASSUME_TAC h) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_nonoverlap; eq_cc_nonoverlap; eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
          MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] (SPEC_ALL (SPEC `u_steps:num` EQ_UNIFY_RATIONAL_NOT_CC_OK))) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN (fun h ->
            SUBGOAL_THEN `uf1 = (uf_fn:int32->int32) /\ tc1 = (tch_fn:int32->int32)`
              (fun h2 -> REWRITE_TAC[h2]) THENL
            [MAP_EVERY EXPAND_TAC ["uf1"; "tc1"; "ur"] THEN REWRITE_TAC[CONJUNCT1 h; CONJUNCT2 h]; ALL_TAC])] THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_ds_ro_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_ds_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_ds_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_told_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_told_ro_mem] o check (fun th -> can (find_term ((=) `eq_told_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          STRIP_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
          TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_touched_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`; ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th) else fail())) THEN
          REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
        ]
      ]
    ];
    (* Step 2: branch on urc != 1 vs urc == 1 *)
    ASM_CASES_TAC `urc:int64 = word 1` THENL [
      ASM_REWRITE_TAC[] THEN
      (* Derive trail/binding WF after unify_rational *)
      SUBGOAL_THEN `ntrail <= nt1 /\ nt1 <= captrail /\ eq_trail_wf capbind capenv nnodes nt1 ts1 to1 b1 e1` STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["nt1"; "ts1"; "to1"; "b1"; "e1"; "ur"] THEN
       REWRITE_TAC[eq_unify_rational_spec; LET_DEF; LET_END_DEF] THEN
       ASM_CASES_TAC `val (capwork:int64) < 2` THENL [ASM_REWRITE_TAC[FST; SND; LE_REFL]; ALL_TAC] THEN
       ASM_REWRITE_TAC[] THEN
       MP_TAC (SPECL
         [`nargv:num`; `u_steps:num`; `cc_steps:num`; `dfs_steps:num->num`; `eqv:int64`; `rational_en:int32`; `bubble_en:int32`;
          `uf:int64`; `cap_uf:int64`; `active_apps:int64`; `touched:int64`; `nnodes:int32`; `neq_pairs:int64`;
          `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
          `val_fn:int32->int64`; `argv_fn:int32->int32`;
          `bind_p:int64`; `env_p:int64`; `capbind:int32`; `capenv:int32`; `captrail:num`;
          `capwork:int64`; `fuel_en:int32`; `mask:int64`; `eqp_l:num->int32`; `eqp_r:num->int32`; `act_fn:num->int32`;
          `ntrail:num`; `[(a:int32, b:int32)]`; `ntrail:num`; `ts:num->int32`; `to:num->int32`;
          `bind_fn:num->int32`; `env_fn:num->int32`; `eq_pairs_begin_gen gen`; `pkey_fn:int64->int64`;
          `eq_pairs_begin_pgen gen mask pgen_fn`; `seengen:int32`; `seen_fn:int32->int32`; `fuel:int64`;
          `uf_fn:int32->int32`; `tch_fn:int32->int32`; `bind_fn:num->int32`; `env_fn:num->int32`]
         EQ_UNIFY_RATIONAL_LOOP_PRESERVES_WF_AND_ROLLBACK) THEN
       REWRITE_TAC[LET_DEF; LET_END_DEF; ALL] THEN CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN
       ANTS_TAC THENL
       [RULE_ASSUM_TAC (REWRITE_RULE[eq_unify_rational_halts; LET_DEF; LET_END_DEF]) THEN
        ASM_SIMP_TAC[LE_REFL; EQ_UNDO_BIND_EMPTY; EQ_UNDO_ENV_EMPTY; ARITH_RULE `~(x < 2) ==> 2 <= x`;
                     ARITH_RULE `x < 2 EXP 32 ==> x <= 2 EXP 32`];
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
      ABBREV_TAC `df1 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv b1 e1` THEN
      ABBREV_TAC `cc_pre = if ~(bubble_en:int32 = word 0) then eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df1 kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf1 tc1 act_fn else (word 1:int64, uf1, tc1)` THEN
      ABBREV_TUPLE_TAC "cc_pre" ["prc_cc"; "uf2"; "tc2"] THEN
      FIRST_ASSUM (fun th ->
        if is_imp (concl th) && can (find_term (fun c -> is_const c && fst (dest_const c) = "eq_separated_rational_halts")) (concl th) then
          STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `urc:int64 = word 1`] th)
        else fail()) THEN
      (fun (asl, _ as gl) ->
        let ab_ths = mapfilter (fun (_, th) ->
          if is_eq (concl th) && is_var (rhs (concl th)) &&
             mem (fst (dest_var (rhs (concl th)))) ["df1"; "cc_pre"; "prc_cc"; "uf2"; "tc2"]
          then th else fail()) asl in
        RULE_ASSUM_TAC (fun h ->
          if can (find_term (fun c -> is_const c && fst (dest_const c) = "eq_separated_rational_halts")) (concl h) ||
             can (find_term ((=) `eq_cc_close_halts`)) (concl h) then
            REWRITE_RULE ab_ths h
          else h) gl) THEN
      ABBREV_TAC `sep_out = if ival (prc_cc:int64) < &0 then (prc_cc, g1, pk1, pg1, fl1) else eq_separated_rational_spec sep_steps df1 eqv bubble_en uf cap_uf uf2 kind_fn flags_fn nargs_fn args_fn val_fn argv_fn capwork fuel_en mask nds ds_l ds_r ds_live ntold told_l told_r g1 pk1 pg1 fl1` THEN
      ABBREV_TUPLE_TAC "sep_out" ["res_rc"; "g2"; "pk2"; "pg2"; "fl2"] THEN
      (* Reach .Lpr_undo_ret (pc + 0x0f19) with RAX = res_rc *)
      ENSURES_SEQUENCE_TAC `pc + 0x0f19`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 40) /\
            read RAX s = res_rc /\ read RBX s = vm /\ read RBP s = eqv /\
            read R12 s = word ntrail /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fl2 /\
            read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
            read (memory :> bytes32 (word_add vm (word 172))) s = g2 /\
            read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
            eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
            eq_pairs_mem pairs mask pk2 pg2 s /\
            eq_seen_mem seen nnodes sn1 s /\
            eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
            eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
            ((~(bubble_en = word 0) /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
             ==> eq_uf_mem uf cap_uf uf2 s /\ eq_touched_mem touched cap_uf tc2 s)` THEN
      CONJ_TAC THENL [
        (* Optional cc_close -> separated_rational *)
        (let CALL_SEP_TAC uf_cur_tm tc_cur_tm =
          ENSURES_SEQUENCE_TAC `pc + 0x0e48`
           (subst [uf_cur_tm, `uf_cur_v:int32->int32`; tc_cur_tm, `tc_cur_v:int32->int32`]
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 48) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0f19) /\
                read RDI s = vm /\ read RSI s = eqv /\
                read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = word ntrail /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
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
                read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = g1 /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes64 (word_add eqv (word 32))) s = nds /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
                eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
                eq_pairs_mem pairs mask pk1 pg1 s /\
                eq_seen_mem seen nnodes sn1 s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
                eq_told_ro_mem told ntold told_l told_r s /\
                eq_uf_mem uf cap_uf uf_cur_v s /\
                ((~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
                 ==> eq_touched_mem touched cap_uf tc_cur_v s)`) in
        let DO_SEP_CALL uf_cur_tm tc_cur_tm =
          GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          MP_TAC (SPECL
            [`sep_steps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
             `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `uf:int64`; `ds:int64`; `told:int64`;
             `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
             `cap_uf:int64`; `nds:int64`; `ntold:int64`; `fuel_en:int32`; `bubble_en:int32`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
             `val_fn:int32->int64`; `argv_fn:int32->int32`; `b1:num->int32`; `e1:num->int32`; uf_cur_tm;
             `ds_l:num->int32`; `ds_r:num->int32`; `ds_live:num->int32`; `told_l:num->int32`; `told_r:num->int32`;
             `g1:int32`; `pk1:int64->int64`; `pg1:int64->int32`; `fl1:int64`;
             `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0f19):int64`;
             `vm:int64`; `eqv:int64`; `word ntrail:int64`; `r13_c:int64`; `r14_0:int64`; `r15_0:int64`]
            TCALC_X86_EQ_SEPARATED_RATIONAL_CORRECT) THEN
          ANTS_TAC THENL [
            ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th) && can (find_term ((=) `b1:num->int32`)) (concl th))) THEN
            REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `u:int32` THEN DISCH_TAC THEN TRY (EXPAND_TAC "df1") THEN TRY (EXPAND_TAC "df") THEN TRY (EXPAND_TAC "df_u") THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY (X_GEN_TAC `w:int32` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_MESON_TAC[];
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
          ] THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN
            ASM_SIMP_TAC[];
            REWRITE_TAC[eq_sep_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
            REWRITE_TAC (stack_frame_rews `272`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_sep_write_frame; SOME_FLAGS; eq_unify_nonoverlap; eq_cc_nonoverlap; eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
            TRY (FIRST_ASSUM (fun h_b ->
              if concl h_b = `bubble_en:int32 = word 0` then
                RULE_ASSUM_TAC (fun th -> if free_in `s1:x86state` (concl th) && not (maychange_term (concl th)) then REWRITE_RULE[h_b] th else th)
              else fail())) THEN
            MAP_EVERY UNABBREV_TAC ["res_rc"; "g2"; "pk2"; "pg2"; "fl2"; "sep_out"; "df1"] THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STRIP_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
            TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_touched_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`; ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th) else fail())) THEN
            CONJ_TAC THENL [
              REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
              REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
            ]
          ] in
        ASM_CASES_TAC `bubble_en:int32 = word 0` THENL [
          SUBGOAL_THEN `prc_cc:int64 = word 1 /\ ~(ival (prc_cc:int64) < &0) /\ uf2 = uf1 /\ tc2 = tc1` STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["prc_cc"; "uf2"; "tc2"; "cc_pre"] THEN ASM_REWRITE_TAC[FST; SND; ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
          CALL_SEP_TAC `uf1:int32->int32` `tch_fn:int32->int32` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
            ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x019)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 25 = pc + 3826`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (3--4) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (5--7) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_pr" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (STACK_MAYCHANGE_TAC `272` THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_ds_ro_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_ds_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_ds_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_told_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_told_ro_mem] o check (fun th -> can (find_term ((=) `eq_told_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STRIP_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
            TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_touched_mem`)) (concl th) && can (find_term ((=) `tch_fn:int32->int32`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `bubble_en:int32 = word 0`; ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`; ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th) else fail())) THEN
            REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
            DO_SEP_CALL `uf1:int32->int32` `tch_fn:int32->int32`
          ];
          (* bubble_en != 0: call cc_close -> if < 0 jump to 0xf19, else call separated_rational *)
          ENSURES_SEQUENCE_TAC `pc + 0x0f09`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RAX s = prc_cc /\ read RBX s = vm /\ read RBP s = eqv /\
                read R12 s = word ntrail /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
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
                read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = g1 /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes64 (word_add eqv (word 32))) s = nds /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
                eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
                eq_pairs_mem pairs mask pk1 pg1 s /\
                eq_seen_mem seen nnodes sn1 s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
                eq_told_ro_mem told ntold told_l told_r s /\
                eq_uf_mem uf cap_uf uf2 s /\
                (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
                 ==> eq_touched_mem touched cap_uf tc2 s)` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x068d`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 48) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0f09) /\
                  read RDI s = vm /\ read RSI s = eqv /\
                  read RBX s = vm /\ read RBP s = eqv /\
                  read R12 s = word ntrail /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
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
                  read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = g1 /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  read (memory :> bytes64 (word_add eqv (word 32))) s = nds /\
                  read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
                  eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
                  eq_pairs_mem pairs mask pk1 pg1 s /\
                  eq_seen_mem seen nnodes sn1 s /\
                  eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                  eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                  eq_ds_ro_mem ds nds ds_l ds_r ds_live s /\
                  eq_told_ro_mem told ntold told_l told_r s /\
                  eq_uf_mem uf cap_uf uf1 s /\
                  (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
                   ==> eq_touched_mem touched cap_uf tc1 s)` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
              ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x019)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 25 = pc + 3826`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (3--4) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (5--7) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_pr" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (STACK_MAYCHANGE_TAC `272` THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_ds_ro_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_ds_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_ds_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_told_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_told_ro_mem] o check (fun th -> can (find_term ((=) `eq_told_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              STRIP_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
              TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_touched_mem`)) (concl th) && can (find_term ((=) `tc1:int32->int32`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(bubble_en:int32 = word 0)`; ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`; ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th) else fail())) THEN
              REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
              GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              MP_TAC (SPECL
                [`cc_steps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
                 `bind_p:int64`; `env_p:int64`; `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                 `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                 `val_fn:int32->int64`; `argv_fn:int32->int32`; `b1:num->int32`; `e1:num->int32`;
                 `eqp_l:num->int32`; `eqp_r:num->int32`; `uf1:int32->int32`; `tc1:int32->int32`; `act_fn:num->int32`;
                 `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0f09):int64`;
                 `vm:int64`; `eqv:int64`; `word ntrail:int64`; `r13_c:int64`; `r14_0:int64`; `r15_0:int64`]
                TCALC_X86_EQ_CC_CLOSE_CORRECT) THEN
              ANTS_TAC THENL [
                ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th) && can (find_term ((=) `b1:num->int32`)) (concl th))) THEN
                REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `u:int32` THEN DISCH_TAC THEN TRY (EXPAND_TAC "df1") THEN TRY (EXPAND_TAC "df") THEN TRY (EXPAND_TAC "df_u") THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY (X_GEN_TAC `w:int32` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_MESON_TAC[];
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
              ] THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
                REWRITE_TAC[eq_cc_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
                REWRITE_TAC (ASSUME `~(bubble_en:int32 = word 0)` :: stack_frame_rews `272`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_write_frame; SOME_FLAGS; eq_unify_nonoverlap; eq_cc_nonoverlap; eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["prc_cc"; "uf2"; "tc2"; "cc_pre"; "df1"] THEN ASM_REWRITE_TAC[] THEN
                ASM_CASES_TAC `~(uf:int64 = word 0) /\ val (nnodes:int32) <= val (cap_uf:int64) /\ ~(active_apps:int64 = word 0) /\ ~(touched:int64 = word 0)` THENL [
                  POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
                  UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
                  ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_ds_ro_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_ds_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_ds_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  REWRITE_TAC[eq_told_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_told_ro_mem] o check (fun th -> can (find_term ((=) `eq_told_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                  POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
                  UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
                  ASM_SIMP_TAC[EQ_CC_CLOSE_NOT_OK; FST; SND] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_ds_ro_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_ds_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_ds_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_told_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_told_ro_mem] o check (fun th -> can (find_term ((=) `eq_told_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  ASM_MESON_TAC[]
                ]
              ]
            ];
            ASM_CASES_TAC `ival (prc_cc:int64) < &0` THENL [
              SUBGOAL_THEN `(res_rc:int64) = prc_cc /\ (g2:int32) = g1 /\ (pk2:int64->int64) = pk1 /\ (pg2:int64->int32) = pg1 /\ (fl2:int64) = fl1` STRIP_ASSUME_TAC THENL
              [MAP_EVERY UNABBREV_TAC ["res_rc"; "g2"; "pk2"; "pg2"; "fl2"; "sep_out"] THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
              ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x030)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 48 = pc + 3849`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
              ENSURES_FINAL_STATE_TAC THEN
              FORWARD_MEM_EQ_TAC `s2:x86state` THEN
              ASM_REWRITE_TAC[] THEN FINISH_MEM_EQ_PC_TAC "pc_pr";
              CALL_SEP_TAC `uf2:int32->int32` `tc2:int32->int32` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
                ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x030)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 48 = pc + 3849`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (3--5) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_pr" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (STACK_MAYCHANGE_TAC `272` THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_ds_ro_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_ds_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_ds_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_told_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_told_ro_mem] o check (fun th -> can (find_term ((=) `eq_told_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                STRIP_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
                TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_touched_mem`)) (concl th) && can (find_term ((=) `tc2:int32->int32`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`; ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th) else fail())) THEN
                REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                DO_SEP_CALL `uf2:int32->int32` `tc2:int32->int32`
              ]
            ]
          ]
        ]);
        (* Step 3: .Lpr_undo_ret (pc + 0x0f19): undo + optional cc_close + return res_rc *)
        ABBREV_TAC `nt_u = MIN nt1 ntrail` THEN
        ABBREV_TAC `b_u = eq_undo_bind_spec ts1 to1 ntrail nt1 b1` THEN
        ABBREV_TAC `e_u = eq_undo_env_spec ts1 to1 ntrail nt1 e1` THEN
        SUBGOAL_THEN `nt_u = ntrail /\ eq_trail_wf capbind capenv nnodes ntrail ts1 to1 b_u e_u` STRIP_ASSUME_TAC THENL
        [CONJ_TAC THENL [EXPAND_TAC "nt_u" THEN ASM_ARITH_TAC;
                         MAP_EVERY EXPAND_TAC ["b_u"; "e_u"] THEN MATCH_MP_TAC EQ_UNDO_SPEC_PRESERVES_WF THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x0f27`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 40) /\
              read RBX s = vm /\ read RBP s = eqv /\ read R13 s = res_rc /\
              read R14 s = r14_0 /\ read R15 s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fl2 /\
              read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
              read (memory :> bytes32 (word_add vm (word 172))) s = g2 /\
              read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv b_u e_u s /\
              eq_trail_mem vm trail_p nt_u captrail ts1 to1 s /\
              eq_pairs_mem pairs mask pk2 pg2 s /\
              eq_seen_mem seen nnodes sn1 s /\
              eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
              eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
              ((~(bubble_en = word 0) /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
               ==> eq_uf_mem uf cap_uf uf2 s /\ eq_touched_mem touched cap_uf tc2 s)` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x009b`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 48) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0f27) /\
                read RDI s = vm /\ read RSI s = word ntrail /\
                read RBX s = vm /\ read RBP s = eqv /\ read R13 s = res_rc /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fl2 /\
                read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = g2 /\
                read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
                eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
                eq_pairs_mem pairs mask pk2 pg2 s /\
                eq_seen_mem seen nnodes sn1 s /\
                eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                ((~(bubble_en = word 0) /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
                 ==> eq_uf_mem uf cap_uf uf2 s /\ eq_touched_mem touched cap_uf tc2 s)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
            ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x040)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 64 = pc + 3865`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--4) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_pr" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (STACK_MAYCHANGE_TAC `272` THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STRIP_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
            TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_uf_mem`)) (concl th) && can (find_term ((=) `uf2:int32->int32`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(bubble_en:int32 = word 0)`; ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`; ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th) else fail())) THEN
            CONJ_TAC THENL [
              REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
              REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
            ];
            RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; eq_unify_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            MP_TAC (SPECL
              [`pc:num`; `vm:int64`; `trail_p:int64`; `bind_p:int64`; `env_p:int64`;
               `ntrail:num`; `nt1:num`; `val (capbind:int32)`; `val (capenv:int32)`;
               `ts1:num->int32`; `to1:num->int32`; `b1:num->int32`; `e1:num->int32`;
               `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0f27):int64`] TCALC_X86_EQ_UNDO_CORRECT) THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
              TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
              TRY (X_GEN_TAC `i:num` THEN STRIP_TAC THEN
                   FIRST_ASSUM (MP_TAC o SPEC `i:num` o CONJUNCT1 o REWRITE_RULE[eq_trail_wf] o
                     check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th) &&
                                      can (find_term ((=) `b1:num->int32`)) (concl th))) THEN
                   ASM_SIMP_TAC[] THEN NO_TAC) THEN
              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `272`) THEN NONOVERLAPPING_TAC;
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (MATCH_MP_TAC BYTES_LOADED_EQ_UNDO THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
              SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["b_u"; "e_u"] THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN SUBGOAL_THEN `i < nt1` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              STRIP_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
              TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_uf_mem`)) (concl th) && can (find_term ((=) `uf2:int32->int32`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(bubble_en:int32 = word 0)`; ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`; ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th) else fail())) THEN
              CONJ_TAC THENL [
                REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
              ]
            ]
          ];
          (* Post-undo optional cc_close -> mov r13, rax -> epilogue *)
          ASM_CASES_TAC `bubble_en:int32 = word 0` THENL [
            ASM_REWRITE_TAC[FST; SND] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0f3b`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 40) /\
                  read RAX s = res_rc /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fl2 /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = g2 /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv b_u e_u s /\
                  eq_trail_mem vm trail_p nt_u captrail ts1 to1 s /\
                  eq_pairs_mem pairs mask pk2 pg2 s /\
                  eq_seen_mem seen nnodes sn1 s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
              ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x04e)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 78 = pc + 3879`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC [3] THEN
              ENSURES_FINAL_STATE_TAC THEN
              FORWARD_MEM_EQ_TAC `s3:x86state` THEN
              FINISH_MEM_EQ_PC_TAC "pc_pr";
              PR_EPILOGUE_DISCHARGE `res_rc:int64`
            ];
            (* bubble_en != 0: restore CC via cc_close, then mov r13, rax -> epilogue *)
            ASM_REWRITE_TAC[FST; SND] THEN
            ABBREV_TAC `df_u = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv b_u e_u` THEN
            (fun (asl, _ as gl) ->
              let ab_ths = mapfilter (fun (_, th) ->
                if is_eq (concl th) && is_var (rhs (concl th)) &&
                   mem (fst (dest_var (rhs (concl th)))) ["b_u"; "e_u"; "df_u"]
                then th else fail()) asl in
              RULE_ASSUM_TAC (fun h ->
                if can (find_term ((=) `eq_cc_close_halts`)) (concl h) then
                  REWRITE_RULE ab_ths h
                else h) gl) THEN
            ABBREV_TAC `cc_post = eq_cc_close_spec cc_steps uf cap_uf active_apps touched nnodes neq_pairs df_u kind_fn val_fn nargs_fn args_fn argv_fn eqp_l eqp_r uf2 tc2 act_fn` THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0f38`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 40) /\
                  read R13 s = res_rc /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fl2 /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = g2 /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv b_u e_u s /\
                  eq_trail_mem vm trail_p nt_u captrail ts1 to1 s /\
                  eq_pairs_mem pairs mask pk2 pg2 s /\
                  eq_seen_mem seen nnodes sn1 s /\
                  (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
                   ==> eq_uf_mem uf cap_uf (FST (SND cc_post)) s /\ eq_touched_mem touched cap_uf (SND (SND cc_post)) s)` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x068d`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 48) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0f38) /\
                    read RDI s = vm /\ read RSI s = eqv /\
                    read RBX s = vm /\ read RBP s = eqv /\ read R13 s = res_rc /\
                    read R14 s = r14_0 /\ read R15 s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fl2 /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = g2 /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_bind_env_mem vm bind_p env_p capbind capenv b_u e_u s /\
                    eq_trail_mem vm trail_p nt_u captrail ts1 to1 s /\
                    eq_pairs_mem pairs mask pk2 pg2 s /\
                    eq_seen_mem seen nnodes sn1 s /\
                    eq_cc_view_mem eqv uf cap_uf eq_pairs neq_pairs active_apps touched s /\
                    eq_pairs_ro_mem eq_pairs neq_pairs eqp_l eqp_r s /\
                    (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
                     ==> eq_uf_mem uf cap_uf uf2 s /\ eq_touched_mem touched cap_uf tc2 s)` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
                ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x04e)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 78 = pc + 3879`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (3--5) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_pr" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (STACK_MAYCHANGE_TAC `272` THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_cc_view_mem] THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_cc_view_mem] o check (fun th -> can (find_term ((=) `eq_cc_view_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (REWRITE_TAC[eq_pairs_ro_mem] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_ro_mem] o check (fun th -> can (find_term ((=) `eq_pairs_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                STRIP_TAC THEN UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
                TRY (FIRST_ASSUM (fun th -> if is_imp (concl th) && can (find_term ((=) `eq_uf_mem`)) (concl th) && can (find_term ((=) `uf2:int32->int32`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `~(bubble_en:int32 = word 0)`; ASSUME `~(uf:int64 = word 0)`; ASSUME `val (nnodes:int32) <= val (cap_uf:int64)`; ASSUME `~(active_apps:int64 = word 0)`; ASSUME `~(touched:int64 = word 0)`] th) else fail())) THEN
                CONJ_TAC THENL [
                  REWRITE_TAC[eq_uf_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_uf_mem] o check (fun th -> can (find_term ((=) `eq_uf_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                  REWRITE_TAC[eq_touched_mem] THEN DISCH_TAC THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_touched_mem] o check (fun th -> can (find_term ((=) `eq_touched_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
                ];
                GHOST_INTRO_TAC `r12_c:int64` `read R12` THEN
                RULE_ASSUM_TAC (REWRITE_RULE[eq_possible_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                MP_TAC (SPECL
                  [`cc_steps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `nodes:int64`; `argv:int64`;
                   `bind_p:int64`; `env_p:int64`; `eq_pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                   `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`; `neq_pairs:int64`; `cap_uf:int64`;
                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                   `val_fn:int32->int64`; `argv_fn:int32->int32`; `b_u:num->int32`; `e_u:num->int32`;
                   `eqp_l:num->int32`; `eqp_r:num->int32`; `uf2:int32->int32`; `tc2:int32->int32`; `act_fn:num->int32`;
                   `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0f38):int64`;
                   `vm:int64`; `eqv:int64`; `r12_c:int64`; `res_rc:int64`; `r14_0:int64`; `r15_0:int64`]
                  TCALC_X86_EQ_CC_CLOSE_CORRECT) THEN
                ANTS_TAC THENL [
                  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_trail_wf] o check (fun th -> can (find_term ((=) `eq_trail_wf`)) (concl th) && can (find_term ((=) `b_u:num->int32`)) (concl th))) THEN
                  REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `u:int32` THEN DISCH_TAC THEN TRY (EXPAND_TAC "df1") THEN TRY (EXPAND_TAC "df") THEN TRY (EXPAND_TAC "df_u") THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY (X_GEN_TAC `w:int32` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_MESON_TAC[];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                ] THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
                  REWRITE_TAC[eq_cc_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
                  REWRITE_TAC (ASSUME `~(bubble_en:int32 = word 0)` :: stack_frame_rews `272`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                  NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_cc_write_frame; SOME_FLAGS; eq_unify_nonoverlap; eq_cc_nonoverlap; eq_sep_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                  NORM_STACK_ASSUMS_TAC THEN UNABBREV_TAC "cc_post" THEN UNABBREV_TAC "df_u" THEN ASM_REWRITE_TAC[] THEN
                  ASM_CASES_TAC `~(uf:int64 = word 0) /\ val (nnodes:int32) <= val (cap_uf:int64) /\ ~(active_apps:int64 = word 0) /\ ~(touched:int64 = word 0)` THENL [
                    POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h THEN STRIP_ASSUME_TAC h) THEN
                    UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
                    ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                    POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
                    UNIFY_UNPACK_NONOVERLAP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
                    ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_trail_mem] THEN REPEAT CONJ_TAC THEN TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_trail_mem] o check (fun th -> can (find_term ((=) `eq_trail_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_pairs_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_pairs_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `eq_pairs_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_seen_mem] o check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    ASM_MESON_TAC[]
                  ]
                ]
              ];
              ENSURES_SEQUENCE_TAC `pc + 0x0f3b`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 40) /\
                    read RAX s = res_rc /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fl2 /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = g2 /\
                    eq_bind_env_mem vm bind_p env_p capbind capenv b_u e_u s /\
                    eq_trail_mem vm trail_p nt_u captrail ts1 to1 s /\
                    eq_pairs_mem pairs mask pk2 pg2 s /\
                    eq_seen_mem seen nnodes sn1 s /\
                    (~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0)
                     ==> eq_uf_mem uf cap_uf (FST (SND cc_post)) s /\ eq_touched_mem touched cap_uf (SND (SND cc_post)) s)` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
                ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x05f)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 95 = pc + 3896`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC [1] THEN
                ENSURES_FINAL_STATE_TAC THEN
                FORWARD_MEM_EQ_TAC `s1:x86state` THEN
                FINISH_MEM_EQ_PC_TAC "pc_pr";
                PR_EPILOGUE_DISCHARGE `res_rc:int64`
              ]
            ]
          ]
        ]
      ];
      (* urc != 1: jump directly to epilogue (+0x062) *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0f3b`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 40) /\
            read RAX s = urc /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fl1 /\
            read (memory :> bytes32 (word_add vm (word 168))) s = sg1 /\
            read (memory :> bytes32 (word_add vm (word 172))) s = g1 /\
            eq_bind_env_mem vm bind_p env_p capbind capenv b1 e1 s /\
            eq_trail_mem vm trail_p nt1 captrail ts1 to1 s /\
            eq_pairs_mem pairs mask pk1 pg1 s /\
            eq_seen_mem seen nnodes sn1 s /\
            ((~(bubble_en = word 0) /\ ~(uf = word 0) /\ val nnodes <= val cap_uf /\ ~(active_apps = word 0) /\ ~(touched = word 0))
             ==> eq_uf_mem uf cap_uf uf1 s /\ eq_touched_mem touched cap_uf tc1 s)` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_POSSIBLE_RATIONAL) THEN
        ABBREV_TAC `pc_pr = pc + 0x0ed9` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x019)` (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN REWRITE_TAC[ARITH_RULE `(pc + 3801) + 25 = pc + 3826`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_POSSIBLE_RATIONAL_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN
        FORWARD_MEM_EQ_TAC `s2:x86state` THEN
        FINISH_MEM_EQ_PC_TAC "pc_pr";
        PR_EPILOGUE_DISCHARGE `urc:int64`
      ]
    ]
  ]);;

let ASM_MESON_TAC = eq_unify_orig_ASM_MESON_TAC;;
let NONOVERLAPPING_TAC = eq_unify_orig_NONOVERLAPPING_TAC;;
let PRESERVE_READ_BY_MAYCHANGE_TAC = eq_unify_orig_PRESERVE_READ_BY_MAYCHANGE_TAC;;

Printf.printf "[PROVED] TCALC_X86_EQ_UNIFY_RATIONAL_CORRECT (off=0xb61, 743B) + TCALC_X86_EQ_POSSIBLE_RATIONAL_CORRECT (off=0xed9, 109B)\n%!";;
