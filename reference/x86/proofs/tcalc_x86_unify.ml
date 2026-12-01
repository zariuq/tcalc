(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_unify                    *)
(* Target: build/tcalc_x86_core.o, section .text slice [0x5f1 .. 0x5f1+742)  *)
(* Verifies full DAG unification with fuel accounting, FLAG_HAS_APPLY host   *)
(* handoff (-7), reversible path compression (.Lderef_compress), canonical   *)
(* var/local binding orientation with 8-byte value trail, pair-hash cycle    *)
(* memoization (.Lpairs_add), child-pair pushing, single end-of-unification  *)
(* 3-color DFS acyclicity check (tcalc_x86_acyclic), and full transactional  *)
(* undo rollback on every non-1 return code (including refuted = 0).         *)
(* ========================================================================= *)

let tcalc_x86_unify_mc =
  assert_elf_slice "tcalc_x86_unify_mc" tcalc_x86_core_object 0x5f1
[
  0x53;                                     (* 05f1 (+  0x0): push   %rbx *)
  0x55;                                     (* 05f2 (+  0x1): push   %rbp *)
  0x41; 0x54;                               (* 05f3 (+  0x2): push   %r12 *)
  0x41; 0x55;                               (* 05f5 (+  0x4): push   %r13 *)
  0x41; 0x56;                               (* 05f7 (+  0x6): push   %r14 *)
  0x41; 0x57;                               (* 05f9 (+  0x8): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                   (* 05fb (+  0xa): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                         (* 05ff (+  0xe): mov    %rdi,%rbx *)
  0x48; 0x8b; 0x43; 0x70;                   (* 0602 (+ 0x11): mov    0x70(%rbx),%rax *)
  0x48; 0x89; 0x04; 0x24;                   (* 0606 (+ 0x15): mov    %rax,(%rsp) *)
  0x4c; 0x8b; 0x3b;                         (* 060a (+ 0x19): mov    (%rbx),%r15 *)
  0x8b; 0x83; 0xac; 0x00; 0x00; 0x00;       (* 060d (+ 0x1c): mov    0xac(%rbx),%eax *)
  0xff; 0xc0;                               (* 0613 (+ 0x22): inc    %eax *)
  0x0f; 0x84; 0x8b; 0x02; 0x00; 0x00;       (* 0615 (+ 0x24): je     8a6 *)
  0x89; 0x83; 0xac; 0x00; 0x00; 0x00;       (* 061b (+ 0x2a): mov    %eax,0xac(%rbx) *)
  0x48; 0x83; 0xbb; 0x80; 0x00; 0x00; 0x00; 0x02; (* 0621 (+ 0x30): cmpq $0x2,0x80(%rbx) *)
  0x0f; 0x82; 0x65; 0x02; 0x00; 0x00;       (* 0629 (+ 0x38): jb     894 *)
  0x48; 0x8b; 0x43; 0x30;                   (* 062f (+ 0x3e): mov    0x30(%rbx),%rax *)
  0x89; 0x30;                               (* 0633 (+ 0x42): mov    %esi,(%rax) *)
  0x89; 0x50; 0x04;                         (* 0635 (+ 0x44): mov    %edx,0x4(%rax) *)
  0x49; 0xc7; 0xc6; 0x02; 0x00; 0x00; 0x00; (* 0638 (+ 0x47): mov    $0x2,%r14 *)
  0x4d; 0x85; 0xf6;                         (* 063f (+ 0x4e): test   %r14,%r14 *)
  0x0f; 0x84; 0x2b; 0x02; 0x00; 0x00;       (* 0642 (+ 0x51): je     873 *)
  0x83; 0xbb; 0xb0; 0x00; 0x00; 0x00; 0x00; (* 0648 (+ 0x57): cmpl   $0x0,0xb0(%rbx) *)
  0x74; 0x1a;                               (* 064f (+ 0x5e): je     66b *)
  0x48; 0x8b; 0x83; 0x90; 0x00; 0x00; 0x00; (* 0651 (+ 0x60): mov    0x90(%rbx),%rax *)
  0x48; 0x85; 0xc0;                         (* 0658 (+ 0x67): test   %rax,%rax *)
  0x0f; 0x84; 0x2a; 0x02; 0x00; 0x00;       (* 065b (+ 0x6a): je     88b *)
  0x48; 0xff; 0xc8;                         (* 0661 (+ 0x70): dec    %rax *)
  0x48; 0x89; 0x83; 0x90; 0x00; 0x00; 0x00; (* 0664 (+ 0x73): mov    %rax,0x90(%rbx) *)
  0x49; 0x83; 0xee; 0x02;                   (* 066b (+ 0x7a): sub    $0x2,%r14 *)
  0x48; 0x8b; 0x43; 0x30;                   (* 066f (+ 0x7e): mov    0x30(%rbx),%rax *)
  0x46; 0x8b; 0x24; 0xb0;                   (* 0673 (+ 0x82): mov    (%rax,%r14,4),%r12d *)
  0x46; 0x8b; 0x6c; 0xb0; 0x04;             (* 0677 (+ 0x86): mov    0x4(%rax,%r14,4),%r13d *)
  0x48; 0x89; 0xdf;                         (* 067c (+ 0x8b): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                         (* 067f (+ 0x8e): mov    %r12d,%esi *)
  0xe8; 0xae; 0xfa; 0xff; 0xff;             (* 0682 (+ 0x91): call   135 <.Lderef_compress> *)
  0x48; 0x85; 0xc0;                         (* 0687 (+ 0x96): test   %rax,%rax *)
  0x0f; 0x88; 0x26; 0x02; 0x00; 0x00;       (* 068a (+ 0x99): js     8b6 *)
  0x41; 0x89; 0xc4;                         (* 0690 (+ 0x9f): mov    %eax,%r12d *)
  0x48; 0x89; 0xdf;                         (* 0693 (+ 0xa2): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                         (* 0696 (+ 0xa5): mov    %r13d,%esi *)
  0xe8; 0x97; 0xfa; 0xff; 0xff;             (* 0699 (+ 0xa8): call   135 <.Lderef_compress> *)
  0x48; 0x85; 0xc0;                         (* 069e (+ 0xad): test   %rax,%rax *)
  0x0f; 0x88; 0x0f; 0x02; 0x00; 0x00;       (* 06a1 (+ 0xb0): js     8b6 *)
  0x41; 0x89; 0xc5;                         (* 06a7 (+ 0xb6): mov    %eax,%r13d *)
  0x45; 0x39; 0xec;                         (* 06aa (+ 0xb9): cmp    %r13d,%r12d *)
  0x74; 0x90;                               (* 06ad (+ 0xbc): je     63f *)
  0x44; 0x89; 0xe0;                         (* 06af (+ 0xbe): mov    %r12d,%eax *)
  0x48; 0x8d; 0x2c; 0x80;                   (* 06b2 (+ 0xc1): lea    (%rax,%rax,4),%rbp *)
  0x48; 0xc1; 0xe5; 0x03;                   (* 06b6 (+ 0xc5): shl    $0x3,%rbp *)
  0x4c; 0x01; 0xfd;                         (* 06ba (+ 0xc9): add    %r15,%rbp *)
  0x48; 0x89; 0x6c; 0x24; 0x08;             (* 06bd (+ 0xcc): mov    %rbp,0x8(%rsp) *)
  0x44; 0x89; 0xe8;                         (* 06c2 (+ 0xd1): mov    %r13d,%eax *)
  0x48; 0x8d; 0x14; 0x80;                   (* 06c5 (+ 0xd4): lea    (%rax,%rax,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                   (* 06c9 (+ 0xd8): shl    $0x3,%rdx *)
  0x4c; 0x01; 0xfa;                         (* 06cd (+ 0xdc): add    %r15,%rdx *)
  0x48; 0x89; 0x54; 0x24; 0x10;             (* 06d0 (+ 0xdf): mov    %rdx,0x10(%rsp) *)
  0x0f; 0xb6; 0x45; 0x01;                   (* 06d5 (+ 0xe4): movzbl 0x1(%rbp),%eax *)
  0x0a; 0x42; 0x01;                         (* 06d9 (+ 0xe8): or     0x1(%rdx),%al *)
  0xa8; 0x10;                               (* 06dc (+ 0xeb): test   $0x10,%al *)
  0x0f; 0x85; 0xcb; 0x01; 0x00; 0x00;       (* 06de (+ 0xed): jne    8af *)
  0xa8; 0x03;                               (* 06e4 (+ 0xf3): test   $0x3,%al *)
  0x0f; 0x84; 0x9b; 0x01; 0x00; 0x00;       (* 06e6 (+ 0xf5): je     887 *)
  0x0f; 0xb6; 0x45; 0x00;                   (* 06ec (+ 0xfb): movzbl 0x0(%rbp),%eax *)
  0x0f; 0xb6; 0x0a;                         (* 06f0 (+ 0xff): movzbl (%rdx),%ecx *)
  0x45; 0x31; 0xc0;                         (* 06f3 (+0x102): xor    %r8d,%r8d *)
  0x83; 0xf8; 0x03;                         (* 06f6 (+0x105): cmp    $0x3,%eax *)
  0x74; 0x05;                               (* 06f9 (+0x108): je     700 *)
  0x83; 0xf8; 0x04;                         (* 06fb (+0x10a): cmp    $0x4,%eax *)
  0x75; 0x06;                               (* 06fe (+0x10d): jne    706 *)
  0x41; 0xb8; 0x01; 0x00; 0x00; 0x00;       (* 0700 (+0x10f): mov    $0x1,%r8d *)
  0x45; 0x31; 0xc9;                         (* 0706 (+0x115): xor    %r9d,%r9d *)
  0x83; 0xf9; 0x03;                         (* 0709 (+0x118): cmp    $0x3,%ecx *)
  0x74; 0x05;                               (* 070c (+0x11b): je     713 *)
  0x83; 0xf9; 0x04;                         (* 070e (+0x11d): cmp    $0x4,%ecx *)
  0x75; 0x06;                               (* 0711 (+0x120): jne    719 *)
  0x41; 0xb9; 0x01; 0x00; 0x00; 0x00;       (* 0713 (+0x122): mov    $0x1,%r9d *)
  0x45; 0x85; 0xc0;                         (* 0719 (+0x128): test   %r8d,%r8d *)
  0x74; 0x26;                               (* 071c (+0x12b): je     744 *)
  0x45; 0x85; 0xc9;                         (* 071e (+0x12d): test   %r9d,%r9d *)
  0x74; 0x17;                               (* 0721 (+0x130): je     73a *)
  0x39; 0xc8;                               (* 0723 (+0x132): cmp    %ecx,%eax *)
  0x75; 0x0c;                               (* 0725 (+0x134): jne    733 *)
  0x4c; 0x8b; 0x55; 0x18;                   (* 0727 (+0x136): mov    0x18(%rbp),%r10 *)
  0x4c; 0x3b; 0x52; 0x18;                   (* 072b (+0x13a): cmp    0x18(%rdx),%r10 *)
  0x77; 0x09;                               (* 072f (+0x13e): ja     73a *)
  0xeb; 0x16;                               (* 0731 (+0x140): jmp    749 *)
  0x83; 0xf8; 0x04;                         (* 0733 (+0x142): cmp    $0x4,%eax *)
  0x74; 0x02;                               (* 0736 (+0x145): je     73a *)
  0xeb; 0x0f;                               (* 0738 (+0x147): jmp    749 *)
  0x48; 0x8b; 0x6c; 0x24; 0x08;             (* 073a (+0x149): mov    0x8(%rsp),%rbp *)
  0x44; 0x89; 0xea;                         (* 073f (+0x14e): mov    %r13d,%edx *)
  0xeb; 0x0d;                               (* 0742 (+0x151): jmp    751 *)
  0x45; 0x85; 0xc9;                         (* 0744 (+0x153): test   %r9d,%r9d *)
  0x74; 0x6f;                               (* 0747 (+0x156): je     7b8 *)
  0x48; 0x8b; 0x6c; 0x24; 0x10;             (* 0749 (+0x158): mov    0x10(%rsp),%rbp *)
  0x44; 0x89; 0xe2;                         (* 074e (+0x15d): mov    %r12d,%edx *)
  0x48; 0x8b; 0x43; 0x70;                   (* 0751 (+0x160): mov    0x70(%rbx),%rax *)
  0x48; 0x3b; 0x43; 0x78;                   (* 0755 (+0x164): cmp    0x78(%rbx),%rax *)
  0x0f; 0x83; 0x3e; 0x01; 0x00; 0x00;       (* 0759 (+0x168): jae    89d *)
  0x4c; 0x8b; 0x43; 0x20;                   (* 075f (+0x16e): mov    0x20(%rbx),%r8 *)
  0x48; 0x8b; 0x4d; 0x18;                   (* 0763 (+0x172): mov    0x18(%rbp),%rcx *)
  0x0f; 0xb6; 0x75; 0x00;                   (* 0767 (+0x176): movzbl 0x0(%rbp),%esi *)
  0x83; 0xfe; 0x03;                         (* 076b (+0x17a): cmp    $0x3,%esi *)
  0x74; 0x27;                               (* 076e (+0x17d): je     797 *)
  0x4c; 0x8b; 0x4b; 0x18;                   (* 0770 (+0x17f): mov    0x18(%rbx),%r9 *)
  0x41; 0x89; 0x14; 0x89;                   (* 0774 (+0x183): mov    %edx,(%r9,%rcx,4) *)
  0x81; 0xc9; 0x00; 0x00; 0x00; 0x80;       (* 0778 (+0x187): or     $0x80000000,%ecx *)
  0x41; 0x89; 0x0c; 0xc0;                   (* 077e (+0x18d): mov    %ecx,(%r8,%rax,8) *)
  0x41; 0xc7; 0x44; 0xc0; 0x04; 0x00; 0x00; 0x00; 0x00; (* 0782 (+0x191): movl $0x0,0x4(%r8,%rax,8) *)
  0x48; 0xff; 0xc0;                         (* 078b (+0x19a): inc    %rax *)
  0x48; 0x89; 0x43; 0x70;                   (* 078e (+0x19d): mov    %rax,0x70(%rbx) *)
  0xe9; 0xa8; 0xfe; 0xff; 0xff;             (* 0792 (+0x1a1): jmp    63f *)
  0x4c; 0x8b; 0x4b; 0x10;                   (* 0797 (+0x1a6): mov    0x10(%rbx),%r9 *)
  0x41; 0x89; 0x14; 0x89;                   (* 079b (+0x1aa): mov    %edx,(%r9,%rcx,4) *)
  0x41; 0x89; 0x0c; 0xc0;                   (* 079f (+0x1ae): mov    %ecx,(%r8,%rax,8) *)
  0x41; 0xc7; 0x44; 0xc0; 0x04; 0x00; 0x00; 0x00; 0x00; (* 07a3 (+0x1b2): movl $0x0,0x4(%r8,%rax,8) *)
  0x48; 0xff; 0xc0;                         (* 07ac (+0x1bb): inc    %rax *)
  0x48; 0x89; 0x43; 0x70;                   (* 07af (+0x1be): mov    %rax,0x70(%rbx) *)
  0xe9; 0x87; 0xfe; 0xff; 0xff;             (* 07b3 (+0x1c2): jmp    63f *)
  0x48; 0x8b; 0x6c; 0x24; 0x08;             (* 07b8 (+0x1c7): mov    0x8(%rsp),%rbp *)
  0x48; 0x8b; 0x54; 0x24; 0x10;             (* 07bd (+0x1cc): mov    0x10(%rsp),%rdx *)
  0x0f; 0xb6; 0x45; 0x00;                   (* 07c2 (+0x1d1): movzbl 0x0(%rbp),%eax *)
  0x0f; 0xb6; 0x0a;                         (* 07c6 (+0x1d5): movzbl (%rdx),%ecx *)
  0x39; 0xc8;                               (* 07c9 (+0x1d8): cmp    %ecx,%eax *)
  0x0f; 0x85; 0xb6; 0x00; 0x00; 0x00;       (* 07cb (+0x1da): jne    887 *)
  0x83; 0xf8; 0x00;                         (* 07d1 (+0x1e0): cmp    $0x0,%eax *)
  0x74; 0x09;                               (* 07d4 (+0x1e3): je     7df *)
  0x83; 0xf8; 0x08;                         (* 07d6 (+0x1e5): cmp    $0x8,%eax *)
  0x0f; 0x85; 0xa8; 0x00; 0x00; 0x00;       (* 07d9 (+0x1e8): jne    887 *)
  0x48; 0x8b; 0x45; 0x18;                   (* 07df (+0x1ee): mov    0x18(%rbp),%rax *)
  0x48; 0x3b; 0x42; 0x18;                   (* 07e3 (+0x1f2): cmp    0x18(%rdx),%rax *)
  0x0f; 0x85; 0x9a; 0x00; 0x00; 0x00;       (* 07e7 (+0x1f6): jne    887 *)
  0x8b; 0x45; 0x04;                         (* 07ed (+0x1fc): mov    0x4(%rbp),%eax *)
  0x3b; 0x42; 0x04;                         (* 07f0 (+0x1ff): cmp    0x4(%rdx),%eax *)
  0x0f; 0x85; 0x8e; 0x00; 0x00; 0x00;       (* 07f3 (+0x202): jne    887 *)
  0x48; 0x89; 0xdf;                         (* 07f9 (+0x208): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                         (* 07fc (+0x20b): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                         (* 07ff (+0x20e): mov    %r13d,%edx *)
  0xe8; 0xaa; 0xf8; 0xff; 0xff;             (* 0802 (+0x211): call   b1 <.Lpairs_add> *)
  0x48; 0x85; 0xc0;                         (* 0807 (+0x216): test   %rax,%rax *)
  0x0f; 0x88; 0xa6; 0x00; 0x00; 0x00;       (* 080a (+0x219): js     8b6 *)
  0x0f; 0x84; 0x29; 0xfe; 0xff; 0xff;       (* 0810 (+0x21f): je     63f *)
  0x48; 0x8b; 0x6c; 0x24; 0x08;             (* 0816 (+0x225): mov    0x8(%rsp),%rbp *)
  0x48; 0x8b; 0x54; 0x24; 0x10;             (* 081b (+0x22a): mov    0x10(%rsp),%rdx *)
  0x44; 0x8b; 0x45; 0x04;                   (* 0820 (+0x22f): mov    0x4(%rbp),%r8d *)
  0x45; 0x85; 0xc0;                         (* 0824 (+0x233): test   %r8d,%r8d *)
  0x0f; 0x84; 0x12; 0xfe; 0xff; 0xff;       (* 0827 (+0x236): je     63f *)
  0x4b; 0x8d; 0x04; 0x46;                   (* 082d (+0x23c): lea    (%r14,%r8,2),%rax *)
  0x48; 0x3b; 0x83; 0x80; 0x00; 0x00; 0x00; (* 0831 (+0x240): cmp    0x80(%rbx),%rax *)
  0x77; 0x5a;                               (* 0838 (+0x247): ja     894 *)
  0x44; 0x8b; 0x4d; 0x08;                   (* 083a (+0x249): mov    0x8(%rbp),%r9d *)
  0x44; 0x8b; 0x52; 0x08;                   (* 083e (+0x24d): mov    0x8(%rdx),%r10d *)
  0x48; 0x8b; 0x4b; 0x08;                   (* 0842 (+0x251): mov    0x8(%rbx),%rcx *)
  0x4c; 0x8b; 0x5b; 0x30;                   (* 0846 (+0x255): mov    0x30(%rbx),%r11 *)
  0x31; 0xf6;                               (* 084a (+0x259): xor    %esi,%esi *)
  0x41; 0x8d; 0x04; 0x31;                   (* 084c (+0x25b): lea    (%r9,%rsi,1),%eax *)
  0x8b; 0x04; 0x81;                         (* 0850 (+0x25f): mov    (%rcx,%rax,4),%eax *)
  0x43; 0x89; 0x04; 0xb3;                   (* 0853 (+0x262): mov    %eax,(%r11,%r14,4) *)
  0x41; 0x8d; 0x04; 0x32;                   (* 0857 (+0x266): lea    (%r10,%rsi,1),%eax *)
  0x8b; 0x04; 0x81;                         (* 085b (+0x26a): mov    (%rcx,%rax,4),%eax *)
  0x43; 0x89; 0x44; 0xb3; 0x04;             (* 085e (+0x26d): mov    %eax,0x4(%r11,%r14,4) *)
  0x49; 0x83; 0xc6; 0x02;                   (* 0863 (+0x272): add    $0x2,%r14 *)
  0xff; 0xc6;                               (* 0867 (+0x276): inc    %esi *)
  0x44; 0x39; 0xc6;                         (* 0869 (+0x278): cmp    %r8d,%esi *)
  0x72; 0xde;                               (* 086c (+0x27b): jb     84c *)
  0xe9; 0xcc; 0xfd; 0xff; 0xff;             (* 086e (+0x27d): jmp    63f *)
  0x48; 0x89; 0xdf;                         (* 0873 (+0x282): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x34; 0x24;                   (* 0876 (+0x285): mov    (%rsp),%rsi *)
  0xe8; 0x96; 0xf9; 0xff; 0xff;             (* 087a (+0x289): call   215 <tcalc_x86_acyclic> *)
  0x48; 0x83; 0xf8; 0x01;                   (* 087f (+0x28e): cmp    $0x1,%rax *)
  0x74; 0x43;                               (* 0883 (+0x292): je     8c8 *)
  0xeb; 0x2f;                               (* 0885 (+0x294): jmp    8b6 *)
  0x31; 0xc0;                               (* 0887 (+0x296): xor    %eax,%eax *)
  0xeb; 0x2b;                               (* 0889 (+0x298): jmp    8b6 *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* 088b (+0x29a): mov    $-2,%rax *)
  0xeb; 0x22;                               (* 0892 (+0x2a1): jmp    8b6 *)
  0x48; 0xc7; 0xc0; 0xfd; 0xff; 0xff; 0xff; (* 0894 (+0x2a3): mov    $-3,%rax *)
  0xeb; 0x19;                               (* 089b (+0x2aa): jmp    8b6 *)
  0x48; 0xc7; 0xc0; 0xfc; 0xff; 0xff; 0xff; (* 089d (+0x2ac): mov    $-4,%rax *)
  0xeb; 0x10;                               (* 08a4 (+0x2b3): jmp    8b6 *)
  0x48; 0xc7; 0xc0; 0xfb; 0xff; 0xff; 0xff; (* 08a6 (+0x2b5): mov    $-5,%rax *)
  0xeb; 0x07;                               (* 08ad (+0x2bc): jmp    8b6 *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 08af (+0x2be): mov    $-7,%rax *)
  0x49; 0x89; 0xc4;                         (* 08b6 (+0x2c5): mov    %rax,%r12 *)
  0x48; 0x89; 0xdf;                         (* 08b9 (+0x2c8): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x34; 0x24;                   (* 08bc (+0x2cb): mov    (%rsp),%rsi *)
  0xe8; 0x9c; 0xf7; 0xff; 0xff;             (* 08c0 (+0x2cf): call   61 <tcalc_x86_undo> *)
  0x4c; 0x89; 0xe0;                         (* 08c5 (+0x2d4): mov    %r12,%rax *)
  0x48; 0x83; 0xc4; 0x18;                   (* 08c8 (+0x2d7): add    $0x18,%rsp *)
  0x41; 0x5f;                               (* 08cc (+0x2db): pop    %r15 *)
  0x41; 0x5e;                               (* 08ce (+0x2dd): pop    %r14 *)
  0x41; 0x5d;                               (* 08d0 (+0x2df): pop    %r13 *)
  0x41; 0x5c;                               (* 08d2 (+0x2e1): pop    %r12 *)
  0x5d;                                     (* 08d4 (+0x2e3): pop    %rbp *)
  0x5b;                                     (* 08d5 (+0x2e4): pop    %rbx *)
  0xc3                                      (* 08d6 (+0x2e5): ret *)
];;

let TCALC_X86_UNIFY_EXEC = X86_MK_EXEC_RULE tcalc_x86_unify_mc;;
let BYTES_LOADED_CORE_UNIFY =
  prove_core_slice_loaded 0x5f1 tcalc_x86_unify_mc;;

(* Canonical orientation when unifying two variables (VAR=3 or LOCAL=4):
   true iff we bind u -> v; false iff we bind v -> u. *)
let unify_bind_u_first = new_definition
 `unify_bind_u_first (ku:byte) (kv:byte) (vu:int64) (vv:int64) : bool =
    if ku = kv then val vv < val vu else ku = word 4`;;

(* Functional helpers for updating bind_fn / env_fn and pushing an 8-byte value-trail entry {slot, 0}. *)
let unify_apply_bind = new_definition
 `unify_apply_bind (is_var:bool) (slot:int64) (rhs:int32)
                   (bind_fn:int64->int32) (env_fn:int64->int32)
                   (ntrail:num) (trail_slot:num->int32) (trail_old:num->int32) =
    if is_var then
      ((\k. if k = slot then rhs else bind_fn k),
       env_fn,
       SUC ntrail,
       (\j. if j = ntrail then word_zx slot else trail_slot j),
       (\j. if j = ntrail then word 0 else trail_old j))
    else
      (bind_fn,
       (\k. if k = slot then rhs else env_fn k),
       SUC ntrail,
       (\j. if j = ntrail then word_or (word_zx slot) (word 0x80000000) else trail_slot j),
       (\j. if j = ntrail then word 0 else trail_old j))`;;

(* Pure recursive specification of .Lu_loop (pc + 0x63f -> pc + 0x8c8):
   takes dynamic deref depth oracle `deref_d (bind_fn, env_fn) t` and acyclic DFS step
   oracle `acyc_d (bind_fn, env_fn) i`, plus saved entry trail `mark` and initial
   `(bind0, env0)` for exact transactional rollback on every non-1 return code.
   Returns 11-tuple:
     (rc, bind', env', ntrail', trail_slot', trail_old', seengen', seen', pkey', pgen', fuel'). *)
let unify_loop_aux = new_recursive_definition num_RECURSION
 `(unify_loop_aux 0 (kind_fn:int32->byte) (flags_fn:int32->byte)
                  (nargs_fn:int32->int32) (args_fn:int32->int32)
                  (val_fn:int32->int64) (argv_fn:int32->int32)
                  (capbind:int32) (capenv:int32) (captrail:int64)
                  (deref_d:(int64->int32)->(int64->int32)->int32->num)
                  (acyc_d:(int64->int32)->(int64->int32)->num->num)
                  (fuel_en:int32) (capwork:int64) (mask:int64) (pgen:int32)
                  (mark:num) (bind0:int64->int32) (env0:int64->int32)
                  (ps:(int32#int32)list) (bind_fn:int64->int32) (env_fn:int64->int32)
                  (ntrail:num) (trail_slot:num->int32) (trail_old:num->int32)
                  (seengen:int32) (seen_fn:int32->int32)
                  (pkey_fn:int64->int64) (pgen_fn:int64->int32) (fuel:int64) =
     (word 0xfffffffffffffffe:int64, bind0, env0, mark, trail_slot, trail_old,
      seengen, seen_fn, pkey_fn, pgen_fn, fuel)) /\
  (unify_loop_aux (SUC nsteps) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                  mark bind0 env0 ps bind_fn env_fn ntrail trail_slot trail_old
                  seengen seen_fn pkey_fn pgen_fn fuel =
     if ps = [] then
       let ares = acyclic_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                               capbind capenv (deref_d bind_fn env_fn) fuel_en capwork
                               mark ntrail trail_slot trail_old (acyc_d bind_fn env_fn)
                               seengen seen_fn fuel in
       let arc = FST ares in
       let sgen1 = FST (SND ares) in
       let seen1 = FST (SND (SND ares)) in
       let fuel1 = SND (SND (SND ares)) in
       if arc = word 1 then
         (word 1:int64, bind_fn, env_fn, ntrail, trail_slot, trail_old,
          sgen1, seen1, pkey_fn, pgen_fn, fuel1)
       else
         (arc, bind0, env0, mark, trail_slot, trail_old,
          sgen1, seen1, pkey_fn, pgen_fn, fuel1)
     else if ~(fuel_en = word 0) /\ fuel = word 0 then
       (word 0xfffffffffffffffe:int64, bind0, env0, mark, trail_slot, trail_old,
        seengen, seen_fn, pkey_fn, pgen_fn, fuel)
     else
       let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
       let x = FST (HD ps) in
       let y = SND (HD ps) in
       let rest = TL ps in
       let dd0 = deref_d bind_fn env_fn in
       let next0 = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
       let dc1 = deref_compress_spec kind_fn val_fn capbind capenv captrail dd0 x
                                     bind_fn env_fn ntrail trail_slot trail_old in
       let drc1 = FST dc1 in
       let bind1 = FST (SND dc1) in
       let env1 = FST (SND (SND dc1)) in
       let ntrail1 = FST (SND (SND (SND dc1))) in
       let tslot1 = FST (SND (SND (SND (SND dc1)))) in
       let told1 = SND (SND (SND (SND (SND dc1)))) in
       if ival drc1 < &0 then
         (drc1, bind0, env0, mark, tslot1, told1, seengen, seen_fn, pkey_fn, pgen_fn, fuel1)
       else
         let u = deref_at next0 x (dd0 x) in
         let dd1 = deref_d bind1 env1 in
         let next1 = deref_next kind_fn val_fn bind1 env1 capbind capenv in
         let dc2 = deref_compress_spec kind_fn val_fn capbind capenv captrail dd1 y
                                       bind1 env1 ntrail1 tslot1 told1 in
         let drc2 = FST dc2 in
         let bind2 = FST (SND dc2) in
         let env2 = FST (SND (SND dc2)) in
         let ntrail2 = FST (SND (SND (SND dc2))) in
         let tslot2 = FST (SND (SND (SND (SND dc2)))) in
         let told2 = SND (SND (SND (SND (SND dc2)))) in
         if ival drc2 < &0 then
           (drc2, bind0, env0, mark, tslot2, told2, seengen, seen_fn, pkey_fn, pgen_fn, fuel1)
         else
           let v = deref_at next1 y (dd1 y) in
           if u = v then
             unify_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                            mark bind0 env0 rest bind2 env2 ntrail2 tslot2 told2
                            seengen seen_fn pkey_fn pgen_fn fuel1
           else
             let fl = word_or (flags_fn u) (flags_fn v) in
             if ~(word_and fl (word 0x10) = word 0) then
               (word 0xfffffffffffffff9:int64, bind0, env0, mark, tslot2, told2,
                seengen, seen_fn, pkey_fn, pgen_fn, fuel1)
             else if word_and fl (word 3) = word 0 then
               (word 0:int64, bind0, env0, mark, tslot2, told2,
                seengen, seen_fn, pkey_fn, pgen_fn, fuel1)
             else
               let ku = kind_fn u in
               let kv = kind_fn v in
               let u_is_v = (ku = word 3 \/ ku = word 4) in
               let v_is_v = (kv = word 3 \/ kv = word 4) in
               if u_is_v \/ v_is_v then
                 if val captrail <= ntrail2 then
                   (word 0xfffffffffffffffc:int64, bind0, env0, mark, tslot2, told2,
                    seengen, seen_fn, pkey_fn, pgen_fn, fuel1)
                 else
                   let b_u = if u_is_v /\ v_is_v then unify_bind_u_first ku kv (val_fn u) (val_fn v)
                             else u_is_v in
                   let lhs = if b_u then u else v in
                   let rhs = if b_u then v else u in
                   let up = unify_apply_bind (kind_fn lhs = word 3) (val_fn lhs) rhs
                                             bind2 env2 ntrail2 tslot2 told2 in
                   let bind_fn' = FST up in
                   let env_fn' = FST (SND up) in
                   let ntrail' = FST (SND (SND up)) in
                   let tslot' = FST (SND (SND (SND up))) in
                   let told' = SND (SND (SND (SND up))) in
                   unify_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                  capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                                  mark bind0 env0 rest bind_fn' env_fn' ntrail' tslot' told'
                                  seengen seen_fn pkey_fn pgen_fn fuel1
               else if ~(ku = kv) \/ (~(ku = word 0) /\ ~(ku = word 8)) \/
                       ~(val_fn u = val_fn v) \/ ~(nargs_fn u = nargs_fn v) then
                 (word 0:int64, bind0, env0, mark, tslot2, told2,
                  seengen, seen_fn, pkey_fn, pgen_fn, fuel1)
               else
                 let pa = pairs_add_spec mask pkey_fn pgen_fn pgen u v in
                 let pa_rc = FST pa in
                 let pkey1 = FST (SND pa) in
                 let pgen1 = SND (SND pa) in
                 if ival pa_rc < &0 then
                   (pa_rc, bind0, env0, mark, tslot2, told2, seengen, seen_fn, pkey1, pgen1, fuel1)
                 else if pa_rc = word 0 \/ nargs_fn u = word 0 then
                   unify_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                  capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                                  mark bind0 env0 rest bind2 env2 ntrail2 tslot2 told2
                                  seengen seen_fn pkey1 pgen1 fuel1
                 else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn u) then
                   (word 0xfffffffffffffffd:int64, bind0, env0, mark, tslot2, told2,
                    seengen, seen_fn, pkey1, pgen1, fuel1)
                 else
                   let ps' = push_pair_children_rec argv_fn (args_fn u) (args_fn v) 0 (val (nargs_fn u)) rest in
                   unify_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                  capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                                  mark bind0 env0 ps' bind2 env2 ntrail2 tslot2 told2
                                  seengen seen_fn pkey1 pgen1 fuel1)`;;

(* Reusable nonoverlap bundle for tcalc_x86_unify over all real VM arrays. *)
let unify_nonoverlap = new_definition
 `unify_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                   (bind_p:int64) (env_p:int64) (trail:int64)
                   (seen:int64) (work:int64) (pairs:int64)
                   (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
                   (captrail:int64) (capwork:int64) (mask:int64) (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 144), 144) in
    let sp_all = (word_sub stackpointer (word 144), 152) in
    let ntrail_slot = (word_add vm (word 112), 8) in
    let fuel_slot = (word_add vm (word 144), 8) in
    let sgen_slot = (word_add vm (word 168), 4) in
    let pgen_slot = (word_add vm (word 172), 4) in
    let sepm_slot = (word_add vm (word 220), 4) in
    let code_r = (word pc, 4793) in
    let vm_r = (vm, 232) in
    let nodes_r = (nodes, 40 * nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let trail_r = (trail, 8 * val captrail) in
    let seen_r = (seen, 4 * nnodes) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    nonoverlapping code_r sp_frame /\ nonoverlapping code_r ntrail_slot /\
    nonoverlapping code_r fuel_slot /\ nonoverlapping code_r sgen_slot /\
    nonoverlapping code_r pgen_slot /\ nonoverlapping code_r sepm_slot /\
    nonoverlapping code_r bind_r /\
    nonoverlapping code_r env_r /\ nonoverlapping code_r trail_r /\
    nonoverlapping code_r seen_r /\ nonoverlapping code_r work_r /\
    nonoverlapping code_r pairs_r /\
    nonoverlapping sp_all vm_r /\ nonoverlapping sp_all nodes_r /\
    nonoverlapping sp_all argv_r /\ nonoverlapping sp_all bind_r /\
    nonoverlapping sp_all env_r /\ nonoverlapping sp_all trail_r /\
    nonoverlapping sp_all seen_r /\ nonoverlapping sp_all work_r /\
    nonoverlapping sp_all pairs_r /\
    nonoverlapping vm_r nodes_r /\ nonoverlapping vm_r argv_r /\
    nonoverlapping vm_r bind_r /\ nonoverlapping vm_r env_r /\
    nonoverlapping vm_r trail_r /\ nonoverlapping vm_r seen_r /\
    nonoverlapping vm_r work_r /\ nonoverlapping vm_r pairs_r /\
    nonoverlapping nodes_r bind_r /\ nonoverlapping nodes_r env_r /\
    nonoverlapping nodes_r trail_r /\ nonoverlapping nodes_r seen_r /\
    nonoverlapping nodes_r work_r /\ nonoverlapping nodes_r pairs_r /\
    nonoverlapping argv_r bind_r /\ nonoverlapping argv_r env_r /\
    nonoverlapping argv_r trail_r /\ nonoverlapping argv_r seen_r /\
    nonoverlapping argv_r work_r /\ nonoverlapping argv_r pairs_r /\
    nonoverlapping bind_r env_r /\ nonoverlapping bind_r trail_r /\
    nonoverlapping bind_r seen_r /\ nonoverlapping bind_r work_r /\
    nonoverlapping bind_r pairs_r /\
    nonoverlapping env_r trail_r /\ nonoverlapping env_r seen_r /\
    nonoverlapping env_r work_r /\ nonoverlapping env_r pairs_r /\
    nonoverlapping trail_r seen_r /\ nonoverlapping trail_r work_r /\
    nonoverlapping trail_r pairs_r /\
    nonoverlapping seen_r work_r /\ nonoverlapping seen_r pairs_r /\
    nonoverlapping work_r pairs_r`;;

let UNIFY_NONOVERLAP_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0x5f1):int64, 742) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

(* Inner child-pair push loop lemma for tcalc_x86_unify at slice offset 0x25b
   (pc + 0x84c) -> jumps back to .Lu_loop (slice offset 0x4e, pc + 0x63f). *)
let TCALC_X86_UNIFY_PUSH_CHILDREN = prove
 (`!cnt pc argv work argv_fn nargv capwork args_x args_y nargs k ps.
     1 <= cnt /\
     k + cnt = val (nargs:int32) /\
     val (args_x:int32) + val nargs <= nargv /\
     val (args_y:int32) + val nargs <= nargv /\
     nargv < 2 EXP 32 /\
     2 * LENGTH (ps:(int32#int32)list) + 2 * cnt <= val (capwork:int64) /\
     4 * val capwork <= 2 EXP 64 /\
     nonoverlapping (word pc, 742) (work, 4 * val capwork) /\
     nonoverlapping (argv, 4 * nargv) (work, 4 * val capwork)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_unify_mc /\
               read RIP s = word (pc + 0x25b) /\
               read R8 s = word_zx (nargs:int32) /\
               read R9 s = word_zx (args_x:int32) /\
               read R10 s = word_zx (args_y:int32) /\
               read RCX s = argv /\
               read R11 s = work /\
               read RSI s = word k /\
               read R14 s = word (2 * LENGTH ps) /\
               (!j:int32. val j < nargv
                 ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
               pair_stack_mem work ps s)
          (\s. read RIP s = word (pc + 0x4e) /\
               read R14 s = word (2 * (LENGTH ps + cnt)) /\
               pair_stack_mem work (push_pair_children_rec argv_fn args_x args_y k cnt ps) s)
          (MAYCHANGE [RIP; RAX; RSI; R14] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (work, 4 * val capwork)] ,,
           MAYCHANGE [events])`,
  INDUCT_TAC THEN REWRITE_TAC[SOME_FLAGS] THENL [
    REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `ax_idx:int32 = word_add (args_x:int32) (word k)` THEN
    ABBREV_TAC `ay_idx:int32 = word_add (args_y:int32) (word k)` THEN
    SUBGOAL_THEN `val (args_x:int32) + k = val (ax_idx:int32) /\ val ax_idx < nargv /\
                  val (args_y:int32) + k = val (ay_idx:int32) /\ val ay_idx < nargv`
      STRIP_ASSUME_TAC THENL
    [MAP_EVERY EXPAND_TAC ["ax_idx"; "ay_idx"] THEN
     SUBGOAL_THEN `val (args_x:int32) + k < 2 EXP 32 /\ val (args_y:int32) + k < 2 EXP 32`
       STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
     ASM_SIMP_TAC[VAL_WORD_ADD_32_LT] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `cnt = 0` THENL [
      UNDISCH_TAC `cnt = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[push_pair_children_rec] THEN
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (ax_idx:int32))))) s0 = argv_fn ax_idx /\
                    read (memory :> bytes32 (word_add argv (word (4 * val (ay_idx:int32))))) s0 = argv_fn ay_idx`
        STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
        `4 * (2 * LENGTH (ps:(int32#int32)list)) + 4 <= 4 * val (capwork:int64) /\
         4 * (2 * LENGTH ps + 1) + 4 <= 4 * val capwork`
        STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc:int64, 742) (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
         nonoverlapping (word pc:int64, 742) (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
         nonoverlapping (word_add argv (word (4 * val (ay_idx:int32))), 4)
                        (word_add work (word (4 * (2 * LENGTH ps))), 4) /\
         nonoverlapping (word_add work (word (4 * (2 * LENGTH ps))), 4)
                        (word_add work (word (4 * (2 * LENGTH ps + 1))), 4)`
        STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [
         NONOVERLAPPING_TAC; NONOVERLAPPING_TAC;
         SUBGOAL_THEN `4 * val (ay_idx:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL
         [SAFE_ARITH_TAC; NONOVERLAPPING_TAC];
         MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
         ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
       ]; ALL_TAC] THEN
      SUBGOAL_THEN `val (word (val (ax_idx:int32)):int64) = val ax_idx /\
                    val (word (val (ay_idx:int32)):int64) = val ay_idx /\
                    val (word (2 * LENGTH (ps:(int32#int32)list)):int64) = 2 * LENGTH ps`
        STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [1] THEN
      SUBGOAL_THEN `read RAX s1 = word_zx (ax_idx:int32)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ax_idx" THEN AP_TERM_TAC THEN
       MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `read RAX s1 = word (val (ax_idx:int32)):int64`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (2--4) THEN
      SUBGOAL_THEN `read RAX s4 = word_zx (ay_idx:int32)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ay_idx" THEN AP_TERM_TAC THEN
       MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `read RAX s4 = word (val (ay_idx:int32)):int64`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--10) THEN
      SUBGOAL_THEN `val (word_add (word_subword (word k:int64) (0, 32):int32) (word 1)) = val (nargs:int32) /\
                    val (word_add (word_zx (word k:int64):int32) (word 1)) = val (nargs:int32)`
        STRIP_ASSUME_TAC THENL
      [SUBGOAL_THEN `k < 2 EXP 32` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       ASM_SIMP_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1`
         (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; LE_REFL] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [11] THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `4 * 2 * n = 4 * (2 * n) /\ 4 * 2 * n + 4 = 4 * (2 * n + 1)`]) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL [
        REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
        MATCH_MP_TAC PAIR_STACK_MEM_PUSH THEN REPEAT CONJ_TAC THENL [
          MATCH_MP_TAC PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add (work:int64) (word (4 * (2 * j))), 4)
                            (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
             nonoverlapping (word_add work (word (4 * (2 * j))), 4)
                            (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
             nonoverlapping (word_add work (word (4 * (2 * j + 1))), 4)
                            (word_add work (word (4 * (2 * LENGTH ps))), 4) /\
             nonoverlapping (word_add work (word (4 * (2 * j + 1))), 4)
                            (word_add work (word (4 * (2 * LENGTH ps + 1))), 4)`
            STRIP_ASSUME_TAC THENL
          [REPEAT CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN
           EXISTS_TAC `val (capwork:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
          ASM_REWRITE_TAC[WORD_ZX_32_64_32];
          ASM_REWRITE_TAC[WORD_ZX_32_64_32]
        ];
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      REWRITE_TAC[push_pair_children_rec] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x25b`
       `\s. read R8 s = word_zx (nargs:int32) /\
            read R9 s = word_zx (args_x:int32) /\
            read R10 s = word_zx (args_y:int32) /\
            read RCX s = argv /\
            read R11 s = work /\
            read RSI s = word (SUC k) /\
            read R14 s = word (2 * LENGTH (CONS (argv_fn ax_idx, argv_fn ay_idx) ps)) /\
            (!j:int32. val j < nargv
              ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
            pair_stack_mem work (CONS (argv_fn ax_idx, argv_fn ay_idx) ps) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (ax_idx:int32))))) s0 = argv_fn ax_idx /\
                      read (memory :> bytes32 (word_add argv (word (4 * val (ay_idx:int32))))) s0 = argv_fn ay_idx`
          STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
          `4 * (2 * LENGTH (ps:(int32#int32)list)) + 4 <= 4 * val (capwork:int64) /\
           4 * (2 * LENGTH ps + 1) + 4 <= 4 * val capwork`
          STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `nonoverlapping (word pc:int64, 742) (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
           nonoverlapping (word pc:int64, 742) (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
           nonoverlapping (word_add argv (word (4 * val (ay_idx:int32))), 4)
                          (word_add work (word (4 * (2 * LENGTH ps))), 4) /\
           nonoverlapping (word_add work (word (4 * (2 * LENGTH ps))), 4)
                          (word_add work (word (4 * (2 * LENGTH ps + 1))), 4)`
          STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THENL [
           NONOVERLAPPING_TAC; NONOVERLAPPING_TAC;
           SUBGOAL_THEN `4 * val (ay_idx:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL
           [SAFE_ARITH_TAC; NONOVERLAPPING_TAC];
           MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
           ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
         ]; ALL_TAC] THEN
        SUBGOAL_THEN `val (word (val (ax_idx:int32)):int64) = val ax_idx /\
                      val (word (val (ay_idx:int32)):int64) = val ay_idx /\
                      val (word (2 * LENGTH (ps:(int32#int32)list)):int64) = 2 * LENGTH ps`
          STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [1] THEN
        SUBGOAL_THEN `read RAX s1 = word_zx (ax_idx:int32)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ax_idx" THEN AP_TERM_TAC THEN
         MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `read RAX s1 = word (val (ax_idx:int32)):int64`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (2--4) THEN
        SUBGOAL_THEN `read RAX s4 = word_zx (ay_idx:int32)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ay_idx" THEN AP_TERM_TAC THEN
         MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `read RAX s4 = word (val (ay_idx:int32)):int64`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--10) THEN
        SUBGOAL_THEN `val (word_add (word_subword (word k:int64) (0, 32):int32) (word 1)) = k + 1 /\
                      val (word_add (word_zx (word k:int64):int32) (word 1)) = k + 1 /\
                      ~(val (nargs:int32) <= k + 1)`
          STRIP_ASSUME_TAC THENL
        [SUBGOAL_THEN `k < 2 EXP 32` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         ASM_SIMP_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
         SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1`
           (fun th -> REWRITE_TAC[th]) THENL
         [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `4 * 2 * n = 4 * (2 * n) /\ 4 * 2 * n + 4 = 4 * (2 * n + 1)`]) THEN
        ASM_REWRITE_TAC[LENGTH] THEN
        REPEAT CONJ_TAC THENL [
          REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_64] THEN
          ASM_REWRITE_TAC[ARITH_RULE `SUC k = k + 1`] THEN
          SUBGOAL_THEN `(k + 1) MOD 2 EXP 64 = k + 1` (fun th -> REWRITE_TAC[th]) THEN
          MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
          REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
          MATCH_MP_TAC PAIR_STACK_MEM_PUSH THEN REPEAT CONJ_TAC THENL [
            MATCH_MP_TAC PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
            X_GEN_TAC `j:num` THEN DISCH_TAC THEN
            SUBGOAL_THEN
              `nonoverlapping (word_add (work:int64) (word (4 * (2 * j))), 4)
                              (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
               nonoverlapping (word_add work (word (4 * (2 * j))), 4)
                              (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
               nonoverlapping (word_add work (word (4 * (2 * j + 1))), 4)
                              (word_add work (word (4 * (2 * LENGTH ps))), 4) /\
               nonoverlapping (word_add work (word (4 * (2 * j + 1))), 4)
                              (word_add work (word (4 * (2 * LENGTH ps + 1))), 4)`
              STRIP_ASSUME_TAC THENL
            [REPEAT CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN
             EXISTS_TAC `val (capwork:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
            CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
            ASM_REWRITE_TAC[WORD_ZX_32_64_32];
            ASM_REWRITE_TAC[WORD_ZX_32_64_32]
          ];
          SAFE_MONOTONE_MAYCHANGE_TAC
        ];
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `argv:int64`; `work:int64`; `argv_fn:int32->int32`;
           `nargv:num`; `capwork:int64`; `args_x:int32`; `args_y:int32`; `nargs:int32`;
           `SUC k`; `CONS (((argv_fn:int32->int32) (ax_idx:int32)), ((argv_fn:int32->int32) (ay_idx:int32))) ps`]) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; LENGTH;
                        ARITH_RULE `SUC l + cnt = l + SUC cnt`] THEN
        ANTS_TAC THENL [SAFE_ARITH_TAC; DISCH_THEN ACCEPT_TAC]
      ]
    ]
  ]);;


(* Inductive termination, variable-slot bounds, and DAG well-formedness across
   every dynamic binding and path-compression step of tcalc_x86_unify. *)
let unify_halts_aux = new_recursive_definition num_RECURSION
 `(unify_halts_aux 0 (kind_fn:int32->byte) (flags_fn:int32->byte)
                   (nargs_fn:int32->int32) (args_fn:int32->int32)
                   (val_fn:int32->int64) (argv_fn:int32->int32)
                   (nnodes:num) (nargv:num)
                   (capbind:int32) (capenv:int32) (captrail:int64)
                   (deref_d:(int64->int32)->(int64->int32)->int32->num)
                   (acyc_d:(int64->int32)->(int64->int32)->num->num)
                   (fuel_en:int32) (capwork:int64) (mask:int64) (pgen:int32)
                   (mark:num)
                   (ps:(int32#int32)list) (bind_fn:int64->int32) (env_fn:int64->int32)
                   (ntrail:num) (trail_slot:num->int32) (trail_old:num->int32)
                   (seengen:int32) (seen_fn:int32->int32)
                   (pkey_fn:int64->int64) (pgen_fn:int64->int32) (fuel:int64) <=> F) /\
  (unify_halts_aux (SUC nsteps) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                   mark ps bind_fn env_fn ntrail trail_slot trail_old
                   seengen seen_fn pkey_fn pgen_fn fuel <=>
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn (deref_d bind_fn env_fn) /\
     if ps = [] then
       acyclic_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                     capbind capenv (deref_d bind_fn env_fn) fuel_en capwork
                     mark ntrail trail_slot trail_old (acyc_d bind_fn env_fn)
                     seengen seen_fn fuel
     else if ~(fuel_en = word 0) /\ fuel = word 0 then T
     else
       let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
       let x = FST (HD ps) in
       let y = SND (HD ps) in
       let rest = TL ps in
       let dd0 = deref_d bind_fn env_fn in
       let next0 = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
       let dc1 = deref_compress_spec kind_fn val_fn capbind capenv captrail dd0 x
                                     bind_fn env_fn ntrail trail_slot trail_old in
       let drc1 = FST dc1 in
       let bind1 = FST (SND dc1) in
       let env1 = FST (SND (SND dc1)) in
       let ntrail1 = FST (SND (SND (SND dc1))) in
       let tslot1 = FST (SND (SND (SND (SND dc1)))) in
       let told1 = SND (SND (SND (SND (SND dc1)))) in
       if ival drc1 < &0 then T
       else
         vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                   bind1 env1 argv_fn (deref_d bind1 env1) /\
         let u = deref_at next0 x (dd0 x) in
         let dd1 = deref_d bind1 env1 in
         let next1 = deref_next kind_fn val_fn bind1 env1 capbind capenv in
         let dc2 = deref_compress_spec kind_fn val_fn capbind capenv captrail dd1 y
                                       bind1 env1 ntrail1 tslot1 told1 in
         let drc2 = FST dc2 in
         let bind2 = FST (SND dc2) in
         let env2 = FST (SND (SND dc2)) in
         let ntrail2 = FST (SND (SND (SND dc2))) in
         let tslot2 = FST (SND (SND (SND (SND dc2)))) in
         let told2 = SND (SND (SND (SND (SND dc2)))) in
         if ival drc2 < &0 then T
         else
           let v = deref_at next1 y (dd1 y) in
           if u = v then
             unify_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                             mark rest bind2 env2 ntrail2 tslot2 told2
                             seengen seen_fn pkey_fn pgen_fn fuel1
           else
             let fl = word_or (flags_fn u) (flags_fn v) in
             if ~(word_and fl (word 0x10) = word 0) then T
             else if word_and fl (word 3) = word 0 then T
             else
               let ku = kind_fn u in
               let kv = kind_fn v in
               let u_is_v = (ku = word 3 \/ ku = word 4) in
               let v_is_v = (kv = word 3 \/ kv = word 4) in
               if u_is_v \/ v_is_v then
                 if val captrail <= ntrail2 then T
                 else
                   let b_u = if u_is_v /\ v_is_v then unify_bind_u_first ku kv (val_fn u) (val_fn v)
                             else u_is_v in
                   let lhs = if b_u then u else v in
                   let rhs = if b_u then v else u in
                   (if kind_fn lhs = word 3 then val (val_fn lhs) < val capbind
                    else val (val_fn lhs) < val capenv) /\
                   let up = unify_apply_bind (kind_fn lhs = word 3) (val_fn lhs) rhs
                                             bind2 env2 ntrail2 tslot2 told2 in
                   let bind_fn' = FST up in
                   let env_fn' = FST (SND up) in
                   let ntrail' = FST (SND (SND up)) in
                   let tslot' = FST (SND (SND (SND up))) in
                   let told' = SND (SND (SND (SND up))) in
                   unify_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                   nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                                   mark rest bind_fn' env_fn' ntrail' tslot' told'
                                   seengen seen_fn pkey_fn pgen_fn fuel1
               else if ~(ku = kv) \/ (~(ku = word 0) /\ ~(ku = word 8)) \/
                       ~(val_fn u = val_fn v) \/ ~(nargs_fn u = nargs_fn v) then T
               else
                 let pa = pairs_add_spec mask pkey_fn pgen_fn pgen u v in
                 let pa_rc = FST pa in
                 let pkey1 = FST (SND pa) in
                 let pgen1 = SND (SND pa) in
                 if ival pa_rc < &0 then T
                 else if pa_rc = word 0 \/ nargs_fn u = word 0 then
                   unify_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                   nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                                   mark rest bind2 env2 ntrail2 tslot2 told2
                                   seengen seen_fn pkey1 pgen1 fuel1
                 else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn u) then T
                 else
                   let ps' = push_pair_children_rec argv_fn (args_fn u) (args_fn v) 0 (val (nargs_fn u)) rest in
                   unify_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                   nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                                   mark ps' bind2 env2 ntrail2 tslot2 told2
                                   seengen seen_fn pkey1 pgen1 fuel1)`;;

(* Top-level pure specification of tcalc_x86_unify:
   returns 12-tuple
     (rc, bind', env', ntrail', trail_slot', trail_old', seengen', seen', pairgen', pkey', pgen', fuel'). *)
let unify_spec = new_definition
 `unify_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
             capbind capenv captrail deref_d acyc_d fuel_en capwork mask
             nsteps a b bind_fn env_fn ntrail trail_slot trail_old
             seengen seen_fn pairgen pkey_fn pgen_fn fuel =
    let pgen' = word_add pairgen (word 1) in
    if pgen' = word 0 then
      (word 0xfffffffffffffffb:int64, bind_fn, env_fn, ntrail, trail_slot, trail_old,
       seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)
    else if val capwork < 2 then
      (word 0xfffffffffffffffd:int64, bind_fn, env_fn, ntrail, trail_slot, trail_old,
       seengen, seen_fn, pgen', pkey_fn, pgen_fn, fuel)
    else
      let r = unify_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen'
                             ntrail bind_fn env_fn [(a, b)] bind_fn env_fn ntrail trail_slot trail_old
                             seengen seen_fn pkey_fn pgen_fn fuel in
      let rc = FST r in
      let bind' = FST (SND r) in
      let env' = FST (SND (SND r)) in
      let ntrail' = FST (SND (SND (SND r))) in
      let tslot' = FST (SND (SND (SND (SND r)))) in
      let told' = FST (SND (SND (SND (SND (SND r))))) in
      let seengen' = FST (SND (SND (SND (SND (SND (SND r)))))) in
      let seen' = FST (SND (SND (SND (SND (SND (SND (SND r))))))) in
      let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND r)))))))) in
      let pgen_arr' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND r))))))))) in
      let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND r))))))))) in
      (rc, bind', env', ntrail', tslot', told', seengen', seen', pgen', pkey', pgen_arr', fuel')`;;

let unify_halts = new_definition
 `unify_halts kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask
              nsteps a b bind_fn env_fn ntrail trail_slot trail_old
              seengen seen_fn pairgen pkey_fn pgen_fn fuel <=>
    let pgen' = word_add pairgen (word 1) in
    if pgen' = word 0 \/ val capwork < 2 then T
    else
      unify_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                      nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen'
                      ntrail [(a, b)] bind_fn env_fn ntrail trail_slot trail_old
                      seengen seen_fn pkey_fn pgen_fn fuel`;;

let DEREF_NEXT_EQ_0_VAR_ENV = prove
 (`!kind_fn val_fn bind_fn env_fn capbind capenv w.
     deref_next kind_fn val_fn bind_fn env_fn capbind capenv w = word 0
     ==> (kind_fn w = word 3 /\ val (val_fn w) < val capbind ==> bind_fn (val_fn w) = word 0) /\
         (kind_fn w = word 4 /\ val (val_fn w) < val capenv ==> env_fn (val_fn w) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[deref_next] THEN DISCH_THEN (fun h ->
    CONJ_TAC THEN STRIP_TAC THENL [
      MP_TAC h THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(kind_fn (w:int32) = (word 3:byte))` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; MP_TAC h THEN ASM_REWRITE_TAC[]]
    ]));;

let DEREF_NEXT_0_MONO = prove
 (`!kind_fn val_fn bind_fn env_fn bind1 env1 capbind capenv w.
     (!k:int64. bind_fn k = word 0 ==> bind1 k = word 0) /\
     (!k:int64. env_fn k = word 0 ==> env1 k = word 0) /\
     deref_next kind_fn val_fn bind_fn env_fn capbind capenv w = word 0
     ==> deref_next kind_fn val_fn bind1 env1 capbind capenv w = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[deref_next] THEN STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let UNIFY_ERR_NEG_CODES = prove
 (`ival (word 0xfffffffffffffffe:int64) < &0 /\
   ival (word 0xfffffffffffffffd:int64) < &0 /\
   ival (word 0xfffffffffffffffc:int64) < &0 /\
   ival (word 0xfffffffffffffffb:int64) < &0 /\
   ival (word 0xfffffffffffffff9:int64) < &0`,
  REWRITE_TAC[GSYM BIT_63_EQ_IVAL_LT_0] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_REDUCE_CONV);;

(* Reusable nonoverlap unpacking and memory preservation tactics for unify. *)
let UNPACK_UNIFY_NONOVERLAP_TAC : tactic =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[unify_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `unify_nonoverlap`)) (concl th))) THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP UNIFY_NONOVERLAP_SLICE) th
    then ASSUME_TAC (MATCH_MP UNIFY_NONOVERLAP_SLICE th)
    else ALL_TAC) THEN
  TRY (FIRST_ASSUM (fun hp ->
    if is_eq (concl hp) && lhs (concl hp) = `pc + 0x5f1`
    then RULE_ASSUM_TAC (fun th -> if concl th = concl hp then th else REWRITE_RULE[hp] th)
    else fail()));;

let UNIFY_PRESERVE_MEM_PRED_EQ_TAC : tactic =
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
      FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC PAIR_STACK_MEM_EQ_MEM;
             MATCH_MP_TAC PAIRS_MEM_EQ_MEM; MATCH_MP_TAC SEEN_MEM_EQ_MEM;
             MATCH_MP_TAC TRAIL_MEM_EQ_MEM] THEN
      EXISTS_TAC s0 THEN ASM_REWRITE_TAC[]]) gl;;

let PREP_UNIFY_LOCAL_SLOTS_TAC : tactic =
  SUBGOAL_THEN
    `word_sub (stackpointer:int64) (word 64) = word_add (word_sub stackpointer (word 72)) (word 8) /\
     word_sub (stackpointer:int64) (word 56) = word_add (word_sub stackpointer (word 72)) (word 16)`
    (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
  [CONJ_TAC THEN CONV_TAC WORD_RULE; ALL_TAC];;

let UNIFY_RO_FINISH_TAC =
  NORM_STACK_ASSUMS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_XOR_REFL; WORD_ZX_0] THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_u" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY UNIFY_PRESERVE_MEM_PRED_EQ_TAC THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

let UNIFY_PRESERVE_VM_DAG_TAC =
  (REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_SIMP_TAC[] THEN NO_TAC) ORELSE
  (REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
   REPEAT CONJ_TAC THEN
   TRY (ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
   TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   TRY (X_GEN_TAC `w_u:int32` THEN DISCH_TAC THEN
        SUBGOAL_THEN `40 * val (w_u:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
   TRY (X_GEN_TAC `k_u:int64` THEN DISCH_TAC THEN
        SUBGOAL_THEN `4 * val (k_u:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
   TRY (X_GEN_TAC `k_u:int64` THEN DISCH_TAC THEN
        SUBGOAL_THEN `4 * val (k_u:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
   TRY (X_GEN_TAC `j_u:int32` THEN DISCH_TAC THEN
        SUBGOAL_THEN `4 * val (j_u:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC));;

let UNIFY_PRESERVE_ALL_TAC =
  REWRITE_TAC (stack_frame_rews `144`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `144`)) THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_u" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_u" THEN CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY (UNABBREV_TAC "fuel1" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY (ASM_REWRITE_TAC[ESI; EDX; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX; bottom_32; bottomhalf; READ_SUBWORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
         check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
       UNIFY_PRESERVE_VM_DAG_TAC THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC TRAIL_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `j_u:num` THEN DISCH_TAC THEN
       SUBGOAL_THEN `8 * j_u + 4 <= 8 * val (captrail:int64) /\ (8 * j_u + 4) + 4 <= 8 * val captrail`
         STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
         check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
       REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w_u:int32` THEN DISCH_TAC THEN
       SUBGOAL_THEN `4 * val (w_u:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `j_u:num` THEN DISCH_TAC THEN
       SUBGOAL_THEN `4 * (2 * j_u) + 4 <= 4 * val (capwork:int64) /\
                     4 * (2 * j_u + 1) + 4 <= 4 * val capwork` STRIP_ASSUME_TAC THENL
       [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN SAFE_ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `slot_u:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       SUBGOAL_THEN `16 * val (slot_u:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
       [UNDISCH_TAC `val (slot_u:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (STACK_MAYCHANGE_TAC `144` THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

(* Factored transactional rollback helper at .Lu_rollback_err (pc + 0x8b6 -> pc + 0x8c8):
   calls tcalc_x86_undo(vm, mark) with mark = (%rsp), restoring bind0/env0/mark
   (and preserving sep_mark since val sep_mark <= mark) and returning RAX = rc while
   preserving seengen/seen/pairs/fuel/trail/saved regs. *)
let TCALC_X86_UNIFY_ROLLBACK_ERR = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs
    nnodes nargv capbind capenv captrail capwork mask
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    sep_mark mark bind0 env0 bind_fn env_fn ntrail trail_slot trail_old
    seengen seen_fn pkey_fn pgen_fn fuel rc stackpointer.
     trail_restores capbind capenv mark ntrail trail_slot trail_old bind0 env0 bind_fn env_fn /\
     val (sep_mark:int32) <= mark /\
     ntrail <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     unify_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                      nnodes nargv capbind capenv captrail capwork mask stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x8b6) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RBX s = vm /\
               read RAX s = rc /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail ntrail trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s)
          (\s. read RIP s = word (pc + 0x8c8) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RAX s = rc /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word mark /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
               trail_mem trail mark trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R12] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 80), 8);
                      memory :> bytes (word_add vm (word 112), 8);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv)] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x8c5`
   `\s. read RSP s = word_sub stackpointer (word 72) /\
        read RBX s = vm /\
        read R12 s = rc /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word mark /\
        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
        read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
        trail_mem trail mark trail_slot trail_old s /\
        seen_mem seen nnodes seen_fn s /\
        pairs_mem pairs mask pkey_fn pgen_fn s` THEN
  CONJ_TAC THENL [
    (* Subsequence at pc + 0x61 (tcalc_x86_undo entry) *)
    ENSURES_SEQUENCE_TAC `pc + 0x61`
     `\s. read RSP s = word_sub stackpointer (word 80) /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x8c5) /\
          read RDI s = vm /\
          read RSI s = word mark /\
          read RBX s = vm /\
          read R12 s = rc /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          trail_mem trail ntrail trail_slot trail_old s /\
          seen_mem seen nnodes seen_fn s /\
          pairs_mem pairs mask pkey_fn pgen_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
      UNPACK_UNIFY_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x2c5)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 709 = pc + 2230`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
      X86_STEP_NORM_TAC TCALC_X86_UNIFY_EXEC 4 THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      UNIFY_PRESERVE_ALL_TAC;
      (* Compositional CALL to TCALC_X86_UNDO_CORRECT *)
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[trail_restores] o
        check (fun th -> can (find_term ((=) `trail_restores`)) (concl th))) THEN
      UNPACK_UNIFY_NONOVERLAP_TAC THEN
      MP_TAC (SPECL [`pc + 0x61`; `vm:int64`; `trail:int64`; `bind_p:int64`; `env_p:int64`;
                     `mark:num`; `ntrail:num`; `val (capbind:int32)`; `val (capenv:int32)`;
                     `trail_slot:num->int32`; `trail_old:num->int32`;
                     `\v:num. (bind_fn:int64->int32) (word v)`;
                     `\v:num. (env_fn:int64->int32) (word v)`;
                     `sep_mark:int32`;
                     `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x8c5):int64`]
                    TCALC_X86_UNDO_CORRECT) THEN
      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        SUBGOAL_THEN `8 * ntrail <= 8 * val (captrail:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN TRY SAFE_ARITH_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_NONOVERLAPPING_TAC `144`;
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
          FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[trail_mem] o
            check (fun th -> can (find_term ((=) `trail_mem`)) (concl th))) THEN
          REPEAT CONJ_TAC THENL [
            FIRST_ASSUM (ACCEPT_TAC o MATCH_MP BYTES_LOADED_CORE_UNDO);
            ASM_REWRITE_TAC[];
            ASM_REWRITE_TAC[];
            X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
            X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
            SUBGOAL_THEN `val (word v:int64) = v` (fun h ->
              FIRST_ASSUM (fun th ->
                if is_forall (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th) &&
                   can (find_term ((=) `s:x86state`)) (concl th)
                then MATCH_MP_TAC (REWRITE_RULE[h] (SPEC `word v:int64` th))
                else fail()) THEN ASM_REWRITE_TAC[]) THEN
            REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
            X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
            SUBGOAL_THEN `val (word v:int64) = v` (fun h ->
              FIRST_ASSUM (fun th ->
                if is_forall (concl th) && can (find_term ((=) `env_p:int64`)) (concl th) &&
                   can (find_term ((=) `s:x86state`)) (concl th)
                then MATCH_MP_TAC (REWRITE_RULE[h] (SPEC `word v:int64` th))
                else fail()) THEN ASM_REWRITE_TAC[]) THEN
            REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
          ];
          REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `MIN mark ntrail = mark` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `undo_sep_mark sep_mark mark = sep_mark` SUBST_ALL_TAC THENL
          [REWRITE_TAC[undo_sep_mark] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
          TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                 check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
               REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT CONJ_TAC THEN
               TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL [
                 X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                 SUBGOAL_THEN `40 * val (w:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                 REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
                 X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
                 FIRST_X_ASSUM (fun th ->
                   if is_forall (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th) &&
                      can (find_term ((=) `s1:x86state`)) (concl th)
                   then MP_TAC (SPEC `val (k:int64)` th) else fail()) THEN ANTS_TAC THENL
                 [ASM_REWRITE_TAC[]; REWRITE_TAC[WORD_VAL] THEN ASM_SIMP_TAC[]];
                 X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
                 FIRST_X_ASSUM (fun th ->
                   if is_forall (concl th) && can (find_term ((=) `env_p:int64`)) (concl th) &&
                      can (find_term ((=) `s1:x86state`)) (concl th)
                   then MP_TAC (SPEC `val (k:int64)` th) else fail()) THEN ANTS_TAC THENL
                 [ASM_REWRITE_TAC[]; REWRITE_TAC[WORD_VAL] THEN ASM_SIMP_TAC[]];
                 X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
                 SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                 PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
               ] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[trail_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
               SUBGOAL_THEN `j < ntrail /\ 8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
                 STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[trail_mem] o
                 check (fun th -> can (find_term ((=) `trail_mem`)) (concl th))) THEN
               ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
                 check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
               REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
               SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
               X_GEN_TAC `slot:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
               SUBGOAL_THEN `16 * val (slot:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
               [UNDISCH_TAC `val (slot:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC)
        ]
      ]
    ];
    (* mov %r12, %rax at pc + 0x8c5 -> pc + 0x8c8 *)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
    ABBREV_TAC `pc_u = pc + 0x5f1` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x2d4)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 724 = pc + 2245`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [1] THEN
    UNIFY_RO_FINISH_TAC
  ]);;

(* Factored bind-and-trail helper at .Lu_record_bind (pc + 0x751):
   if captrail <= ntrail -> rolls back to (bind0, env0, mark) and exits at pc + 0x8c8 with RAX = -4;
   otherwise writes bind[slot] or env[slot] = rhs, trail[ntrail] = {entry, 0}, vm->ntrail = ntrail + 1,
   and jumps back to .Lu_loop (pc + 0x63f). *)
let TCALC_X86_UNIFY_RECORD_BIND = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs
    nnodes nargv capbind capenv captrail capwork mask pgen fuel_en
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    sep_mark mark bind0 env0 bind_fn env_fn ntrail trail_slot trail_old
    seengen seen_fn pkey_fn pgen_fn fuel rest lhs rhs stackpointer.
     trail_restores capbind capenv mark ntrail trail_slot trail_old bind0 env0 bind_fn env_fn /\
     val (sep_mark:int32) <= mark /\
     val (lhs:int32) < nnodes /\
     (kind_fn lhs = word 3 \/ kind_fn lhs = word 4) /\
     (ntrail < val (captrail:int64)
      ==> (if kind_fn lhs = word 3 then val (val_fn lhs) < val (capbind:int32)
           else val (val_fn lhs) < val (capenv:int32))) /\
     ntrail <= val captrail /\
     val (captrail:int64) < 2 EXP 32 /\
     2 * LENGTH (rest:(int32#int32)list) <= val (capwork:int64) /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     unify_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                      nnodes nargv capbind capenv captrail capwork mask stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x751) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RBX s = vm /\
               read RBP s = word_add nodes (word (40 * val lhs)) /\
               read RDX s = word_zx (rhs:int32) /\
               read R14 s = word (2 * LENGTH rest) /\
               read R15 s = nodes /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail ntrail trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pair_stack_mem work rest s /\
               pairs_mem pairs mask pkey_fn pgen_fn s)
          (\s. if val captrail <= ntrail then
                 read RIP s = word (pc + 0x8c8) /\
                 read RSP s = word_sub stackpointer (word 72) /\
                 read RAX s = word 0xfffffffffffffffc /\
                 read (memory :> bytes64 (word_add vm (word 112))) s = word mark /\
                 read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                 read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                 read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                 vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                            kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
                 trail_mem trail mark trail_slot trail_old s /\
                 seen_mem seen nnodes seen_fn s /\
                 pairs_mem pairs mask pkey_fn pgen_fn s
               else
                 let up = unify_apply_bind (kind_fn lhs = word 3) (val_fn lhs) rhs
                                           bind_fn env_fn ntrail trail_slot trail_old in
                 read RIP s = word (pc + 0x63f) /\
                 read RSP s = word_sub stackpointer (word 72) /\
                 read RBX s = vm /\
                 read R14 s = word (2 * LENGTH rest) /\
                 read R15 s = nodes /\
                 read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                 read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                 read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 112))) s = word (FST (SND (SND up))) /\
                 read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                 read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                 read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                 vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                            kind_fn flags_fn nargs_fn args_fn val_fn
                            (FST up) (FST (SND up)) argv_fn s /\
                 trail_mem trail (FST (SND (SND up))) (FST (SND (SND (SND up))))
                           (SND (SND (SND (SND up)))) s /\
                 seen_mem seen nnodes seen_fn s /\
                 pair_stack_mem work rest s /\
                 pairs_mem pairs mask pkey_fn pgen_fn s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R12] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 80), 8);
                      memory :> bytes (word_add vm (word 112), 8);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv);
                      memory :> bytes (trail, 8 * val captrail)] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `val (captrail:int64) <= ntrail` THENL [
    (* Trail full -> mov $-4, %rax; jmp .Lu_rollback_err (pc + 0x8b6) *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x8b6`
     `\s. read RSP s = word_sub stackpointer (word 72) /\
          read RBX s = vm /\
          read RAX s = word 0xfffffffffffffffc /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          trail_mem trail ntrail trail_slot trail_old s /\
          seen_mem seen nnodes seen_fn s /\
          pairs_mem pairs mask pkey_fn pgen_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x160)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 352 = pc + 1873`]; ALL_TAC] THEN
      SUBGOAL_THEN `val (word ntrail:int64) = ntrail` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--5) THEN
      UNIFY_RO_FINISH_TAC;
      MP_TAC (SPECL
        [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
         `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
         `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `sep_mark:int32`; `mark:num`; `bind0:int64->int32`; `env0:int64->int32`;
         `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:num`;
         `trail_slot:num->int32`; `trail_old:num->int32`;
         `seengen:int32`; `seen_fn:int32->int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
         `fuel:int64`; `word 0xfffffffffffffffc:int64`; `stackpointer:int64`]
        TCALC_X86_UNIFY_ROLLBACK_ERR) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
      ]
    ];
    (* ntrail < val captrail: record bind[slot] or env[slot] + trail[ntrail] = {slot_enc, 0} *)
    SUBGOAL_THEN `ntrail < val (captrail:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[unify_apply_bind] THEN
    ASM_CASES_TAC `(kind_fn:int32->byte) (lhs:int32) = (word 3:byte)` THENL [
      (* Frame var (kind = 3) -> pc + 0x797 -> pc + 0x63f *)
      SUBGOAL_THEN `val ((val_fn:int32->int64) (lhs:int32)) < val (capbind:int32)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
      UNPACK_UNIFY_NONOVERLAP_TAC THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
      INST_ASSUM_TAC `lhs:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
      ABBREV_TAC `node_lhs:int64 = word_add nodes (word (40 * val (lhs:int32)))` THEN
      ABBREV_TAC `slot:int64 = (val_fn:int32->int64) (lhs:int32)` THEN
      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x160)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 352 = pc + 1873`]; ALL_TAC] THEN
      SUBGOAL_THEN `val (word ntrail:int64) = ntrail /\
                    4 * val (slot:int64) + 4 <= 4 * val (capbind:int32) /\
                    8 * ntrail + 4 <= 8 * val (captrail:int64) /\
                    (8 * ntrail + 4) + 4 <= 8 * val captrail /\
                    nonoverlapping (word_add (trail:int64) (word (8 * ntrail)), 4)
                                   (word_add trail (word (8 * ntrail + 4)), 4)` STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN
       TRY (MATCH_MP_TAC MOD_LT) THEN TRY NONOVERLAPPING_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--8) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (9--15) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32;
                      WORD_ZX_32_64_32; GSYM WORD_ADD; WORD_ADD_ADD_NORM] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_u" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (REWRITE_TAC[GSYM WORD_ADD; ADD1] THEN REFL_TAC THEN NO_TAC) THEN
      TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC VM_DAG_MEM_UPDATE_BIND THEN EXISTS_TAC `s0:x86state` THEN
           REPEAT CONJ_TAC THEN
           TRY (ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
           TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THENL [
             X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
             SUBGOAL_THEN `40 * val (w:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
             X_GEN_TAC `k:int64` THEN STRIP_TAC THEN
             SUBGOAL_THEN `nonoverlapping (word_add (bind_p:int64) (word (4 * val (k:int64))), 4)
                                          (word_add bind_p (word (4 * val (slot:int64))), 4)` ASSUME_TAC THENL
             [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capbind:int32)` THEN
              ASM_REWRITE_TAC[VAL_EQ] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
             SUBGOAL_THEN `4 * val (k:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
             X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (k:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
             X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
           ] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC TRAIL_MEM_APPEND THEN EXISTS_TAC `s0:x86state` THEN
           ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32;
                           WORD_ZX_32_64_32; GSYM WORD_ADD; WORD_ADD_ADD_NORM] THEN
           REPEAT CONJ_TAC THEN
           TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
           X_GEN_TAC `j:num` THEN DISCH_TAC THEN
           SUBGOAL_THEN `nonoverlapping (word_add (trail:int64) (word (8 * j)), 4)
                                        (word_add trail (word (8 * ntrail)), 4) /\
                         nonoverlapping (word_add (trail:int64) (word (8 * j)), 4)
                                        (word_add trail (word (8 * ntrail + 4)), 4) /\
                         nonoverlapping (word_add (trail:int64) (word (8 * j + 4)), 4)
                                        (word_add trail (word (8 * ntrail)), 4) /\
                         nonoverlapping (word_add (trail:int64) (word (8 * j + 4)), 4)
                                        (word_add trail (word (8 * ntrail + 4)), 4) /\
                         8 * j + 4 <= 8 * val (captrail:int64) /\
                         (8 * j + 4) + 4 <= 8 * val captrail`
             STRIP_ASSUME_TAC THENL
           [REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
             check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
           REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
           SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           X_GEN_TAC `j:num` THEN DISCH_TAC THEN
           SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\
                         4 * (2 * j + 1) + 4 <= 4 * val capwork` STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
           SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
           [UNDISCH_TAC `val (sl:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);
      (* Env var (kind = 4) -> pc + 0x770 -> pc + 0x63f *)
      SUBGOAL_THEN `(kind_fn:int32->byte) (lhs:int32) = (word 4:byte) /\
                    val ((val_fn:int32->int64) (lhs:int32)) < val (capenv:int32) /\
                    ~((word 4:byte) = word 3)` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; CONV_TAC WORD_REDUCE_CONV]; ALL_TAC] THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
      UNPACK_UNIFY_NONOVERLAP_TAC THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
      INST_ASSUM_TAC `lhs:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
      ABBREV_TAC `node_lhs:int64 = word_add nodes (word (40 * val (lhs:int32)))` THEN
      ABBREV_TAC `slot:int64 = (val_fn:int32->int64) (lhs:int32)` THEN
      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x160)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 352 = pc + 1873`]; ALL_TAC] THEN
      SUBGOAL_THEN `val (word ntrail:int64) = ntrail /\
                    4 * val (slot:int64) + 4 <= 4 * val (capenv:int32) /\
                    8 * ntrail + 4 <= 8 * val (captrail:int64) /\
                    (8 * ntrail + 4) + 4 <= 8 * val captrail /\
                    nonoverlapping (word_add (trail:int64) (word (8 * ntrail)), 4)
                                   (word_add trail (word (8 * ntrail + 4)), 4)` STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN
       TRY (MATCH_MP_TAC MOD_LT) THEN TRY NONOVERLAPPING_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--8) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (9--16) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32;
                      WORD_ZX_32_64_32; GSYM WORD_ADD; WORD_ADD_ADD_NORM] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_u" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (REWRITE_TAC[GSYM WORD_ADD; ADD1] THEN REFL_TAC THEN NO_TAC) THEN
      TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC VM_DAG_MEM_UPDATE_ENV THEN EXISTS_TAC `s0:x86state` THEN
           REPEAT CONJ_TAC THEN
           TRY (ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
           TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THENL [
             X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
             SUBGOAL_THEN `40 * val (w:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
             X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (k:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
             X_GEN_TAC `k:int64` THEN STRIP_TAC THEN
             SUBGOAL_THEN `nonoverlapping (word_add (env_p:int64) (word (4 * val (k:int64))), 4)
                                          (word_add env_p (word (4 * val (slot:int64))), 4)` ASSUME_TAC THENL
             [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capenv:int32)` THEN
              ASM_REWRITE_TAC[VAL_EQ] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
             SUBGOAL_THEN `4 * val (k:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
             X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
           ] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC TRAIL_MEM_APPEND THEN EXISTS_TAC `s0:x86state` THEN
           ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32;
                           WORD_ZX_32_64_32; GSYM WORD_ADD; WORD_ADD_ADD_NORM] THEN
           REPEAT CONJ_TAC THEN
           TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
           X_GEN_TAC `j:num` THEN DISCH_TAC THEN
           SUBGOAL_THEN `nonoverlapping (word_add (trail:int64) (word (8 * j)), 4)
                                        (word_add trail (word (8 * ntrail)), 4) /\
                         nonoverlapping (word_add (trail:int64) (word (8 * j)), 4)
                                        (word_add trail (word (8 * ntrail + 4)), 4) /\
                         nonoverlapping (word_add (trail:int64) (word (8 * j + 4)), 4)
                                        (word_add trail (word (8 * ntrail)), 4) /\
                         nonoverlapping (word_add (trail:int64) (word (8 * j + 4)), 4)
                                        (word_add trail (word (8 * ntrail + 4)), 4) /\
                         8 * j + 4 <= 8 * val (captrail:int64) /\
                         (8 * j + 4) + 4 <= 8 * val captrail`
             STRIP_ASSUME_TAC THENL
           [REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
             check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
           REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
           SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           X_GEN_TAC `j:num` THEN DISCH_TAC THEN
           SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\
                         4 * (2 * j + 1) + 4 <= 4 * val capwork` STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
           SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
           [UNDISCH_TAC `val (sl:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC)
    ]
  ]);;


(* Helper: unify_bind_u_first orientation lemma for canonical two-var bind. *)
let WORD_MOD256_EQ_ZX_U = prove
 (`!x:int64. word (val x MOD 256):byte = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_ZX_GEN; DIMINDEX_8;
                           ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL]);;

let NONOVERLAPPING_SUBRANGE_ELEM = prove
 (`!(a:int64) (m:num) (b:int64) (sz:num) (n:num) (i:num).
     nonoverlapping (a, m) (b, sz * n) /\ 0 < sz /\ sz * n <= 2 EXP 64 /\ i < n
     ==> nonoverlapping (a, m) (word_add b (word (sz * i)), sz)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; `b:int64`; `sz * n`] THEN
  ASM_REWRITE_TAC[CONTAINED] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `sz * (i + 1) <= sz * n` MP_TAC THENL
  [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
   REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN DISCH_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN EXISTS_TAC `sz * i + k` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

let WORD_ZX_8_32_64 = prove
 (`!b:byte. (word_zx:int32->int64) ((word_zx:byte->int32) b) = word_zx b`,
  CONV_TAC WORD_BLAST);;

let WORD_EQ_WORD_ZX_8_32 = prove
 (`!(a:byte) n. n < 256 ==> ((word n = word_zx a:int32) <=> (word n = a))`,
  MESON_TAC[WORD_ZX_8_32_WORD]);;

let UNIFY_NONOVERLAP_IMP_DEREF_COMPRESS = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs
    nnodes nargv capbind capenv captrail capwork mask stackpointer.
     unify_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                      nnodes nargv capbind capenv captrail capwork mask stackpointer
     ==> deref_compress_nonoverlap pc vm nodes argv bind_p env_p trail
                                   nnodes nargv capbind capenv captrail
                                   (word_sub stackpointer (word 80))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unify_nonoverlap; deref_compress_nonoverlap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (NONOVERLAPPING_TAC THEN NO_TAC) THEN
  STACK_NONOVERLAPPING_TAC `144`);;

let UNIFY_NONOVERLAP_IMP_ACYCLIC = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs
    nnodes nargv capbind capenv captrail capwork mask stackpointer.
     unify_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                      nnodes nargv capbind capenv captrail capwork mask stackpointer
     ==> acyclic_nonoverlap pc vm nodes argv bind_p env_p trail seen work
                            nnodes nargv capbind capenv captrail capwork
                            (word_sub stackpointer (word 80))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unify_nonoverlap; acyclic_nonoverlap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (NONOVERLAPPING_TAC THEN NO_TAC) THEN
  STACK_NONOVERLAPPING_TAC `144`);;

(* Factored end-of-unification acyclicity check at .Lu_solved (pc + 0x873 -> pc + 0x8c8):
   calls tcalc_x86_acyclic(vm, mark); if rc = 1 exits directly to .Lu_ret (pc + 0x8c8)
   preserving all bindings; otherwise rolls back via .Lu_rollback_err (pc + 0x8b6). *)
let TCALC_X86_UNIFY_SOLVED_ACYCLIC = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs
    nnodes nargv capbind capenv captrail capwork mask
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    deref_d acyc_d fuel_en sep_mark mark bind0 env0
    bind_fn env_fn ntrail trail_slot trail_old
    seengen seen_fn pkey_fn pgen_fn fuel stackpointer.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     acyclic_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                   capbind capenv deref_d fuel_en capwork mark ntrail trail_slot trail_old acyc_d
                   seengen seen_fn fuel /\
     trail_restores capbind capenv mark ntrail trail_slot trail_old bind0 env0 bind_fn env_fn /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     val (sep_mark:int32) <= mark /\
     ntrail <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     unify_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                      nnodes nargv capbind capenv captrail capwork mask stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x873) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RBX s = vm /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail ntrail trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s)
          (\s. let ares = acyclic_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                       capbind capenv deref_d fuel_en capwork mark ntrail trail_slot trail_old
                                       acyc_d seengen seen_fn fuel in
               let arc = FST ares in
               let sgen1 = FST (SND ares) in
               let seen1 = FST (SND (SND ares)) in
               let fuel1 = SND (SND (SND ares)) in
               read RIP s = word (pc + 0x8c8) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RAX s = arc /\
               read (memory :> bytes32 (word_add vm (word 168))) s = sgen1 /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
               seen_mem seen nnodes seen1 s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               (if arc = word 1 then
                  read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  trail_mem trail ntrail trail_slot trail_old s
                else
                  read (memory :> bytes64 (word_add vm (word 112))) s = word mark /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
                  trail_mem trail mark trail_slot trail_old s))
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 72);
                      memory :> bytes (word_add vm (word 112), 8);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 168), 4);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv);
                      memory :> bytes (seen, 4 * nnodes);
                      memory :> bytes (work, 4 * val capwork)] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `ares = acyclic_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                  capbind capenv deref_d fuel_en capwork mark ntrail trail_slot trail_old
                                  acyc_d seengen seen_fn fuel` THEN
  ABBREV_TUPLE_TAC "ares" ["arc"; "sgen1"; "seen1"; "fuel1"] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x87f`
   `\s. read RSP s = word_sub stackpointer (word 72) /\
        read RBX s = vm /\
        read RAX s = arc /\
        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
        read (memory :> bytes32 (word_add vm (word 168))) s = sgen1 /\
        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
        trail_mem trail ntrail trail_slot trail_old s /\
        seen_mem seen nnodes seen1 s /\
        pairs_mem pairs mask pkey_fn pgen_fn s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x215`
     `\s. read RSP s = word_sub stackpointer (word 80) /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x87f) /\
          read RDI s = vm /\
          read RSI s = word mark /\
          read RBX s = vm /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          trail_mem trail ntrail trail_slot trail_old s /\
          seen_mem seen nnodes seen_fn s /\
          pairs_mem pairs mask pkey_fn pgen_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
      UNPACK_UNIFY_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x282)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 642 = pc + 2163`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
      X86_STEP_NORM_TAC TCALC_X86_UNIFY_EXEC 3 THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      UNIFY_PRESERVE_ALL_TAC;
      MP_TAC (SPECL
        [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `trail:int64`; `seen:int64`; `work:int64`;
         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
         `argv_fn:int32->int32`; `deref_d:int32->num`; `fuel_en:int32`;
         `mark:num`; `ntrail:num`; `trail_slot:num->int32`; `trail_old:num->int32`;
         `acyc_d:num->num`; `seengen:int32`; `seen_fn:int32->int32`; `fuel:int64`;
         `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x87f):int64`]
        TCALC_X86_ACYCLIC_CORRECT) THEN
      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[trail_restores] o
          check (fun th -> can (find_term ((=) `trail_restores`)) (concl th))) THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP UNIFY_NONOVERLAP_IMP_ACYCLIC) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
          let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
        UNPACK_UNIFY_NONOVERLAP_TAC THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 64) =
                        word_sub stackpointer (word 144)` SUBST1_TAC THENL
          [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 64) =
                        word_sub stackpointer (word 144)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
          [CONV_TAC WORD_RULE; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN UNIFY_PRESERVE_ALL_TAC
        ]
      ]
    ];
    ASM_CASES_TAC `arc:int64 = word 1` THENL [
      (* arc = 1 -> je 8c8 (.Lu_ret) *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x28e)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 654 = pc + 2175`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
      UNIFY_RO_FINISH_TAC;
      (* arc <> 1 -> jmp 8b6 (.Lu_rollback_err) -> 8c8 *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x8b6`
       `\s. read RSP s = word_sub stackpointer (word 72) /\
            read RBX s = vm /\
            read RAX s = arc /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
            read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 168))) s = sgen1 /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
            trail_mem trail ntrail trail_slot trail_old s /\
            seen_mem seen nnodes seen1 s /\
            pairs_mem pairs mask pkey_fn pgen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
        ABBREV_TAC `pc_u = pc + 0x5f1` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x28e)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 654 = pc + 2175`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [3] THEN
        UNIFY_RO_FINISH_TAC;
        MP_TAC (SPECL
          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
           `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
           `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `sep_mark:int32`; `mark:num`; `bind0:int64->int32`; `env0:int64->int32`;
           `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:num`;
           `trail_slot:num->int32`; `trail_old:num->int32`;
           `sgen1:int32`; `seen1:int32->int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
           `fuel1:int64`; `arc:int64`; `stackpointer:int64`]
          TCALC_X86_UNIFY_ROLLBACK_ERR) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
        ]
      ]
    ]
  ]);;

(* Main unification work-stack loop at .Lu_loop (pc + 0x63f -> pc + 0x8c8):
   composes CALL .Lderef_compress (x2), TCALC_X86_UNIFY_RECORD_BIND,
   CALL .Lpairs_add, TCALC_X86_UNIFY_PUSH_CHILDREN, TCALC_X86_UNIFY_SOLVED_ACYCLIC,
   and TCALC_X86_UNIFY_ROLLBACK_ERR. *)
let TCALC_X86_UNIFY_LOOP = prove
 (`!nsteps pc vm nodes argv bind_p env_p trail seen work pairs
    nnodes nargv capbind capenv captrail capwork mask pgen fuel_en
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    deref_d acyc_d sep_mark mark bind0 env0
    ps bind_fn env_fn ntrail trail_slot trail_old
    seengen seen_fn pkey_fn pgen_fn fuel stackpointer.
     unify_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                     mark ps bind_fn env_fn ntrail trail_slot trail_old
                     seengen seen_fn pkey_fn pgen_fn fuel /\
     trail_restores capbind capenv mark ntrail trail_slot trail_old bind0 env0 bind_fn env_fn /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
     ALL (\p. val (FST p) < nnodes /\ val (SND p) < nnodes) ps /\
     2 * LENGTH (ps:(int32#int32)list) <= val (capwork:int64) /\
     val (sep_mark:int32) <= mark /\
     ntrail <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     unify_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                      nnodes nargv capbind capenv captrail capwork mask stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x63f) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RBX s = vm /\
               read R14 s = word (2 * LENGTH ps) /\
               read R15 s = nodes /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail ntrail trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pair_stack_mem work ps s /\
               pairs_mem pairs mask pkey_fn pgen_fn s)
          (\s. let res = unify_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                        capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen
                                        mark bind0 env0 ps bind_fn env_fn ntrail trail_slot trail_old
                                        seengen seen_fn pkey_fn pgen_fn fuel in
               let rc = FST res in
               let bind' = FST (SND res) in
               let env' = FST (SND (SND res)) in
               let ntrail' = FST (SND (SND (SND res))) in
               let tslot' = FST (SND (SND (SND (SND res)))) in
               let told' = FST (SND (SND (SND (SND (SND res))))) in
               let seengen' = FST (SND (SND (SND (SND (SND (SND res)))))) in
               let seen' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
               let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
               let pgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
               let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
               read RIP s = word (pc + 0x8c8) /\
               read RSP s = word_sub stackpointer (word 72) /\
               read RAX s = rc /\
               trail_restores capbind capenv mark ntrail' tslot' told' bind0 env0 bind' env' /\
               (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
               (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
               ntrail' <= val captrail /\
               (!j. j < mark ==> tslot' j = trail_slot j /\ told' j = trail_old j) /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail' /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen' /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind' env' argv_fn s /\
               trail_mem trail ntrail' tslot' told' s /\
               seen_mem seen nnodes seen' s /\
               pairs_mem pairs mask pkey' pgen' s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; RBP; R8; R9; R10; R11; R12; R13; R14] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 96);
                      memory :> bytes (word_add vm (word 112), 8);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 168), 4);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv);
                      memory :> bytes (trail, 8 * val captrail);
                      memory :> bytes (seen, 4 * nnodes);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[unify_halts_aux] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                            bind_fn env_fn argv_fn ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn)`
      ASSUME_TAC THENL
    [FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts_aux] o
       check (fun th -> can (find_term ((=) `unify_halts_aux`)) (concl th))) THEN SIMP_TAC[]; ALL_TAC] THEN
    (* Helper to call TCALC_X86_UNIFY_ROLLBACK_ERR for any error code / trail state *)
    let call_rollback_tac b_tm e_tm nt_tm ts_tm to_tm pk_tm pg_tm f_tm rc_tm =
      MP_TAC (SPECL
        [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
         `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
         `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `sep_mark:int32`; `mark:num`; `bind0:int64->int32`; `env0:int64->int32`;
         b_tm; e_tm; nt_tm; ts_tm; to_tm;
         `seengen:int32`; `seen_fn:int32->int32`; pk_tm; pg_tm;
         f_tm; rc_tm; `stackpointer:int64`]
        TCALC_X86_UNIFY_ROLLBACK_ERR) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        EVERY_ASSUM (fun th ->
          if can (find_term ((=) `trail_restores`)) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[trail_restores] th)
          else ALL_TAC) THEN
        ASM_REWRITE_TAC[TRAIL_RESTORES_REFL] THEN
        REPEAT CONJ_TAC THEN TRY SAFE_ARITH_TAC THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        EVERY_ASSUM (fun th ->
          let c = concl th in
          if is_forall c && type_of (fst (dest_forall c)) = `:num` &&
             is_imp (snd (dest_forall c)) && is_binary "<" (lhand (snd (dest_forall c)))
          then TRY (MP_TAC (SPEC `j:num` th) THEN ANTS_TAC THENL [SAFE_ARITH_TAC THEN NO_TAC; STRIP_TAC])
          else ALL_TAC) THEN
        ASM_REWRITE_TAC[]
      ] in
    DISJ_CASES_TAC (ISPEC `ps:(int32#int32)list` list_CASES) THENL [
      (* ps = []: je .Lu_solved (pc + 0x873) -> TCALC_X86_UNIFY_SOLVED_ACYCLIC *)
      UNDISCH_TAC `ps:(int32#int32)list = []` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[unify_loop_aux; LENGTH; MULT_CLAUSES; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      SUBGOAL_THEN `acyclic_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                  capbind capenv (deref_d bind_fn env_fn) fuel_en capwork
                                  mark ntrail trail_slot trail_old (acyc_d bind_fn env_fn)
                                  seengen seen_fn fuel` ASSUME_TAC THENL
      [FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts_aux; LET_DEF; LET_END_DEF] o
         check (fun th -> can (find_term ((=) `unify_halts_aux`)) (concl th))) THEN SIMP_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `ares = acyclic_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                      capbind capenv (deref_d bind_fn env_fn) fuel_en capwork
                                      mark ntrail trail_slot trail_old (acyc_d bind_fn env_fn)
                                      seengen seen_fn fuel` THEN
      ABBREV_TUPLE_TAC "ares" ["arc"; "sgen1"; "seen1"; "fuel1"] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x873`
       `\s. read RSP s = word_sub stackpointer (word 72) /\
            read RBX s = vm /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
            read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
            trail_mem trail ntrail trail_slot trail_old s /\
            seen_mem seen nnodes seen_fn s /\
            pairs_mem pairs mask pkey_fn pgen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
        ABBREV_TAC `pc_u = pc + 0x5f1` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x4e)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 78 = pc + 1599`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
        UNIFY_RO_FINISH_TAC;
        MP_TAC (SPECL
          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
           `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
           `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn`;
           `(acyc_d:(int64->int32)->(int64->int32)->num->num) bind_fn env_fn`;
           `fuel_en:int32`; `sep_mark:int32`; `mark:num`; `bind0:int64->int32`; `env0:int64->int32`;
           `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:num`;
           `trail_slot:num->int32`; `trail_old:num->int32`;
           `seengen:int32`; `seen_fn:int32->int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
           `fuel:int64`; `stackpointer:int64`]
          TCALC_X86_UNIFY_SOLVED_ACYCLIC) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          ASM_CASES_TAC `arc:int64 = word 1` THENL [
            UNDISCH_TAC `if arc:int64 = word 1 then
                           read (memory :> bytes64 (word_add vm (word 112))) s1 = word ntrail /\
                           vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                      kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s1 /\
                           trail_mem trail ntrail trail_slot trail_old s1
                         else
                           read (memory :> bytes64 (word_add vm (word 112))) s1 = word mark /\
                           vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                      kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s1 /\
                           trail_mem trail mark trail_slot trail_old s1` THEN
            ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            UNDISCH_TAC `if arc:int64 = word 1 then
                           read (memory :> bytes64 (word_add vm (word 112))) s1 = word ntrail /\
                           vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                      kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s1 /\
                           trail_mem trail ntrail trail_slot trail_old s1
                         else
                           read (memory :> bytes64 (word_add vm (word 112))) s1 = word mark /\
                           vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                      kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s1 /\
                           trail_mem trail mark trail_slot trail_old s1` THEN
            ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[trail_restores] o
              check (fun th -> can (find_term ((=) `trail_restores`)) (concl th))) THEN
            ASM_REWRITE_TAC[TRAIL_RESTORES_REFL] THEN SAFE_ARITH_TAC
          ]
        ]
      ];
      (* ps = CONS (x, y) rest *)
      FIRST_X_ASSUM (X_CHOOSE_THEN `p:int32#int32` (X_CHOOSE_THEN `rest:(int32#int32)list` SUBST_ALL_TAC)) THEN
      X_CHOOSE_THEN `x:int32` (X_CHOOSE_THEN `y:int32` SUBST_ALL_TAC) (ISPEC `p:int32#int32` PAIR_SURJECTIVE) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN
      SUBGOAL_THEN `val (x:int32) < nnodes /\ val (y:int32) < nnodes /\
                    ALL (\p:int32#int32. val (FST p) < nnodes /\ val (SND p) < nnodes) rest`
        STRIP_ASSUME_TAC THENL
      [FIRST_ASSUM (MP_TAC o REWRITE_RULE[ALL] o
         check (fun th -> can (find_term (fun c -> is_const c && fst (dest_const c) = "ALL")) (concl th))) THEN
       BETA_TAC THEN REWRITE_TAC[FST; SND] THEN SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      SUBGOAL_THEN `~(word (2 * LENGTH (CONS (x:int32, y:int32) rest)):int64 = word 0)` ASSUME_TAC THENL
      [REWRITE_TAC[LENGTH; GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `(2 * SUC (LENGTH (rest:(int32#int32)list))) MOD 2 EXP 64 = 2 * SUC (LENGTH rest)` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
      (* Fuel check *)
      ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ (fuel:int64 = word 0)` THENL [
        REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL] THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x8b6`
         `\s. read RSP s = word_sub stackpointer (word 72) /\
              read RBX s = vm /\
              read RAX s = word 0xfffffffffffffffe /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail ntrail trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s /\
              pairs_mem pairs mask pkey_fn pgen_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
          ABBREV_TAC `pc_u = pc + 0x5f1` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x4e)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 78 = pc + 1599`]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[WORD_SUB_0; VAL_EQ_0] THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--7) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (8--9) THEN
          UNIFY_RO_FINISH_TAC;
          call_rollback_tac `bind_fn:int64->int32` `env_fn:int64->int32` `ntrail:num`
                            `trail_slot:num->int32` `trail_old:num->int32`
                            `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                            `fuel:int64` `word 0xfffffffffffffffe:int64`
        ];
        (* Fuel OK -> factor at pc + 0x66b *)
        ABBREV_TAC `fuel1:int64 = if ~(fuel_en:int32 = word 0) then word_sub fuel (word 1) else fuel` THEN
        ENSURES_SEQUENCE_TAC `pc + 0x66b`
         `\s. read RSP s = word_sub stackpointer (word 72) /\
              read RBX s = vm /\
              read R14 s = word (2 * LENGTH (CONS (x, y) rest)) /\
              read R15 s = nodes /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail ntrail trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s /\
              pair_stack_mem work (CONS (x, y) rest) s /\
              pairs_mem pairs mask pkey_fn pgen_fn s` THEN
        CONJ_TAC THENL [
          ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
            SUBGOAL_THEN `fuel1:int64 = fuel` ASSUME_TAC THENL
            [UNABBREV_TAC "fuel1" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
            ABBREV_TAC `pc_u = pc + 0x5f1` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x4e)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 78 = pc + 1599`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_0] THEN
            UNIFY_RO_FINISH_TAC;
            SUBGOAL_THEN `~(fuel:int64 = word 0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN `fuel1:int64 = word_sub fuel (word 1)` ASSUME_TAC THENL
            [UNABBREV_TAC "fuel1" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
            UNPACK_UNIFY_NONOVERLAP_TAC THEN
            ABBREV_TAC `pc_u = pc + 0x5f1` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x4e)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 78 = pc + 1599`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--7) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (8--9) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            UNIFY_PRESERVE_ALL_TAC
          ];
          (* Pop (x, y) and call 1st .Lderef_compress(vm, x) -> pc + 0x687 *)
          ABBREV_TAC `dd0:int32->num = (deref_d:(int64->int32)->(int64->int32)->int32->num) bind_fn env_fn` THEN
          ABBREV_TAC `next0 = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
          ABBREV_TAC `u:int32 = deref_at next0 x (dd0 x)` THEN
          ABBREV_TAC `dc1 = deref_compress_spec kind_fn val_fn capbind capenv captrail dd0 x
                                                bind_fn env_fn ntrail trail_slot trail_old` THEN
          ABBREV_TUPLE_TAC "dc1" ["drc1"; "bind1"; "env1"; "ntrail1"; "tslot1"; "told1"] THEN
          MP_TAC (SPECL
            [`kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
             `val_fn:int32->int64`; `argv_fn:int32->int32`; `nnodes:num`; `nargv:num`;
             `capbind:int32`; `capenv:int32`; `captrail:int64`; `mark:num`; `dd0:int32->num`; `x:int32`;
             `bind0:int64->int32`; `env0:int64->int32`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
             `ntrail:num`; `trail_slot:num->int32`; `trail_old:num->int32`]
            DEREF_COMPRESS_SPEC_PROPS) THEN
          REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
          ENSURES_SEQUENCE_TAC `pc + 0x687`
           `\s. read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = vm /\
                read RAX s = drc1 /\
                read R13 s = word_zx (y:int32) /\
                read R14 s = word (2 * LENGTH rest) /\
                read R15 s = nodes /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail1 /\
                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
                trail_mem trail ntrail1 tslot1 told1 s /\
                seen_mem seen nnodes seen_fn s /\
                pair_stack_mem work rest s /\
                pairs_mem pairs mask pkey_fn pgen_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x135`
             `\s. read RSP s = word_sub stackpointer (word 80) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x687) /\
                  read RDI s = vm /\
                  read RSI s = word_zx (x:int32) /\
                  read RBX s = vm /\
                  read R13 s = word_zx (y:int32) /\
                  read R14 s = word (2 * LENGTH rest) /\
                  read R15 s = nodes /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  trail_mem trail ntrail trail_slot trail_old s /\
                  seen_mem seen nnodes seen_fn s /\
                  pair_stack_mem work rest s /\
                  pairs_mem pairs mask pkey_fn pgen_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP PAIR_STACK_MEM_TOP) THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP PAIR_STACK_MEM_POP) THEN
              UNPACK_UNIFY_NONOVERLAP_TAC THEN
              ABBREV_TAC `pc_u = pc + 0x5f1` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x7a)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 122 = pc + 1643`]; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [1] THEN
              SUBGOAL_THEN `read R14 s1 = word (2 * LENGTH (rest:(int32#int32)list))`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R14 s1` then h else th)) THENL
              [ASM_REWRITE_TAC[LENGTH; ARITH_RULE `2 * SUC l = 2 * l + 2`; WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
              SUBGOAL_THEN `val (word (2 * LENGTH (rest:(int32#int32)list)):int64) = 2 * LENGTH rest` ASSUME_TAC THENL
              [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
              SUBGOAL_THEN `read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH (rest:(int32#int32)list)) + 4)))) s1 = y /\
                            read (memory :> bytes32 (word_add work (word (4 * 2 * LENGTH rest + 4)))) s1 = y /\
                            read (memory :> bytes32 (word_add work (word (4 * 2 * LENGTH rest)))) s1 = x`
                STRIP_ASSUME_TAC THENL
              [REWRITE_TAC[ARITH_RULE `4 * (2 * l) + 4 = 4 * (2 * l + 1) /\ 4 * 2 * l + 4 = 4 * (2 * l + 1) /\ 4 * 2 * l = 4 * (2 * l)`] THEN
               ASM_REWRITE_TAC[]; ALL_TAC] THEN
              SUBGOAL_THEN `word_add (word_add (work:int64) (word (4 * (2 * LENGTH (rest:(int32#int32)list))))) (word 4) =
                            word_add work (word (4 * (2 * LENGTH rest + 1)))` ASSUME_TAC THENL
              [REWRITE_TAC[ARITH_RULE `4 * (2 * l + 1) = 4 * (2 * l) + 4`; WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
              RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `4 * 2 * n = 4 * (2 * n)`]) THEN
              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (2--6) THEN
              X86_STEP_NORM_TAC TCALC_X86_UNIFY_EXEC 7 THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_XOR_REFL; WORD_ZX_0] THEN
              UNIFY_PRESERVE_ALL_TAC;
              MP_TAC (SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`; `trail:int64`;
                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `dd0:int32->num`; `x:int32`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
                 `ntrail:num`; `trail_slot:num->int32`; `trail_old:num->int32`;
                 `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x687):int64`]
                TCALC_X86_DEREF_COMPRESS_CORRECT) THEN
              REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              ANTS_TAC THENL [
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP UNIFY_NONOVERLAP_IMP_DEREF_COMPRESS) THEN
                ASM_REWRITE_TAC[];
                DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                  let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                  MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                UNPACK_UNIFY_NONOVERLAP_TAC THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ESI; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX];
                  SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 32) =
                                word_sub stackpointer (word 112)` SUBST1_TAC THENL
                  [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 32) =
                                word_sub stackpointer (word 112)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
                  [CONV_TAC WORD_RULE; ALL_TAC] THEN
                  ASM_REWRITE_TAC[] THEN UNIFY_PRESERVE_ALL_TAC
                ]
              ]
            ];
            (* Check ival drc1 < &0 *)
            ASM_CASES_TAC `ival (drc1:int64) < &0` THENL [
              REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
              ASM_REWRITE_TAC[FST; SND] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x8b6`
               `\s. read RSP s = word_sub stackpointer (word 72) /\
                    read RBX s = vm /\
                    read RAX s = drc1 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail1 /\
                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
                    trail_mem trail ntrail1 tslot1 told1 s /\
                    seen_mem seen nnodes seen_fn s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x96)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 150 = pc + 1671`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                UNIFY_RO_FINISH_TAC;
                call_rollback_tac `bind1:int64->int32` `env1:int64->int32` `ntrail1:num`
                                  `tslot1:num->int32` `told1:num->int32`
                                  `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                                  `fuel1:int64` `drc1:int64`
              ];
              (* 1st deref_compress succeeded: drc1 = word_zx u; now 2nd .Lderef_compress(vm, y) -> pc + 0x69e *)
              SUBGOAL_THEN `drc1:int64 = word_zx (u:int32)`
                (fun h -> ASSUME_TAC h THEN ASSUME_TAC (REWRITE_RULE[h] (ASSUME `~(ival (drc1:int64) < &0)`))) THENL
              [FIRST_ASSUM (MP_TAC o check (fun th -> is_disj (concl th) && can (find_term ((=) `drc1:int64`)) (concl th))) THEN
               DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL [ASM_REWRITE_TAC[]; UNDISCH_TAC `~(ival (drc1:int64) < &0)` THEN ASM_REWRITE_TAC[UNIFY_ERR_NEG_CODES]]; ALL_TAC] THEN
              SUBGOAL_THEN `vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                                      bind1 env1 argv_fn ((deref_d:(int64->int32)->(int64->int32)->int32->num) bind1 env1)`
                ASSUME_TAC THENL
              [FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] o
                 check (fun th -> can (find_term ((=) `unify_halts_aux`)) (concl th))) THEN
               ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
              ABBREV_TAC `dd1:int32->num = (deref_d:(int64->int32)->(int64->int32)->int32->num) bind1 env1` THEN
              ABBREV_TAC `next1 = deref_next kind_fn val_fn bind1 env1 capbind capenv` THEN
              ABBREV_TAC `v:int32 = deref_at next1 y (dd1 y)` THEN
              ABBREV_TAC `dc2 = deref_compress_spec kind_fn val_fn capbind capenv captrail dd1 y
                                                    bind1 env1 ntrail1 tslot1 told1` THEN
              ABBREV_TUPLE_TAC "dc2" ["drc2"; "bind2"; "env2"; "ntrail2"; "tslot2"; "told2"] THEN
              MP_TAC (SPECL
                [`kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                 `val_fn:int32->int64`; `argv_fn:int32->int32`; `nnodes:num`; `nargv:num`;
                 `capbind:int32`; `capenv:int32`; `captrail:int64`; `mark:num`; `dd1:int32->num`; `y:int32`;
                 `bind0:int64->int32`; `env0:int64->int32`; `bind1:int64->int32`; `env1:int64->int32`;
                 `ntrail1:num`; `tslot1:num->int32`; `told1:num->int32`]
                DEREF_COMPRESS_SPEC_PROPS) THEN
              REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
              DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
              SUBGOAL_THEN `!j. j < ntrail ==> (tslot2:num->int32) j = trail_slot j /\ (told2:num->int32) j = trail_old j`
                ASSUME_TAC THENL
              [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
               SUBGOAL_THEN `j < ntrail1` ASSUME_TAC THENL [MAP_EVERY UNDISCH_TAC [`j < ntrail`; `ntrail <= ntrail1`] THEN ARITH_TAC; ASM_SIMP_TAC[]]; ALL_TAC] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x69e`
               `\s. read RSP s = word_sub stackpointer (word 72) /\
                    read RBX s = vm /\
                    read RAX s = drc2 /\
                    read R12 s = word_zx (u:int32) /\
                    read R14 s = word (2 * LENGTH rest) /\
                    read R15 s = nodes /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                    trail_mem trail ntrail2 tslot2 told2 s /\
                    seen_mem seen nnodes seen_fn s /\
                    pair_stack_mem work rest s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_SEQUENCE_TAC `pc + 0x135`
                 `\s. read RSP s = word_sub stackpointer (word 80) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x69e) /\
                      read RDI s = vm /\
                      read RSI s = word_zx (y:int32) /\
                      read RBX s = vm /\
                      read R12 s = word_zx (u:int32) /\
                      read R14 s = word (2 * LENGTH rest) /\
                      read R15 s = nodes /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                      read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail1 /\
                      read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
                      trail_mem trail ntrail1 tslot1 told1 s /\
                      seen_mem seen nnodes seen_fn s /\
                      pair_stack_mem work rest s /\
                      pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                  UNPACK_UNIFY_NONOVERLAP_TAC THEN
                  ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x96)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 150 = pc + 1671`]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--5) THEN
                  X86_STEP_NORM_TAC TCALC_X86_UNIFY_EXEC 6 THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_XOR_REFL; WORD_ZX_0] THEN
                  UNIFY_PRESERVE_ALL_TAC;
                  MP_TAC (SPECL
                    [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`; `trail:int64`;
                     `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                     `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                     `dd1:int32->num`; `y:int32`; `bind1:int64->int32`; `env1:int64->int32`;
                     `ntrail1:num`; `tslot1:num->int32`; `told1:num->int32`;
                     `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x69e):int64`]
                    TCALC_X86_DEREF_COMPRESS_CORRECT) THEN
                  REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                  ANTS_TAC THENL [
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP UNIFY_NONOVERLAP_IMP_DEREF_COMPRESS) THEN
                    ASM_REWRITE_TAC[];
                    DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                      let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                      MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                    UNPACK_UNIFY_NONOVERLAP_TAC THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ESI; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX];
                      SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 32) =
                                    word_sub stackpointer (word 112)` SUBST1_TAC THENL
                      [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                      SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word 32) =
                                    word_sub stackpointer (word 112)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
                      [CONV_TAC WORD_RULE; ALL_TAC] THEN
                      ASM_REWRITE_TAC[] THEN UNIFY_PRESERVE_ALL_TAC
                    ]
                  ]
                ];
                (* Check ival drc2 < &0 *)
                ASM_CASES_TAC `ival (drc2:int64) < &0` THENL [
                  REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                  ASM_REWRITE_TAC[FST; SND] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x8b6`
                   `\s. read RSP s = word_sub stackpointer (word 72) /\
                        read RBX s = vm /\
                        read RAX s = drc2 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                        trail_mem trail ntrail2 tslot2 told2 s /\
                        seen_mem seen nnodes seen_fn s /\
                        pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                    ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_u + 0xad)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 173 = pc + 1694`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                    UNIFY_RO_FINISH_TAC;
                    call_rollback_tac `bind2:int64->int32` `env2:int64->int32` `ntrail2:num`
                                      `tslot2:num->int32` `told2:num->int32`
                                      `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                                      `fuel1:int64` `drc2:int64`
                  ];
                  (* 2nd deref_compress succeeded: drc2 = word_zx v *)
                  SUBGOAL_THEN `drc2:int64 = word_zx (v:int32)`
                    (fun h -> ASSUME_TAC h THEN ASSUME_TAC (REWRITE_RULE[h] (ASSUME `~(ival (drc2:int64) < &0)`))) THENL
                  [FIRST_ASSUM (MP_TAC o check (fun th -> is_disj (concl th) && can (find_term ((=) `drc2:int64`)) (concl th))) THEN
                   DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL [ASM_REWRITE_TAC[]; UNDISCH_TAC `~(ival (drc2:int64) < &0)` THEN ASM_REWRITE_TAC[UNIFY_ERR_NEG_CODES]]; ALL_TAC] THEN
                  (* Also both u and v are roots under (bind2, env2) *)
                  SUBGOAL_THEN `deref_next kind_fn val_fn bind2 env2 capbind capenv (u:int32) = word 0 /\
                                deref_next kind_fn val_fn bind2 env2 capbind capenv (v:int32) = word 0`
                    STRIP_ASSUME_TAC THENL
                  [CONJ_TAC THENL [
                     MATCH_MP_TAC DEREF_NEXT_0_MONO THEN
                     MAP_EVERY EXISTS_TAC [`bind1:int64->int32`; `env1:int64->int32`] THEN
                     ASM_REWRITE_TAC[] THEN EXPAND_TAC "next1" THEN MATCH_MP_TAC DEREF_NEXT_0_MONO THEN
                     MAP_EVERY EXISTS_TAC [`bind_fn:int64->int32`; `env_fn:int64->int32`] THEN
                     ASM_REWRITE_TAC[];
                     MATCH_MP_TAC DEREF_NEXT_0_MONO THEN
                     MAP_EVERY EXISTS_TAC [`bind1:int64->int32`; `env1:int64->int32`] THEN
                     ASM_REWRITE_TAC[]
                   ]; ALL_TAC] THEN
                  (* Helper to close IH at pc + 0x63f *)
                  let unify_ih_tac ps_tm b_tm e_tm nt_tm ts_tm to_tm pk_tm pg_tm extra_tac =
                    FIRST_X_ASSUM (MP_TAC o SPECL
                      [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                       `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                       `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                       `capwork:int64`; `mask:int64`; `pgen:int32`; `fuel_en:int32`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                       `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                       `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                       `sep_mark:int32`; `mark:num`; `bind0:int64->int32`; `env0:int64->int32`;
                       ps_tm; b_tm; e_tm; nt_tm; ts_tm; to_tm;
                       `seengen:int32`; `seen_fn:int32->int32`; pk_tm; pg_tm;
                       `fuel1:int64`; `stackpointer:int64`]) THEN
                    ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                    ANTS_TAC THENL [
                      extra_tac;
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                        SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                        EVERY_ASSUM (fun th ->
                          if can (find_term ((=) `trail_restores`)) (concl th)
                          then STRIP_ASSUME_TAC (REWRITE_RULE[trail_restores] th)
                          else ALL_TAC) THEN
                        EVERY_ASSUM (fun th ->
                          let c = concl th in
                          if is_forall c && type_of (fst (dest_forall c)) = `:num` &&
                             is_imp (snd (dest_forall c)) && is_binary "<" (lhand (snd (dest_forall c)))
                          then TRY (MP_TAC (SPEC `j:num` th) THEN ANTS_TAC THENL [SAFE_ARITH_TAC THEN NO_TAC; STRIP_TAC])
                          else ALL_TAC) THEN
                        ASM_REWRITE_TAC[]
                      ]
                    ] in
                  (* u = v vs u <> v *)
                  ASM_CASES_TAC `u:int32 = v` THENL [
                    REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                    ASM_REWRITE_TAC[] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x63f`
                     `\s. read RSP s = word_sub stackpointer (word 72) /\
                          read RBX s = vm /\
                          read R14 s = word (2 * LENGTH rest) /\
                          read R15 s = nodes /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                     kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                          trail_mem trail ntrail2 tslot2 told2 s /\
                          seen_mem seen nnodes seen_fn s /\
                          pair_stack_mem work rest s /\
                          pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0xad)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 173 = pc + 1694`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--5) THEN
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      UNIFY_RO_FINISH_TAC;
                      unify_ih_tac `rest:(int32#int32)list` `bind2:int64->int32` `env2:int64->int32`
                                   `ntrail2:num` `tslot2:num->int32` `told2:num->int32`
                                   `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                        (CONJ_TAC THENL [
                           FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] o
                             check (fun th -> can (find_term ((=) `unify_halts_aux`)) (concl th))) THEN
                           ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                           SAFE_ARITH_TAC
                         ])
                    ];
                    (* u <> v: check fl = flags[u] | flags[v] *)
                    ABBREV_TAC `fl:byte = word_or ((flags_fn:int32->byte) (u:int32)) (flags_fn (v:int32))` THEN
                    ASM_CASES_TAC `~(word_and (fl:byte) (word 0x10:byte) = (word 0:byte))` THENL [
                      (* FLAG_HAS_APPLY -> -7 -> ROLLBACK_ERR *)
                      REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                      ASM_REWRITE_TAC[FST; SND] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x8b6`
                       `\s. read RSP s = word_sub stackpointer (word 72) /\
                            read RBX s = vm /\
                            read RAX s = word 0xfffffffffffffff9 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                            read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                            read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                       kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                            trail_mem trail ntrail2 tslot2 told2 s /\
                            seen_mem seen nnodes seen_fn s /\
                            pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                        UNPACK_UNIFY_NONOVERLAP_TAC THEN
                        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                        INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                        INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                        ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                        ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                        SUBGOAL_THEN
                          `nonoverlapping (word_sub (stackpointer:int64) (word 144), 152) (node_u:int64, 40) /\
                           nonoverlapping (word_sub (stackpointer:int64) (word 144), 152) (node_v:int64, 40)`
                          STRIP_ASSUME_TAC THENL
                        [MAP_EVERY EXPAND_TAC ["node_u"; "node_v"] THEN
                         CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBRANGE_ELEM THEN
                         EXISTS_TAC `nnodes:num` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                        ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_u + 0xad)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 173 = pc + 1694`]; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--5) THEN
                        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (6--9) THEN
                        SUBGOAL_THEN `read RBP s9 = node_u`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RBP s9` then h else th)) THENL
                        [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (10--14) THEN
                        SUBGOAL_THEN `read RDX s14 = node_v`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s14` then h else th)) THENL
                        [EXPAND_TAC "node_v" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (15--19) THEN
                        RESOLVE_RIP_TAC[WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; VAL_EQ_0] THEN
                        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [20] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        UNIFY_PRESERVE_ALL_TAC;
                        call_rollback_tac `bind2:int64->int32` `env2:int64->int32` `ntrail2:num`
                                          `tslot2:num->int32` `told2:num->int32`
                                          `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                                          `fuel1:int64` `word 0xfffffffffffffff9:int64`
                      ];
                      SUBGOAL_THEN `word_and (fl:byte) (word 0x10:byte) = (word 0:byte)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                      ASM_CASES_TAC `word_and (fl:byte) (word 3:byte) = (word 0:byte)` THENL [
                        (* Closed distinct IDs -> 0 -> ROLLBACK_ERR *)
                        REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                        ASM_REWRITE_TAC[FST; SND] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x8b6`
                         `\s. read RSP s = word_sub stackpointer (word 72) /\
                              read RBX s = vm /\
                              read RAX s = word 0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                         kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                              trail_mem trail ntrail2 tslot2 told2 s /\
                              seen_mem seen nnodes seen_fn s /\
                              pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                          UNPACK_UNIFY_NONOVERLAP_TAC THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                          INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                          INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                          ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                          ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                          SUBGOAL_THEN
                            `nonoverlapping (word_sub (stackpointer:int64) (word 144), 152) (node_u:int64, 40) /\
                             nonoverlapping (word_sub (stackpointer:int64) (word 144), 152) (node_v:int64, 40)`
                            STRIP_ASSUME_TAC THENL
                          [MAP_EVERY EXPAND_TAC ["node_u"; "node_v"] THEN
                           CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBRANGE_ELEM THEN
                           EXISTS_TAC `nnodes:num` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                          ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_u + 0xad)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 173 = pc + 1694`]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--5) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (6--9) THEN
                          SUBGOAL_THEN `read RBP s9 = node_u`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RBP s9` then h else th)) THENL
                          [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (10--14) THEN
                          SUBGOAL_THEN `read RDX s14 = node_v`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s14` then h else th)) THENL
                          [EXPAND_TAC "node_v" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (15--19) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; VAL_WORD_0] THEN
                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (20--21) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; VAL_WORD_0] THEN
                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (22--23) THEN
                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL; WORD_ZX_0] THEN
                          UNIFY_PRESERVE_ALL_TAC;
                          call_rollback_tac `bind2:int64->int32` `env2:int64->int32` `ntrail2:num`
                                            `tslot2:num->int32` `told2:num->int32`
                                            `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                                            `fuel1:int64` `word 0:int64`
                        ];
                        (* Open pair: factor classification at pc + 0x719 *)
                        ABBREV_TAC `ku:byte = (kind_fn:int32->byte) (u:int32)` THEN
                        ABBREV_TAC `kv:byte = (kind_fn:int32->byte) (v:int32)` THEN
                        ABBREV_TAC `u_is_v:bool = (ku = (word 3:byte) \/ ku = (word 4:byte))` THEN
                        ABBREV_TAC `v_is_v:bool = (kv = (word 3:byte) \/ kv = (word 4:byte))` THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x719`
                         `\s. read RSP s = word_sub stackpointer (word 72) /\
                              read RBX s = vm /\
                              read RBP s = word_add nodes (word (40 * val u)) /\
                              read RDX s = word_add nodes (word (40 * val v)) /\
                              read RAX s = word_zx (ku:byte) /\
                              read RCX s = word_zx (kv:byte) /\
                              read R8 s = (if u_is_v then word 1 else word 0) /\
                              read R9 s = (if v_is_v then word 1 else word 0) /\
                              read R12 s = word_zx (u:int32) /\
                              read R13 s = word_zx (v:int32) /\
                              read R14 s = word (2 * LENGTH rest) /\
                              read R15 s = nodes /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word_add nodes (word (40 * val u)) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 56))) s = word_add nodes (word (40 * val v)) /\
                              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                         kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                              trail_mem trail ntrail2 tslot2 told2 s /\
                              seen_mem seen nnodes seen_fn s /\
                              pair_stack_mem work rest s /\
                              pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                        CONJ_TAC THENL [
                          (* Factor 0x69e -> 0x6ec -> 0x706 -> 0x719 *)
                          ENSURES_SEQUENCE_TAC `pc + 0x706`
                           `\s. read RSP s = word_sub stackpointer (word 72) /\
                                read RBX s = vm /\
                                read RBP s = word_add nodes (word (40 * val u)) /\
                                read RDX s = word_add nodes (word (40 * val v)) /\
                                read RAX s = word_zx (ku:byte) /\
                                read RCX s = word_zx (kv:byte) /\
                                read R8 s = (if u_is_v then word 1 else word 0) /\
                                read R12 s = word_zx (u:int32) /\
                                read R13 s = word_zx (v:int32) /\
                                read R14 s = word (2 * LENGTH rest) /\
                                read R15 s = nodes /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word_add nodes (word (40 * val u)) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 56))) s = word_add nodes (word (40 * val v)) /\
                                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                           kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                trail_mem trail ntrail2 tslot2 told2 s /\
                                seen_mem seen nnodes seen_fn s /\
                                pair_stack_mem work rest s /\
                                pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                          CONJ_TAC THENL [
                            ENSURES_SEQUENCE_TAC `pc + 0x6ec`
                             `\s. read RSP s = word_sub stackpointer (word 72) /\
                                  read RBX s = vm /\
                                  read RBP s = word_add nodes (word (40 * val u)) /\
                                  read RDX s = word_add nodes (word (40 * val v)) /\
                                  read R12 s = word_zx (u:int32) /\
                                  read R13 s = word_zx (v:int32) /\
                                  read R14 s = word (2 * LENGTH rest) /\
                                  read R15 s = nodes /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word_add nodes (word (40 * val u)) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 56))) s = word_add nodes (word (40 * val v)) /\
                                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                             kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                  trail_mem trail ntrail2 tslot2 told2 s /\
                                  seen_mem seen nnodes seen_fn s /\
                                  pair_stack_mem work rest s /\
                                  pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                              UNPACK_UNIFY_NONOVERLAP_TAC THEN
                              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                              INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                              INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                              ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                              ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                              SUBGOAL_THEN
                                `nonoverlapping (word_sub (stackpointer:int64) (word 144), 152) (node_u:int64, 40) /\
                                 nonoverlapping (word_sub (stackpointer:int64) (word 144), 152) (node_v:int64, 40)`
                                STRIP_ASSUME_TAC THENL
                              [MAP_EVERY EXPAND_TAC ["node_u"; "node_v"] THEN
                               CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBRANGE_ELEM THEN
                               EXISTS_TAC `nnodes:num` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                              ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_u + 0xad)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 173 = pc + 1694`]; ALL_TAC] THEN
                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--5) THEN
                              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (6--9) THEN
                              SUBGOAL_THEN `read RBP s9 = node_u`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RBP s9` then h else th)) THENL
                              [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                              X86_STEP_NORM_TAC TCALC_X86_UNIFY_EXEC 10 THEN
                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (11--14) THEN
                              SUBGOAL_THEN `read RDX s14 = node_v`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s14` then h else th)) THENL
                              [EXPAND_TAC "node_v" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                              X86_STEP_NORM_TAC TCALC_X86_UNIFY_EXEC 15 THEN
                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (16--19) THEN
                              RESOLVE_RIP_TAC[WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; VAL_WORD_0] THEN
                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (20--21) THEN
                              RESOLVE_RIP_TAC[WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; VAL_EQ_0] THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                              UNIFY_PRESERVE_ALL_TAC;
                              (* Classify u at pc + 0x6ec -> pc + 0x706 *)
                              let cls_u_tac steps =
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                  check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_u + 0xfb)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 251 = pc + 1772`]; ALL_TAC] THEN
                                steps THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_8_32_64; WORD_XOR_REFL; WORD_ZX_0] THEN
                                UNIFY_PRESERVE_ALL_TAC in
                              ASM_CASES_TAC `ku:byte = word 3` THENL [
                                SUBGOAL_THEN `u_is_v:bool` ASSUME_TAC THENL [UNABBREV_TAC "u_is_v" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                                ASM_REWRITE_TAC[] THEN
                                cls_u_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--5) THEN
                                           RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `3 < 256`] THEN
                                           X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [6]);
                                ASM_CASES_TAC `ku:byte = word 4` THENL [
                                  SUBGOAL_THEN `u_is_v:bool` ASSUME_TAC THENL [UNABBREV_TAC "u_is_v" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                                  ASM_REWRITE_TAC[] THEN
                                  cls_u_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--5) THEN
                                             RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `3 < 256`] THEN
                                             X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (6--7) THEN
                                             RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `4 < 256`] THEN
                                             X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [8]);
                                  SUBGOAL_THEN `~(u_is_v:bool)` ASSUME_TAC THENL [UNABBREV_TAC "u_is_v" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                                  ASM_REWRITE_TAC[] THEN
                                  cls_u_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--5) THEN
                                             RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `3 < 256`] THEN
                                             X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (6--7) THEN
                                             RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `4 < 256`])
                                ]
                              ]
                            ];
                            (* Classify v at pc + 0x706 -> pc + 0x719 *)
                            let cls_v_tac steps =
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                              ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x115)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 277 = pc + 1798`]; ALL_TAC] THEN
                              steps THEN
                              UNIFY_RO_FINISH_TAC in
                            ASM_CASES_TAC `kv:byte = word 3` THENL [
                              SUBGOAL_THEN `v_is_v:bool` ASSUME_TAC THENL [UNABBREV_TAC "v_is_v" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                              ASM_REWRITE_TAC[] THEN
                              cls_v_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
                                         RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `3 < 256`] THEN
                                         X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [4]);
                              ASM_CASES_TAC `kv:byte = word 4` THENL [
                                SUBGOAL_THEN `v_is_v:bool` ASSUME_TAC THENL [UNABBREV_TAC "v_is_v" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                                ASM_REWRITE_TAC[] THEN
                                cls_v_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
                                           RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `3 < 256`] THEN
                                           X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--5) THEN
                                           RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `4 < 256`] THEN
                                           X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [6]);
                                SUBGOAL_THEN `~(v_is_v:bool)` ASSUME_TAC THENL [UNABBREV_TAC "v_is_v" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                                ASM_REWRITE_TAC[] THEN
                                cls_v_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
                                           RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `3 < 256`] THEN
                                           X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--5) THEN
                                           RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `4 < 256`])
                              ]
                            ]
                          ];
                          (* At pc + 0x719: variable branch vs structural branch *)
                          ASM_CASES_TAC `u_is_v:bool \/ v_is_v:bool` THENL [
                            (* At least one side is VAR/LOCAL: orient (lhs, rhs), jump to .Lu_record_bind (pc + 0x751) *)
                            ABBREV_TAC `b_u:bool = if u_is_v /\ v_is_v then unify_bind_u_first ku kv ((val_fn:int32->int64) (u:int32)) (val_fn (v:int32)) else u_is_v` THEN
                            ABBREV_TAC `lhs:int32 = if b_u then u else v` THEN
                            ABBREV_TAC `rhs:int32 = if b_u then v else u` THEN
                            SUBGOAL_THEN `val (lhs:int32) < nnodes /\ val (rhs:int32) < nnodes /\
                                          (kind_fn lhs = word 3 \/ kind_fn lhs = word 4) /\
                                          deref_next kind_fn val_fn bind2 env2 capbind capenv lhs = word 0`
                              (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
                            [UNABBREV_TAC "lhs" THEN UNABBREV_TAC "rhs" THEN ASM_CASES_TAC `b_u:bool` THEN ASM_REWRITE_TAC[] THENL [
                               SUBGOAL_THEN `u_is_v:bool` MP_TAC THENL
                               [ASM_CASES_TAC `u_is_v:bool` THEN ASM_REWRITE_TAC[] THEN
                                UNABBREV_TAC "b_u" THEN
                                FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th))) THEN
                                ASM_REWRITE_TAC[];
                                UNABBREV_TAC "u_is_v" THEN ASM_REWRITE_TAC[]];
                               SUBGOAL_THEN `v_is_v:bool` MP_TAC THENL
                               [ASM_CASES_TAC `v_is_v:bool` THEN ASM_REWRITE_TAC[] THEN
                                UNABBREV_TAC "b_u" THEN
                                FIRST_X_ASSUM (MP_TAC o check (fun th -> is_neg (concl th) && is_cond (rand (concl th)))) THEN
                                ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
                                UNABBREV_TAC "v_is_v" THEN ASM_REWRITE_TAC[]]
                             ]; ALL_TAC] THEN
                            (* Sequence at pc + 0x751 (.Lu_record_bind) *)
                            ENSURES_SEQUENCE_TAC `pc + 0x751`
                             `\s. read RSP s = word_sub stackpointer (word 72) /\
                                  read RBX s = vm /\
                                  read RBP s = word_add nodes (word (40 * val (lhs:int32))) /\
                                  read RDX s = word_zx (rhs:int32) /\
                                  read R14 s = word (2 * LENGTH rest) /\
                                  read R15 s = nodes /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                             kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                  trail_mem trail ntrail2 tslot2 told2 s /\
                                  seen_mem seen nnodes seen_fn s /\
                                  pair_stack_mem work rest s /\
                                  pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                            CONJ_TAC THENL [
                              (let orient_tac steps =
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                  check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `val_fn:int32->int64`)) tm) THEN
                                INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `val_fn:int32->int64`)) tm) THEN
                                ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                                PREP_UNIFY_LOCAL_SLOTS_TAC THEN
                                ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x128)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 296 = pc + 1817`]; ALL_TAC] THEN
                                steps THEN
                                UNIFY_RO_FINISH_TAC in
                              ASM_CASES_TAC `u_is_v:bool` THENL [
                                ASM_CASES_TAC `v_is_v:bool` THENL [
                                  (* Both u and v are vars *)
                                  ASM_CASES_TAC `ku:byte = kv` THENL [
                                    ASM_CASES_TAC `val ((val_fn:int32->int64) (v:int32)) < val ((val_fn:int32->int64) (u:int32))` THENL [
                                      SUBGOAL_THEN `b_u:bool /\ lhs:int32 = u /\ rhs:int32 = v` STRIP_ASSUME_TAC THENL
                                      [UNABBREV_TAC "lhs" THEN UNABBREV_TAC "rhs" THEN UNABBREV_TAC "b_u" THEN ASM_REWRITE_TAC[unify_bind_u_first]; ALL_TAC] THEN
                                      ASM_REWRITE_TAC[] THEN
                                      orient_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--6) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_REFL; VAL_WORD_0] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--9) THEN
                                                  RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; JBE_SIMP; NOT_LE] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (10--12));
                                      SUBGOAL_THEN `~(b_u:bool) /\ lhs:int32 = v /\ rhs:int32 = u` STRIP_ASSUME_TAC THENL
                                      [UNABBREV_TAC "lhs" THEN UNABBREV_TAC "rhs" THEN UNABBREV_TAC "b_u" THEN ASM_REWRITE_TAC[unify_bind_u_first]; ALL_TAC] THEN
                                      ASM_REWRITE_TAC[] THEN
                                      orient_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--6) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_REFL; VAL_WORD_0] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--9) THEN
                                                  RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; JBE_SIMP; NOT_LE] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (10--12))
                                    ];
                                    ASM_CASES_TAC `ku:byte = word 4` THENL [
                                      SUBGOAL_THEN `b_u:bool /\ lhs:int32 = u /\ rhs:int32 = v` STRIP_ASSUME_TAC THENL
                                      [UNABBREV_TAC "lhs" THEN UNABBREV_TAC "rhs" THEN UNABBREV_TAC "b_u" THEN ASM_REWRITE_TAC[unify_bind_u_first]; ALL_TAC] THEN
                                      SUBGOAL_THEN `~(word 4:int32 = word_zx (kv:byte))` ASSUME_TAC THENL
                                      [ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[WORD_ZX_8_32_WORD; ARITH_RULE `4 < 256`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
                                      ASM_REWRITE_TAC[] THEN
                                      orient_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--6) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_EQ] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--8) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_REFL; WORD_SUB_0; VAL_WORD_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `4 < 256`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (9--11));
                                      SUBGOAL_THEN `~(b_u:bool) /\ lhs:int32 = v /\ rhs:int32 = u` STRIP_ASSUME_TAC THENL
                                      [UNABBREV_TAC "lhs" THEN UNABBREV_TAC "rhs" THEN UNABBREV_TAC "b_u" THEN ASM_REWRITE_TAC[unify_bind_u_first]; ALL_TAC] THEN
                                      ASM_REWRITE_TAC[] THEN
                                      orient_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--6) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_EQ] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--8) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `4 < 256`] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (9--11))
                                    ]
                                  ];
                                  (* u_is_v /\ ~v_is_v *)
                                  SUBGOAL_THEN `b_u:bool /\ lhs:int32 = u /\ rhs:int32 = v` STRIP_ASSUME_TAC THENL
                                  [UNABBREV_TAC "lhs" THEN UNABBREV_TAC "rhs" THEN UNABBREV_TAC "b_u" THEN ASM_REWRITE_TAC[unify_bind_u_first]; ALL_TAC] THEN
                                  ASM_REWRITE_TAC[] THEN
                                  orient_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
                                              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--7))
                                ];
                                (* ~u_is_v /\ v_is_v *)
                                SUBGOAL_THEN `v_is_v:bool` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                                SUBGOAL_THEN `~(b_u:bool) /\ lhs:int32 = v /\ rhs:int32 = u` STRIP_ASSUME_TAC THENL
                                [UNABBREV_TAC "lhs" THEN UNABBREV_TAC "rhs" THEN UNABBREV_TAC "b_u" THEN ASM_REWRITE_TAC[unify_bind_u_first]; ALL_TAC] THEN
                                ASM_REWRITE_TAC[] THEN
                                orient_tac (X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                                            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
                                            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                                            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (5--6))
                              ]);
                              (* At pc + 0x751: branch on captrail <= ntrail2 vs ntrail2 < captrail *)
                              ASM_CASES_TAC `val (captrail:int64) <= ntrail2` THENL [
                                REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                ASM_REWRITE_TAC[FST; SND] THEN
                                MP_TAC (SPECL
                                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                   `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                                   `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                                   `capwork:int64`; `mask:int64`; `pgen:int32`; `fuel_en:int32`;
                                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                                   `sep_mark:int32`; `mark:num`; `bind0:int64->int32`; `env0:int64->int32`;
                                   `bind2:int64->int32`; `env2:int64->int32`; `ntrail2:num`;
                                   `tslot2:num->int32`; `told2:num->int32`;
                                   `seengen:int32`; `seen_fn:int32->int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                                   `fuel1:int64`; `rest:(int32#int32)list`; `lhs:int32`; `rhs:int32`; `stackpointer:int64`]
                                  TCALC_X86_UNIFY_RECORD_BIND) THEN
                                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                                ANTS_TAC THENL [
                                  CONJ_TAC THENL [UNDISCH_TAC `val (captrail:int64) <= ntrail2` THEN ARITH_TAC; SAFE_ARITH_TAC];
                                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                  REPEAT CONJ_TAC THENL [
                                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                                    REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                    EVERY_ASSUM (fun th ->
                                      if can (find_term ((=) `trail_restores`)) (concl th)
                                      then STRIP_ASSUME_TAC (REWRITE_RULE[trail_restores] th)
                                      else ALL_TAC) THEN
                                    ASM_REWRITE_TAC[TRAIL_RESTORES_REFL] THEN
                                    REPEAT CONJ_TAC THEN TRY SAFE_ARITH_TAC THEN
                                    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                                    EVERY_ASSUM (fun th ->
                                      let c = concl th in
                                      if is_forall c && type_of (fst (dest_forall c)) = `:num` &&
                                         is_imp (snd (dest_forall c)) && is_binary "<" (lhand (snd (dest_forall c)))
                                      then TRY (MP_TAC (SPEC `j:num` th) THEN ANTS_TAC THENL [SAFE_ARITH_TAC THEN NO_TAC; STRIP_TAC])
                                      else ALL_TAC) THEN
                                    ASM_REWRITE_TAC[]
                                  ]
                                ];
                                (* ntrail2 < val captrail: RECORD_BIND -> pc + 0x63f -> IH *)
                                SUBGOAL_THEN `ntrail2 < val (captrail:int64)` ASSUME_TAC THENL [UNDISCH_TAC `~(val (captrail:int64) <= ntrail2)` THEN ARITH_TAC; ALL_TAC] THEN
                                SUBGOAL_THEN `(if (kind_fn:int32->byte) (lhs:int32) = word 3 then val ((val_fn:int32->int64) lhs) < val (capbind:int32)
                                               else val ((val_fn:int32->int64) lhs) < val (capenv:int32))` ASSUME_TAC THENL
                                [FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] o
                                   check (fun th -> can (find_term ((=) `unify_halts_aux`)) (concl th))) THEN
                                 ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
                                ABBREV_TAC `up = unify_apply_bind ((kind_fn:int32->byte) (lhs:int32) = word 3) ((val_fn:int32->int64) lhs) (rhs:int32)
                                                                  bind2 env2 ntrail2 tslot2 told2` THEN
                                ABBREV_TUPLE_TAC "up" ["bind3"; "env3"; "ntrail3"; "tslot3"; "told3"] THEN
                                SUBGOAL_THEN
                                  `trail_restores capbind capenv mark ntrail3 tslot3 told3 bind0 env0 bind3 env3 /\
                                   (!k:int64. val k < val capbind /\ ~(bind3 k = word 0) ==> val (bind3 k) < nnodes) /\
                                   (!k:int64. val k < val capenv /\ ~(env3 k = word 0) ==> val (env3 k) < nnodes) /\
                                   ntrail3 <= val (captrail:int64) /\
                                   (!j. j < ntrail ==> tslot3 j = trail_slot j /\ told3 j = trail_old j)`
                                  STRIP_ASSUME_TAC THENL [
                                  MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                                                 `bind2:int64->int32`; `env2:int64->int32`;
                                                 `capbind:int32`; `capenv:int32`; `lhs:int32`]
                                                DEREF_NEXT_EQ_0_VAR_ENV) THEN
                                  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                                  ASM_CASES_TAC `(kind_fn:int32->byte) (lhs:int32) = (word 3:byte)` THENL [
                                    SUBGOAL_THEN `val ((val_fn:int32->int64) (lhs:int32)) < val (capbind:int32)` ASSUME_TAC THENL
                                    [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th))) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
                                    SUBGOAL_THEN `(bind2:int64->int32) ((val_fn:int32->int64) (lhs:int32)) = word 0` ASSUME_TAC THENL
                                    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                                    SUBGOAL_THEN `(bind3:int64->int32) = (\k:int64. if k = (val_fn:int32->int64) (lhs:int32) then (rhs:int32) else bind2 k) /\
                                                  (env3:int64->int32) = env2 /\
                                                  ntrail3 = SUC ntrail2 /\
                                                  (tslot3:num->int32) = (\j:num. if j = ntrail2 then (word_zx ((val_fn:int32->int64) lhs):int32) else tslot2 j) /\
                                                  (told3:num->int32) = (\j:num. if j = ntrail2 then (word 0:int32) else told2 j)`
                                      STRIP_ASSUME_TAC THENL
                                    [MAP_EVERY UNABBREV_TAC ["bind3"; "env3"; "ntrail3"; "tslot3"; "told3"; "up"] THEN
                                     ASM_REWRITE_TAC[unify_apply_bind; FST; SND]; ALL_TAC] THEN
                                    REPEAT CONJ_TAC THENL [
                                      ASM_REWRITE_TAC[] THEN
                                      MP_TAC (SPECL [`capbind:int32`; `capenv:int32`; `mark:num`; `ntrail2:num`;
                                                     `tslot2:num->int32`; `told2:num->int32`;
                                                     `bind0:int64->int32`; `env0:int64->int32`;
                                                     `bind2:int64->int32`; `env2:int64->int32`;
                                                     `(val_fn:int32->int64) (lhs:int32)`; `rhs:int32`]
                                                    TRAIL_RESTORES_STEP_FRAME) THEN
                                      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                                      X_GEN_TAC `k:int64` THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
                                      ASM_CASES_TAC `k:int64 = (val_fn:int32->int64) (lhs:int32)` THEN ASM_SIMP_TAC[];
                                      ASM_REWRITE_TAC[];
                                      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ntrail2 < val (captrail:int64)` THEN ARITH_TAC;
                                      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
                                      SUBGOAL_THEN `~(j:num = ntrail2) /\ j < ntrail1` STRIP_ASSUME_TAC THENL
                                      [MAP_EVERY UNDISCH_TAC [`j < ntrail`; `ntrail <= ntrail1`; `ntrail1 <= ntrail2`] THEN ARITH_TAC; ASM_SIMP_TAC[]]
                                    ];
                                    SUBGOAL_THEN `(kind_fn:int32->byte) (lhs:int32) = (word 4:byte)` ASSUME_TAC THENL [UNDISCH_TAC `kind_fn (lhs:int32) = (word 3:byte) \/ kind_fn lhs = word 4` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
                                    SUBGOAL_THEN `val ((val_fn:int32->int64) (lhs:int32)) < val (capenv:int32)` ASSUME_TAC THENL
                                    [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th))) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
                                    SUBGOAL_THEN `(env2:int64->int32) ((val_fn:int32->int64) (lhs:int32)) = word 0` ASSUME_TAC THENL
                                    [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                                    SUBGOAL_THEN `(bind3:int64->int32) = bind2 /\
                                                  (env3:int64->int32) = (\k:int64. if k = (val_fn:int32->int64) (lhs:int32) then (rhs:int32) else env2 k) /\
                                                  ntrail3 = SUC ntrail2 /\
                                                  (tslot3:num->int32) = (\j:num. if j = ntrail2 then word_or (word_zx ((val_fn:int32->int64) lhs):int32) (word 0x80000000) else tslot2 j) /\
                                                  (told3:num->int32) = (\j:num. if j = ntrail2 then (word 0:int32) else told2 j)`
                                      STRIP_ASSUME_TAC THENL
                                    [MAP_EVERY UNABBREV_TAC ["bind3"; "env3"; "ntrail3"; "tslot3"; "told3"; "up"] THEN
                                     ASM_REWRITE_TAC[unify_apply_bind; FST; SND]; ALL_TAC] THEN
                                    REPEAT CONJ_TAC THENL [
                                      ASM_REWRITE_TAC[] THEN
                                      MP_TAC (SPECL [`capbind:int32`; `capenv:int32`; `mark:num`; `ntrail2:num`;
                                                     `tslot2:num->int32`; `told2:num->int32`;
                                                     `bind0:int64->int32`; `env0:int64->int32`;
                                                     `bind2:int64->int32`; `env2:int64->int32`;
                                                     `(val_fn:int32->int64) (lhs:int32)`; `rhs:int32`]
                                                    TRAIL_RESTORES_STEP_LOCAL) THEN
                                      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                                      ASM_REWRITE_TAC[];
                                      X_GEN_TAC `k:int64` THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
                                      ASM_CASES_TAC `k:int64 = (val_fn:int32->int64) (lhs:int32)` THEN ASM_SIMP_TAC[];
                                      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ntrail2 < val (captrail:int64)` THEN ARITH_TAC;
                                      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
                                      SUBGOAL_THEN `~(j:num = ntrail2) /\ j < ntrail1` STRIP_ASSUME_TAC THENL
                                      [MAP_EVERY UNDISCH_TAC [`j < ntrail`; `ntrail <= ntrail1`; `ntrail1 <= ntrail2`] THEN ARITH_TAC; ASM_SIMP_TAC[]]
                                    ]
                                  ];
                                  ALL_TAC
                                ] THEN
                                REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                ASM_REWRITE_TAC[] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x63f`
                                 `\s. read RSP s = word_sub stackpointer (word 72) /\
                                      read RBX s = vm /\
                                      read R14 s = word (2 * LENGTH rest) /\
                                      read R15 s = nodes /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                      read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                      read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail3 /\
                                      read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                      read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                      read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                 kind_fn flags_fn nargs_fn args_fn val_fn bind3 env3 argv_fn s /\
                                      trail_mem trail ntrail3 tslot3 told3 s /\
                                      seen_mem seen nnodes seen_fn s /\
                                      pair_stack_mem work rest s /\
                                      pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                                CONJ_TAC THENL [
                                  MP_TAC (SPECL
                                    [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                     `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                                     `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                                     `capwork:int64`; `mask:int64`; `pgen:int32`; `fuel_en:int32`;
                                     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                                     `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                                     `sep_mark:int32`; `mark:num`; `bind0:int64->int32`; `env0:int64->int32`;
                                     `bind2:int64->int32`; `env2:int64->int32`; `ntrail2:num`;
                                     `tslot2:num->int32`; `told2:num->int32`;
                                     `seengen:int32`; `seen_fn:int32->int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                                     `fuel1:int64`; `rest:(int32#int32)list`; `lhs:int32`; `rhs:int32`; `stackpointer:int64`]
                                    TCALC_X86_UNIFY_RECORD_BIND) THEN
                                  ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                                  ANTS_TAC THENL [
                                    SAFE_ARITH_TAC;
                                    DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                                      let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                                      MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                                    UNPACK_UNIFY_NONOVERLAP_TAC THEN
                                    REPEAT CONJ_TAC THENL [
                                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                                      REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                      ASM_REWRITE_TAC[] THEN UNIFY_PRESERVE_ALL_TAC
                                    ]
                                  ];
                                  unify_ih_tac `rest:(int32#int32)list` `bind3:int64->int32` `env3:int64->int32`
                                               `ntrail3:num` `tslot3:num->int32` `told3:num->int32`
                                               `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                                    (CONJ_TAC THENL [
                                       FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] o
                                         check (fun th -> can (find_term ((=) `unify_halts_aux`)) (concl th))) THEN
                                       ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                                       SAFE_ARITH_TAC
                                     ])
                                ]
                              ]
                            ];
                            (* Neither u nor v is a var: jump to .Lu_struct (pc + 0x7b8) *)
                            SUBGOAL_THEN `~(u_is_v:bool) /\ ~(v_is_v:bool)` STRIP_ASSUME_TAC THENL [UNDISCH_TAC `~(u_is_v:bool \/ v_is_v:bool)` THEN SIMP_TAC[DE_MORGAN_THM]; ALL_TAC] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x7b8`
                             `\s. read RSP s = word_sub stackpointer (word 72) /\
                                  read RBX s = vm /\
                                  read R12 s = word_zx (u:int32) /\
                                  read R13 s = word_zx (v:int32) /\
                                  read R14 s = word (2 * LENGTH rest) /\
                                  read R15 s = nodes /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word_add nodes (word (40 * val u)) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 56))) s = word_add nodes (word (40 * val v)) /\
                                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                             kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                  trail_mem trail ntrail2 tslot2 told2 s /\
                                  seen_mem seen nnodes seen_fn s /\
                                  pair_stack_mem work rest s /\
                                  pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                              ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x128)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 296 = pc + 1817`]; ALL_TAC] THEN
                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (3--4) THEN
                              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                              UNIFY_RO_FINISH_TAC;
                              (* Structural check at pc + 0x7b8 *)
                              let struct_fail_0_pre =
                                `\s. read RSP s = word_sub stackpointer (word 72) /\
                                     read RBX s = vm /\
                                     read RAX s = word 0 /\
                                     read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                     read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                     read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                     read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                     read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                     read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                     read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                     read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                     read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                     read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                     read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                     read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                     vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                     trail_mem trail ntrail2 tslot2 told2 s /\
                                     seen_mem seen nnodes seen_fn s /\
                                     pairs_mem pairs mask pkey_fn pgen_fn s` in
                              ASM_CASES_TAC `~(ku:byte = kv)` THENL [
                                REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                ASM_REWRITE_TAC[FST; SND] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x8b6` struct_fail_0_pre THEN
                                CONJ_TAC THENL [
                                  ENSURES_INIT_TAC "s0" THEN
                                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                    check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                  INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                  INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                  PREP_UNIFY_LOCAL_SLOTS_TAC THEN
                                  ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x1c7)`
                                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 455 = pc + 1976`]; ALL_TAC] THEN
                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--6) THEN
                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_EQ] THEN
                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--8) THEN
                                  UNIFY_RO_FINISH_TAC;
                                  call_rollback_tac `bind2:int64->int32` `env2:int64->int32` `ntrail2:num`
                                                    `tslot2:num->int32` `told2:num->int32`
                                                    `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                                                    `fuel1:int64` `word 0:int64`
                                ];
                                POP_ASSUM (ASSUME_TAC o SYM o REWRITE_RULE[]) THEN
                                ASM_CASES_TAC `~(ku:byte = word 0) /\ ~(ku:byte = word 8)` THENL [
                                  REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                  ASM_REWRITE_TAC[FST; SND] THEN
                                  ENSURES_SEQUENCE_TAC `pc + 0x8b6` struct_fail_0_pre THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN
                                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                    INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                    INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                    PREP_UNIFY_LOCAL_SLOTS_TAC THEN
                                    ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x1c7)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 455 = pc + 1976`]; ALL_TAC] THEN
                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--6) THEN
                                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_REFL; VAL_WORD_0] THEN
                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--8) THEN
                                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `0 < 256`] THEN
                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (9--10) THEN
                                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `8 < 256`] THEN
                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (11--12) THEN
                                    UNIFY_RO_FINISH_TAC;
                                    call_rollback_tac `bind2:int64->int32` `env2:int64->int32` `ntrail2:num`
                                                      `tslot2:num->int32` `told2:num->int32`
                                                      `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                                                      `fuel1:int64` `word 0:int64`
                                  ];
                                  (* Compound: factor arrival at pc + 0x7df (sym/nargs check) *)
                                  ENSURES_SEQUENCE_TAC `pc + 0x7df`
                                   `\s. read RSP s = word_sub stackpointer (word 72) /\
                                        read RBX s = vm /\
                                        read RBP s = word_add nodes (word (40 * val u)) /\
                                        read RDX s = word_add nodes (word (40 * val v)) /\
                                        read R12 s = word_zx (u:int32) /\
                                        read R13 s = word_zx (v:int32) /\
                                        read R14 s = word (2 * LENGTH rest) /\
                                        read R15 s = nodes /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word_add nodes (word (40 * val u)) /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 56))) s = word_add nodes (word (40 * val v)) /\
                                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                        read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                        read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                   kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                        trail_mem trail ntrail2 tslot2 told2 s /\
                                        seen_mem seen nnodes seen_fn s /\
                                        pair_stack_mem work rest s /\
                                        pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                                  CONJ_TAC THENL [
                                    ASM_CASES_TAC `ku:byte = word 0` THENL [
                                      ENSURES_INIT_TAC "s0" THEN
                                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                      INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                      INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                      PREP_UNIFY_LOCAL_SLOTS_TAC THEN
                                      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x1c7)`
                                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 455 = pc + 1976`]; ALL_TAC] THEN
                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--6) THEN
                                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_REFL; VAL_WORD_0] THEN
                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--8) THEN
                                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `0 < 256`] THEN
                                      UNIFY_RO_FINISH_TAC;
                                      SUBGOAL_THEN `ku:byte = word 8` ASSUME_TAC THENL [UNDISCH_TAC `~(~(ku:byte = word 0) /\ ~(ku:byte = word 8))` THEN ASM_SIMP_TAC[DE_MORGAN_THM]; ALL_TAC] THEN
                                      ENSURES_INIT_TAC "s0" THEN
                                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                      INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                      INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `kind_fn:int32->byte`)) tm) THEN
                                      PREP_UNIFY_LOCAL_SLOTS_TAC THEN
                                      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x1c7)`
                                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 455 = pc + 1976`]; ALL_TAC] THEN
                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--6) THEN
                                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_REFL; VAL_WORD_0] THEN
                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--8) THEN
                                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `0 < 256`] THEN
                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (9--10) THEN
                                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `8 < 256`] THEN
                                      UNIFY_RO_FINISH_TAC
                                    ];
                                    (* At pc + 0x7df: check val_fn u = val_fn v and nargs_fn u = nargs_fn v *)
                                    SUBGOAL_THEN `ku:byte = word 0 \/ ku:byte = word 8` ASSUME_TAC THENL [UNDISCH_TAC `~(~(ku:byte = word 0) /\ ~(ku:byte = word 8))` THEN SIMP_TAC[DE_MORGAN_THM]; ALL_TAC] THEN
                                    ASM_CASES_TAC `~((val_fn:int32->int64) u = val_fn v)` THENL [
                                      REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                      ASM_REWRITE_TAC[FST; SND] THEN
                                      ENSURES_SEQUENCE_TAC `pc + 0x8b6` struct_fail_0_pre THEN
                                      CONJ_TAC THENL [
                                        ENSURES_INIT_TAC "s0" THEN
                                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                        INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `val_fn:int32->int64`)) tm) THEN
                                        INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `val_fn:int32->int64`)) tm) THEN
                                        ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                        ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                                        ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                        SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x1ee)`
                                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 494 = pc + 2015`]; ALL_TAC] THEN
                                        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
                                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--5) THEN
                                        UNIFY_RO_FINISH_TAC;
                                        call_rollback_tac `bind2:int64->int32` `env2:int64->int32` `ntrail2:num`
                                                          `tslot2:num->int32` `told2:num->int32`
                                                          `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                                                          `fuel1:int64` `word 0:int64`
                                      ];
                                      POP_ASSUM (ASSUME_TAC o SYM o REWRITE_RULE[]) THEN
                                      ASM_CASES_TAC `~((nargs_fn:int32->int32) u = nargs_fn v)` THENL [
                                        REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                        ASM_REWRITE_TAC[FST; SND] THEN
                                        ENSURES_SEQUENCE_TAC `pc + 0x8b6` struct_fail_0_pre THEN
                                        CONJ_TAC THENL [
                                          ENSURES_INIT_TAC "s0" THEN
                                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                          INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                          INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                          ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                          ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                                          ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                          SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x1ee)`
                                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 494 = pc + 2015`]; ALL_TAC] THEN
                                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
                                          RESOLVE_RIP_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
                                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--6) THEN
                                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--8) THEN
                                          UNIFY_RO_FINISH_TAC;
                                          call_rollback_tac `bind2:int64->int32` `env2:int64->int32` `ntrail2:num`
                                                            `tslot2:num->int32` `told2:num->int32`
                                                            `pkey_fn:int64->int64` `pgen_fn:int64->int32`
                                                            `fuel1:int64` `word 0:int64`
                                        ];
                                        (* Head+arity match -> CALL .Lpairs_add (pc + 0xb1) -> pc + 0x807 *)
                                        POP_ASSUM (ASSUME_TAC o SYM o REWRITE_RULE[]) THEN
                                        ABBREV_TAC `pa = pairs_add_spec mask pkey_fn pgen_fn pgen u v` THEN
                                        ABBREV_TUPLE_TAC "pa" ["pa_rc"; "pkey1"; "pgen1"] THEN
                                        ENSURES_SEQUENCE_TAC `pc + 0x807`
                                         `\s. read RSP s = word_sub stackpointer (word 72) /\
                                              read RBX s = vm /\
                                              read RAX s = pa_rc /\
                                              read R14 s = word (2 * LENGTH rest) /\
                                              read R15 s = nodes /\
                                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word_add nodes (word (40 * val (u:int32))) /\
                                              read (memory :> bytes64 (word_sub stackpointer (word 56))) s = word_add nodes (word (40 * val (v:int32))) /\
                                              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                              read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                              read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                         kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                              trail_mem trail ntrail2 tslot2 told2 s /\
                                              seen_mem seen nnodes seen_fn s /\
                                              pair_stack_mem work rest s /\
                                              pairs_mem pairs mask pkey1 pgen1 s` THEN
                                        CONJ_TAC THENL [
                                          ENSURES_SEQUENCE_TAC `pc + 0xb1`
                                           `\s. read RSP s = word_sub stackpointer (word 80) /\
                                                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x807) /\
                                                read RDI s = vm /\
                                                read ESI s = u /\
                                                read EDX s = v /\
                                                read RBX s = vm /\
                                                read R14 s = word (2 * LENGTH rest) /\
                                                read R15 s = nodes /\
                                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word_add nodes (word (40 * val u)) /\
                                                read (memory :> bytes64 (word_sub stackpointer (word 56))) s = word_add nodes (word (40 * val v)) /\
                                                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                                read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                                read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                           kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                                trail_mem trail ntrail2 tslot2 told2 s /\
                                                seen_mem seen nnodes seen_fn s /\
                                                pair_stack_mem work rest s /\
                                                pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                                          CONJ_TAC THENL [
                                            ENSURES_INIT_TAC "s0" THEN
                                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                            UNPACK_UNIFY_NONOVERLAP_TAC THEN
                                            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                              check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                            INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                            INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                            ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                            ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                                            ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                            SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x1ee)`
                                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 494 = pc + 2015`]; ALL_TAC] THEN
                                            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--3) THEN
                                            RESOLVE_RIP_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
                                            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--6) THEN
                                            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_REFL; VAL_WORD_0] THEN
                                            X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (7--9) THEN
                                            X86_STEP_NORM_TAC TCALC_X86_UNIFY_EXEC 10 THEN
                                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_XOR_REFL; WORD_ZX_0] THEN
                                            UNIFY_PRESERVE_ALL_TAC;
                                            MP_TAC (SPECL
                                              [`pc + 0xb1`; `vm:int64`; `pairs:int64`; `mask:int64`;
                                               `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `pgen:int32`; `u:int32`; `v:int32`;
                                               `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x807):int64`]
                                              TCALC_X86_PAIRS_ADD_CORRECT) THEN
                                            REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                                            ANTS_TAC THENL [
                                              UNPACK_UNIFY_NONOVERLAP_TAC THEN
                                              REPEAT CONJ_TAC THEN TRY SAFE_ARITH_TAC THEN NONOVERLAPPING_TAC;
                                              DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                                                let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                                                MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                                              UNPACK_UNIFY_NONOVERLAP_TAC THEN
                                              REPEAT CONJ_TAC THENL [
                                                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                                FIRST_ASSUM (ACCEPT_TAC o MATCH_MP BYTES_LOADED_CORE_PAIRS_ADD);
                                                REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                                ASM_REWRITE_TAC[] THEN UNIFY_PRESERVE_ALL_TAC
                                              ]
                                            ]
                                          ];
                                          (* At pc + 0x807: check pa_rc < 0, pa_rc = 0, nargs = 0, capwork, push children *)
                                          ASM_CASES_TAC `ival (pa_rc:int64) < &0` THENL [
                                            REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                            ASM_REWRITE_TAC[FST; SND] THEN
                                            ENSURES_SEQUENCE_TAC `pc + 0x8b6`
                                             `\s. read RSP s = word_sub stackpointer (word 72) /\
                                                  read RBX s = vm /\
                                                  read RAX s = pa_rc /\
                                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                                  read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                                  read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                                  read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                             kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                                  trail_mem trail ntrail2 tslot2 told2 s /\
                                                  seen_mem seen nnodes seen_fn s /\
                                                  pairs_mem pairs mask pkey1 pgen1 s` THEN
                                            CONJ_TAC THENL [
                                              ENSURES_INIT_TAC "s0" THEN
                                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                              ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                              SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x216)`
                                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 534 = pc + 2055`]; ALL_TAC] THEN
                                              X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                                              UNIFY_RO_FINISH_TAC;
                                              call_rollback_tac `bind2:int64->int32` `env2:int64->int32` `ntrail2:num`
                                                                `tslot2:num->int32` `told2:num->int32`
                                                                `pkey1:int64->int64` `pgen1:int64->int32`
                                                                `fuel1:int64` `pa_rc:int64`
                                            ];
                                            ASM_CASES_TAC `pa_rc:int64 = word 0` THENL [
                                              ASSUME_TAC IVAL_WORD_0_NOT_LT_0 THEN
                                              REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                              ASM_REWRITE_TAC[] THEN
                                              ENSURES_SEQUENCE_TAC `pc + 0x63f`
                                               `\s. read RSP s = word_sub stackpointer (word 72) /\
                                                    read RBX s = vm /\
                                                    read R14 s = word (2 * LENGTH rest) /\
                                                    read R15 s = nodes /\
                                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                                    read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                                    read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                               kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                                    trail_mem trail ntrail2 tslot2 told2 s /\
                                                    seen_mem seen nnodes seen_fn s /\
                                                    pair_stack_mem work rest s /\
                                                    pairs_mem pairs mask pkey1 pgen1 s` THEN
                                              CONJ_TAC THENL [
                                                ENSURES_INIT_TAC "s0" THEN
                                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                                ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                                SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x216)`
                                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 534 = pc + 2055`]; ALL_TAC] THEN
                                                X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                                                X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [3] THEN
                                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                                                UNIFY_RO_FINISH_TAC;
                                                unify_ih_tac `rest:(int32#int32)list` `bind2:int64->int32` `env2:int64->int32`
                                                             `ntrail2:num` `tslot2:num->int32` `told2:num->int32`
                                                             `pkey1:int64->int64` `pgen1:int64->int32`
                                                  (CONJ_TAC THENL [
                                                     FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] o
                                                       check (fun th -> can (find_term ((=) `unify_halts_aux`)) (concl th))) THEN
                                                     ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                                                     SAFE_ARITH_TAC
                                                   ])
                                              ];
                                              ASM_CASES_TAC `(nargs_fn:int32->int32) u = word 0` THENL [
                                                REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                                ASM_REWRITE_TAC[] THEN
                                                ENSURES_SEQUENCE_TAC `pc + 0x63f`
                                                 `\s. read RSP s = word_sub stackpointer (word 72) /\
                                                      read RBX s = vm /\
                                                      read R14 s = word (2 * LENGTH rest) /\
                                                      read R15 s = nodes /\
                                                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                                      read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                                      read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                                      read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                                      read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                                      read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                                      read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                                 kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                                      trail_mem trail ntrail2 tslot2 told2 s /\
                                                      seen_mem seen nnodes seen_fn s /\
                                                      pair_stack_mem work rest s /\
                                                      pairs_mem pairs mask pkey1 pgen1 s` THEN
                                                CONJ_TAC THENL [
                                                  ENSURES_INIT_TAC "s0" THEN
                                                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                                    check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                                  INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                                  ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                                  PREP_UNIFY_LOCAL_SLOTS_TAC THEN
                                                  ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                                  SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x216)`
                                                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 534 = pc + 2055`]; ALL_TAC] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [3] THEN
                                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                                  X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--8) THEN
                                                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                                                  UNIFY_RO_FINISH_TAC;
                                                  unify_ih_tac `rest:(int32#int32)list` `bind2:int64->int32` `env2:int64->int32`
                                                               `ntrail2:num` `tslot2:num->int32` `told2:num->int32`
                                                               `pkey1:int64->int64` `pgen1:int64->int32`
                                                    (CONJ_TAC THENL [
                                                       FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] o
                                                         check (fun th -> can (find_term ((=) `unify_halts_aux`)) (concl th))) THEN
                                                       ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                                                       SAFE_ARITH_TAC
                                                     ])
                                                ];
                                                (* nargs > 0: check capwork < 2 * LENGTH rest + 2 * val (nargs_fn u) *)
                                                SUBGOAL_THEN `1 <= val ((nargs_fn:int32->int32) u) /\
                                                              2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) u) < 2 EXP 64`
                                                  STRIP_ASSUME_TAC THENL
                                                [MP_TAC (ISPEC `(nargs_fn:int32->int32) (u:int32)` VAL_BOUND) THEN
                                                 REWRITE_TAC[DIMINDEX_32] THEN
                                                 SUBGOAL_THEN `~(val ((nargs_fn:int32->int32) u) = 0)` ASSUME_TAC THENL
                                                 [ASM_REWRITE_TAC[VAL_EQ_0]; SAFE_ARITH_TAC]; ALL_TAC] THEN
                                                ASM_CASES_TAC `val (capwork:int64) < 2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) u)` THENL [
                                                  REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                                  ASM_REWRITE_TAC[FST; SND] THEN
                                                  ENSURES_SEQUENCE_TAC `pc + 0x8b6`
                                                   `\s. read RSP s = word_sub stackpointer (word 72) /\
                                                        read RBX s = vm /\
                                                        read RAX s = word 0xfffffffffffffffd /\
                                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                                        read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                                        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                                        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                                   kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                                        trail_mem trail ntrail2 tslot2 told2 s /\
                                                        seen_mem seen nnodes seen_fn s /\
                                                        pairs_mem pairs mask pkey1 pgen1 s` THEN
                                                  CONJ_TAC THENL [
                                                    ENSURES_INIT_TAC "s0" THEN
                                                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                                    INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                                    ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                                    PREP_UNIFY_LOCAL_SLOTS_TAC THEN
                                                    ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                                    SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x216)`
                                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 534 = pc + 2055`]; ALL_TAC] THEN
                                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [3] THEN
                                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--8) THEN
                                                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [9] THEN
                                                    SUBGOAL_THEN `read RAX s9 = word (2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (u:int32)))`
                                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s9` then h else th)) THENL
                                                    [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64; WORD_ZX_32_64_EQ_WORD; GSYM WORD_MUL; GSYM WORD_ADD] THEN TRY (REWRITE_TAC[WORD_ADD; WORD_MUL] THEN CONV_TAC WORD_RULE); ALL_TAC] THEN
                                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (10--11) THEN
                                                    SUBGOAL_THEN `val (word (2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (u:int32))):int64) =
                                                                  2 * LENGTH rest + 2 * val ((nargs_fn:int32->int32) u)` ASSUME_TAC THENL
                                                    [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                                    RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; JBE_SIMP; NOT_LE] THEN
                                                    X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (12--13) THEN
                                                    UNIFY_RO_FINISH_TAC;
                                                    call_rollback_tac `bind2:int64->int32` `env2:int64->int32` `ntrail2:num`
                                                                      `tslot2:num->int32` `told2:num->int32`
                                                                      `pkey1:int64->int64` `pgen1:int64->int32`
                                                                      `fuel1:int64` `word 0xfffffffffffffffd:int64`
                                                  ];
                                                  (* Push children via TCALC_X86_UNIFY_PUSH_CHILDREN -> pc + 0x63f -> IH *)
                                                  ABBREV_TAC `ps':(int32#int32)list = push_pair_children_rec argv_fn (args_fn u) (args_fn v) 0 (val ((nargs_fn:int32->int32) u)) rest` THEN
                                                  REWRITE_TAC[unify_loop_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] THEN
                                                  ASM_REWRITE_TAC[] THEN
                                                  ENSURES_SEQUENCE_TAC `pc + 0x63f`
                                                   `\s. read RSP s = word_sub stackpointer (word 72) /\
                                                        read RBX s = vm /\
                                                        read R14 s = word (2 * LENGTH ps') /\
                                                        read R15 s = nodes /\
                                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                                        read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                                        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                                        read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                                        read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                                        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                                   kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                                        trail_mem trail ntrail2 tslot2 told2 s /\
                                                        seen_mem seen nnodes seen_fn s /\
                                                        pair_stack_mem work ps' s /\
                                                        pairs_mem pairs mask pkey1 pgen1 s` THEN
                                                  CONJ_TAC THENL [
                                                    ENSURES_SEQUENCE_TAC `pc + 0x84c`
                                                     `\s. read RSP s = word_sub stackpointer (word 72) /\
                                                          read RBX s = vm /\
                                                          read R14 s = word (2 * LENGTH rest) /\
                                                          read R15 s = nodes /\
                                                          read R8 s = word_zx ((nargs_fn:int32->int32) u) /\
                                                          read R9 s = word_zx ((args_fn:int32->int32) u) /\
                                                          read R10 s = word_zx ((args_fn:int32->int32) v) /\
                                                          read RCX s = argv /\
                                                          read R11 s = work /\
                                                          read RSI s = word 0 /\
                                                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word mark /\
                                                          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                                          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                                          read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail2 /\
                                                          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                                          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                                                          read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                                          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                                                          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                                     kind_fn flags_fn nargs_fn args_fn val_fn bind2 env2 argv_fn s /\
                                                          trail_mem trail ntrail2 tslot2 told2 s /\
                                                          seen_mem seen nnodes seen_fn s /\
                                                          pair_stack_mem work rest s /\
                                                          pairs_mem pairs mask pkey1 pgen1 s` THEN
                                                    CONJ_TAC THENL [
                                                      ENSURES_INIT_TAC "s0" THEN
                                                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
                                                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                                      INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                                      INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                                      ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                                      ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                                                      PREP_UNIFY_LOCAL_SLOTS_TAC THEN
                                                      ABBREV_TAC `pc_u = pc + 0x5f1` THEN
                                                      SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x216)`
                                                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 534 = pc + 2055`]; ALL_TAC] THEN
                                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (1--2) THEN
                                                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [3] THEN
                                                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (4--8) THEN
                                                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC [9] THEN
                                                      SUBGOAL_THEN `read RAX s9 = word (2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (u:int32)))`
                                                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s9` then h else th)) THENL
                                                      [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64; WORD_ZX_32_64_EQ_WORD; GSYM WORD_MUL; GSYM WORD_ADD] THEN TRY (REWRITE_TAC[WORD_ADD; WORD_MUL] THEN CONV_TAC WORD_RULE); ALL_TAC] THEN
                                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (10--11) THEN
                                                      SUBGOAL_THEN `val (word (2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (u:int32))):int64) =
                                                                    2 * LENGTH rest + 2 * val ((nargs_fn:int32->int32) u)` ASSUME_TAC THENL
                                                      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                                      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; JBE_SIMP; NOT_LE] THEN
                                                      X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (12--16) THEN
                                                      UNIFY_RO_FINISH_TAC;
                                                      MP_TAC (SPECL
                                                        [`val ((nargs_fn:int32->int32) (u:int32))`; `pc + 0x5f1`; `argv:int64`;
                                                         `work:int64`; `argv_fn:int32->int32`; `nargv:num`;
                                                         `capwork:int64`; `(args_fn:int32->int32) (u:int32)`; `(args_fn:int32->int32) (v:int32)`;
                                                         `(nargs_fn:int32->int32) (u:int32)`; `0`; `rest:(int32#int32)list`]
                                                        TCALC_X86_UNIFY_PUSH_CHILDREN) THEN
                                                      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES] THEN
                                                      ANTS_TAC THENL [
                                                        UNPACK_UNIFY_NONOVERLAP_TAC THEN
                                                        FIRST_ASSUM (fun th ->
                                                          if can (find_term ((=) `vm_dag_wf`)) (concl th) &&
                                                             can (find_term ((=) `bind_fn:int64->int32`)) (concl th) then
                                                            let wf = CONV_RULE (DEPTH_CONV BETA_CONV) (REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th) in
                                                            MP_TAC (SPEC `u:int32` wf) THEN MP_TAC (SPEC `v:int32` wf)
                                                          else fail()) THEN
                                                        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
                                                        REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                                        TRY SAFE_ARITH_TAC THEN NONOVERLAPPING_TAC;
                                                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                                        UNPACK_UNIFY_NONOVERLAP_TAC THEN
                                                        REPEAT CONJ_TAC THENL [
                                                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                                          REPEAT CONJ_TAC THENL [
                                                            FIRST_ASSUM (ACCEPT_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY);
                                                            REWRITE_TAC[ARITH_RULE `(pc + 1521) + 603 = pc + 2124`];
                                                            FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem] o
                                                              check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[]
                                                          ];
                                                          REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                                          ASM_REWRITE_TAC[] THEN
                                                          REPEAT CONJ_TAC THEN
                                                          TRY (REWRITE_TAC[ARITH_RULE `(pc + 1521) + 78 = pc + 1599`] THEN NO_TAC) THEN
                                                          TRY (EXPAND_TAC "ps'" THEN REWRITE_TAC[LENGTH_PUSH_PAIR_CHILDREN_REC] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                                          TRY (UNABBREV_TAC "ps'" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                                          UNIFY_PRESERVE_ALL_TAC
                                                        ]
                                                      ]
                                                    ];
                                                    unify_ih_tac `ps':(int32#int32)list` `bind2:int64->int32` `env2:int64->int32`
                                                                 `ntrail2:num` `tslot2:num->int32` `told2:num->int32`
                                                                 `pkey1:int64->int64` `pgen1:int64->int32`
                                                      (REPEAT CONJ_TAC THENL [
                                                         FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL; FST; SND] o
                                                           check (fun th -> can (find_term ((=) `unify_halts_aux`)) (concl th))) THEN
                                                         ASM_REWRITE_TAC[] THEN SIMP_TAC[];
                                                         EXPAND_TAC "ps'" THEN MATCH_MP_TAC ALL_PUSH_PAIR_CHILDREN_REC THEN
                                                         ASM_REWRITE_TAC[ADD_CLAUSES] THEN BETA_TAC THEN
                                                         X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[FST; SND] THEN
                                                         FIRST_ASSUM (fun th ->
                                                           if can (find_term ((=) `vm_dag_wf`)) (concl th) &&
                                                              can (find_term ((=) `bind_fn:int64->int32`)) (concl th) then
                                                             let wf = CONV_RULE (DEPTH_CONV BETA_CONV) (REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th) in
                                                             MP_TAC (SPEC `u:int32` wf) THEN MP_TAC (SPEC `v:int32` wf)
                                                           else fail()) THEN
                                                         ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
                                                         EXPAND_TAC "ps'" THEN REWRITE_TAC[LENGTH_PUSH_PAIR_CHILDREN_REC] THEN SAFE_ARITH_TAC
                                                       ])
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

(* Main theorem: tcalc_x86_unify at core offset 0x5f1 (742B). *)
let TCALC_X86_UNIFY_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs
    nnodes nargv capbind capenv captrail capwork mask
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    deref_d acyc_d fuel_en sep_mark usteps a b
    bind_fn env_fn ntrail trail_slot trail_old
    seengen seen_fn pairgen pkey_fn pgen_fn fuel
    stackpointer returnaddress.
     unify_halts kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                 usteps a b bind_fn env_fn ntrail trail_slot trail_old
                 seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     val (a:int32) < nnodes /\ val (b:int32) < nnodes /\
     val (sep_mark:int32) <= ntrail /\
     ntrail <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     unify_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                      nnodes nargv capbind capenv captrail capwork mask stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x5f1) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = vm /\
               read ESI s = a /\
               read EDX s = b /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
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
               trail_mem trail ntrail trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s)
          (\s. let res = unify_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                    capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                                    usteps a b bind_fn env_fn ntrail trail_slot trail_old
                                    seengen seen_fn pairgen pkey_fn pgen_fn fuel in
               let rc = FST res in
               let bind' = FST (SND res) in
               let env' = FST (SND (SND res)) in
               let ntrail' = FST (SND (SND (SND res))) in
               let tslot' = FST (SND (SND (SND (SND res)))) in
               let told' = FST (SND (SND (SND (SND (SND res))))) in
               let seengen' = FST (SND (SND (SND (SND (SND (SND res)))))) in
               let seen' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
               let pairgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
               let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
               let pgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
               let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RAX s = rc /\
               trail_restores capbind capenv ntrail ntrail' tslot' told' bind_fn env_fn bind' env' /\
               (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
               (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
               ntrail' <= val captrail /\
               (!j. j < ntrail ==> tslot' j = trail_slot j /\ told' j = trail_old j) /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail' /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen' /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind' env' argv_fn s /\
               trail_mem trail ntrail' tslot' told' s /\
               seen_mem seen nnodes seen' s /\
               pairs_mem pairs mask pkey' pgen' s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 144), 144);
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
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; unify_spec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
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
  ABBREV_TAC `pgen':int32 = word_add pairgen (word 1)` THEN
  let epilogue_tac =
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
    ABBREV_TAC `pc_u = pc + 0x5f1` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_u + 0x2d7)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_u" THEN REWRITE_TAC[ARITH_RULE `(pc + 1521) + 727 = pc + 2248`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_UNIFY_EXEC (1--8) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; PAIR]) THEN
    UNIFY_RO_FINISH_TAC in
  ASM_CASES_TAC `pgen':int32 = word 0` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x8c8`
     `\s. read RSP s = word_sub stackpointer (word 72) /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RAX s = word 0xfffffffffffffffb /\
          read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          trail_mem trail ntrail trail_slot trail_old s /\
          seen_mem seen nnodes seen_fn s /\
          pairs_mem pairs mask pkey_fn pgen_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x8b6`
       `\s. read RSP s = word_sub stackpointer (word 72) /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word ntrail /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RBX s = vm /\
            read RAX s = word 0xfffffffffffffffb /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
            read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
            trail_mem trail ntrail trail_slot trail_old s /\
            seen_mem seen nnodes seen_fn s /\
            pairs_mem pairs mask pkey_fn pgen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
        UNPACK_UNIFY_NONOVERLAP_TAC THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_u = pc + 0x5f1` THEN
        SUBGOAL_THEN `read RIP s0 = word pc_u`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_u" THEN REFL_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_UNIFY_EXEC (1--7) THEN
        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (8--14) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_0] THEN
        X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (15--16) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        UNIFY_PRESERVE_ALL_TAC;
        MP_TAC (SPECL
          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
           `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
           `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `sep_mark:int32`; `ntrail:num`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
           `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:num`;
           `trail_slot:num->int32`; `trail_old:num->int32`;
           `seengen:int32`; `seen_fn:int32->int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
           `fuel:int64`; `word 0xfffffffffffffffb:int64`; `stackpointer:int64`]
          TCALC_X86_UNIFY_ROLLBACK_ERR) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; TRAIL_RESTORES_REFL; LE_REFL] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        UNPACK_UNIFY_NONOVERLAP_TAC THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          ASM_REWRITE_TAC[] THEN UNIFY_PRESERVE_ALL_TAC
        ]
      ];
      epilogue_tac THEN ASM_REWRITE_TAC[TRAIL_RESTORES_REFL]
    ];
    ASM_CASES_TAC `val (capwork:int64) < 2` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x8c8`
       `\s. read RSP s = word_sub stackpointer (word 72) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RAX s = word 0xfffffffffffffffd /\
            read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pgen' /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
            trail_mem trail ntrail trail_slot trail_old s /\
            seen_mem seen nnodes seen_fn s /\
            pairs_mem pairs mask pkey_fn pgen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x8b6`
         `\s. read RSP s = word_sub stackpointer (word 72) /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word ntrail /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RBX s = vm /\
              read RAX s = word 0xfffffffffffffffd /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pgen' /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail ntrail trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s /\
              pairs_mem pairs mask pkey_fn pgen_fn s` THEN
        CONJ_TAC THENL [
          GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
          GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
          ENSURES_INIT_TAC "s0" THEN
          EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
          EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
          UNPACK_UNIFY_NONOVERLAP_TAC THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_u = pc + 0x5f1` THEN
          SUBGOAL_THEN `read RIP s0 = word pc_u`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_u" THEN REFL_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_UNIFY_EXEC (1--7) THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (8--14) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_EQ_0] THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (15--17) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `2 MOD 2 EXP 64 = 2`; NOT_LE] THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (18--19) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_XOR_REFL; WORD_ZX_0] THEN
          UNIFY_PRESERVE_ALL_TAC;
          MP_TAC (SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
             `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
             `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `sep_mark:int32`; `ntrail:num`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
             `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:num`;
             `trail_slot:num->int32`; `trail_old:num->int32`;
             `seengen:int32`; `seen_fn:int32->int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
             `fuel:int64`; `word 0xfffffffffffffffd:int64`; `stackpointer:int64`]
            TCALC_X86_UNIFY_ROLLBACK_ERR) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; TRAIL_RESTORES_REFL; LE_REFL] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          UNPACK_UNIFY_NONOVERLAP_TAC THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            ASM_REWRITE_TAC[] THEN UNIFY_PRESERVE_ALL_TAC
          ]
        ];
        epilogue_tac THEN ASM_REWRITE_TAC[TRAIL_RESTORES_REFL]
      ];
      (* Normal path: push (a, b) -> TCALC_X86_UNIFY_LOOP -> epilogue *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ABBREV_TAC `r = unify_loop_aux usteps kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                     capbind capenv captrail deref_d acyc_d fuel_en capwork mask pgen'
                                     ntrail bind_fn env_fn [(a, b)] bind_fn env_fn ntrail trail_slot trail_old
                                     seengen seen_fn pkey_fn pgen_fn fuel` THEN
      ABBREV_TUPLE_TAC "r" ["r_rc"; "r_bind"; "r_env"; "r_ntrail"; "r_tslot"; "r_told";
                            "r_sgen"; "r_seen"; "r_pkey"; "r_pgen"; "r_fuel"] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x8c8`
       `\s. read RSP s = word_sub stackpointer (word 72) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RAX s = r_rc /\
            trail_restores capbind capenv ntrail r_ntrail r_tslot r_told bind_fn env_fn r_bind r_env /\
            (!k:int64. val k < val capbind /\ ~(r_bind k = word 0) ==> val (r_bind k) < nnodes) /\
            (!k:int64. val k < val capenv /\ ~(r_env k = word 0) ==> val (r_env k) < nnodes) /\
            r_ntrail <= val (captrail:int64) /\
            (!j. j < ntrail ==> r_tslot j = trail_slot j /\ r_told j = trail_old j) /\
            read (memory :> bytes64 (word_add vm (word 112))) s = word r_ntrail /\
            read (memory :> bytes32 (word_add vm (word 168))) s = r_sgen /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pgen' /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
            read (memory :> bytes64 (word_add vm (word 144))) s = r_fuel /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn r_bind r_env argv_fn s /\
            trail_mem trail r_ntrail r_tslot r_told s /\
            seen_mem seen nnodes r_seen s /\
            pairs_mem pairs mask r_pkey r_pgen s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x63f`
         `\s. read RSP s = word_sub stackpointer (word 72) /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word ntrail /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RBX s = vm /\
              read R14 s = word (2 * LENGTH [(a:int32, b:int32)]) /\
              read R15 s = nodes /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pgen' /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail ntrail trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s /\
              pair_stack_mem work [(a, b)] s /\
              pairs_mem pairs mask pkey_fn pgen_fn s` THEN
        CONJ_TAC THENL [
          GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
          GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
          ENSURES_INIT_TAC "s0" THEN
          EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
          EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_UNIFY) THEN
          UNPACK_UNIFY_NONOVERLAP_TAC THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_u = pc + 0x5f1` THEN
          SUBGOAL_THEN `read RIP s0 = word pc_u`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_u" THEN REFL_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `8 <= 4 * val (capwork:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `nonoverlapping (work:int64, 4) (word_add work (word 4), 4)` ASSUME_TAC THENL
          [NONOVERLAPPING_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_UNIFY_EXEC (1--7) THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (8--14) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_EQ_0] THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (15--17) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `2 MOD 2 EXP 64 = 2`; NOT_LE] THEN
          X86_STEPS_TAC TCALC_X86_UNIFY_EXEC (18--21) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; LENGTH; ARITH_RULE `2 * SUC 0 = 2`] THEN
          REPEAT CONJ_TAC THEN
          TRY (REWRITE_TAC[pair_stack_mem; LENGTH; REVERSE; APPEND; ARITH_RULE `j < SUC 0 <=> j = 0`] THEN
               X_GEN_TAC `j:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
               REWRITE_TAC[EL; HD; FST; SND; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
               ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          UNIFY_PRESERVE_ALL_TAC;
          MP_TAC (SPECL
            [`usteps:num`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
             `capwork:int64`; `mask:int64`; `pgen':int32`; `fuel_en:int32`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `deref_d:(int64->int32)->(int64->int32)->int32->num`;
             `acyc_d:(int64->int32)->(int64->int32)->num->num`;
             `sep_mark:int32`; `ntrail:num`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
             `[(a:int32, b:int32)]`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
             `ntrail:num`; `trail_slot:num->int32`; `trail_old:num->int32`;
             `seengen:int32`; `seen_fn:int32->int32`;
             `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]
            TCALC_X86_UNIFY_LOOP) THEN
          REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ALL; FST; SND; LENGTH; ARITH_RULE `2 * SUC 0 = 2`] THEN
          BETA_TAC THEN
          ANTS_TAC THENL [
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[unify_halts; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `unify_halts`)) (concl th))) THEN
            ASM_REWRITE_TAC[TRAIL_RESTORES_REFL] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
            DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
              let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
            UNPACK_UNIFY_NONOVERLAP_TAC THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH; ARITH_RULE `2 * SUC 0 = 2`];
              REWRITE_TAC (stack_frame_rews `144`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              ASM_REWRITE_TAC[] THEN UNIFY_PRESERVE_ALL_TAC
            ]
          ]
        ];
        epilogue_tac
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_UNIFY_CORRECT (off=0x5f1, 742B, deref_compress x2 + canonical 8B value-trail + pairs_add + acyclic 3-color DFS + transactional undo rollback) + core ELF link\n";;
