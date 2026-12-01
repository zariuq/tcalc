(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_guard_scan_ext           *)
(* Target: build/tcalc_x86_ext.o, section .text slice [0x05a6 .. 0x0896)     *)
(* Verifies G_NONE (1), G_COUNT (2), G_ANY (5), and G_COLLECT (9) scans      *)
(* including dynamic head-bucket lookup, phase 0->1 open-bucket chaining,    *)
(* fuel metering, space filtering, @apply guard, pre-opened stored-schema    *)
(* classification, and binary search over strictly-increasing seen[] ids.    *)
(* ========================================================================= *)

let tcalc_x86_guard_scan_ext_mc =
  assert_elf_slice "tcalc_x86_guard_scan_ext_mc" tcalc_x86_core_object 0x05a6
[
  0x53;                                    (* 5a6 (+0x000): push   %rbx *)
  0x55;                                    (* 5a7 (+0x001): push   %rbp *)
  0x41; 0x54;                              (* 5a8 (+0x002): push   %r12 *)
  0x41; 0x55;                              (* 5aa (+0x004): push   %r13 *)
  0x41; 0x56;                              (* 5ac (+0x006): push   %r14 *)
  0x41; 0x57;                              (* 5ae (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                  (* 5b0 (+0x00a): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                        (* 5b4 (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                        (* 5b7 (+0x011): mov    %rsi,%rbp *)
  0x49; 0x89; 0xd5;                        (* 5ba (+0x014): mov    %rdx,%r13 *)
  0x41; 0x8b; 0x45; 0x00;                  (* 5bd (+0x017): mov    0x0(%r13),%eax *)
  0x89; 0x44; 0x24; 0x20;                  (* 5c1 (+0x01b): mov    %eax,0x20(%rsp) *)
  0xc7; 0x44; 0x24; 0x08; 0x00; 0x00; 0x00; 0x00; (* 5c5 (+0x01f): movl $0x0,0x8(%rsp) *)
  0xc7; 0x44; 0x24; 0x0c; 0x00; 0x00; 0x00; 0x00; (* 5cd (+0x027): movl $0x0,0xc(%rsp) *)
  0x48; 0xc7; 0x44; 0x24; 0x10; 0x00; 0x00; 0x00; 0x00; (* 5d5 (+0x02f): movq $0x0,0x10(%rsp) *)
  0x48; 0x31; 0xc9;                        (* 5de (+0x038): xor    %rcx,%rcx *)
  0x83; 0xf8; 0x02;                        (* 5e1 (+0x03b): cmp    $0x2,%eax *)
  0x74; 0x1b;                              (* 5e4 (+0x03e): je     601 (+0x05b) *)
  0x83; 0xf8; 0x09;                        (* 5e6 (+0x040): cmp    $0x9,%eax *)
  0x75; 0x1a;                              (* 5e9 (+0x043): jne    605 (+0x05f) *)
  0x49; 0x8b; 0x4d; 0x10;                  (* 5eb (+0x045): mov    0x10(%r13),%rcx *)
  0x48; 0x85; 0xc9;                        (* 5ef (+0x049): test   %rcx,%rcx *)
  0x74; 0x11;                              (* 5f2 (+0x04c): je     605 (+0x05f) *)
  0x49; 0x83; 0x7d; 0x20; 0x00;            (* 5f4 (+0x04e): cmpq   $0x0,0x20(%r13) *)
  0x0f; 0x84; 0x6b; 0x02; 0x00; 0x00;      (* 5f9 (+0x053): je     86a (+0x2c4) *)
  0xeb; 0x04;                              (* 5ff (+0x059): jmp    605 (+0x05f) *)
  0x49; 0x8b; 0x4d; 0x10;                  (* 601 (+0x05b): mov    0x10(%r13),%rcx *)
  0x48; 0x89; 0x4c; 0x24; 0x18;            (* 605 (+0x05f): mov    %rcx,0x18(%rsp) *)
  0x41; 0x83; 0x7d; 0x1c; 0x02;            (* 60a (+0x064): cmpl   $0x2,0x1c(%r13) *)
  0x74; 0x11;                              (* 60f (+0x069): je     622 (+0x07c) *)
  0x41; 0x8b; 0x45; 0x18;                  (* 611 (+0x06b): mov    0x18(%r13),%eax *)
  0x89; 0x44; 0x24; 0x04;                  (* 615 (+0x06f): mov    %eax,0x4(%rsp) *)
  0x41; 0x8b; 0x45; 0x1c;                  (* 619 (+0x073): mov    0x1c(%r13),%eax *)
  0x89; 0x04; 0x24;                        (* 61d (+0x077): mov    %eax,(%rsp) *)
  0xeb; 0x18;                              (* 620 (+0x07a): jmp    63a (+0x094) *)
  0x48; 0x89; 0xdf;                        (* 622 (+0x07c): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x75; 0x08;                  (* 625 (+0x07f): mov    0x8(%r13),%esi *)
  0x48; 0x8d; 0x14; 0x24;                  (* 629 (+0x083): lea    (%rsp),%rdx *)
  0x4c; 0x8b; 0x5d; 0x28;                  (* 62d (+0x087): mov    0x28(%rbp),%r11 *)
  0xe8; 0xca; 0xf9; 0xff; 0xff;            (* 631 (+0x08b): call   0 (.Lext_trampoline) *)
  0x89; 0x44; 0x24; 0x04;                  (* 636 (+0x090): mov    %eax,0x4(%rsp) *)
  0x83; 0x3c; 0x24; 0x00;                  (* 63a (+0x094): cmpl   $0x0,(%rsp) *)
  0x75; 0x28;                              (* 63e (+0x098): jne    668 (+0x0c2) *)
  0x8b; 0x4c; 0x24; 0x04;                  (* 640 (+0x09a): mov    0x4(%rsp),%ecx *)
  0x83; 0xf9; 0xff;                        (* 644 (+0x09e): cmp    $0xffffffff,%ecx *)
  0x74; 0x0e;                              (* 647 (+0x0a1): je     657 (+0x0b1) *)
  0x48; 0x8b; 0x43; 0x60;                  (* 649 (+0x0a3): mov    0x60(%rbx),%rax *)
  0x48; 0xc1; 0xe1; 0x04;                  (* 64d (+0x0a7): shl    $0x4,%rcx *)
  0x44; 0x8b; 0x24; 0x08;                  (* 651 (+0x0ab): mov    (%rax,%rcx,1),%r12d *)
  0xeb; 0x18;                              (* 655 (+0x0af): jmp    66f (+0x0c9) *)
  0xc7; 0x44; 0x24; 0x08; 0x01; 0x00; 0x00; 0x00; (* 657 (+0x0b1): movl $0x1,0x8(%rsp) *)
  0x48; 0x8b; 0x43; 0x60;                  (* 65f (+0x0b9): mov    0x60(%rbx),%rax *)
  0x44; 0x8b; 0x20;                        (* 663 (+0x0bd): mov    (%rax),%r12d *)
  0xeb; 0x07;                              (* 666 (+0x0c0): jmp    66f (+0x0c9) *)
  0x44; 0x8b; 0xa3; 0xb8; 0x00; 0x00; 0x00; (* 668 (+0x0c2): mov    0xb8(%rbx),%r12d *)
  0x41; 0x83; 0xfc; 0xff;                  (* 66f (+0x0c9): cmp    $0xffffffff,%r12d *)
  0x0f; 0x84; 0xa2; 0x01; 0x00; 0x00;      (* 673 (+0x0cd): je     81b (+0x275) *)
  0x83; 0xbb; 0xb0; 0x00; 0x00; 0x00; 0x00; (* 679 (+0x0d3): cmpl   $0x0,0xb0(%rbx) *)
  0x74; 0x1a;                              (* 680 (+0x0da): je     69c (+0x0f6) *)
  0x48; 0x8b; 0x83; 0x90; 0x00; 0x00; 0x00; (* 682 (+0x0dc): mov    0x90(%rbx),%rax *)
  0x48; 0x85; 0xc0;                        (* 689 (+0x0e3): test   %rax,%rax *)
  0x0f; 0x84; 0xe5; 0x01; 0x00; 0x00;      (* 68c (+0x0e6): je     877 (+0x2d1) *)
  0x48; 0xff; 0xc8;                        (* 692 (+0x0ec): dec    %rax *)
  0x48; 0x89; 0x83; 0x90; 0x00; 0x00; 0x00; (* 695 (+0x0ef): mov    %rax,0x90(%rbx) *)
  0x44; 0x89; 0xe0;                        (* 69c (+0x0f6): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x34; 0x80;                  (* 69f (+0x0f9): lea    (%rax,%rax,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                  (* 6a3 (+0x0fd): shl    $0x3,%r14 *)
  0x4c; 0x03; 0x73; 0x58;                  (* 6a7 (+0x101): add    0x58(%rbx),%r14 *)
  0x41; 0x8b; 0x4d; 0x04;                  (* 6ab (+0x105): mov    0x4(%r13),%ecx *)
  0x83; 0xf9; 0xff;                        (* 6af (+0x109): cmp    $0xffffffff,%ecx *)
  0x74; 0x0a;                              (* 6b2 (+0x10c): je     6be (+0x118) *)
  0x41; 0x3b; 0x4e; 0x10;                  (* 6b4 (+0x10e): cmp    0x10(%r14),%ecx *)
  0x0f; 0x85; 0x36; 0x01; 0x00; 0x00;      (* 6b8 (+0x112): jne    7f4 (+0x24e) *)
  0x41; 0x83; 0x7e; 0x0c; 0x00;            (* 6be (+0x118): cmpl   $0x0,0xc(%r14) *)
  0x0f; 0x85; 0x84; 0x00; 0x00; 0x00;      (* 6c3 (+0x11d): jne    74d (+0x1a7) *)
  0x45; 0x8b; 0x7e; 0x08;                  (* 6c9 (+0x123): mov    0x8(%r14),%r15d *)
  0x48; 0x8b; 0x03;                        (* 6cd (+0x127): mov    (%rbx),%rax *)
  0x41; 0x8b; 0x4d; 0x08;                  (* 6d0 (+0x12a): mov    0x8(%r13),%ecx *)
  0x48; 0x8d; 0x0c; 0x89;                  (* 6d4 (+0x12e): lea    (%rcx,%rcx,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                  (* 6d8 (+0x132): shl    $0x3,%rcx *)
  0x0f; 0xb6; 0x4c; 0x08; 0x01;            (* 6dc (+0x136): movzbl 0x1(%rax,%rcx,1),%ecx *)
  0x44; 0x89; 0xfa;                        (* 6e1 (+0x13b): mov    %r15d,%edx *)
  0x48; 0x8d; 0x14; 0x92;                  (* 6e4 (+0x13e): lea    (%rdx,%rdx,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                  (* 6e8 (+0x142): shl    $0x3,%rdx *)
  0x0a; 0x4c; 0x10; 0x01;                  (* 6ec (+0x146): or     0x1(%rax,%rdx,1),%cl *)
  0xf6; 0xc1; 0x10;                        (* 6f0 (+0x14a): test   $0x10,%cl *)
  0x0f; 0x85; 0x87; 0x01; 0x00; 0x00;      (* 6f3 (+0x14d): jne    880 (+0x2da) *)
  0x48; 0x89; 0xdf;                        (* 6f9 (+0x153): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x75; 0x08;                  (* 6fc (+0x156): mov    0x8(%r13),%esi *)
  0x44; 0x89; 0xfa;                        (* 700 (+0x15a): mov    %r15d,%edx *)
  0x4c; 0x8b; 0x5d; 0x08;                  (* 703 (+0x15d): mov    0x8(%rbp),%r11 *)
  0xe8; 0xf4; 0xf8; 0xff; 0xff;            (* 707 (+0x161): call   0 (.Lext_trampoline) *)
  0x48; 0x85; 0xc0;                        (* 70c (+0x166): test   %rax,%rax *)
  0x0f; 0x88; 0x72; 0x01; 0x00; 0x00;      (* 70f (+0x169): js     887 (+0x2e1) *)
  0x0f; 0x85; 0x8d; 0x00; 0x00; 0x00;      (* 715 (+0x16f): jne    7a8 (+0x202) *)
  0x83; 0x7c; 0x24; 0x20; 0x05;            (* 71b (+0x175): cmpl   $0x5,0x20(%rsp) *)
  0x0f; 0x84; 0xce; 0x00; 0x00; 0x00;      (* 720 (+0x17a): je     7f4 (+0x24e) *)
  0x48; 0x89; 0xdf;                        (* 726 (+0x180): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x75; 0x08;                  (* 729 (+0x183): mov    0x8(%r13),%esi *)
  0x44; 0x89; 0xfa;                        (* 72d (+0x187): mov    %r15d,%edx *)
  0x4c; 0x8b; 0x5d; 0x20;                  (* 730 (+0x18a): mov    0x20(%rbp),%r11 *)
  0xe8; 0xc7; 0xf8; 0xff; 0xff;            (* 734 (+0x18e): call   0 (.Lext_trampoline) *)
  0x48; 0x85; 0xc0;                        (* 739 (+0x193): test   %rax,%rax *)
  0x0f; 0x88; 0x45; 0x01; 0x00; 0x00;      (* 73c (+0x196): js     887 (+0x2e1) *)
  0x0f; 0x85; 0x22; 0x01; 0x00; 0x00;      (* 742 (+0x19c): jne    86a (+0x2c4) *)
  0xe9; 0xa7; 0x00; 0x00; 0x00;            (* 748 (+0x1a2): jmp    7f4 (+0x24e) *)
  0x83; 0x7c; 0x24; 0x20; 0x05;            (* 74d (+0x1a7): cmpl   $0x5,0x20(%rsp) *)
  0x0f; 0x84; 0x9c; 0x00; 0x00; 0x00;      (* 752 (+0x1ac): je     7f4 (+0x24e) *)
  0x48; 0x8b; 0x85; 0xa0; 0x00; 0x00; 0x00; (* 758 (+0x1b2): mov    0xa0(%rbp),%rax *)
  0x48; 0x85; 0xc0;                        (* 75f (+0x1b9): test   %rax,%rax *)
  0x0f; 0x84; 0x18; 0x01; 0x00; 0x00;      (* 762 (+0x1bc): je     880 (+0x2da) *)
  0x44; 0x89; 0xe1;                        (* 768 (+0x1c2): mov    %r12d,%ecx *)
  0x48; 0x3b; 0x8d; 0xa8; 0x00; 0x00; 0x00; (* 76b (+0x1c5): cmp    0xa8(%rbp),%rcx *)
  0x0f; 0x83; 0x08; 0x01; 0x00; 0x00;      (* 772 (+0x1cc): jae    880 (+0x2da) *)
  0x8b; 0x14; 0x88;                        (* 778 (+0x1d2): mov    (%rax,%rcx,4),%edx *)
  0x85; 0xd2;                              (* 77b (+0x1d5): test   %edx,%edx *)
  0x0f; 0x84; 0xfd; 0x00; 0x00; 0x00;      (* 77d (+0x1d7): je     880 (+0x2da) *)
  0x48; 0x89; 0xdf;                        (* 783 (+0x1dd): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x75; 0x08;                  (* 786 (+0x1e0): mov    0x8(%r13),%esi *)
  0x4c; 0x8b; 0x5d; 0x20;                  (* 78a (+0x1e4): mov    0x20(%rbp),%r11 *)
  0xe8; 0x6d; 0xf8; 0xff; 0xff;            (* 78e (+0x1e8): call   0 (.Lext_trampoline) *)
  0x48; 0x85; 0xc0;                        (* 793 (+0x1ed): test   %rax,%rax *)
  0x0f; 0x88; 0xeb; 0x00; 0x00; 0x00;      (* 796 (+0x1f0): js     887 (+0x2e1) *)
  0x74; 0x56;                              (* 79c (+0x1f6): je     7f4 (+0x24e) *)
  0xc7; 0x44; 0x24; 0x0c; 0x01; 0x00; 0x00; 0x00; (* 79e (+0x1f8): movl $0x1,0xc(%rsp) *)
  0xeb; 0x4c;                              (* 7a6 (+0x200): jmp    7f4 (+0x24e) *)
  0x83; 0x7c; 0x24; 0x20; 0x05;            (* 7a8 (+0x202): cmpl   $0x5,0x20(%rsp) *)
  0x0f; 0x84; 0xb0; 0x00; 0x00; 0x00;      (* 7ad (+0x207): je     863 (+0x2bd) *)
  0x83; 0x7c; 0x24; 0x20; 0x09;            (* 7b3 (+0x20d): cmpl   $0x9,0x20(%rsp) *)
  0x75; 0x35;                              (* 7b8 (+0x212): jne    7ef (+0x249) *)
  0x4d; 0x8b; 0x06;                        (* 7ba (+0x214): mov    (%r14),%r8 *)
  0x4d; 0x8b; 0x4d; 0x20;                  (* 7bd (+0x217): mov    0x20(%r13),%r9 *)
  0x4d; 0x31; 0xd2;                        (* 7c1 (+0x21b): xor    %r10,%r10 *)
  0x4c; 0x8b; 0x5c; 0x24; 0x18;            (* 7c4 (+0x21e): mov    0x18(%rsp),%r11 *)
  0x4d; 0x39; 0xda;                        (* 7c9 (+0x223): cmp    %r11,%r10 *)
  0x0f; 0x83; 0x98; 0x00; 0x00; 0x00;      (* 7cc (+0x226): jae    86a (+0x2c4) *)
  0x4b; 0x8d; 0x04; 0x1a;                  (* 7d2 (+0x22c): lea    (%r10,%r11,1),%rax *)
  0x48; 0xd1; 0xe8;                        (* 7d6 (+0x230): shr    $1,%rax *)
  0x49; 0x8b; 0x0c; 0xc1;                  (* 7d9 (+0x233): mov    (%r9,%rax,8),%rcx *)
  0x4c; 0x39; 0xc1;                        (* 7dd (+0x237): cmp    %r8,%rcx *)
  0x74; 0x0d;                              (* 7e0 (+0x23a): je     7ef (+0x249) *)
  0x72; 0x05;                              (* 7e2 (+0x23c): jb     7e9 (+0x243) *)
  0x49; 0x89; 0xc3;                        (* 7e4 (+0x23e): mov    %rax,%r11 *)
  0xeb; 0xe0;                              (* 7e7 (+0x241): jmp    7c9 (+0x223) *)
  0x4c; 0x8d; 0x50; 0x01;                  (* 7e9 (+0x243): lea    0x1(%rax),%r10 *)
  0xeb; 0xda;                              (* 7ed (+0x247): jmp    7c9 (+0x223) *)
  0x48; 0xff; 0x44; 0x24; 0x10;            (* 7ef (+0x249): incq   0x10(%rsp) *)
  0x44; 0x89; 0xe0;                        (* 7f4 (+0x24e): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x34; 0x80;                  (* 7f7 (+0x251): lea    (%rax,%rax,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                  (* 7fb (+0x255): shl    $0x3,%r14 *)
  0x4c; 0x03; 0x73; 0x58;                  (* 7ff (+0x259): add    0x58(%rbx),%r14 *)
  0x83; 0x3c; 0x24; 0x00;                  (* 803 (+0x25d): cmpl   $0x0,(%rsp) *)
  0x75; 0x09;                              (* 807 (+0x261): jne    812 (+0x26c) *)
  0x45; 0x8b; 0x66; 0x20;                  (* 809 (+0x263): mov    0x20(%r14),%r12d *)
  0xe9; 0x5d; 0xfe; 0xff; 0xff;            (* 80d (+0x267): jmp    66f (+0x0c9) *)
  0x45; 0x8b; 0x66; 0x18;                  (* 812 (+0x26c): mov    0x18(%r14),%r12d *)
  0xe9; 0x54; 0xfe; 0xff; 0xff;            (* 816 (+0x270): jmp    66f (+0x0c9) *)
  0x83; 0x3c; 0x24; 0x00;                  (* 81b (+0x275): cmpl   $0x0,(%rsp) *)
  0x75; 0x22;                              (* 81f (+0x279): jne    843 (+0x29d) *)
  0x83; 0x7c; 0x24; 0x08; 0x00;            (* 821 (+0x27b): cmpl   $0x0,0x8(%rsp) *)
  0x75; 0x1b;                              (* 826 (+0x280): jne    843 (+0x29d) *)
  0x83; 0x7c; 0x24; 0x04; 0x00;            (* 828 (+0x282): cmpl   $0x0,0x4(%rsp) *)
  0x74; 0x14;                              (* 82d (+0x287): je     843 (+0x29d) *)
  0xc7; 0x44; 0x24; 0x08; 0x01; 0x00; 0x00; 0x00; (* 82f (+0x289): movl $0x1,0x8(%rsp) *)
  0x48; 0x8b; 0x43; 0x60;                  (* 837 (+0x291): mov    0x60(%rbx),%rax *)
  0x44; 0x8b; 0x20;                        (* 83b (+0x295): mov    (%rax),%r12d *)
  0xe9; 0x2c; 0xfe; 0xff; 0xff;            (* 83e (+0x298): jmp    66f (+0x0c9) *)
  0x83; 0x7c; 0x24; 0x20; 0x05;            (* 843 (+0x29d): cmpl   $0x5,0x20(%rsp) *)
  0x74; 0x20;                              (* 848 (+0x2a2): je     86a (+0x2c4) *)
  0x83; 0x7c; 0x24; 0x0c; 0x00;            (* 84a (+0x2a4): cmpl   $0x0,0xc(%rsp) *)
  0x75; 0x1d;                              (* 84f (+0x2a9): jne    86e (+0x2c8) *)
  0x48; 0x8b; 0x44; 0x24; 0x10;            (* 851 (+0x2ab): mov    0x10(%rsp),%rax *)
  0x48; 0x3b; 0x44; 0x24; 0x18;            (* 856 (+0x2b0): cmp    0x18(%rsp),%rax *)
  0x0f; 0x94; 0xc0;                        (* 85b (+0x2b5): sete   %al *)
  0x0f; 0xb6; 0xc0;                        (* 85e (+0x2b8): movzbl %al,%eax *)
  0xeb; 0x24;                              (* 861 (+0x2bb): jmp    887 (+0x2e1) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;            (* 863 (+0x2bd): mov    $0x1,%eax *)
  0xeb; 0x1d;                              (* 868 (+0x2c2): jmp    887 (+0x2e1) *)
  0x31; 0xc0;                              (* 86a (+0x2c4): xor    %eax,%eax *)
  0xeb; 0x19;                              (* 86c (+0x2c6): jmp    887 (+0x2e1) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff; (* 86e (+0x2c8): mov    $-1,%rax *)
  0xeb; 0x10;                              (* 875 (+0x2cf): jmp    887 (+0x2e1) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* 877 (+0x2d1): mov    $-2,%rax *)
  0xeb; 0x07;                              (* 87e (+0x2d8): jmp    887 (+0x2e1) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 880 (+0x2da): mov    $-7,%rax *)
  0x48; 0x83; 0xc4; 0x28;                  (* 887 (+0x2e1): add    $0x28,%rsp *)
  0x41; 0x5f;                              (* 88b (+0x2e5): pop    %r15 *)
  0x41; 0x5e;                              (* 88d (+0x2e7): pop    %r14 *)
  0x41; 0x5d;                              (* 88f (+0x2e9): pop    %r13 *)
  0x41; 0x5c;                              (* 891 (+0x2eb): pop    %r12 *)
  0x5d;                                    (* 893 (+0x2ed): pop    %rbp *)
  0x5b;                                    (* 894 (+0x2ee): pop    %rbx *)
  0xc3                                     (* 895 (+0x2ef): ret *)
];;

let TCALC_X86_GUARD_SCAN_EXT_EXEC = X86_MK_EXEC_RULE tcalc_x86_guard_scan_ext_mc;;
let BYTES_LOADED_EXT_GUARD_SCAN =
  prove_ext_slice_loaded 0x05a6 tcalc_x86_guard_scan_ext_mc;;

(* Shared epilogue for tcalc_x86_guard_scan_ext (+0x2e1 -> ret). *)
let TCALC_X86_GS_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_guard_scan_ext_mc /\
            read RIP s = word (pc + 0x2e1) /\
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
  X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Sub-lemma 1: Binary search in seen[lo..hi) (+0x223 -> +0x249 or +0x2c4)   *)
(* ========================================================================= *)

(* Fuel-indexed binary search over seen[lo..hi). *)
let gs_bsearch_aux = new_recursive_definition num_RECURSION
 `(gs_bsearch_aux 0 (seen_fn:num->int64) (target:int64) (lo:num) (hi:num) = F) /\
  (gs_bsearch_aux (SUC k) seen_fn target lo hi =
     if hi <= lo then F
     else
       let mid = (lo + hi) DIV 2 in
       let v = seen_fn mid in
       if v = target then T
       else if val v < val target then
         gs_bsearch_aux k seen_fn target (mid + 1) hi
       else
         gs_bsearch_aux k seen_fn target lo mid)`;;

let GS_BSEARCH_AUX_EXACT = prove
 (`!k seen_fn target lo hi.
     hi - lo <= k /\
     (!i j. lo <= i /\ i < j /\ j < hi ==> val (seen_fn i) < val (seen_fn j))
     ==> (gs_bsearch_aux k seen_fn target lo hi <=>
          ?i. lo <= i /\ i < hi /\ seen_fn i = target)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[gs_bsearch_aux; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN SUBGOAL_THEN `hi <= lo` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[ARITH_RULE `hi <= lo ==> ~(lo <= i /\ i < hi)`];
    STRIP_TAC THEN ASM_CASES_TAC `hi <= lo` THENL [
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE `hi <= lo ==> ~(lo <= i /\ i < hi)`];
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `mid = (lo + hi) DIV 2` THEN
      SUBGOAL_THEN `lo <= mid /\ mid < hi` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "mid" THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `(seen_fn:num->int64) (mid:num) = (target:int64)` THENL [
        ASM_REWRITE_TAC[] THEN EXISTS_TAC `mid:num` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `val ((seen_fn:num->int64) (mid:num)) < val (target:int64)` THENL [
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM (MP_TAC o SPECL [`seen_fn:num->int64`; `target:int64`; `mid + 1`; `hi:num`]) THEN
          ANTS_TAC THENL [
            CONJ_TAC THENL [SAFE_ARITH_TAC; REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC];
            DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL [
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `~(i < mid) /\ ~(i = mid)` STRIP_ASSUME_TAC THENL [
                CONJ_TAC THENL [
                  DISCH_TAC THEN
                  SUBGOAL_THEN `val ((seen_fn:num->int64) (i:num)) < val (seen_fn (mid:num))` MP_TAC THENL
                  [FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
                  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]
                ];
                SAFE_ARITH_TAC
              ]
            ]
          ];
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM (MP_TAC o SPECL [`seen_fn:num->int64`; `target:int64`; `lo:num`; `mid:num`]) THEN
          ANTS_TAC THENL [
            CONJ_TAC THENL [SAFE_ARITH_TAC; REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC];
            DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL [
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `~(mid < i) /\ ~(i = mid)` STRIP_ASSUME_TAC THENL [
                CONJ_TAC THENL [
                  DISCH_TAC THEN
                  SUBGOAL_THEN `val ((seen_fn:num->int64) (mid:num)) < val (seen_fn (i:num))` MP_TAC THENL
                  [FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
                  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]
                ];
                SAFE_ARITH_TAC
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

let WORD_USHR_1_EQ_DIV_2 = prove
 (`!x:int64. val (word_ushr x 1) = val x DIV 2`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_USHR; ARITH_RULE `2 EXP 1 = 2`]);;

let TCALC_X86_GS_BSEARCH = prove
 (`!k pc seen_ptr nseen seen_fn target lo hi.
     hi - lo <= k /\
     lo <= hi /\ hi <= nseen /\ nseen < 2 EXP 62 /\ 8 * nseen <= 2 EXP 64
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_guard_scan_ext_mc /\
                read RIP s = word (pc + 0x223) /\
                read R8 s = target /\
                read R9 s = seen_ptr /\
                read R10 s = word lo /\
                read R11 s = word hi /\
                (!i. i < nseen ==> read (memory :> bytes64 (word_add seen_ptr (word (8 * i)))) s = seen_fn i))
           (\s. read RIP s = (if gs_bsearch_aux k seen_fn target lo hi
                              then word (pc + 0x249) else word (pc + 0x2c4)))
           (MAYCHANGE [RIP; RAX; RCX; R10; R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[gs_bsearch_aux; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN SUBGOAL_THEN `hi:num = lo` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_CASES_TAC `hi <= lo` THENL [
      ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `hi:num = lo` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `mid = (lo + hi) DIV 2` THEN
      SUBGOAL_THEN
        `lo < hi /\ lo <= mid /\ mid < hi /\ mid < nseen /\
         val (word lo:int64) = lo /\ val (word hi:int64) = hi /\
         word_ushr (word_add (word lo:int64) (word (1 * hi))) 1 = word mid /\
         word_ushr (word_add (word lo:int64) (word hi)) 1 = word mid /\
         val (word mid:int64) = mid`
        STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THEN
       TRY (EXPAND_TAC "mid" THEN SAFE_ARITH_TAC) THEN
       TRY (REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN EXPAND_TAC "mid" THEN SAFE_ARITH_TAC) THEN
       REWRITE_TAC[GSYM VAL_EQ; WORD_USHR_1_EQ_DIV_2; MULT_CLAUSES; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `lo MOD 2 EXP 64 = lo /\ hi MOD 2 EXP 64 = hi /\
                     (lo + hi) MOD 2 EXP 64 = lo + hi /\ mid MOD 2 EXP 64 = mid`
         (fun th -> REWRITE_TAC[th] THEN EXPAND_TAC "mid" THEN REFL_TAC) THEN
       REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN EXPAND_TAC "mid" THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `seen_fn (mid:num) = (target:int64)` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        SUBGOAL_THEN `read (memory :> bytes64 (word_add seen_ptr (word (8 * mid)))) s0 = seen_fn mid` ASSUME_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--7) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `val (seen_fn (mid:num):int64) < val (target:int64)` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x223`
           `\s. bytes_loaded s (word pc) tcalc_x86_guard_scan_ext_mc /\
                read R8 s = target /\ read R9 s = seen_ptr /\
                read R10 s = word (mid + 1) /\ read R11 s = word hi /\
                (!i. i < nseen ==> read (memory :> bytes64 (word_add seen_ptr (word (8 * i)))) s = seen_fn i)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            SUBGOAL_THEN `read (memory :> bytes64 (word_add seen_ptr (word (8 * mid)))) s0 = seen_fn mid` ASSUME_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--7) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [8] THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(val (target:int64) <= val ((seen_fn:num->int64) (mid:num))) <=> val (seen_fn mid) < val target`] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (9--10) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
            SUBGOAL_THEN `read memory s10 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC);
            FIRST_X_ASSUM (MP_TAC o SPECL [`pc:num`; `seen_ptr:int64`; `nseen:num`; `seen_fn:num->int64`;
                                           `target:int64`; `mid + 1`; `hi:num`]) THEN
            ASM_REWRITE_TAC[SOME_FLAGS] THEN ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ];
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x223`
           `\s. bytes_loaded s (word pc) tcalc_x86_guard_scan_ext_mc /\
                read R8 s = target /\ read R9 s = seen_ptr /\
                read R10 s = word lo /\ read R11 s = word mid /\
                (!i. i < nseen ==> read (memory :> bytes64 (word_add seen_ptr (word (8 * i)))) s = seen_fn i)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            SUBGOAL_THEN `read (memory :> bytes64 (word_add seen_ptr (word (8 * mid)))) s0 = seen_fn mid` ASSUME_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--7) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [8] THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(val (target:int64) <= val ((seen_fn:num->int64) (mid:num))) <=> val (seen_fn mid) < val target`] THEN
            X86_STEPS_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (9--10) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s10 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC);
            FIRST_X_ASSUM (MP_TAC o SPECL [`pc:num`; `seen_ptr:int64`; `nseen:num`; `seen_fn:num->int64`;
                                           `target:int64`; `lo:num`; `mid:num`]) THEN
            ASM_REWRITE_TAC[SOME_FLAGS] THEN ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ]
        ]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Shared abstract VM workspace + compositional contracts for core calls     *)
(* ========================================================================= *)

let ext_core_ws_frame = new_definition
 `ext_core_ws_frame (vm:int64) (bind_p:int64) (env_p:int64) (trail:int64) (seen_buf:int64)
                    (work:int64) (pairs:int64)
                    (capbind:num) (capenv:num) (captrail:int64) (nnodes:num) (capwork:int64) (mask:int64) =
    MAYCHANGE [memory :> bytes (word_add vm (word 112), 8);
               memory :> bytes (word_add vm (word 136), 8);
               memory :> bytes (word_add vm (word 144), 8);
               memory :> bytes (word_add vm (word 172), 4);
               memory :> bytes (word_add vm (word 220), 4);
               memory :> bytes (bind_p, 4 * capbind);
               memory :> bytes (env_p, 4 * capenv);
               memory :> bytes (trail, 8 * val captrail);
               memory :> bytes (seen_buf, 4 * nnodes);
               memory :> bytes (work, 4 * val capwork);
               memory :> bytes (pairs, 16 * (val mask + 1))]`;;

let ext_head_bucket_contract = new_definition
 `ext_head_bucket_contract (fn_hb:int64) (vm:int64) (hb_idx_f:int32->int32) (hb_open_f:int32->int32)
                           (vm_mem:A->x86state->bool) <=>
    !st:A a:int32 out_p:int64 sp:int64 ret:int64.
      nonoverlapping (word_sub sp (word 64), 72) (out_p, 4)
      ==> ensures x86
            (\s. read RIP s = fn_hb /\
                 read RSP s = sp /\
                 read (memory :> bytes64 sp) s = ret /\
                 read RDI s = vm /\ read ESI s = a /\ read RDX s = out_p /\
                 vm_mem st s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add sp (word 8) /\
                 read EAX s = hb_idx_f a /\
                 read (memory :> bytes32 out_p) s = hb_open_f a /\
                 vm_mem st s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub sp (word 64), 64);
                        memory :> bytes (out_p, 4)] ,,
             MAYCHANGE [events])`;;

let ext_same_contract = new_definition
 `ext_same_contract (fn_same:int64) (vm:int64) (same_f:A->int32->int32->int64#A)
                    (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 sp:int64 ret:int64.
      ensures x86
        (\s. read RIP s = fn_same /\
             read RSP s = sp /\
             read (memory :> bytes64 sp) s = ret /\
             read RDI s = vm /\ read ESI s = a /\ read EDX s = b /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add sp (word 8) /\
             read RAX s = FST (same_f st a b) /\
             vm_mem (SND (same_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp (word 128), 128)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ext_possible_contract = new_definition
 `ext_possible_contract (fn_poss:int64) (vm:int64) (poss_f:A->int32->int32->int64#A)
                        (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 sp:int64 ret:int64.
      ensures x86
        (\s. read RIP s = fn_poss /\
             read RSP s = sp /\
             read (memory :> bytes64 sp) s = ret /\
             read RDI s = vm /\ read ESI s = a /\ read EDX s = b /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add sp (word 8) /\
             read RAX s = FST (poss_f st a b) /\
             vm_mem (SND (poss_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp (word 384), 384)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

(* Read-only store/guard memory layout read by tcalc_x86_guard_scan_ext. *)
let ext_guard_scan_ro_mem = new_definition
 `ext_guard_scan_ro_mem (vm:int64) (ext:int64) (g:int64)
                        (nodes:int64) (slots:int64) (heads:int64) (slot_opened:int64) (seen_ptr:int64)
                        (nnodes:num) (nslots:num) (nheads:num) (nsl:int64) (nseen:num)
                        (fuel_en:int32) (first_occ:int32)
                        (fn_same:int64) (fn_poss:int64) (fn_hb:int64)
                        (flags_fn:int32->byte)
                        (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
                        (sl_space:int32->int32) (sl_next:int32->int32) (sl_hnext:int32->int32)
                        (bk_first:int32->int32) (opened_fn:int32->int32) (seen_fn:num->int64)
                        (g_kind:int32) (g_space:int32) (g_a:int32) (g_num:int64)
                        (g_bidx:int32) (g_hopen:int32) (s:x86state) <=>
    read (memory :> bytes64 vm) s = nodes /\
    read (memory :> bytes64 (word_add vm (word 88))) s = slots /\
    read (memory :> bytes64 (word_add vm (word 96))) s = heads /\
    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
    read (memory :> bytes64 (word_add ext (word 8))) s = fn_same /\
    read (memory :> bytes64 (word_add ext (word 32))) s = fn_poss /\
    read (memory :> bytes64 (word_add ext (word 40))) s = fn_hb /\
    read (memory :> bytes64 (word_add ext (word 160))) s = slot_opened /\
    read (memory :> bytes64 (word_add ext (word 168))) s = nsl /\
    read (memory :> bytes32 g) s = g_kind /\
    read (memory :> bytes32 (word_add g (word 4))) s = g_space /\
    read (memory :> bytes32 (word_add g (word 8))) s = g_a /\
    read (memory :> bytes64 (word_add g (word 16))) s = g_num /\
    read (memory :> bytes32 (word_add g (word 24))) s = g_bidx /\
    read (memory :> bytes32 (word_add g (word 28))) s = g_hopen /\
    read (memory :> bytes64 (word_add g (word 32))) s = seen_ptr /\
    (!u:int32. val u < nnodes
       ==> read (memory :> bytes8 (word_add (word_add nodes (word (40 * val u))) (word 1))) s = flags_fn u) /\
    (!i:int32. val i < nslots
       ==> let sp = word_add slots (word (40 * val i)) in
           read (memory :> bytes64 sp) s = sl_id i /\
           read (memory :> bytes32 (word_add sp (word 8))) s = sl_label i /\
           read (memory :> bytes32 (word_add sp (word 12))) s = sl_schema i /\
           read (memory :> bytes32 (word_add sp (word 16))) s = sl_space i /\
           read (memory :> bytes32 (word_add sp (word 24))) s = sl_next i /\
           read (memory :> bytes32 (word_add sp (word 32))) s = sl_hnext i) /\
    (!b:int32. val b < nheads
       ==> read (memory :> bytes32 (word_add heads (word (16 * val b)))) s = bk_first b) /\
    (~(slot_opened = word 0)
       ==> !i:int32. val i < val nsl
             ==> read (memory :> bytes32 (word_add slot_opened (word (4 * val i)))) s = opened_fn i) /\
    (~(seen_ptr = word 0)
       ==> !j:num. j < nseen
             ==> read (memory :> bytes64 (word_add seen_ptr (word (8 * j)))) s = seen_fn j)`;;

(* Pure recursive specification of the main slot-walk loop (.Lgs_loop, +0x0c9). *)
let gs_loop_spec = new_recursive_definition num_RECURSION
 `(gs_loop_spec 0 (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
      (flags_fn:int32->byte) (sl_id:int32->int64) (sl_label:int32->int32)
      (sl_schema:int32->int32) (sl_space:int32->int32) (sl_next:int32->int32) (sl_hnext:int32->int32)
      (bk_first:int32->int32) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
      (seen_fn:num->int64) (g_kind:int32) (g_space:int32) (g_a:int32)
      (head_open:int32) (bidx:int32) (expected:int64)
      (phase:int32) (undet:int32) (def_cnt:int64) (cur:int32) (st:A) =
      (word 0xfffffffffffffffe:int64, st)) /\
  (gs_loop_spec (SUC nsteps) fuel_en vm_fuel vm_fuel_dec same_f poss_f
      flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
      bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
      head_open bidx expected phase undet def_cnt cur st =
      if cur = word 0xffffffff then
        if head_open = word 0 /\ phase = word 0 /\ ~(bidx = word 0) then
          gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
            flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
            bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
            head_open bidx expected (word 1) undet def_cnt (bk_first (word 0)) st
        else if g_kind = word 5 then (word 0:int64, st)
        else if ~(undet = word 0) then (word 0xffffffffffffffff:int64, st)
        else ((if def_cnt = expected then word 1 else word 0), st)
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then
        (word 0xfffffffffffffffe:int64, st)
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = if head_open = word 0 then sl_hnext cur else sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
            flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
            bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
            head_open bidx expected phase undet def_cnt nxt st1
        else if ~(sl_schema cur = word 0) then
          if g_kind = word 5 then
            gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
              flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
              bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
              head_open bidx expected phase undet def_cnt nxt st1
          else if slot_opened = word 0 \/ val nsl <= val cur \/ opened_fn cur = word 0 then
            (word 0xfffffffffffffff9:int64, st1)
          else
            let pr = poss_f st1 g_a (opened_fn cur) in
            let prc = FST pr in
            let st2 = SND pr in
            if ival prc < &0 then (prc, st2)
            else
              let undet' = if prc = word 0 then undet else word 1 in
              gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
                head_open bidx expected phase undet' def_cnt nxt st2
        else
          let lbl = sl_label cur in
          if ~(word_and (word_or (flags_fn g_a) (flags_fn lbl)) (word 16:byte) = word 0) then
            (word 0xfffffffffffffff9:int64, st1)
          else
            let sr = same_f st1 g_a lbl in
            let src = FST sr in
            let st2 = SND sr in
            if ival src < &0 then (src, st2)
            else if ~(src = word 0) then
              if g_kind = word 5 then (word 1:int64, st2)
              else if g_kind = word 9 /\ ~gs_bsearch_aux (val expected) seen_fn (sl_id cur) 0 (val expected) then
                (word 0:int64, st2)
              else
                gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                  flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                  bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
                  head_open bidx expected phase undet (word_add (def_cnt:int64) (word 1)) nxt st2
            else if g_kind = word 5 then
              gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
                head_open bidx expected phase undet def_cnt nxt st2
            else
              let pr = poss_f st2 g_a lbl in
              let prc = FST pr in
              let st3 = SND pr in
              if ival prc < &0 then (prc, st3)
              else if ~(prc = word 0) then (word 0:int64, st3)
              else
                gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                  flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                  bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
                  head_open bidx expected phase undet def_cnt nxt st3)`;;

let gs_loop_halts = new_recursive_definition num_RECURSION
 `(gs_loop_halts 0 (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
      (flags_fn:int32->byte) (sl_id:int32->int64) (sl_label:int32->int32)
      (sl_schema:int32->int32) (sl_space:int32->int32) (sl_next:int32->int32) (sl_hnext:int32->int32)
      (bk_first:int32->int32) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
      (seen_fn:num->int64) (g_kind:int32) (g_space:int32) (g_a:int32)
      (head_open:int32) (bidx:int32) (expected:int64)
      (phase:int32) (undet:int32) (def_cnt:int64) (cur:int32) (st:A) <=> F) /\
  (gs_loop_halts (SUC nsteps) fuel_en vm_fuel vm_fuel_dec same_f poss_f
      flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
      bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
      head_open bidx expected phase undet def_cnt cur st <=>
      if cur = word 0xffffffff then
        if head_open = word 0 /\ phase = word 0 /\ ~(bidx = word 0) then
          gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
            flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
            bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
            head_open bidx expected (word 1) undet def_cnt (bk_first (word 0)) st
        else T
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then T
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = if head_open = word 0 then sl_hnext cur else sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
            flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
            bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
            head_open bidx expected phase undet def_cnt nxt st1
        else if ~(sl_schema cur = word 0) then
          if g_kind = word 5 then
            gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
              flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
              bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
              head_open bidx expected phase undet def_cnt nxt st1
          else if slot_opened = word 0 \/ val nsl <= val cur \/ opened_fn cur = word 0 then T
          else
            let pr = poss_f st1 g_a (opened_fn cur) in
            if ival (FST pr) < &0 then T
            else
              let undet' = if FST pr = word 0 then undet else word 1 in
              gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
                head_open bidx expected phase undet' def_cnt nxt (SND pr)
        else
          let lbl = sl_label cur in
          if ~(word_and (word_or (flags_fn g_a) (flags_fn lbl)) (word 16:byte) = word 0) then T
          else
            let sr = same_f st1 g_a lbl in
            let src = FST sr in
            let st2 = SND sr in
            if ival src < &0 then T
            else if ~(src = word 0) then
              if g_kind = word 5 then T
              else if g_kind = word 9 /\ ~gs_bsearch_aux (val expected) seen_fn (sl_id cur) 0 (val expected) then T
              else
                gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                  flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                  bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
                  head_open bidx expected phase undet (word_add (def_cnt:int64) (word 1)) nxt st2
            else if g_kind = word 5 then
              gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
                head_open bidx expected phase undet def_cnt nxt st2
            else
              let pr = poss_f st2 g_a lbl in
              if ival (FST pr) < &0 \/ ~(FST pr = word 0) then T
              else
                gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                  flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                  bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
                  head_open bidx expected phase undet def_cnt nxt (SND pr))`;;

let guard_scan_ext_spec = new_definition
 `guard_scan_ext_spec nsteps fuel_en first_occ vm_fuel vm_fuel_dec hb_idx_f hb_open_f same_f poss_f
                      flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                      bk_first slot_opened nsl opened_fn seen_ptr seen_fn
                      g_kind g_space g_a g_num g_bidx g_hopen st =
    if g_kind = word 9 /\ ~(g_num = word 0) /\ seen_ptr = word 0 then
      (word 0:int64, st)
    else
      let expected = if g_kind = word 2 \/ g_kind = word 9 then g_num else word 0 in
      let bidx = if g_hopen = word 2 then hb_idx_f g_a else g_bidx in
      let head_open = if g_hopen = word 2 then hb_open_f g_a else g_hopen in
      let phase0 = if head_open = word 0 /\ bidx = word 0xffffffff then word 1 else word 0 in
      let cur0 = if ~(head_open = word 0) then first_occ
                 else if bidx = word 0xffffffff then bk_first (word 0)
                 else bk_first bidx in
      gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
        flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
        bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
        head_open bidx expected phase0 (word 0) (word 0) cur0 st`;;

let gs_write_frame = new_definition
 `gs_write_frame (stackpointer:int64) (vm:int64)
                 (bind_p:int64) (env_p:int64) (trail:int64) (seen_buf:int64)
                 (work:int64) (pairs:int64)
                 (capbind:num) (capenv:num) (captrail:int64) (nnodes:num) (capwork:int64) (mask:int64) =
    (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 480), 480)] ,,
     ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask ,,
     MAYCHANGE [events])`;;

let gs_nonoverlap = new_definition
 `gs_nonoverlap (pc:num) (vm:int64) (ext:int64) (g:int64)
                (nodes:int64) (slots:int64) (heads:int64) (slot_opened:int64) (seen_ptr:int64)
                (bind_p:int64) (env_p:int64) (trail:int64) (seen_buf:int64) (work:int64) (pairs:int64)
                (nnodes:num) (nslots:num) (nheads:num) (nsl:int64) (nseen:num)
                (capbind:num) (capenv:num) (captrail:int64) (capwork:int64) (mask:int64)
                (stackpointer:int64) <=>
    let code_r = (word pc, 3389) in
    let sp_r = (word_sub stackpointer (word 480), 488) in
    let ext_r = (ext, 176) in
    let g_r = (g, 40) in
    let nodes_r = (nodes, 40 * nnodes) in
    let slots_r = (slots, 40 * nslots) in
    let heads_r = (heads, 16 * nheads) in
    let op_r = (slot_opened, 4 * val nsl) in
    let sn_r = (seen_ptr, 8 * nseen) in
    let vm_r = (vm, 232) in
    let vm_m1 = (word_add vm (word 112), 8) in
    let vm_m2 = (word_add vm (word 136), 8) in
    let vm_m3 = (word_add vm (word 144), 8) in
    let vm_m4 = (word_add vm (word 172), 4) in
    let vm_m5 = (word_add vm (word 220), 4) in
    let b_r = (bind_p, 4 * capbind) in
    let e_r = (env_p, 4 * capenv) in
    let tr_r = (trail, 8 * val captrail) in
    let sb_r = (seen_buf, 4 * nnodes) in
    let w_r = (work, 4 * val capwork) in
    let p_r = (pairs, 16 * (val mask + 1)) in
    nonoverlapping code_r sp_r /\ nonoverlapping code_r vm_r /\ nonoverlapping code_r b_r /\
    nonoverlapping code_r e_r /\ nonoverlapping code_r tr_r /\ nonoverlapping code_r sb_r /\
    nonoverlapping code_r w_r /\ nonoverlapping code_r p_r /\
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r ext_r /\ nonoverlapping sp_r g_r /\
    nonoverlapping sp_r nodes_r /\ nonoverlapping sp_r slots_r /\ nonoverlapping sp_r heads_r /\
    nonoverlapping sp_r op_r /\ nonoverlapping sp_r sn_r /\
    nonoverlapping sp_r b_r /\ nonoverlapping sp_r e_r /\ nonoverlapping sp_r tr_r /\
    nonoverlapping sp_r sb_r /\ nonoverlapping sp_r w_r /\ nonoverlapping sp_r p_r /\
    nonoverlapping vm_r ext_r /\ nonoverlapping vm_r g_r /\ nonoverlapping vm_r nodes_r /\
    nonoverlapping vm_r slots_r /\ nonoverlapping vm_r heads_r /\ nonoverlapping vm_r op_r /\
    nonoverlapping vm_r sn_r /\
    nonoverlapping vm_r b_r /\ nonoverlapping vm_r e_r /\ nonoverlapping vm_r tr_r /\
    nonoverlapping vm_r sb_r /\ nonoverlapping vm_r w_r /\ nonoverlapping vm_r p_r /\
    nonoverlapping ext_r b_r /\ nonoverlapping ext_r e_r /\ nonoverlapping ext_r tr_r /\
    nonoverlapping ext_r sb_r /\ nonoverlapping ext_r w_r /\ nonoverlapping ext_r p_r /\
    nonoverlapping g_r b_r /\ nonoverlapping g_r e_r /\ nonoverlapping g_r tr_r /\
    nonoverlapping g_r sb_r /\ nonoverlapping g_r w_r /\ nonoverlapping g_r p_r /\
    nonoverlapping nodes_r b_r /\ nonoverlapping nodes_r e_r /\ nonoverlapping nodes_r tr_r /\
    nonoverlapping nodes_r sb_r /\ nonoverlapping nodes_r w_r /\ nonoverlapping nodes_r p_r /\
    nonoverlapping slots_r b_r /\ nonoverlapping slots_r e_r /\ nonoverlapping slots_r tr_r /\
    nonoverlapping slots_r sb_r /\ nonoverlapping slots_r w_r /\ nonoverlapping slots_r p_r /\
    nonoverlapping heads_r b_r /\ nonoverlapping heads_r e_r /\ nonoverlapping heads_r tr_r /\
    nonoverlapping heads_r sb_r /\ nonoverlapping heads_r w_r /\ nonoverlapping heads_r p_r /\
    nonoverlapping op_r b_r /\ nonoverlapping op_r e_r /\ nonoverlapping op_r tr_r /\
    nonoverlapping op_r sb_r /\ nonoverlapping op_r w_r /\ nonoverlapping op_r p_r /\
    nonoverlapping sn_r b_r /\ nonoverlapping sn_r e_r /\ nonoverlapping sn_r tr_r /\
    nonoverlapping sn_r sb_r /\ nonoverlapping sn_r w_r /\ nonoverlapping sn_r p_r /\
    nonoverlapping vm_m1 (vm, 8) /\ nonoverlapping vm_m2 (vm, 8) /\ nonoverlapping vm_m3 (vm, 8) /\
    nonoverlapping vm_m4 (vm, 8) /\ nonoverlapping vm_m5 (vm, 8)`;;

let GS_NONOVERLAP_SLICE =
  prove_ext_slice_nonoverlap 0x05a6 tcalc_x86_guard_scan_ext_mc;;

let GS_SP_SUB_NONOVERLAP = prove_sp_subframe_nonoverlap 480 88;;
let UNPACK_GS_NONOVERLAP_TAC =
  UNPACK_EXT_NONOVERLAP_TAC gs_nonoverlap GS_NONOVERLAP_SLICE GS_SP_SUB_NONOVERLAP `pc + 0x5a6`;;

let EXT_GUARD_SCAN_RO_EQ_MEM = prove
 (`!vm ext g nodes slots heads slot_opened seen_ptr nnodes nslots nheads nsl nseen
    fuel_en first_occ fn_same fn_poss fn_hb flags_fn
    sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
    g_kind g_space g_a g_num g_bidx g_hopen s s'.
     read memory s' = read memory s /\
     ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
       nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
       sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
       g_kind g_space g_a g_num g_bidx g_hopen s
     ==> ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
           nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
           sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
           g_kind g_space g_a g_num g_bidx g_hopen s'`,
  REWRITE_TAC[ext_guard_scan_ro_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let EXT_GUARD_SCAN_RO_PRESERVED = prove
 (`!pc vm ext g nodes slots heads slot_opened seen_ptr
    bind_p env_p trail seen_buf work pairs
    nnodes nslots nheads nsl nseen capbind capenv captrail capwork mask stackpointer
    fuel_en first_occ fn_same fn_poss fn_hb flags_fn
    sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
    g_kind g_space g_a g_num g_bidx g_hopen s s'.
      gs_nonoverlap pc vm ext g nodes slots heads slot_opened seen_ptr
                    bind_p env_p trail seen_buf work pairs
                    nnodes nslots nheads nsl nseen capbind capenv captrail capwork mask stackpointer /\
      gs_write_frame stackpointer vm bind_p env_p trail seen_buf work pairs
                     capbind capenv captrail nnodes capwork mask s s' /\
      ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
        nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
        sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
        g_kind g_space g_a g_num g_bidx g_hopen s
      ==> ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
            nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
            sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
            g_kind g_space g_a g_num g_bidx g_hopen s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[gs_nonoverlap; gs_write_frame; ext_core_ws_frame; SOME_FLAGS;
              ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL [
    X_GEN_TAC `u:int32` THEN DISCH_TAC THEN
    SUBGOAL_THEN `40 * val (u:int32) + 2 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
    SUBGOAL_THEN `40 * val (i:int32) + 40 <= 40 * nslots` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `b:int32` THEN DISCH_TAC THEN
    SUBGOAL_THEN `16 * val (b:int32) + 4 <= 16 * nheads` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN
    SUBGOAL_THEN `4 * val (i:int32) + 4 <= 4 * val (nsl:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `8 * j + 8 <= 8 * nseen` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
  ]);;

let GS_NODE_FLAG_ADDR = prove
 (`!(nodes:int64) (u:int32).
     word_add (word_add nodes (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3)) (word 1) =
     word_add (word_add nodes (word (40 * val u))) (word 1) /\
     word_add (word_add nodes (word_shl (word_add (word_zx u:int64) (word_mul (word 4) (word_zx u:int64))) 3)) (word 1) =
     word_add (word_add nodes (word (40 * val u))) (word 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXT_NODE_OFFSET_40; WORD_40_MUL]);;

let GS_SLOT_ADDR = prove
 (`!(slots:int64) (i:int32).
     word_add (word_shl (word_add (word_zx i:int64) (word (4 * val (word_zx i:int64)))) 3) slots =
     word_add slots (word (40 * val i)) /\
     word_add slots (word_shl (word_add (word_zx i:int64) (word (4 * val (word_zx i:int64)))) 3) =
     word_add slots (word (40 * val i)) /\
     word_add (word_shl (word_add (word_zx i:int64) (word_mul (word 4) (word_zx i:int64))) 3) slots =
     word_add slots (word (40 * val i)) /\
     word_add slots (word_shl (word_add (word_zx i:int64) (word_mul (word 4) (word_zx i:int64))) 3) =
     word_add slots (word (40 * val i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXT_NODE_OFFSET_40; WORD_40_MUL] THEN CONV_TAC WORD_RULE);;

let FOLD_SLP_TAC : tactic =
  EVERY_ASSUM (fun th ->
    let c = concl th in
    if is_eq c && rhs c = `sl_p:int64` then
      RULE_ASSUM_TAC (fun a -> if concl a = c then a else REWRITE_RULE[th] a)
    else ALL_TAC);;

let GS_HEADS_BSID_ADDR = prove
 (`!(heads:int64) (b:int32).
     word_add heads (word (1 * val (word_shl (word_zx b:int64) 4))) =
     word_add heads (word (16 * val b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MULT_CLAUSES; WORD_VAL] THEN
  SUBGOAL_THEN `word_shl (word_zx (b:int32):int64) 4 = word (16 * val b)`
    (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_64;
              ARITH_RULE `2 EXP 4 = 16`; ARITH_RULE `a * 16 = 16 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

let GS_SETE_ZBL_64 = prove
 (`!(hi:(56)word) (a:int64) (b:int64).
     (word_zx (word_zx (word (val (word_join hi (if a = b then (word 1:byte) else (word 0:byte)):int64) MOD 256):byte):int32):int64) =
     if a = b then word 1 else word 0`,
  REWRITE_TAC[SETCC_JOIN_ZBL_64]);;

(* Main loop theorem: .Lgs_loop (+0x0c9, pc + 0x66f) -> ret. *)
let TCALC_X86_GS_LOOP = prove
 (`!nsteps pc vm ext g nodes slots heads slot_opened seen_ptr
    bind_p env_p trail seen_buf work pairs
    nnodes nslots nheads nsl nseen capbind capenv captrail capwork mask
    fuel_en first_occ fn_same fn_poss fn_hb
    (vm_mem:A->x86state->bool) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
    (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
    flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
    g_kind g_space g_a g_num g_bidx g_hopen
    head_open bidx expected phase undet def_cnt cur (st:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
        flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
        bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
        head_open bidx expected phase undet def_cnt cur st /\
      ext_same_contract fn_same vm same_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      ext_possible_contract fn_poss vm poss_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
      (!st0:A s s'.
         vm_mem st0 s /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_sub stackpointer (word 480), 480)] ,,
          MAYCHANGE [events]) s s'
         ==> vm_mem st0 s') /\
      (!st0:A s s'.
         vm_mem st0 s /\
         read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_sub stackpointer (word 480), 480);
                     memory :> bytes (word_add vm (word 144), 8)] ,,
          MAYCHANGE [events]) s s'
         ==> vm_mem (vm_fuel_dec st0) s') /\
      val g_a < nnodes /\
      0 < nheads /\
      (cur = word 0xffffffff \/ val cur < nslots) /\
      (bk_first (word 0) = word 0xffffffff \/ val (bk_first (word 0)) < nslots) /\
      (!i:int32. val i < nslots
         ==> (sl_schema i = word 0 ==> val (sl_label i) < nnodes) /\
             (sl_next i = word 0xffffffff \/ val (sl_next i) < nslots) /\
             (sl_hnext i = word 0xffffffff \/ val (sl_hnext i) < nslots)) /\
      (g_kind = word 9 ==> val expected = nseen /\ (0 < nseen ==> ~(seen_ptr = word 0))) /\
      nseen < 2 EXP 62 /\ 8 * nseen <= 2 EXP 64 /\
      40 * nnodes <= 2 EXP 64 /\ 40 * nslots <= 2 EXP 64 /\ 16 * nheads <= 2 EXP 64 /\
      4 * val nsl <= 2 EXP 64 /\
      gs_nonoverlap pc vm ext g nodes slots heads slot_opened seen_ptr
                    bind_p env_p trail seen_buf work pairs
                    nnodes nslots nheads nsl nseen capbind capenv captrail capwork mask stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x66f) /\
                 read RSP s = word_sub (stackpointer:int64) (word 88) /\
                 read RBX s = vm /\ read RBP s = ext /\
                 read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                 read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                 read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                 read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                 read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                 read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                 read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                 read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                   nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                   sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                   g_kind g_space g_a g_num g_bidx g_hopen s /\
                 vm_mem st s)
            (\s. let res = gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                             flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                             bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
                             head_open bidx expected phase undet def_cnt cur st in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST res /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem (SND res) s)
            (gs_write_frame stackpointer vm bind_p env_p trail seen_buf work pairs
                            capbind capenv captrail nnodes capwork mask)`,
  let GS_EPILOGUE_DISCHARGE_TAC =
    MP_TAC (SPECL [`pc + 0x5a6`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                  TCALC_X86_GS_EPILOGUE) THEN
    DISCH_THEN (fun th ->
      W (fun (_, w) ->
        let pre = lhand (rator w) in
        let rv = find_term (fun t -> is_eq t && lhs t = `read RAX s`) pre in
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (SPEC (rhs rv) th)))) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN
      MATCH_MP_TAC BYTES_LOADED_EXT_GUARD_SCAN THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[gs_write_frame; ext_core_ws_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      TRY (UNABBREV_TAC "rv_end") THEN
      REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[FST; SND]) THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      FIRST_ASSUM (fun pth ->
        if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
           not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl pth)) &&
           not (can (find_term ((=) `vm_fuel:A->int64`)) (concl pth)) then
          MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
          SAFE_MONOTONE_MAYCHANGE_TAC
        else fail())
    ] in
  let GS_VM_PRESERVE_TAC =
    fun (asl, w as gl) ->
      try
        FIRST_ASSUM (fun pth ->
          if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
             not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl pth)) &&
             not (can (find_term ((=) `vm_fuel:A->int64`)) (concl pth)) then
            MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
            STACK_MAYCHANGE_TAC `480`
          else fail()) gl
      with Failure _ ->
        let rips = map (fun (_,th) -> string_of_term (concl th))
          (filter (fun (_,th) -> can (find_term ((=) `RIP`)) (concl th)) asl) in
        failwith ("GS_VM_PRESERVE_TAC failed on: " ^ string_of_term w ^ " | RIPs: " ^ String.concat " ; " rips) in
  let GS_RO_PRESERVE_TAC =
    MATCH_MP_TAC EXT_GUARD_SCAN_RO_PRESERVED THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`;
                          `work:int64`; `pairs:int64`; `capbind:num`; `capenv:num`; `captrail:int64`;
                          `capwork:int64`; `mask:int64`; `stackpointer:int64`; `s0:x86state`] THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[];
      REWRITE_TAC[gs_write_frame; ext_core_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `480`;
      FIRST_X_ASSUM (fun h ->
        if is_comb (concl h) && fst (strip_comb (concl h)) = `ext_guard_scan_ro_mem` then
          MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN (TRAMP_ACCEPT_TAC "gs_ro")
        else fail())
    ] in
  let GS_IH_DISCHARGE_TAC : tactic =
    REWRITE_TAC[gs_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[FST; SND] THEN
    TRY (ANTS_TAC THENL [
      REPEAT CONJ_TAC THEN
      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "nxt" THEN COND_CASES_TAC THEN LIGHT_MESON_TAC[] THEN NO_TAC) THEN
      TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
      (fun (_, w) -> failwith ("GS_IH_DISCHARGE_TAC ant failed: " ^ string_of_term w));
      ALL_TAC
    ]) THEN
    (IH_ENSURES_TAC ORELSE
     (SIMP_TAC[] THEN NO_TAC) ORELSE
     (fun (_, w) -> failwith ("GS_IH_DISCHARGE_TAC concl failed: " ^ string_of_term w))) in
  let GS_STEP_ADVANCE_TAC =
    (* Step from .Lgs_advance (pc + 0x7f4, pc_gs + 0x24e) back to .Lgs_loop (pc + 0x66f, pc_gs + 0x0c9) *)
    ASM_CASES_TAC `head_open:int32 = word 0` THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
          let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
          STRIP_ASSUME_TAC d THEN
          STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
        else fail()) THEN
      FOLD_SLP_TAC THEN
      ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x24e)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--4) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; GS_SLOT_ADDR]) THEN
      FOLD_SLP_TAC THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--6) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (7--8) THEN
      ENSURES_FINAL_STATE_TAC THEN TRY (UNABBREV_TAC "nxt") THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
      TRY (GS_VM_PRESERVE_TAC THEN NO_TAC) THEN
      (STACK_MAYCHANGE_TAC `480` ORELSE (fun (_, w) -> failwith ("GS_STEP_ADVANCE failed on: " ^ string_of_term w)));
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
          let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
          STRIP_ASSUME_TAC d THEN
          STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
        else fail()) THEN
      FOLD_SLP_TAC THEN
      ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x24e)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--4) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; GS_SLOT_ADDR]) THEN
      FOLD_SLP_TAC THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--6) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (7--8) THEN
      ENSURES_FINAL_STATE_TAC THEN TRY (UNABBREV_TAC "nxt") THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
      TRY (GS_VM_PRESERVE_TAC THEN NO_TAC) THEN
      (STACK_MAYCHANGE_TAC `480` ORELSE (fun (_, w) -> failwith ("GS_STEP_ADVANCE failed on: " ^ string_of_term w)))
    ] in
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[gs_loop_halts];
    REPEAT GEN_TAC THEN REWRITE_TAC[gs_loop_halts; gs_loop_spec; gs_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    ASM_CASES_TAC `cur:int32 = word 0xffffffff` THENL [
      (* cur == TR_NIL: check phase switch or return final verdict *)
      ASM_REWRITE_TAC[] THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      ASM_CASES_TAC `head_open:int32 = word 0 /\ phase:int32 = word 0 /\ ~(bidx:int32 = word 0)` THENL [
        (* Switch to phase 1 open bucket heads[0] -> loop back to pc + 0x66f -> IH *)
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x66f`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 88) /\
              read RBX s = vm /\ read RBP s = ext /\
              read R12 s = word_zx (bk_first (word 0)) /\ read R13 s = g /\
              read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
              read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 1 /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                g_kind g_space g_a g_num g_bidx g_hopen s /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
          UNPACK_GS_NONOVERLAP_TAC THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC d THEN
              ASSUME_TAC (REWRITE_RULE[VAL_WORD_0; MULT_CLAUSES; WORD_ADD_0]
                (MATCH_MP (REWRITE_RULE[VAL_WORD_0] (SPEC `word 0:int32` (el 19 (CONJUNCTS d)))) (ASSUME `0 < nheads`)))
            else fail()) THEN
          ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0c9)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 201 = pc + 1647`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--6) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (7--8) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (9--12) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
          TRY (GS_VM_PRESERVE_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `480`;
          SIMP_HALTS_ASSUM_TAC "gs_loop_halts" THEN
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `vm:int64`; `ext:int64`; `g:int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
             `slot_opened:int64`; `seen_ptr:int64`;
             `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
             `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `nseen:num`;
             `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
             `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
             `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
             `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
             `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
             `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
             `bk_first:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
             `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`; `g_bidx:int32`; `g_hopen:int32`;
             `head_open:int32`; `bidx:int32`; `expected:int64`; `word 1:int32`; `undet:int32`;
             `def_cnt:int64`; `(bk_first:int32->int32) (word 0:int32)`; `st:A`;
             `stackpointer:int64`; `returnaddress:int64`;
             `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
          GS_IH_DISCHARGE_TAC
        ];
        (* End of scan: reach +0x29d (pc + 0x843) -> return 0 (ANY), -1 (undet), or (def_cnt == expected) *)
        ASM_REWRITE_TAC[FST; SND] THEN
        ABBREV_TAC `rv_end:int64 = if g_kind:int32 = word 5 then word 0
                                   else if ~(undet:int32 = word 0) then word 0xffffffffffffffff
                                   else if def_cnt:int64 = expected then word 1 else word 0` THEN
        ENSURES_SEQUENCE_TAC `pc + 0x887`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 88) /\
              read RAX s = rv_end /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x843`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 88) /\
                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (vm_mem:A->x86state->bool) (st:A) s` THEN
          CONJ_TAC THENL [
            (let STEP_TO_843_TAC extra_tac =
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0c9)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 201 = pc + 1647`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              extra_tac THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 669 = pc + 2115`] THEN NO_TAC) THEN
              GS_VM_PRESERVE_TAC in
            ASM_CASES_TAC `head_open:int32 = word 0` THENL [
              ASM_CASES_TAC `phase:int32 = word 0` THENL [
                SUBGOAL_THEN `bidx:int32 = word 0` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
                STEP_TO_843_TAC
                  (X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--6) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (7--8) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0]);
                STEP_TO_843_TAC
                  (X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--6) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0])
              ];
              STEP_TO_843_TAC
                (X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0])
            ]);
            (* From +0x29d (pc + 0x843) -> +0x2e1 (pc + 0x887) *)
            ASM_CASES_TAC `g_kind:int32 = word 5` THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x29d)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 669 = pc + 2115`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
              ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "rv_end" THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
              GS_VM_PRESERVE_TAC;
              ASM_CASES_TAC `undet:int32 = word 0` THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x29d)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 669 = pc + 2115`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--9) THEN
                ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "rv_end" THEN
                ASM_REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; GS_SETE_ZBL_64; SETCC_JOIN_ZBL_64] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                GS_VM_PRESERVE_TAC;
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x29d)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 669 = pc + 2115`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--6) THEN
                ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "rv_end" THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                GS_VM_PRESERVE_TAC
              ]
            ]
          ];
          GS_EPILOGUE_DISCHARGE_TAC
        ]
      ];
      (* cur != TR_NIL: val cur < nslots *)
      ASM_REWRITE_TAC[] THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      SUBGOAL_THEN `val (cur:int32) < nslots` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
      (* Fuel check *)
      ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) (st:A) = word 0` THENL [
        (* Budget exhausted -> return -2 *)
        FIRST_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x887`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 88) /\
              read RAX s = word 0xfffffffffffffffe /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
          SUBGOAL_THEN `read (memory :> bytes64 (word_add vm (word 144))) s0 = word 0` ASSUME_TAC THENL
          [FIRST_ASSUM (fun h ->
             if is_forall (concl h) && can (find_term ((=) `vm_fuel:A->int64`)) (concl h) &&
                not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) then
               MESON_TAC[h; ASSUME `(vm_mem:A->x86state->bool) (st:A) s0`; ASSUME `(vm_fuel:A->int64) (st:A) = word 0`]
             else fail()); ALL_TAC] THEN
          ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0c9)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 201 = pc + 1647`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--7) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--9) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
          GS_VM_PRESERVE_TAC;
          GS_EPILOGUE_DISCHARGE_TAC
        ];
        (* Fuel OK -> step to +0x0f6 (pc + 0x69c) with st1, then process slot cur *)
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `st1:A = if ~(fuel_en:int32 = word 0) then vm_fuel_dec st else st` THEN
        ABBREV_TAC `nxt:int32 = if head_open:int32 = word 0 then sl_hnext (cur:int32) else sl_next cur` THEN
        SUBGOAL_THEN `nxt:int32 = word 0xffffffff \/ val nxt < nslots` ASSUME_TAC THENL
        [EXPAND_TAC "nxt" THEN COND_CASES_TAC THEN FIRST_ASSUM (fun th ->
           if is_forall (concl th) && can (find_term ((=) `sl_hnext:int32->int32`)) (concl th) &&
              not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) then
             MESON_TAC[th; ASSUME `val (cur:int32) < nslots`] else fail()); ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x69c`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 88) /\
              read RBX s = vm /\ read RBP s = ext /\
              read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
              read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
              read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                g_kind g_space g_a g_num g_bidx g_hopen s /\
              (vm_mem:A->x86state->bool) (st1:A) s` THEN
        CONJ_TAC THENL [
          ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0c9)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 201 = pc + 1647`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "st1" THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 246 = pc + 1692`] THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
            GS_VM_PRESERVE_TAC;
            SUBGOAL_THEN `~((vm_fuel:A->int64) (st:A) = word 0)` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
            UNPACK_GS_NONOVERLAP_TAC THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
            SUBGOAL_THEN `read (memory :> bytes64 (word_add vm (word 144))) s0 = vm_fuel (st:A)` ASSUME_TAC THENL
            [FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `vm_fuel:A->int64`)) (concl h) &&
                  not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) then
                 MESON_TAC[h; ASSUME `(vm_mem:A->x86state->bool) (st:A) s0`] else fail()); ALL_TAC] THEN
            ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0c9)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 201 = pc + 1647`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--7) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--9) THEN
            ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "st1" THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 246 = pc + 1692`] THEN NO_TAC) THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun pth ->
                  if is_forall (concl pth) && can (find_term ((=) `vm_fuel_dec:A->A`)) (concl pth) then
                    MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                    STACK_MAYCHANGE_TAC `480`
                  else fail()) THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `480`
          ];
          (* From +0x0f6 (pc + 0x69c): space filter -> schema vs regular slot *)
          ASM_CASES_TAC `~(g_space:int32 = word 0xffffffff) /\ ~(sl_space (cur:int32) = g_space)` THENL [
            (* Space mismatch -> jump to .Lgs_advance (pc + 0x7f4) -> loop -> IH *)
            FIRST_ASSUM STRIP_ASSUME_TAC THEN
            SUBGOAL_THEN `~(g_space:int32 = sl_space (cur:int32))` ASSUME_TAC THENL
            [ASM_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x66f`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 88) /\
                  read RBX s = vm /\ read RBP s = ext /\
                  read R12 s = word_zx (nxt:int32) /\ read R13 s = g /\
                  read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                  read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                  read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                    nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                    sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                    g_kind g_space g_a g_num g_bidx g_hopen s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x7f4`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub (stackpointer:int64) (word 88) /\
                    read RBX s = vm /\ read RBP s = ext /\
                    read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                    read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                    read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                    read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                    read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                      nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                      sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                      g_kind g_space g_a g_num g_bidx g_hopen s /\
                    (vm_mem:A->x86state->bool) (st1:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                    let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                    STRIP_ASSUME_TAC d THEN
                    STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                  else fail()) THEN
                ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0f6)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 246 = pc + 1692`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--4) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; GS_SLOT_ADDR]) THEN
                ABBREV_TAC `sl_p_mm:int64 = word_add slots (word (40 * val (cur:int32)))` THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--7) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--9) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`] THEN NO_TAC) THEN
                TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                GS_VM_PRESERVE_TAC;
                GS_STEP_ADVANCE_TAC
              ];
              SIMP_HALTS_ASSUM_TAC "gs_loop_halts" THEN
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`pc:num`; `vm:int64`; `ext:int64`; `g:int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
                 `slot_opened:int64`; `seen_ptr:int64`;
                 `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                 `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `nseen:num`;
                 `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                 `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
                 `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
                 `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                 `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
                 `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
                 `bk_first:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
                 `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`; `g_bidx:int32`; `g_hopen:int32`;
                 `head_open:int32`; `bidx:int32`; `expected:int64`; `phase:int32`; `undet:int32`;
                 `def_cnt:int64`; `nxt:int32`; `st1:A`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
              GS_IH_DISCHARGE_TAC
            ];
            (* Space matches: reach +0x118 (pc + 0x6be) with R14 = slots + 40 * cur *)
            SUBGOAL_THEN `g_space:int32 = word 0xffffffff \/ sl_space (cur:int32) = g_space` ASSUME_TAC THENL
            [LIGHT_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ABBREV_TAC `sl_p:int64 = word_add slots (word (40 * val (cur:int32)))` THEN
            ENSURES_SEQUENCE_TAC `pc + 0x6be`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 88) /\
                  read RBX s = vm /\ read RBP s = ext /\
                  read R12 s = word_zx (cur:int32) /\ read R13 s = g /\ read R14 s = sl_p /\
                  read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                  read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                  read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                    nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                    sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                    g_kind g_space g_a g_num g_bidx g_hopen s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ASM_CASES_TAC `g_space:int32 = word 0xffffffff` THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0f6)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 246 = pc + 1692`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--4) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; GS_SLOT_ADDR]) THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--7) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN EXPAND_TAC "sl_p" THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 280 = pc + 1726`] THEN NO_TAC) THEN
                TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                GS_VM_PRESERVE_TAC;
                SUBGOAL_THEN `(sl_space:int32->int32) (cur:int32) = (g_space:int32)` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                    let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                    STRIP_ASSUME_TAC d THEN
                    STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                  else fail()) THEN
                ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0f6)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 246 = pc + 1692`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--4) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; GS_SLOT_ADDR]) THEN
                FOLD_SLP_TAC THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--7) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--9) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN EXPAND_TAC "sl_p" THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 280 = pc + 1726`] THEN NO_TAC) THEN
                TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                GS_VM_PRESERVE_TAC
              ];
              (* From +0x118 (pc + 0x6be): schema slot vs normal slot *)
              ASM_CASES_TAC `(sl_schema:int32->int32) (cur:int32) = word 0` THENL [
                (* Normal slot: @apply check, fn_same, definite or fn_possible *)
                ASM_REWRITE_TAC[] THEN
                ABBREV_TAC `lbl:int32 = sl_label (cur:int32)` THEN
                SUBGOAL_THEN `val (lbl:int32) < nnodes` ASSUME_TAC THENL
                [EXPAND_TAC "lbl" THEN FIRST_ASSUM (fun th ->
                   if is_forall (concl th) && can (find_term ((=) `sl_schema:int32->int32`)) (concl th) &&
                      not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) then
                     MESON_TAC[th; ASSUME `val (cur:int32) < nslots`; ASSUME `(sl_schema:int32->int32) (cur:int32) = word 0`]
                   else fail()); ALL_TAC] THEN
                ASM_CASES_TAC `word_and (word_or (flags_fn (g_a:int32)) (flags_fn (lbl:int32))) (word 16:byte) = word 0` THENL [
                  (* No @apply: call fn_same via trampoline -> pc + 0x70c (+0x166) *)
                  ASM_REWRITE_TAC[] THEN
                  ABBREV_TAC `sr:int64#A = (same_f:A->int32->int32->int64#A) (st1:A) (g_a:int32) (lbl:int32)` THEN
                  ABBREV_TUPLE_TAC "sr" ["src"; "st2"] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x70c`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub (stackpointer:int64) (word 88) /\
                        read RAX s = src /\
                        read RBX s = vm /\ read RBP s = ext /\
                        read R12 s = word_zx (cur:int32) /\ read R13 s = g /\ read R14 s = sl_p /\
                        read R15 s = word_zx (lbl:int32) /\
                        read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                        read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                        read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                        read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                          nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                          sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                          g_kind g_space g_a g_num g_bidx g_hopen s /\
                        (vm_mem:A->x86state->bool) (st2:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc:num`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub (stackpointer:int64) (word 96) /\
                          read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x70c) /\
                          read R11 s = fn_same /\ read RDI s = vm /\ read ESI s = g_a /\ read EDX s = lbl /\
                          read RBX s = vm /\ read RBP s = ext /\
                          read R12 s = word_zx (cur:int32) /\ read R13 s = g /\ read R14 s = sl_p /\
                          read R15 s = word_zx (lbl:int32) /\
                          read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                          read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                          read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                            nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                            sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                            g_kind g_space g_a g_num g_bidx g_hopen s /\
                          (vm_mem:A->x86state->bool) (st1:A) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                      UNPACK_GS_NONOVERLAP_TAC THEN
                      FIRST_ASSUM (fun th ->
                        if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                          let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                          STRIP_ASSUME_TAC d THEN
                          ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR] (MP (SPEC `g_a:int32` (el 17 (CONJUNCTS d))) (ASSUME `val (g_a:int32) < nnodes`))) THEN
                          ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR] (MP (SPEC `lbl:int32` (el 17 (CONJUNCTS d))) (ASSUME `val (lbl:int32) < nnodes`))) THEN
                          STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                        else fail()) THEN
                      FOLD_SLP_TAC THEN
                      ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x118)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 280 = pc + 1726`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--7) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_WORD_40_MUL_ZX32]) THEN
                      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--11) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_WORD_40_MUL_ZX32]) THEN
                      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [12] THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP]) THEN
                      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (13--14) THEN
                      RESOLVE_RIP_TAC[EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP; WORD_SUBWORD_ZX32; VAL_WORD_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (15--19) THEN
                      ENSURES_FINAL_STATE_TAC THEN
                      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                      TRY_CONJS_TAC [
                        PRESERVE_EXT_BYTES_TAC;
                        EXPAND_TAC "pc_gs" THEN WORD_PC_TAC;
                        EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 358 = pc + 1804`];
                        PRESERVE_REG32_TAC ESI;
                        PRESERVE_REG32_TAC EDX;
                        ALL_TAC
                      ] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                      TRY (GS_VM_PRESERVE_TAC THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `480`;
                      (* Trampoline -> fn_same *)
                      UNPACK_GS_NONOVERLAP_TAC THEN
                      MP_TAC (SPECL [`pc:num`; `fn_same:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x70c):int64`]
                                    EXT_TRAMPOLINE_DISPATCH) THEN
                      DISCH_THEN (fun dth ->
                        FIRST_ASSUM (fun cth ->
                          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_same_contract")) (concl cth) then
                            MP_TAC cth
                          else fail()) THEN
                        DISCH_THEN (fun cth ->
                          let sc = SPECL [`st1:A`; `g_a:int32`; `lbl:int32`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x70c):int64`]
                                         (REWRITE_RULE[ext_same_contract] cth) in
                          MP_TAC (ISPECL
                            [`\s. read RDI s = vm /\ read ESI s = g_a /\ read EDX s = lbl /\ vm_mem (st1:A) s`;
                             `\s. read RIP s = word (pc + 0x70c) /\
                                  read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                  read RAX s = FST ((same_f:A->int32->int32->int64#A) (st1:A) (g_a:int32) (lbl:int32)) /\
                                  (vm_mem:A->x86state->bool) (SND ((same_f:A->int32->int32->int64#A) (st1:A) (g_a:int32) (lbl:int32))) s`;
                             `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                               MAYCHANGE SOME_FLAGS ,,
                               MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 96)) (word 128), 128)] ,,
                               ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask ,,
                               MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                          ANTS_TAC THENL [
                            REPEAT CONJ_TAC THENL [
                              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN NONOVERLAPPING_TAC;
                              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN NONOVERLAPPING_TAC;
                              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                              TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                              GS_VM_PRESERVE_TAC;
                              BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] THEN TRAMP_ACCEPT_TAC "gs_same" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] (NORM_STACK_RULE sc))
                            ];
                            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                          ])) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                        MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN
                        REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
                        NORM_STACK_ASSUMS_TAC THEN
                        MAP_EVERY UNABBREV_TAC ["src"; "st2"; "sr"] THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN
                             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        GS_RO_PRESERVE_TAC
                      ]
                    ];
                    (* Branch on src (+0x166) *)
                    ASM_CASES_TAC `ival (src:int64) < &0` THENL [
                      ASM_REWRITE_TAC[FST; SND] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x887`
                       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                            read RSP s = word_sub (stackpointer:int64) (word 88) /\
                            read RAX s = src /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            (vm_mem:A->x86state->bool) (st2:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                        ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x166)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 358 = pc + 1804`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                        GS_VM_PRESERVE_TAC;
                        GS_EPILOGUE_DISCHARGE_TAC
                      ];
                      ASM_REWRITE_TAC[] THEN
                      ASM_CASES_TAC `src:int64 = word 0` THENL [
                        (* src == 0: if ANY -> advance; else call fn_possible *)
                        ASM_REWRITE_TAC[] THEN
                        ASM_CASES_TAC `g_kind:int32 = word 5` THENL [
                          ASM_REWRITE_TAC[] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x66f`
                           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                read RBX s = vm /\ read RBP s = ext /\
                                read R12 s = word_zx (nxt:int32) /\ read R13 s = g /\
                                read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                  nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                  sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                  g_kind g_space g_a g_num g_bidx g_hopen s /\
                                (vm_mem:A->x86state->bool) (st2:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_SEQUENCE_TAC `pc + 0x7f4`
                             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                  read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                  read RBX s = vm /\ read RBP s = ext /\
                                  read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                                  read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                    nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                    sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                    g_kind g_space g_a g_num g_bidx g_hopen s /\
                                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x166)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 358 = pc + 1804`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (4--5) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`] THEN NO_TAC) THEN
                              TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                              GS_VM_PRESERVE_TAC;
                              GS_STEP_ADVANCE_TAC
                            ];
                            SIMP_HALTS_ASSUM_TAC "gs_loop_halts" THEN
                            FIRST_X_ASSUM (MP_TAC o SPECL
                              [`pc:num`; `vm:int64`; `ext:int64`; `g:int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
                               `slot_opened:int64`; `seen_ptr:int64`;
                               `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                               `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `nseen:num`;
                               `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                               `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
                               `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
                               `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                               `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
                               `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
                               `bk_first:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
                               `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`; `g_bidx:int32`; `g_hopen:int32`;
                               `head_open:int32`; `bidx:int32`; `expected:int64`; `phase:int32`; `undet:int32`;
                               `def_cnt:int64`; `nxt:int32`; `st2:A`;
                               `stackpointer:int64`; `returnaddress:int64`;
                               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                            GS_IH_DISCHARGE_TAC
                          ];
                          (* Not ANY: call fn_possible(vm, g_a, lbl) via trampoline -> pc + 0x739 (+0x193) *)
                          ASM_REWRITE_TAC[] THEN
                          ABBREV_TAC `pr:int64#A = (poss_f:A->int32->int32->int64#A) (st2:A) (g_a:int32) (lbl:int32)` THEN
                          ABBREV_TUPLE_TAC "pr" ["prc"; "st3"] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x739`
                           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                read RAX s = prc /\
                                read RBX s = vm /\ read RBP s = ext /\
                                read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                                read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                  nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                  sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                  g_kind g_space g_a g_num g_bidx g_hopen s /\
                                (vm_mem:A->x86state->bool) (st3:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_SEQUENCE_TAC `pc:num`
                             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                  read RSP s = word_sub (stackpointer:int64) (word 96) /\
                                  read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x739) /\
                                  read R11 s = fn_poss /\ read RDI s = vm /\ read ESI s = g_a /\ read EDX s = lbl /\
                                  read RBX s = vm /\ read RBP s = ext /\
                                  read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                                  read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                    nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                    sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                    g_kind g_space g_a g_num g_bidx g_hopen s /\
                                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                              UNPACK_GS_NONOVERLAP_TAC THEN
                              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
                                check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
                              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x166)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 358 = pc + 1804`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (4--5) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (6--10) THEN
                              ENSURES_FINAL_STATE_TAC THEN
                              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                              TRY_CONJS_TAC [
                                PRESERVE_EXT_BYTES_TAC;
                                EXPAND_TAC "pc_gs" THEN WORD_PC_TAC;
                                EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 403 = pc + 1849`];
                                PRESERVE_REG32_TAC ESI;
                                PRESERVE_REG32_TAC EDX;
                                ALL_TAC
                              ] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                              TRY (GS_VM_PRESERVE_TAC THEN NO_TAC) THEN
                              STACK_MAYCHANGE_TAC `480`;
                              (* Trampoline -> fn_poss *)
                              UNPACK_GS_NONOVERLAP_TAC THEN
                              MP_TAC (SPECL [`pc:num`; `fn_poss:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x739):int64`]
                                            EXT_TRAMPOLINE_DISPATCH) THEN
                              DISCH_THEN (fun dth ->
                                FIRST_ASSUM (fun cth ->
                                  if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_possible_contract")) (concl cth) then
                                    MP_TAC cth
                                  else fail()) THEN
                                DISCH_THEN (fun cth ->
                                  let pc_th = SPECL [`st2:A`; `g_a:int32`; `lbl:int32`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x739):int64`]
                                                    (REWRITE_RULE[ext_possible_contract] cth) in
                                  MP_TAC (ISPECL
                                    [`\s. read RDI s = vm /\ read ESI s = g_a /\ read EDX s = lbl /\ vm_mem (st2:A) s`;
                                     `\s. read RIP s = word (pc + 0x739) /\
                                          read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                          read RAX s = FST ((poss_f:A->int32->int32->int64#A) (st2:A) (g_a:int32) (lbl:int32)) /\
                                          (vm_mem:A->x86state->bool) (SND ((poss_f:A->int32->int32->int64#A) (st2:A) (g_a:int32) (lbl:int32))) s`;
                                     `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                                       MAYCHANGE SOME_FLAGS ,,
                                       MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 96)) (word 384), 384)] ,,
                                       ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask ,,
                                       MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                                  ANTS_TAC THENL [
                                    REPEAT CONJ_TAC THENL [
                                      NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN NONOVERLAPPING_TAC;
                                      NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN NONOVERLAPPING_TAC;
                                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                                      REPEAT CONJ_TAC THEN
                                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                      TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                                      TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                                      GS_VM_PRESERVE_TAC;
                                      BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] THEN TRAMP_ACCEPT_TAC "gs_poss1" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] (NORM_STACK_RULE pc_th))
                                    ];
                                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                                  ])) THEN
                              REPEAT CONJ_TAC THENL [
                                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN
                                REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
                                NORM_STACK_ASSUMS_TAC THEN
                                MAP_EVERY UNABBREV_TAC ["prc"; "st3"; "pr"] THEN ASM_REWRITE_TAC[] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN
                                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                GS_RO_PRESERVE_TAC
                              ]
                            ];
                            (* Branch on prc (+0x193) *)
                            ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
                              ASM_REWRITE_TAC[FST; SND] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x887`
                               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                    read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                    read RAX s = prc /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    (vm_mem:A->x86state->bool) (st3:A) s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                                ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x193)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 403 = pc + 1849`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                                GS_VM_PRESERVE_TAC;
                                GS_EPILOGUE_DISCHARGE_TAC
                              ];
                              ASM_CASES_TAC `prc:int64 = word 0` THENL [
                                (* Impossible -> advance + IH *)
                                ASM_REWRITE_TAC[] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x66f`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                      read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                      read RBX s = vm /\ read RBP s = ext /\
                                      read R12 s = word_zx (nxt:int32) /\ read R13 s = g /\
                                      read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                        nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                        sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                        g_kind g_space g_a g_num g_bidx g_hopen s /\
                                      (vm_mem:A->x86state->bool) (st3:A) s` THEN
                                CONJ_TAC THENL [
                                  ENSURES_SEQUENCE_TAC `pc + 0x7f4`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                        read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                        read RBX s = vm /\ read RBP s = ext /\
                                        read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                                        read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                          nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                          sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                          g_kind g_space g_a g_num g_bidx g_hopen s /\
                                        (vm_mem:A->x86state->bool) (st3:A) s` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN
                                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                                    ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x193)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 403 = pc + 1849`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [4] THEN
                                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`] THEN NO_TAC) THEN
                                    TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                                    GS_VM_PRESERVE_TAC;
                                    GS_STEP_ADVANCE_TAC
                                  ];
                                  SIMP_HALTS_ASSUM_TAC "gs_loop_halts" THEN
                                  FIRST_X_ASSUM (MP_TAC o SPECL
                                    [`pc:num`; `vm:int64`; `ext:int64`; `g:int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
                                     `slot_opened:int64`; `seen_ptr:int64`;
                                     `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                                     `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `nseen:num`;
                                     `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                                     `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
                                     `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
                                     `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                                     `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
                                     `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
                                     `bk_first:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
                                     `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`; `g_bidx:int32`; `g_hopen:int32`;
                                     `head_open:int32`; `bidx:int32`; `expected:int64`; `phase:int32`; `undet:int32`;
                                     `def_cnt:int64`; `nxt:int32`; `st3:A`;
                                     `stackpointer:int64`; `returnaddress:int64`;
                                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                                  GS_IH_DISCHARGE_TAC
                                ];
                                (* Possible -> refuted (return 0) *)
                                ASM_REWRITE_TAC[FST; SND] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x887`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                      read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                      read RAX s = word 0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      (vm_mem:A->x86state->bool) (st3:A) s` THEN
                                CONJ_TAC THENL [
                                  ENSURES_INIT_TAC "s0" THEN
                                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                                  ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x193)`
                                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 403 = pc + 1849`]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (4--5) THEN
                                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                  REPEAT CONJ_TAC THEN
                                  TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                  TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                                  GS_VM_PRESERVE_TAC;
                                  GS_EPILOGUE_DISCHARGE_TAC
                                ]
                              ]
                            ]
                          ]
                        ];
                        (* src != 0 (definite match!): .Lgs_definite (+0x202, pc + 0x7a8) *)
                        ASM_REWRITE_TAC[] THEN
                        ASM_CASES_TAC `g_kind:int32 = word 5` THENL [
                          (* G_ANY -> return 1 *)
                          ASM_REWRITE_TAC[FST; SND] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x887`
                           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                read RAX s = word 1 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                (vm_mem:A->x86state->bool) (st2:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                            ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x166)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 358 = pc + 1804`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (4--5) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (6--7) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                            GS_VM_PRESERVE_TAC;
                            GS_EPILOGUE_DISCHARGE_TAC
                          ];
                          (* Not ANY: G_COLLECT runs bsearch, others jump straight to incq def_cnt (+0x249) *)
                          ASM_REWRITE_TAC[] THEN
                          ASM_CASES_TAC `g_kind:int32 = word 9` THENL [
                            ASM_REWRITE_TAC[] THEN
                            SUBGOAL_THEN `val (expected:int64) = nseen` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
                            ASM_CASES_TAC `gs_bsearch_aux (val (expected:int64)) seen_fn (sl_id (cur:int32)) 0 (val expected)` THENL [
                              (* Found in seen[] -> inc def_cnt -> advance -> IH *)
                              ASM_REWRITE_TAC[] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x66f`
                               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                    read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                    read RBX s = vm /\ read RBP s = ext /\
                                    read R12 s = word_zx (nxt:int32) /\ read R13 s = g /\
                                    read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word_add (def_cnt:int64) (word 1) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                      nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                      sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                      g_kind g_space g_a g_num g_bidx g_hopen s /\
                                    (vm_mem:A->x86state->bool) (st2:A) s` THEN
                              CONJ_TAC THENL [
                                ENSURES_SEQUENCE_TAC `pc + 0x7ef`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                      read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                      read RBX s = vm /\ read RBP s = ext /\
                                      read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                                      read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                        nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                        sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                        g_kind g_space g_a g_num g_bidx g_hopen s /\
                                      (vm_mem:A->x86state->bool) (st2:A) s` THEN
                                CONJ_TAC THENL [
                                  ENSURES_SEQUENCE_TAC `pc + 0x7c9`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                        read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                        read R8 s = sl_id cur /\ read R9 s = seen_ptr /\
                                        read R10 s = word 0 /\ read R11 s = expected /\
                                        read RBX s = vm /\ read RBP s = ext /\
                                        read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                                        read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                          nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                          sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                          g_kind g_space g_a g_num g_bidx g_hopen s /\
                                        (vm_mem:A->x86state->bool) (st2:A) s` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN
                                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                                    FIRST_ASSUM (fun th ->
                                      if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                                        let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                                        STRIP_ASSUME_TAC d THEN
                                        STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                                      else fail()) THEN
                                    FOLD_SLP_TAC THEN
                                    ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x166)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 358 = pc + 1804`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (4--5) THEN
                                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (6--7) THEN
                                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--11) THEN
                                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 547 = pc + 1993`] THEN NO_TAC) THEN
                                    TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                                    GS_VM_PRESERVE_TAC;
                                    (* Invoke TCALC_X86_GS_BSEARCH *)
                                    MP_TAC (SPECL [`val (expected:int64)`; `pc + 0x5a6`; `seen_ptr:int64`; `nseen:num`;
                                                   `seen_fn:num->int64`; `(sl_id:int32->int64) (cur:int32)`; `0`; `val (expected:int64)`]
                                                  TCALC_X86_GS_BSEARCH) THEN
                                    ASM_REWRITE_TAC[SUB_0; LE_REFL; LE_0; WORD_VAL] THEN
                                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                    REPEAT CONJ_TAC THENL [
                                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                                      ASM_REWRITE_TAC[ARITH_RULE `(pc + 1446) + 547 = pc + 1993`] THEN
                                      CONJ_TAC THENL [
                                        MATCH_MP_TAC BYTES_LOADED_EXT_GUARD_SCAN THEN ASM_REWRITE_TAC[];
                                        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                                        SUBGOAL_THEN `~(seen_ptr:int64 = word 0)` ASSUME_TAC THENL
                                        [FIRST_ASSUM (fun h -> if is_imp (concl h) && lhand (concl h) = `g_kind:int32 = word 9`
                                                               then MESON_TAC[h; ASSUME `g_kind:int32 = word 9`; ASSUME `i < nseen`; ARITH_RULE `i < n ==> 0 < n`] else fail()); ALL_TAC] THEN
                                        FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
                                          check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
                                        ASM_SIMP_TAC[]
                                      ];
                                      SAFE_SUBSUMED_MAYCHANGE_TAC;
                                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                      SUBGOAL_THEN `read memory s1 = read memory s0`
                                        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
                                      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                                      ASM_REWRITE_TAC[ARITH_RULE `(pc + 1446) + 585 = pc + 2031`] THEN
                                      REPEAT CONJ_TAC THEN
                                      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                      TRY (MATCH_MP_TAC EXT_GUARD_SCAN_RO_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                      GS_VM_PRESERVE_TAC
                                    ]
                                  ];
                                  (* incq 0x10(%rsp) -> .Lgs_advance -> .Lgs_loop *)
                                  ENSURES_SEQUENCE_TAC `pc + 0x7f4`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                        read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                        read RBX s = vm /\ read RBP s = ext /\
                                        read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                                        read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word_add (def_cnt:int64) (word 1) /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                          nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                          sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                          g_kind g_space g_a g_num g_bidx g_hopen s /\
                                        (vm_mem:A->x86state->bool) (st2:A) s` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN
                                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                                    UNPACK_GS_NONOVERLAP_TAC THEN
                                    ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x249)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 585 = pc + 2031`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [1] THEN
                                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`] THEN NO_TAC) THEN
                                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                                    TRY (GS_VM_PRESERVE_TAC THEN NO_TAC) THEN
                                    STACK_MAYCHANGE_TAC `480`;
                                    GS_STEP_ADVANCE_TAC
                                  ]
                                ];
                                SIMP_HALTS_ASSUM_TAC "gs_loop_halts" THEN
                                FIRST_X_ASSUM (MP_TAC o SPECL
                                  [`pc:num`; `vm:int64`; `ext:int64`; `g:int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
                                   `slot_opened:int64`; `seen_ptr:int64`;
                                   `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                                   `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `nseen:num`;
                                   `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                                   `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
                                   `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
                                   `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                                   `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
                                   `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
                                   `bk_first:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
                                   `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`; `g_bidx:int32`; `g_hopen:int32`;
                                   `head_open:int32`; `bidx:int32`; `expected:int64`; `phase:int32`; `undet:int32`;
                                   `word_add (def_cnt:int64) (word 1)`; `nxt:int32`; `st2:A`;
                                   `stackpointer:int64`; `returnaddress:int64`;
                                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                                GS_IH_DISCHARGE_TAC
                              ];
                              (* Not found in seen[] -> bsearch lands at +0x2c4 -> return 0 *)
                              ASM_REWRITE_TAC[FST; SND] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x887`
                               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                    read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                    read RAX s = word 0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    (vm_mem:A->x86state->bool) (st2:A) s` THEN
                              CONJ_TAC THENL [
                                ENSURES_SEQUENCE_TAC `pc + 0x86a`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                      read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      (vm_mem:A->x86state->bool) (st2:A) s` THEN
                                CONJ_TAC THENL [
                                  ENSURES_SEQUENCE_TAC `pc + 0x7c9`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                        read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                        read R8 s = sl_id cur /\ read R9 s = seen_ptr /\
                                        read R10 s = word 0 /\ read R11 s = expected /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                          nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                          sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                          g_kind g_space g_a g_num g_bidx g_hopen s /\
                                        (vm_mem:A->x86state->bool) (st2:A) s` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN
                                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                                    FIRST_ASSUM (fun th ->
                                      if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                                        let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                                        STRIP_ASSUME_TAC d THEN
                                        STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                                      else fail()) THEN
                                    FOLD_SLP_TAC THEN
                                    ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x166)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 358 = pc + 1804`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (4--5) THEN
                                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (6--7) THEN
                                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--11) THEN
                                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 547 = pc + 1993`] THEN NO_TAC) THEN
                                    TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                                    GS_VM_PRESERVE_TAC;
                                    MP_TAC (SPECL [`val (expected:int64)`; `pc + 0x5a6`; `seen_ptr:int64`; `nseen:num`;
                                                   `seen_fn:num->int64`; `(sl_id:int32->int64) (cur:int32)`; `0`; `val (expected:int64)`]
                                                  TCALC_X86_GS_BSEARCH) THEN
                                    ASM_REWRITE_TAC[SUB_0; LE_REFL; LE_0; WORD_VAL] THEN
                                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                    REPEAT CONJ_TAC THENL [
                                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                                      ASM_REWRITE_TAC[ARITH_RULE `(pc + 1446) + 547 = pc + 1993`] THEN
                                      CONJ_TAC THENL [
                                        MATCH_MP_TAC BYTES_LOADED_EXT_GUARD_SCAN THEN ASM_REWRITE_TAC[];
                                        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                                        SUBGOAL_THEN `~(seen_ptr:int64 = word 0)` ASSUME_TAC THENL
                                        [FIRST_ASSUM (fun h -> if is_imp (concl h) && lhand (concl h) = `g_kind:int32 = word 9`
                                                               then MESON_TAC[h; ASSUME `g_kind:int32 = word 9`; ASSUME `i < nseen`; ARITH_RULE `i < n ==> 0 < n`] else fail()); ALL_TAC] THEN
                                        FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
                                          check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
                                        ASM_SIMP_TAC[]
                                      ];
                                      SAFE_SUBSUMED_MAYCHANGE_TAC;
                                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                      SUBGOAL_THEN `read memory s1 = read memory s0`
                                        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
                                      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                                      ASM_REWRITE_TAC[ARITH_RULE `(pc + 1446) + 708 = pc + 2154`] THEN
                                      REPEAT CONJ_TAC THEN
                                      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                      GS_VM_PRESERVE_TAC
                                    ]
                                  ];
                                  ENSURES_INIT_TAC "s0" THEN
                                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                                  ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x2c4)`
                                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 708 = pc + 2154`]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                  REPEAT CONJ_TAC THEN
                                  TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                  TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                                  GS_VM_PRESERVE_TAC
                                ];
                                GS_EPILOGUE_DISCHARGE_TAC
                              ]
                            ];
                            (* NONE/COUNT definite match -> inc def_cnt -> advance -> IH *)
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x66f`
                             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                  read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                  read RBX s = vm /\ read RBP s = ext /\
                                  read R12 s = word_zx (nxt:int32) /\ read R13 s = g /\
                                  read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word_add (def_cnt:int64) (word 1) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                    nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                    sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                    g_kind g_space g_a g_num g_bidx g_hopen s /\
                                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
                            CONJ_TAC THENL [
                              ENSURES_SEQUENCE_TAC `pc + 0x7f4`
                               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                    read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                    read RBX s = vm /\ read RBP s = ext /\
                                    read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                                    read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word_add (def_cnt:int64) (word 1) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                      nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                      sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                      g_kind g_space g_a g_num g_bidx g_hopen s /\
                                    (vm_mem:A->x86state->bool) (st2:A) s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                                UNPACK_GS_NONOVERLAP_TAC THEN
                                ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x166)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 358 = pc + 1804`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (4--5) THEN
                                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (6--7) THEN
                                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [8] THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`] THEN NO_TAC) THEN
                                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                                TRY (GS_VM_PRESERVE_TAC THEN NO_TAC) THEN
                                STACK_MAYCHANGE_TAC `480`;
                                GS_STEP_ADVANCE_TAC
                              ];
                              SIMP_HALTS_ASSUM_TAC "gs_loop_halts" THEN
                              FIRST_X_ASSUM (MP_TAC o SPECL
                                [`pc:num`; `vm:int64`; `ext:int64`; `g:int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
                                 `slot_opened:int64`; `seen_ptr:int64`;
                                 `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                                 `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `nseen:num`;
                                 `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                                 `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
                                 `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
                                 `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                                 `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
                                 `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
                                 `bk_first:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
                                 `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`; `g_bidx:int32`; `g_hopen:int32`;
                                 `head_open:int32`; `bidx:int32`; `expected:int64`; `phase:int32`; `undet:int32`;
                                 `word_add (def_cnt:int64) (word 1)`; `nxt:int32`; `st2:A`;
                                 `stackpointer:int64`; `returnaddress:int64`;
                                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                              GS_IH_DISCHARGE_TAC
                            ]
                          ]
                        ]
                      ]
                    ]
                  ];
                  (* @apply flag set -> return -7 (TC_NEEDS_HOST) *)
                  ASM_REWRITE_TAC[FST; SND] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x887`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub (stackpointer:int64) (word 88) /\
                        read RAX s = word 0xfffffffffffffff9 /\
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
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                    FIRST_ASSUM (fun th ->
                      if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                        let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                        STRIP_ASSUME_TAC d THEN
                        ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR] (MP (SPEC `g_a:int32` (el 17 (CONJUNCTS d))) (ASSUME `val (g_a:int32) < nnodes`))) THEN
                        ASSUME_TAC (REWRITE_RULE[EXT_NODE_FLAG_BSID_ADDR] (MP (SPEC `lbl:int32` (el 17 (CONJUNCTS d))) (ASSUME `val (lbl:int32) < nnodes`))) THEN
                        STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                      else fail()) THEN
                    FOLD_SLP_TAC THEN
                    ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x118)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 280 = pc + 1726`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--7) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_WORD_40_MUL_ZX32]) THEN
                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--11) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_WORD_40_MUL_ZX32]) THEN
                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [12] THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP]) THEN
                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (13--14) THEN
                    RESOLVE_RIP_TAC[EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP; WORD_SUBWORD_ZX32; VAL_EQ_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [15] THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                    GS_VM_PRESERVE_TAC;
                    GS_EPILOGUE_DISCHARGE_TAC
                  ]
                ];
                (* Schema slot (+0x1a7, pc + 0x74d) *)
                ASM_REWRITE_TAC[] THEN
                ASM_CASES_TAC `g_kind:int32 = word 5` THENL [
                  (* G_ANY skips schemas -> advance -> IH *)
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x66f`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub (stackpointer:int64) (word 88) /\
                        read RBX s = vm /\ read RBP s = ext /\
                        read R12 s = word_zx (nxt:int32) /\ read R13 s = g /\
                        read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                        read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                        read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                        read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                          nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                          sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                          g_kind g_space g_a g_num g_bidx g_hopen s /\
                        (vm_mem:A->x86state->bool) (st1:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc + 0x7f4`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub (stackpointer:int64) (word 88) /\
                          read RBX s = vm /\ read RBP s = ext /\
                          read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                          read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                          read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                          read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                            nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                            sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                            g_kind g_space g_a g_num g_bidx g_hopen s /\
                          (vm_mem:A->x86state->bool) (st1:A) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                      FIRST_ASSUM (fun th ->
                        if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                          let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                          STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                        else fail()) THEN
                      FOLD_SLP_TAC THEN
                      ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x118)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 280 = pc + 1726`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`] THEN NO_TAC) THEN
                      TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                      GS_VM_PRESERVE_TAC;
                      GS_STEP_ADVANCE_TAC
                    ];
                    SIMP_HALTS_ASSUM_TAC "gs_loop_halts" THEN
                    FIRST_X_ASSUM (MP_TAC o SPECL
                      [`pc:num`; `vm:int64`; `ext:int64`; `g:int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
                       `slot_opened:int64`; `seen_ptr:int64`;
                       `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                       `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `nseen:num`;
                       `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                       `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
                       `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
                       `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                       `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
                       `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
                       `bk_first:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
                       `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`; `g_bidx:int32`; `g_hopen:int32`;
                       `head_open:int32`; `bidx:int32`; `expected:int64`; `phase:int32`; `undet:int32`;
                       `def_cnt:int64`; `nxt:int32`; `st1:A`;
                       `stackpointer:int64`; `returnaddress:int64`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                    GS_IH_DISCHARGE_TAC
                  ];
                  (* Schema under NONE/COUNT/COLLECT: check slot_opened[cur] *)
                  ASM_REWRITE_TAC[] THEN
                  ASM_CASES_TAC `slot_opened:int64 = word 0 \/ val (nsl:int64) <= val (cur:int32) \/ (opened_fn:int32->int32) cur = word 0` THENL [
                    (* Missing pre-opened schema -> return -7 *)
                    ASM_REWRITE_TAC[FST; SND] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x887`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub (stackpointer:int64) (word 88) /\
                          read RAX s = word 0xfffffffffffffff9 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          (vm_mem:A->x86state->bool) (st1:A) s` THEN
                    CONJ_TAC THENL [
                      (let SCHEMA_HOST_START_TAC extra_s0_tac =
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                        FIRST_ASSUM (fun th ->
                          if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                            let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                            STRIP_ASSUME_TAC d THEN
                            STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`)) THEN
                            extra_s0_tac d
                          else fail()) THEN
                        FOLD_SLP_TAC THEN
                        ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x118)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 280 = pc + 1726`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] in
                      let SCHEMA_HOST_END_TAC =
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                        GS_VM_PRESERVE_TAC in
                      ASM_CASES_TAC `slot_opened:int64 = word 0` THENL [
                        SCHEMA_HOST_START_TAC (K ALL_TAC) THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--7) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [8] THEN
                        SCHEMA_HOST_END_TAC;
                        ASM_CASES_TAC `val (nsl:int64) <= val (cur:int32)` THENL [
                          SCHEMA_HOST_START_TAC (K ALL_TAC) THEN
                          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--7) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--10) THEN
                          RESOLVE_RIP_TAC[CMP64_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [11] THEN
                          SCHEMA_HOST_END_TAC;
                          SUBGOAL_THEN `val (cur:int32) < val (nsl:int64) /\ (opened_fn:int32->int32) cur = word 0` STRIP_ASSUME_TAC THENL
                          [LIGHT_MESON_TAC[ARITH_RULE `~(b <= a) <=> a < b`]; ALL_TAC] THEN
                          SCHEMA_HOST_START_TAC (fun d ->
                            ASSUME_TAC (REWRITE_RULE[SPEC `cur:int32` (GSYM VAL_WORD_ZX_32_64); ASSUME `(opened_fn:int32->int32) cur = word 0`]
                              (MP (SPEC `cur:int32` (MP (el 20 (CONJUNCTS d)) (ASSUME `~(slot_opened:int64 = word 0)`)))
                                  (ASSUME `val (cur:int32) < val (nsl:int64)`)))) THEN
                          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--7) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--10) THEN
                          RESOLVE_RIP_TAC[CMP64_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (11--13) THEN
                          RESOLVE_RIP_TAC[WORD_4_MUL_ZX32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [14] THEN
                          SCHEMA_HOST_END_TAC
                        ]
                      ]);
                      GS_EPILOGUE_DISCHARGE_TAC
                    ];
                    (* Pre-opened schema term available: call fn_possible -> set undet if != 0 -> advance -> IH *)
                    SUBGOAL_THEN `~(slot_opened:int64 = word 0) /\ val (cur:int32) < val (nsl:int64) /\ ~((opened_fn:int32->int32) cur = word 0)`
                      STRIP_ASSUME_TAC THENL [LIGHT_MESON_TAC[ARITH_RULE `~(b <= a) <=> a < b`]; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN
                    ABBREV_TAC `pr:int64#A = (poss_f:A->int32->int32->int64#A) (st1:A) (g_a:int32) ((opened_fn:int32->int32) (cur:int32))` THEN
                    ABBREV_TUPLE_TAC "pr" ["prc"; "st2"] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x793`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub (stackpointer:int64) (word 88) /\
                          read RAX s = prc /\
                          read RBX s = vm /\ read RBP s = ext /\
                          read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                          read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                          read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                          read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                            nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                            sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                            g_kind g_space g_a g_num g_bidx g_hopen s /\
                          (vm_mem:A->x86state->bool) (st2:A) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_SEQUENCE_TAC `pc:num`
                       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                            read RSP s = word_sub (stackpointer:int64) (word 96) /\
                            read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x793) /\
                            read R11 s = fn_poss /\ read RDI s = vm /\ read ESI s = g_a /\ read EDX s = opened_fn cur /\
                            read RBX s = vm /\ read RBP s = ext /\
                            read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                            read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                            read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                            read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                            read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                              nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                              sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                              g_kind g_space g_a g_num g_bidx g_hopen s /\
                            (vm_mem:A->x86state->bool) (st1:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                        UNPACK_GS_NONOVERLAP_TAC THEN
                        FIRST_ASSUM (fun th ->
                          if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                            let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                            STRIP_ASSUME_TAC d THEN
                            STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 18 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`)) THEN
                            ASSUME_TAC (REWRITE_RULE[SPEC `cur:int32` (GSYM VAL_WORD_ZX_32_64)]
                                          (MP (SPEC `cur:int32` (MP (el 20 (CONJUNCTS d)) (ASSUME `~(slot_opened:int64 = word 0)`)))
                                              (ASSUME `val (cur:int32) < val (nsl:int64)`)))
                          else fail()) THEN
                        FOLD_SLP_TAC THEN
                        ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x118)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 280 = pc + 1726`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--4) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (5--7) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (8--10) THEN
                        RESOLVE_RIP_TAC[CMP64_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (11--13) THEN
                        RESOLVE_RIP_TAC[WORD_4_MUL_ZX32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (14--17) THEN
                        ENSURES_FINAL_STATE_TAC THEN
                        ASM_REWRITE_TAC[WORD_4_MUL_ZX32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                        TRY_CONJS_TAC [
                          PRESERVE_EXT_BYTES_TAC;
                          EXPAND_TAC "pc_gs" THEN WORD_PC_TAC;
                          EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 493 = pc + 1939`];
                          PRESERVE_REG32_TAC ESI;
                          PRESERVE_REG32_TAC EDX;
                          ALL_TAC
                        ] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                        TRY (GS_VM_PRESERVE_TAC THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `480`;
                        (* Trampoline -> fn_poss *)
                        UNPACK_GS_NONOVERLAP_TAC THEN
                        MP_TAC (SPECL [`pc:num`; `fn_poss:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x793):int64`]
                                      EXT_TRAMPOLINE_DISPATCH) THEN
                        DISCH_THEN (fun dth ->
                          FIRST_ASSUM (fun cth ->
                            if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_possible_contract")) (concl cth) then
                              MP_TAC cth
                            else fail()) THEN
                          DISCH_THEN (fun cth ->
                            let pc_th = SPECL [`st1:A`; `g_a:int32`; `(opened_fn:int32->int32) (cur:int32)`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x793):int64`]
                                              (REWRITE_RULE[ext_possible_contract] cth) in
                            MP_TAC (ISPECL
                              [`\s. read RDI s = vm /\ read ESI s = g_a /\ read EDX s = (opened_fn:int32->int32) (cur:int32) /\ vm_mem (st1:A) s`;
                               `\s. read RIP s = word (pc + 0x793) /\
                                    read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                    read RAX s = FST ((poss_f:A->int32->int32->int64#A) (st1:A) (g_a:int32) ((opened_fn:int32->int32) (cur:int32))) /\
                                    (vm_mem:A->x86state->bool) (SND ((poss_f:A->int32->int32->int64#A) (st1:A) (g_a:int32) ((opened_fn:int32->int32) (cur:int32)))) s`;
                               `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                                 MAYCHANGE SOME_FLAGS ,,
                                 MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 96)) (word 384), 384)] ,,
                                 ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask ,,
                                 MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                            ANTS_TAC THENL [
                              REPEAT CONJ_TAC THENL [
                                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN NONOVERLAPPING_TAC;
                                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN NONOVERLAPPING_TAC;
                                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                                TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                                GS_VM_PRESERVE_TAC;
                                BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] THEN TRAMP_ACCEPT_TAC "gs_poss2" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] (NORM_STACK_RULE pc_th))
                              ];
                              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                            ])) THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                          MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                          NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN
                          REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
                          NORM_STACK_ASSUMS_TAC THEN
                          MAP_EVERY UNABBREV_TAC ["prc"; "st2"; "pr"] THEN ASM_REWRITE_TAC[] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN
                               PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          GS_RO_PRESERVE_TAC
                        ]
                      ];
                      (* Branch on schema prc (+0x1ed) *)
                      ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
                        ASM_REWRITE_TAC[FST; SND] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x887`
                         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                              read RSP s = word_sub (stackpointer:int64) (word 88) /\
                              read RAX s = prc /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              (vm_mem:A->x86state->bool) (st2:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                          ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x1ed)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 493 = pc + 1939`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                          TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
                          GS_VM_PRESERVE_TAC;
                          GS_EPILOGUE_DISCHARGE_TAC
                        ];
                        ASM_REWRITE_TAC[] THEN
                        ABBREV_TAC `undet':int32 = if prc:int64 = word 0 then undet else word 1` THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x66f`
                         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                              read RSP s = word_sub (stackpointer:int64) (word 88) /\
                              read RBX s = vm /\ read RBP s = ext /\
                              read R12 s = word_zx (nxt:int32) /\ read R13 s = g /\
                              read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                              read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet' /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                g_kind g_space g_a g_num g_bidx g_hopen s /\
                              (vm_mem:A->x86state->bool) (st2:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_SEQUENCE_TAC `pc + 0x7f4`
                           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                read RSP s = word_sub (stackpointer:int64) (word 88) /\
                                read RBX s = vm /\ read RBP s = ext /\
                                read R12 s = word_zx (cur:int32) /\ read R13 s = g /\
                                read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                                read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
                                read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase /\
                                read (memory :> bytes32 (word_sub stackpointer (word 76))) s = undet' /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                                  nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                                  sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                                  g_kind g_space g_a g_num g_bidx g_hopen s /\
                                (vm_mem:A->x86state->bool) (st2:A) s` THEN
                          CONJ_TAC THENL [
                            ASM_CASES_TAC `prc:int64 = word 0` THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x1ed)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 493 = pc + 1939`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                              ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "undet'" THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`] THEN NO_TAC) THEN
                              TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                              GS_VM_PRESERVE_TAC;
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                              UNPACK_GS_NONOVERLAP_TAC THEN
                              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x1ed)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 493 = pc + 1939`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (4--5) THEN
                              ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "undet'" THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 590 = pc + 2036`] THEN NO_TAC) THEN
                              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              TRY (GS_RO_PRESERVE_TAC THEN NO_TAC) THEN
                              TRY (GS_VM_PRESERVE_TAC THEN NO_TAC) THEN
                              STACK_MAYCHANGE_TAC `480`
                            ];
                            GS_STEP_ADVANCE_TAC
                          ];
                          SIMP_HALTS_ASSUM_TAC "gs_loop_halts" THEN
                          FIRST_X_ASSUM (MP_TAC o SPECL
                            [`pc:num`; `vm:int64`; `ext:int64`; `g:int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
                             `slot_opened:int64`; `seen_ptr:int64`;
                             `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                             `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `nseen:num`;
                             `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                             `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
                             `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
                             `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                             `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
                             `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
                             `bk_first:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
                             `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`; `g_bidx:int32`; `g_hopen:int32`;
                             `head_open:int32`; `bidx:int32`; `expected:int64`; `phase:int32`; `undet':int32`;
                             `def_cnt:int64`; `nxt:int32`; `st2:A`;
                             `stackpointer:int64`; `returnaddress:int64`;
                             `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                          GS_IH_DISCHARGE_TAC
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

(* Full entry-to-ret theorem for tcalc_x86_guard_scan_ext (Slice 7, off=0x5a6, 752B). *)
let TCALC_X86_GUARD_SCAN_EXT_CORRECT = prove
 (`!nsteps pc vm ext g nodes slots heads slot_opened seen_ptr
    bind_p env_p trail seen_buf work pairs
    nnodes nslots nheads nsl nseen capbind capenv captrail capwork mask
    fuel_en first_occ fn_same fn_poss fn_hb
    (vm_mem:A->x86state->bool) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
    (hb_idx_f:int32->int32) (hb_open_f:int32->int32)
    (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
    flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
    g_kind g_space g_a g_num g_bidx g_hopen (st:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      let bidx = if g_hopen = word 2 then hb_idx_f g_a else g_bidx in
      let head_open = if g_hopen = word 2 then hb_open_f g_a else g_hopen in
      let expected = if g_kind = word 2 \/ g_kind = word 9 then g_num else word 0 in
      let phase0 = if head_open = word 0 /\ bidx = word 0xffffffff then word 1 else word 0 in
      let cur0 = if ~(head_open = word 0) then first_occ
                 else if bidx = word 0xffffffff then bk_first (word 0)
                 else bk_first bidx in
      (~(g_kind = word 9 /\ ~(g_num = word 0) /\ seen_ptr = word 0)
       ==> gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
             flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
             bk_first slot_opened nsl opened_fn seen_fn g_kind g_space g_a
             head_open bidx expected phase0 (word 0) (word 0) cur0 st) /\
      ext_head_bucket_contract fn_hb vm hb_idx_f hb_open_f vm_mem /\
      ext_same_contract fn_same vm same_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      ext_possible_contract fn_poss vm poss_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
      (!st0:A s s'.
         vm_mem st0 s /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_sub stackpointer (word 480), 480)] ,,
          MAYCHANGE [events]) s s'
         ==> vm_mem st0 s') /\
      (!st0:A s s'.
         vm_mem st0 s /\
         read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_sub stackpointer (word 480), 480);
                     memory :> bytes (word_add vm (word 144), 8)] ,,
          MAYCHANGE [events]) s s'
         ==> vm_mem (vm_fuel_dec st0) s') /\
      val g_a < nnodes /\
      0 < nheads /\
      (head_open = word 0 /\ ~(bidx = word 0xffffffff) ==> val bidx < nheads) /\
      (cur0 = word 0xffffffff \/ val cur0 < nslots) /\
      (bk_first (word 0) = word 0xffffffff \/ val (bk_first (word 0)) < nslots) /\
      (!i:int32. val i < nslots
         ==> (sl_schema i = word 0 ==> val (sl_label i) < nnodes) /\
             (sl_next i = word 0xffffffff \/ val (sl_next i) < nslots) /\
             (sl_hnext i = word 0xffffffff \/ val (sl_hnext i) < nslots)) /\
      (g_kind = word 9 ==> val g_num = nseen) /\
      nseen < 2 EXP 62 /\ 8 * nseen <= 2 EXP 64 /\
      40 * nnodes <= 2 EXP 64 /\ 40 * nslots <= 2 EXP 64 /\ 16 * nheads <= 2 EXP 64 /\
      4 * val nsl <= 2 EXP 64 /\
      gs_nonoverlap pc vm ext g nodes slots heads slot_opened seen_ptr
                    bind_p env_p trail seen_buf work pairs
                    nnodes nslots nheads nsl nseen capbind capenv captrail capwork mask stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x5a6) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RDI s = vm /\ read RSI s = ext /\ read RDX s = g /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                   nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                   sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                   g_kind g_space g_a g_num g_bidx g_hopen s /\
                 vm_mem st s)
            (\s. let res = guard_scan_ext_spec nsteps fuel_en first_occ vm_fuel vm_fuel_dec
                             hb_idx_f hb_open_f same_f poss_f
                             flags_fn sl_id sl_label sl_schema sl_space sl_next sl_hnext
                             bk_first slot_opened nsl opened_fn seen_ptr seen_fn
                             g_kind g_space g_a g_num g_bidx g_hopen st in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST res /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem (SND res) s)
            (gs_write_frame stackpointer vm bind_p env_p trail seen_buf work pairs
                            capbind capenv captrail nnodes capwork mask)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[guard_scan_ext_spec; gs_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `expected:int64 = if g_kind:int32 = word 2 \/ g_kind = word 9 then g_num else word 0` THEN
  ABBREV_TAC `bidx:int32 = if g_hopen:int32 = word 2 then hb_idx_f (g_a:int32) else g_bidx` THEN
  ABBREV_TAC `head_open:int32 = if g_hopen:int32 = word 2 then hb_open_f (g_a:int32) else g_hopen` THEN
  ABBREV_TAC `phase0:int32 = if head_open:int32 = word 0 /\ bidx:int32 = word 0xffffffff then word 1 else word 0` THEN
  ABBREV_TAC `cur0:int32 = if ~(head_open:int32 = word 0) then first_occ
                           else if bidx:int32 = word 0xffffffff then bk_first (word 0:int32)
                           else bk_first bidx` THEN
  let GS_VM_PRES_ENTRY =
    FIRST_ASSUM (fun pth ->
      if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
         not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl pth)) &&
         not (can (find_term ((=) `vm_fuel:A->int64`)) (concl pth)) then
        MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
        STACK_MAYCHANGE_TAC `480`
      else fail()) in
  let GS_RO_PRES_ENTRY =
    MATCH_MP_TAC EXT_GUARD_SCAN_RO_PRESERVED THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`;
                          `work:int64`; `pairs:int64`; `capbind:num`; `capenv:num`; `captrail:int64`;
                          `capwork:int64`; `mask:int64`; `stackpointer:int64`; `s0:x86state`] THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[];
      REWRITE_TAC[gs_write_frame; ext_core_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `480`;
      FIRST_X_ASSUM (fun h ->
        if is_comb (concl h) && fst (strip_comb (concl h)) = `ext_guard_scan_ro_mem` then
          MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN (TRAMP_ACCEPT_TAC "gs_ro")
        else fail())
    ] in
  (* Early exit: G_COLLECT with nseen > 0 and seen_ptr = 0 -> return 0 *)
  ASM_CASES_TAC `g_kind:int32 = word 9 /\ ~(g_num:int64 = word 0) /\ seen_ptr:int64 = word 0` THENL [
    FIRST_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x887`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 88) /\
          read RAX s = word 0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
      UNPACK_GS_NONOVERLAP_TAC THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--18) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                      VAL_WORD; DIMINDEX_32; ARITH_RULE `~(9 MOD 2 EXP 32 = 2 MOD 2 EXP 32)`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (19--20) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (21--23) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (24--25) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (26--27) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (GS_VM_PRES_ENTRY THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `480`;
      MP_TAC (SPECL [`pc + 0x5a6`; `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                     `word 0:int64`] TCALC_X86_GS_EPILOGUE) THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[ARITH_RULE `(pc + 1446) + 737 = pc + 2183`] THEN
        MATCH_MP_TAC BYTES_LOADED_EXT_GUARD_SCAN THEN ASM_REWRITE_TAC[];
        SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN GS_VM_PRES_ENTRY
      ]
    ];
    (* Normal entry: Stage 1 (expected -> +0x064) -> Stage 2 (bucket -> +0x094) -> Stage 3 (cursor -> +0x0c9) -> TCALC_X86_GS_LOOP *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x66f`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 88) /\
          read RBX s = vm /\ read RBP s = ext /\
          read R12 s = word_zx (cur0:int32) /\ read R13 s = g /\
          read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
          read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
          read (memory :> bytes32 (word_sub stackpointer (word 80))) s = phase0 /\
          read (memory :> bytes32 (word_sub stackpointer (word 76))) s = word 0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
            nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
            sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
            g_kind g_space g_a g_num g_bidx g_hopen s /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      (* Stage 1: prologue + expected -> +0x064 (pc + 0x60a) *)
      ENSURES_SEQUENCE_TAC `pc + 0x60a`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 88) /\
            read RBX s = vm /\ read RBP s = ext /\ read R13 s = g /\
            read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 0 /\
            read (memory :> bytes32 (word_sub stackpointer (word 76))) s = word 0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
              nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
              sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
              g_kind g_space g_a g_num g_bidx g_hopen s /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        (let S1_FINISH_TAC =
          ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "expected" THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 100 = pc + 1546`] THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (GS_RO_PRES_ENTRY THEN NO_TAC) THEN
          TRY (GS_VM_PRES_ENTRY THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `480` in
        ASM_CASES_TAC `g_kind:int32 = word 2` THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
          UNPACK_GS_NONOVERLAP_TAC THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--18) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (19--20) THEN
          S1_FINISH_TAC;
          ASM_CASES_TAC `g_kind:int32 = word 9` THENL [
            ASM_CASES_TAC `g_num:int64 = word 0` THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
              UNPACK_GS_NONOVERLAP_TAC THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--18) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                              VAL_WORD; DIMINDEX_32; ARITH_RULE `~(9 MOD 2 EXP 32 = 2 MOD 2 EXP 32)`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (19--20) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (21--23) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [24] THEN
              S1_FINISH_TAC;
              SUBGOAL_THEN `~(seen_ptr:int64 = word 0)` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
              UNPACK_GS_NONOVERLAP_TAC THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--18) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ;
                              VAL_WORD; DIMINDEX_32; ARITH_RULE `~(9 MOD 2 EXP 32 = 2 MOD 2 EXP 32)`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (19--20) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (21--23) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (24--25) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (26--27) THEN
              S1_FINISH_TAC
            ];
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
            UNPACK_GS_NONOVERLAP_TAC THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--18) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (19--20) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [21] THEN
            S1_FINISH_TAC
          ]
        ]);
        (* Stage 2: resolve bucket -> +0x094 (pc + 0x63a), then Stage 3: init cursor -> +0x0c9 (pc + 0x66f) *)
        ENSURES_SEQUENCE_TAC `pc + 0x63a`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 88) /\
              read RBX s = vm /\ read RBP s = ext /\ read R13 s = g /\
              read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
              read (memory :> bytes32 (word_sub stackpointer (word 84))) s = bidx /\
              read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 0 /\
              read (memory :> bytes32 (word_sub stackpointer (word 76))) s = word 0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                g_kind g_space g_a g_num g_bidx g_hopen s /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ASM_CASES_TAC `g_hopen:int32 = word 2` THENL [
            (* Dynamic head_bucket via trampoline *)
            ENSURES_SEQUENCE_TAC `pc + 0x636`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 88) /\
                  read EAX s = bidx /\
                  read RBX s = vm /\ read RBP s = ext /\ read R13 s = g /\
                  read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = head_open /\
                  read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 0 /\
                  read (memory :> bytes32 (word_sub stackpointer (word 76))) s = word 0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                    nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                    sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                    g_kind g_space g_a g_num g_bidx g_hopen s /\
                  (vm_mem:A->x86state->bool) (st:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc:num`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub (stackpointer:int64) (word 96) /\
                    read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x636) /\
                    read R11 s = fn_hb /\ read RDI s = vm /\ read ESI s = g_a /\
                    read RDX s = word_sub (stackpointer:int64) (word 88) /\
                    read RBX s = vm /\ read RBP s = ext /\ read R13 s = g /\
                    read (memory :> bytes32 (word_sub stackpointer (word 80))) s = word 0 /\
                    read (memory :> bytes32 (word_sub stackpointer (word 76))) s = word 0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = expected /\
                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = g_kind /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    ext_guard_scan_ro_mem vm ext g nodes slots heads slot_opened seen_ptr
                      nnodes nslots nheads nsl nseen fuel_en first_occ fn_same fn_poss fn_hb flags_fn
                      sl_id sl_label sl_schema sl_space sl_next sl_hnext bk_first opened_fn seen_fn
                      g_kind g_space g_a g_num g_bidx g_hopen s /\
                    (vm_mem:A->x86state->bool) (st:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
                UNPACK_GS_NONOVERLAP_TAC THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x064)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 100 = pc + 1546`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--7) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                TRY_CONJS_TAC [
                  PRESERVE_EXT_BYTES_TAC;
                  EXPAND_TAC "pc_gs" THEN WORD_PC_TAC;
                  EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 144 = pc + 1590`];
                  PRESERVE_REG32_TAC ESI;
                  ALL_TAC
                ] THEN
                REPEAT CONJ_TAC THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (GS_RO_PRES_ENTRY THEN NO_TAC) THEN
                TRY (GS_VM_PRES_ENTRY THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `480`;
                (* Trampoline -> fn_hb *)
                UNPACK_GS_NONOVERLAP_TAC THEN
                MP_TAC (SPECL [`pc:num`; `fn_hb:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x636):int64`]
                              EXT_TRAMPOLINE_DISPATCH) THEN
                DISCH_THEN (fun dth ->
                  FIRST_ASSUM (fun cth ->
                    if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_head_bucket_contract")) (concl cth) then
                      MP_TAC cth
                    else fail()) THEN
                  DISCH_THEN (fun cth ->
                    let hbc = MP (SPECL [`st:A`; `g_a:int32`; `word_sub (stackpointer:int64) (word 88)`;
                                         `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x636):int64`]
                                        (REWRITE_RULE[ext_head_bucket_contract] cth))
                                 (prove (`nonoverlapping (word_sub (word_sub (stackpointer:int64) (word 96)) (word 64), 72)
                                                         (word_sub (stackpointer:int64) (word 88), 4)`,
                                         NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN NONOVERLAPPING_TAC)) in
                    MP_TAC (ISPECL
                      [`\s. read RDI s = vm /\ read ESI s = g_a /\ read RDX s = word_sub (stackpointer:int64) (word 88) /\ vm_mem (st:A) s`;
                       `\s. read RIP s = word (pc + 0x636) /\
                            read RSP s = word_sub (stackpointer:int64) (word 88) /\
                            read EAX s = (hb_idx_f:int32->int32) (g_a:int32) /\
                            read (memory :> bytes32 (word_sub (stackpointer:int64) (word 88))) s = (hb_open_f:int32->int32) (g_a:int32) /\
                            (vm_mem:A->x86state->bool) (st:A) s`;
                       `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                         MAYCHANGE SOME_FLAGS ,,
                         MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 96)) (word 64), 64);
                                    memory :> bytes (word_sub (stackpointer:int64) (word 88), 4)] ,,
                         MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                    ANTS_TAC THENL [
                      REPEAT CONJ_TAC THENL [
                        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN NONOVERLAPPING_TAC;
                        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN NONOVERLAPPING_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                        GS_VM_PRES_ENTRY;
                        BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN TRAMP_ACCEPT_TAC "gs_hb" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE hbc))
                      ];
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                    ])) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                  MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                  NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `480`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  NORM_STACK_ASSUMS_TAC THEN
                  UNABBREV_TAC "bidx" THEN UNABBREV_TAC "head_open" THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  GS_RO_PRES_ENTRY
                ]
              ];
              (* mov %eax, 0x4(%rsp) *)
              GHOST_INTRO_TAC `rax_v:int64` `read RAX` THEN
              ENSURES_INIT_TAC "s0" THEN
              EXTRACT_REG32_TAC `read EAX s0` EAX `read RAX s0` THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
              UNPACK_GS_NONOVERLAP_TAC THEN
              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x090)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 144 = pc + 1590`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [1] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 148 = pc + 1594`] THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (GS_RO_PRES_ENTRY THEN NO_TAC) THEN
              TRY (GS_VM_PRES_ENTRY THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `480`
            ];
            (* Precomputed head_open != 2 *)
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
            UNPACK_GS_NONOVERLAP_TAC THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x064)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 100 = pc + 1546`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--7) THEN
            ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "bidx" THEN UNABBREV_TAC "head_open" THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 148 = pc + 1594`] THEN NO_TAC) THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (GS_RO_PRES_ENTRY THEN NO_TAC) THEN
            TRY (GS_VM_PRES_ENTRY THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `480`
          ];
          (* Stage 3: init cursor (+0x094 -> +0x0c9) *)
          ASM_CASES_TAC `head_open:int32 = word 0` THENL [
            ASM_CASES_TAC `bidx:int32 = word 0xffffffff` THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
              UNPACK_GS_NONOVERLAP_TAC THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                  let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC d THEN
                  ASSUME_TAC (REWRITE_RULE[VAL_WORD_0; MULT_CLAUSES; WORD_ADD_0]
                    (MATCH_MP (REWRITE_RULE[VAL_WORD_0] (SPEC `word 0:int32` (el 19 (CONJUNCTS d)))) (ASSUME `0 < nheads`)))
                else fail()) THEN
              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x094)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 148 = pc + 1594`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--5) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (6--9) THEN
              ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "phase0" THEN UNABBREV_TAC "cur0" THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (GS_RO_PRES_ENTRY THEN NO_TAC) THEN
              TRY (GS_VM_PRES_ENTRY THEN NO_TAC) THEN
              (STACK_MAYCHANGE_TAC `480` ORELSE (fun (_, w) -> failwith ("Stage3a failed on: " ^ string_of_term w)));
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
              UNPACK_GS_NONOVERLAP_TAC THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th) then
                  let d = REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC d THEN
                  SUBGOAL_THEN `val (bidx:int32) < nheads`
                    (fun h -> ASSUME_TAC h THEN
                      ASSUME_TAC (REWRITE_RULE[GSYM GS_HEADS_BSID_ADDR] (MP (SPEC `bidx:int32` (el 19 (CONJUNCTS d))) h)))
                  THENL [LIGHT_MESON_TAC[]; ALL_TAC]
                else fail()) THEN
              ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x094)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 148 = pc + 1594`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (3--5) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (6--9) THEN
              ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "phase0" THEN UNABBREV_TAC "cur0" THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_DS_ADDR_NORM; GS_HEADS_BSID_ADDR] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (GS_RO_PRES_ENTRY THEN NO_TAC) THEN
              TRY (GS_VM_PRES_ENTRY THEN NO_TAC) THEN
              (STACK_MAYCHANGE_TAC `480` ORELSE (fun (_, w) -> failwith ("Stage3b failed on: " ^ string_of_term w)))
            ];
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_GUARD_SCAN) THEN
            UNPACK_GS_NONOVERLAP_TAC THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_guard_scan_ro_mem; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `ext_guard_scan_ro_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_gs = pc + 0x5a6` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x094)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 1446) + 148 = pc + 1594`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_GUARD_SCAN_EXT_EXEC [3] THEN
            ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "phase0" THEN UNABBREV_TAC "cur0" THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `480`)) THEN REWRITE_TAC (stack_frame_rews `480`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (GS_RO_PRES_ENTRY THEN NO_TAC) THEN
            TRY (GS_VM_PRES_ENTRY THEN NO_TAC) THEN
            (STACK_MAYCHANGE_TAC `480` ORELSE (fun (_, w) -> failwith ("Stage3c failed on: " ^ string_of_term w)))
          ]
        ]
      ];
      (* Invoke TCALC_X86_GS_LOOP *)
      MP_TAC (SPECL
        [`nsteps:num`; `pc:num`; `vm:int64`; `ext:int64`; `g:int64`; `nodes:int64`; `slots:int64`; `heads:int64`;
         `slot_opened:int64`; `seen_ptr:int64`;
         `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
         `nnodes:num`; `nslots:num`; `nheads:num`; `nsl:int64`; `nseen:num`;
         `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
         `fuel_en:int32`; `first_occ:int32`; `fn_same:int64`; `fn_poss:int64`; `fn_hb:int64`;
         `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
         `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
         `flags_fn:int32->byte`; `sl_id:int32->int64`; `sl_label:int32->int32`;
         `sl_schema:int32->int32`; `sl_space:int32->int32`; `sl_next:int32->int32`; `sl_hnext:int32->int32`;
         `bk_first:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
         `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`; `g_bidx:int32`; `g_hopen:int32`;
         `head_open:int32`; `bidx:int32`; `expected:int64`; `phase0:int32`; `word 0:int32`;
         `word 0:int64`; `cur0:int32`; `st:A`;
         `stackpointer:int64`; `returnaddress:int64`;
         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
        TCALC_X86_GS_LOOP) THEN
      REWRITE_TAC[gs_write_frame; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [
        REPEAT CONJ_TAC THEN
        TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
        ((DISCH_TAC THEN UNABBREV_TAC "expected" THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL [
            ASM_SIMP_TAC[];
            DISCH_TAC THEN
            SUBGOAL_THEN `~(g_num:int64 = word 0)` ASSUME_TAC THENL
            [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN LIGHT_MESON_TAC[ARITH_RULE `0 < n ==> ~(n = 0)`];
             LIGHT_MESON_TAC[]]
          ]) ORELSE
         (fun (_, w) -> failwith ("Stage4 ant failed on: " ^ string_of_term w)));
        IH_ENSURES_TAC
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_GUARD_SCAN_EXT_CORRECT (off=0x5a6, 752B)\n%!";;
