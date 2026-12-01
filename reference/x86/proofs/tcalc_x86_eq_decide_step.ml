(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_eq_decide_step           *)
(* Target: build/tcalc_x86_eq.o, section .text slice:                        *)
(*   Slice 21: [0x12ae .. 0x1563) (693 bytes, tcalc_x86_eq_decide_step)      *)
(* Composes Slices 3 (.Leq_undo), 14 (.Leq_cc_close), 16 (.Leq_unify_rat),   *)
(* 17 (.Leq_separated_rational), and 20 (.Leq_decide_guards) into the        *)
(* whole Phase-5 step decision theorem with exact rollback guarantees.       *)
(* ========================================================================= *)

let tcalc_x86_eq_decide_step_mc =
  assert_elf_slice "tcalc_x86_eq_decide_step_mc" tcalc_x86_core_object 0x12ae
[
  0x53;                                     (* 0x12ae (+0x000): push   %rbx *)
  0x55;                                     (* 0x12af (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x12b0 (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x12b2 (+0x004): push   %r13 *)
  0x41; 0x56;                               (* 0x12b4 (+0x006): push   %r14 *)
  0x41; 0x57;                               (* 0x12b6 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x38;                   (* 0x12b8 (+0x00a): sub    $0x38,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0x12bc (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                         (* 0x12bf (+0x011): mov    %rsi,%rbp *)
  0x49; 0x89; 0xd4;                         (* 0x12c2 (+0x014): mov    %rdx,%r12 *)
  0x48; 0x89; 0x4c; 0x24; 0x20;             (* 0x12c5 (+0x017): mov    %rcx,0x20(%rsp) *)
  0x48; 0x8b; 0x43; 0x70;                   (* 0x12ca (+0x01c): mov    0x70(%rbx),%rax *)
  0x48; 0x89; 0x04; 0x24;                   (* 0x12ce (+0x020): mov    %rax,(%rsp) *)
  0x48; 0x8b; 0x83; 0x90; 0x00; 0x00; 0x00; (* 0x12d2 (+0x024): mov    0x90(%rbx),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x08;             (* 0x12d9 (+0x02b): mov    %rax,0x8(%rsp) *)
  0x48; 0x8b; 0x43; 0x38;                   (* 0x12de (+0x030): mov    0x38(%rbx),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x10;             (* 0x12e2 (+0x034): mov    %rax,0x10(%rsp) *)
  0x48; 0x8b; 0x83; 0x88; 0x00; 0x00; 0x00; (* 0x12e7 (+0x039): mov    0x88(%rbx),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x18;             (* 0x12ee (+0x040): mov    %rax,0x18(%rsp) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x12f3 (+0x045): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x14;                               (* 0x12f7 (+0x049): je     0x130d (+0x05f) *)
  0x48; 0x89; 0xdf;                         (* 0x12f9 (+0x04b): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x12fc (+0x04e): mov    %rbp,%rsi *)
  0xe8; 0x89; 0xf3; 0xff; 0xff;             (* 0x12ff (+0x051): call   0x068d (cc_close) *)
  0x48; 0x85; 0xc0;                         (* 0x1304 (+0x056): test   %rax,%rax *)
  0x0f; 0x88; 0x10; 0x02; 0x00; 0x00;       (* 0x1307 (+0x059): js     0x151d (+0x26f) *)
  0x45; 0x31; 0xf6;                         (* 0x130d (+0x05f): xor    %r14d,%r14d *)
  0x4d; 0x8b; 0x7c; 0x24; 0x28;             (* 0x1310 (+0x062): mov    0x28(%r12),%r15 *)
  0x4d; 0x39; 0xfe;                         (* 0x1315 (+0x067): cmp    %r15,%r14 *)
  0x73; 0x2b;                               (* 0x1318 (+0x06a): jae    0x1345 (+0x097) *)
  0x49; 0x8b; 0x04; 0x24;                   (* 0x131a (+0x06c): mov    (%r12),%rax *)
  0x42; 0x8b; 0x14; 0xb0;                   (* 0x131e (+0x070): mov    (%rax,%r14,4),%edx *)
  0x49; 0x8b; 0x44; 0x24; 0x08;             (* 0x1322 (+0x074): mov    0x8(%r12),%rax *)
  0x42; 0x8b; 0x0c; 0xb0;                   (* 0x1327 (+0x079): mov    (%rax,%r14,4),%ecx *)
  0x48; 0x89; 0xdf;                         (* 0x132b (+0x07d): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x132e (+0x080): mov    %rbp,%rsi *)
  0xe8; 0x2b; 0xf8; 0xff; 0xff;             (* 0x1331 (+0x083): call   0x0b61 (unify_rational) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x1336 (+0x088): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xa4; 0x01; 0x00; 0x00;       (* 0x133a (+0x08c): jne    0x14e4 (+0x236) *)
  0x49; 0xff; 0xc6;                         (* 0x1340 (+0x092): inc    %r14 *)
  0xeb; 0xd0;                               (* 0x1343 (+0x095): jmp    0x1315 (+0x067) *)
  0x41; 0x83; 0x7c; 0x24; 0x48; 0x00;       (* 0x1345 (+0x097): cmpl   $0x0,0x48(%r12) *)
  0x0f; 0x85; 0xa2; 0x00; 0x00; 0x00;       (* 0x134b (+0x09d): jne    0x13f3 (+0x145) *)
  0x45; 0x31; 0xf6;                         (* 0x1351 (+0x0a3): xor    %r14d,%r14d *)
  0x4d; 0x8b; 0x7c; 0x24; 0x30;             (* 0x1354 (+0x0a6): mov    0x30(%r12),%r15 *)
  0x4d; 0x39; 0xfe;                         (* 0x1359 (+0x0ab): cmp    %r15,%r14 *)
  0x73; 0x28;                               (* 0x135c (+0x0ae): jae    0x1386 (+0x0d8) *)
  0x49; 0x8b; 0x44; 0x24; 0x10;             (* 0x135e (+0x0b0): mov    0x10(%r12),%rax *)
  0x42; 0x8b; 0x14; 0xf0;                   (* 0x1363 (+0x0b5): mov    (%rax,%r14,8),%edx *)
  0x42; 0x8b; 0x4c; 0xf0; 0x04;             (* 0x1367 (+0x0b9): mov    0x4(%rax,%r14,8),%ecx *)
  0x48; 0x89; 0xdf;                         (* 0x136c (+0x0be): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x136f (+0x0c1): mov    %rbp,%rsi *)
  0xe8; 0xea; 0xf7; 0xff; 0xff;             (* 0x1372 (+0x0c4): call   0x0b61 (unify_rational) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x1377 (+0x0c9): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x63; 0x01; 0x00; 0x00;       (* 0x137b (+0x0cd): jne    0x14e4 (+0x236) *)
  0x49; 0xff; 0xc6;                         (* 0x1381 (+0x0d3): inc    %r14 *)
  0xeb; 0xd3;                               (* 0x1384 (+0x0d6): jmp    0x1359 (+0x0ab) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x1386 (+0x0d8): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x14;                               (* 0x138a (+0x0dc): je     0x13a0 (+0x0f2) *)
  0x48; 0x89; 0xdf;                         (* 0x138c (+0x0de): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x138f (+0x0e1): mov    %rbp,%rsi *)
  0xe8; 0xf6; 0xf2; 0xff; 0xff;             (* 0x1392 (+0x0e4): call   0x068d (cc_close) *)
  0x48; 0x85; 0xc0;                         (* 0x1397 (+0x0e9): test   %rax,%rax *)
  0x0f; 0x88; 0x7d; 0x01; 0x00; 0x00;       (* 0x139a (+0x0ec): js     0x151d (+0x26f) *)
  0x49; 0x8b; 0x44; 0x24; 0x20;             (* 0x13a0 (+0x0f2): mov    0x20(%r12),%rax *)
  0x48; 0x89; 0x43; 0x38;                   (* 0x13a5 (+0x0f7): mov    %rax,0x38(%rbx) *)
  0x49; 0x8b; 0x44; 0x24; 0x40;             (* 0x13a9 (+0x0fb): mov    0x40(%r12),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00; (* 0x13ae (+0x100): mov    %rax,0x88(%rbx) *)
  0x48; 0x89; 0xdf;                         (* 0x13b5 (+0x107): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x13b8 (+0x10a): mov    %rbp,%rsi *)
  0xe8; 0x88; 0xfa; 0xff; 0xff;             (* 0x13bb (+0x10d): call   0x0e48 (separated_rational) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x13c0 (+0x112): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x1a; 0x01; 0x00; 0x00;       (* 0x13c4 (+0x116): jne    0x14e4 (+0x236) *)
  0x48; 0x89; 0xdf;                         (* 0x13ca (+0x11c): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x13cd (+0x11f): mov    %rbp,%rsi *)
  0x49; 0x8b; 0x54; 0x24; 0x18;             (* 0x13d0 (+0x122): mov    0x18(%r12),%rdx *)
  0x49; 0x8b; 0x4c; 0x24; 0x38;             (* 0x13d5 (+0x127): mov    0x38(%r12),%rcx *)
  0x4c; 0x8b; 0x44; 0x24; 0x20;             (* 0x13da (+0x12c): mov    0x20(%rsp),%r8 *)
  0xe8; 0x45; 0xfd; 0xff; 0xff;             (* 0x13df (+0x131): call   0x1129 (decide_guards) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x13e4 (+0x136): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xf6; 0x00; 0x00; 0x00;       (* 0x13e8 (+0x13a): jne    0x14e4 (+0x236) *)
  0xe9; 0xd3; 0x00; 0x00; 0x00;             (* 0x13ee (+0x140): jmp    0x14c6 (+0x218) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x13f3 (+0x145): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x14;                               (* 0x13f7 (+0x149): je     0x140d (+0x15f) *)
  0x48; 0x89; 0xdf;                         (* 0x13f9 (+0x14b): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x13fc (+0x14e): mov    %rbp,%rsi *)
  0xe8; 0x89; 0xf2; 0xff; 0xff;             (* 0x13ff (+0x151): call   0x068d (cc_close) *)
  0x48; 0x85; 0xc0;                         (* 0x1404 (+0x156): test   %rax,%rax *)
  0x0f; 0x88; 0x10; 0x01; 0x00; 0x00;       (* 0x1407 (+0x159): js     0x151d (+0x26f) *)
  0x48; 0xc7; 0x43; 0x38; 0x00; 0x00; 0x00; 0x00;       (* 0x140d (+0x15f): movq $0x0,0x38(%rbx) *)
  0x48; 0xc7; 0x83; 0x88; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; (* 0x1415 (+0x167): movq $0x0,0x88(%rbx) *)
  0x48; 0x89; 0xdf;                         (* 0x1420 (+0x172): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x1423 (+0x175): mov    %rbp,%rsi *)
  0xe8; 0x1d; 0xfa; 0xff; 0xff;             (* 0x1426 (+0x178): call   0x0e48 (separated_rational) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x142b (+0x17d): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xaf; 0x00; 0x00; 0x00;       (* 0x142f (+0x181): jne    0x14e4 (+0x236) *)
  0x48; 0x89; 0xdf;                         (* 0x1435 (+0x187): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x1438 (+0x18a): mov    %rbp,%rsi *)
  0x49; 0x8b; 0x54; 0x24; 0x18;             (* 0x143b (+0x18d): mov    0x18(%r12),%rdx *)
  0x49; 0x8b; 0x4c; 0x24; 0x38;             (* 0x1440 (+0x192): mov    0x38(%r12),%rcx *)
  0x4c; 0x8b; 0x44; 0x24; 0x20;             (* 0x1445 (+0x197): mov    0x20(%rsp),%r8 *)
  0xe8; 0xda; 0xfc; 0xff; 0xff;             (* 0x144a (+0x19c): call   0x1129 (decide_guards) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x144f (+0x1a1): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x8b; 0x00; 0x00; 0x00;       (* 0x1453 (+0x1a5): jne    0x14e4 (+0x236) *)
  0x45; 0x31; 0xf6;                         (* 0x1459 (+0x1ab): xor    %r14d,%r14d *)
  0x4d; 0x8b; 0x7c; 0x24; 0x30;             (* 0x145c (+0x1ae): mov    0x30(%r12),%r15 *)
  0x4d; 0x39; 0xfe;                         (* 0x1461 (+0x1b3): cmp    %r15,%r14 *)
  0x73; 0x24;                               (* 0x1464 (+0x1b6): jae    0x148a (+0x1dc) *)
  0x49; 0x8b; 0x44; 0x24; 0x10;             (* 0x1466 (+0x1b8): mov    0x10(%r12),%rax *)
  0x42; 0x8b; 0x14; 0xf0;                   (* 0x146b (+0x1bd): mov    (%rax,%r14,8),%edx *)
  0x42; 0x8b; 0x4c; 0xf0; 0x04;             (* 0x146f (+0x1c1): mov    0x4(%rax,%r14,8),%ecx *)
  0x48; 0x89; 0xdf;                         (* 0x1474 (+0x1c6): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x1477 (+0x1c9): mov    %rbp,%rsi *)
  0xe8; 0xe2; 0xf6; 0xff; 0xff;             (* 0x147a (+0x1cc): call   0x0b61 (unify_rational) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x147f (+0x1d1): cmp    $0x1,%rax *)
  0x75; 0x5f;                               (* 0x1483 (+0x1d5): jne    0x14e4 (+0x236) *)
  0x49; 0xff; 0xc6;                         (* 0x1485 (+0x1d7): inc    %r14 *)
  0xeb; 0xd7;                               (* 0x1488 (+0x1da): jmp    0x1461 (+0x1b3) *)
  0x83; 0x7d; 0x2c; 0x00;                   (* 0x148a (+0x1dc): cmpl   $0x0,0x2c(%rbp) *)
  0x74; 0x10;                               (* 0x148e (+0x1e0): je     0x14a0 (+0x1f2) *)
  0x48; 0x89; 0xdf;                         (* 0x1490 (+0x1e2): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x1493 (+0x1e5): mov    %rbp,%rsi *)
  0xe8; 0xf2; 0xf1; 0xff; 0xff;             (* 0x1496 (+0x1e8): call   0x068d (cc_close) *)
  0x48; 0x85; 0xc0;                         (* 0x149b (+0x1ed): test   %rax,%rax *)
  0x78; 0x7d;                               (* 0x149e (+0x1f0): js     0x151d (+0x26f) *)
  0x49; 0x8b; 0x44; 0x24; 0x20;             (* 0x14a0 (+0x1f2): mov    0x20(%r12),%rax *)
  0x48; 0x89; 0x43; 0x38;                   (* 0x14a5 (+0x1f7): mov    %rax,0x38(%rbx) *)
  0x49; 0x8b; 0x44; 0x24; 0x40;             (* 0x14a9 (+0x1fb): mov    0x40(%r12),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00; (* 0x14ae (+0x200): mov    %rax,0x88(%rbx) *)
  0x48; 0x89; 0xdf;                         (* 0x14b5 (+0x207): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x14b8 (+0x20a): mov    %rbp,%rsi *)
  0xe8; 0x88; 0xf9; 0xff; 0xff;             (* 0x14bb (+0x20d): call   0x0e48 (separated_rational) *)
  0x48; 0x83; 0xf8; 0x01;                   (* 0x14c0 (+0x212): cmp    $0x1,%rax *)
  0x75; 0x1e;                               (* 0x14c4 (+0x216): jne    0x14e4 (+0x236) *)
  0x48; 0x8b; 0x4c; 0x24; 0x10;             (* 0x14c6 (+0x218): mov    0x10(%rsp),%rcx *)
  0x48; 0x89; 0x4b; 0x38;                   (* 0x14cb (+0x21d): mov    %rcx,0x38(%rbx) *)
  0x48; 0x8b; 0x4c; 0x24; 0x18;             (* 0x14cf (+0x221): mov    0x18(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x88; 0x00; 0x00; 0x00; (* 0x14d4 (+0x226): mov    %rcx,0x88(%rbx) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x14db (+0x22d): mov    $0x1,%rax *)
  0xeb; 0x70;                               (* 0x14e2 (+0x234): jmp    0x1554 (+0x2a6) *)
  0x48; 0x83; 0xf8; 0xf8;                   (* 0x14e4 (+0x236): cmp    $-8,%rax *)
  0x74; 0x06;                               (* 0x14e8 (+0x23a): je     0x14f0 (+0x242) *)
  0x48; 0x83; 0xf8; 0xfd;                   (* 0x14ea (+0x23c): cmp    $-3,%rax *)
  0x7e; 0x2d;                               (* 0x14ee (+0x240): jle    0x151d (+0x26f) *)
  0x48; 0x89; 0x44; 0x24; 0x28;             (* 0x14f0 (+0x242): mov    %rax,0x28(%rsp) *)
  0x48; 0x89; 0xdf;                         (* 0x14f5 (+0x247): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x34; 0x24;                   (* 0x14f8 (+0x24a): mov    (%rsp),%rsi *)
  0xe8; 0x9a; 0xeb; 0xff; 0xff;             (* 0x14fc (+0x24e): call   0x009b (.Leq_undo) *)
  0x48; 0x8b; 0x4c; 0x24; 0x10;             (* 0x1501 (+0x253): mov    0x10(%rsp),%rcx *)
  0x48; 0x89; 0x4b; 0x38;                   (* 0x1506 (+0x258): mov    %rcx,0x38(%rbx) *)
  0x48; 0x8b; 0x4c; 0x24; 0x18;             (* 0x150a (+0x25c): mov    0x18(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x88; 0x00; 0x00; 0x00; (* 0x150f (+0x261): mov    %rcx,0x88(%rbx) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;             (* 0x1516 (+0x268): mov    0x28(%rsp),%rax *)
  0xeb; 0x37;                               (* 0x151b (+0x26d): jmp    0x1554 (+0x2a6) *)
  0x48; 0x89; 0x44; 0x24; 0x28;             (* 0x151d (+0x26f): mov    %rax,0x28(%rsp) *)
  0x48; 0x89; 0xdf;                         (* 0x1522 (+0x274): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x34; 0x24;                   (* 0x1525 (+0x277): mov    (%rsp),%rsi *)
  0xe8; 0x6d; 0xeb; 0xff; 0xff;             (* 0x1529 (+0x27b): call   0x009b (.Leq_undo) *)
  0x48; 0x8b; 0x4c; 0x24; 0x08;             (* 0x152e (+0x280): mov    0x8(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x00; 0x00; 0x00; (* 0x1533 (+0x285): mov    %rcx,0x90(%rbx) *)
  0x48; 0x8b; 0x4c; 0x24; 0x10;             (* 0x153a (+0x28c): mov    0x10(%rsp),%rcx *)
  0x48; 0x89; 0x4b; 0x38;                   (* 0x153f (+0x291): mov    %rcx,0x38(%rbx) *)
  0x48; 0x8b; 0x4c; 0x24; 0x18;             (* 0x1543 (+0x295): mov    0x18(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x88; 0x00; 0x00; 0x00; (* 0x1548 (+0x29a): mov    %rcx,0x88(%rbx) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;             (* 0x154f (+0x2a1): mov    0x28(%rsp),%rax *)
  0x48; 0x83; 0xc4; 0x38;                   (* 0x1554 (+0x2a6): add    $0x38,%rsp *)
  0x41; 0x5f;                               (* 0x1558 (+0x2aa): pop    %r15 *)
  0x41; 0x5e;                               (* 0x155a (+0x2ac): pop    %r14 *)
  0x41; 0x5d;                               (* 0x155c (+0x2ae): pop    %r13 *)
  0x41; 0x5c;                               (* 0x155e (+0x2b0): pop    %r12 *)
  0x5d;                                     (* 0x1560 (+0x2b2): pop    %rbp *)
  0x5b;                                     (* 0x1561 (+0x2b3): pop    %rbx *)
  0xc3                                      (* 0x1562 (+0x2b4): ret *)
];;

let TCALC_X86_EQ_DECIDE_STEP_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_decide_step_mc;;
let BYTES_LOADED_EQ_DECIDE_STEP =
  prove_eq_slice_loaded 0x12ae tcalc_x86_eq_decide_step_mc;;

(* ========================================================================= *)
(* Direct-call contracts for Slices 3, 14, 16, 17, 20                        *)
(* ========================================================================= *)

let eq_undo_contract = new_definition
 `eq_undo_contract (pc:num) (vm:int64) (undo_f:A->int64->A)
                   (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A mark:int64 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RIP s = word (pc + 0x009b) /\
             read RSP s = stk_p /\
             read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = vm /\ read RSI s = mark /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem (undo_f st mark) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let eq_cc_close_contract = new_definition
 `eq_cc_close_contract (pc:num) (vm:int64) (eqv:int64)
                       (cc_f:A->int64#A)
                       (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RIP s = word (pc + 0x068d) /\
             read RSP s = stk_p /\
             read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = vm /\ read RSI s = eqv /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (cc_f st) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem (SND (cc_f st)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word 144), 144)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let eq_unify_contract = new_definition
 `eq_unify_contract (pc:num) (vm:int64) (eqv:int64)
                    (unify_f:A->int32->int32->int64#A)
                    (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RIP s = word (pc + 0x0b61) /\
             read RSP s = stk_p /\
             read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (unify_f st a b) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem (SND (unify_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word 224), 224)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let eq_sep_contract = new_definition
 `eq_sep_contract (pc:num) (vm:int64) (eqv:int64)
                  (sep_f:A->int64#A)
                  (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RIP s = word (pc + 0x0e48) /\
             read RSP s = stk_p /\
             read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = vm /\ read RSI s = eqv /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (sep_f st) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem (SND (sep_f st)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word 160), 160)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let eq_decide_guards_contract = new_definition
 `eq_decide_guards_contract (pc:num) (vm:int64) (eqv:int64)
                            (guards:int64) (nguards:int64) (out_fail:int64)
                            (guards_f:A->int64#bool#num#A)
                            (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A out_fail0:int64 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RIP s = word (pc + 0x1129) /\
             read RSP s = stk_p /\
             read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = vm /\ read RSI s = eqv /\
             read RDX s = guards /\ read RCX s = nguards /\ read R8 s = out_fail /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
             vm_mem st s)
        (\s. let res = guards_f st in
             read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST res /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             (~(out_fail = word 0)
              ==> read (memory :> bytes64 out_fail) s =
                  if FST (SND res) then word (FST (SND (SND res))) else out_fail0) /\
             vm_mem (SND (SND (SND res))) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word 448), 448);
                    memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

(* Concrete linking theorems: verified Slices 19 & 20 directly meet their contracts *)
let TCALC_X86_EQ_GUARD_SCAN_MEETS_CONTRACT = prove
 (`!pc vm eqv guards (nguards:int64) slots slot_opened seen_ptr_fn
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nslots nsl nseen_fn nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    fuel_en first_occ sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn_arr
    g_kind g_space g_a g_num nsteps_fn
    vm_mem vm_fuel vm_fuel_dec same_f poss_f sp_lo.
     eq_same_contract pc vm eqv same_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_poss_contract pc vm eqv poss_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
     (!st0:A i s. i < val nguards /\ vm_mem st0 s
        ==> eq_gs_ro_mem vm eqv (word_add guards (word (40 * i))) slots slot_opened (seen_ptr_fn i)
              nslots nsl (nseen_fn i) fuel_en first_occ sl_id sl_label sl_schema sl_space sl_next
              opened_fn (seen_fn_arr i) (g_kind i) (g_space i) (g_a i) (g_num i) s) /\
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp_lo (word 352), 352)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     (!st0:A s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp_lo (word 352), 352);
                    memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (vm_fuel_dec st0) s') /\
     (first_occ = word 0xffffffff \/ val first_occ < nslots) /\
     (!j:int32. val j < nslots ==> sl_next j = word 0xffffffff \/ val (sl_next j) < nslots) /\
     40 * nslots <= 2 EXP 64 /\ 4 * val nsl <= 2 EXP 64 /\
     (!i:num. i < val nguards
        ==> (g_kind i = word 9 ==> val (g_num i) = nseen_fn i) /\
            nseen_fn i < 2 EXP 62 /\ 8 * nseen_fn i <= 2 EXP 64 /\
            eq_gs_nonoverlap pc vm eqv (word_add guards (word (40 * i))) slots slot_opened (seen_ptr_fn i)
              bind_p env_p trail_p seen work pairs uf active_apps touched
              nslots nsl (nseen_fn i) nnodes capbind capenv captrail capwork mask cap_uf cc_ok sp_lo) /\
     (!st0:A i. i < val nguards
        ==> eq_gs_loop_halts (nsteps_fn i) fuel_en vm_fuel vm_fuel_dec same_f poss_f
              sl_id sl_label sl_schema sl_space sl_next
              slot_opened nsl opened_fn (seen_fn_arr i) (g_kind i) (g_space i) (g_a i) (g_num i)
              (word 0) (word 0) first_occ st0)
     ==> !st:A i:num ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
           i < val nguards
           ==> ensures x86
                 (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RIP s = word (pc + 0x0f46) /\
                      read RSP s = sp_lo /\
                      read (memory :> bytes64 sp_lo) s = ret /\
                      read RDI s = vm /\ read RSI s = eqv /\
                      read RDX s = word_add guards (word (40 * i)) /\
                      read RBX s = rbx0 /\ read RBP s = rbp0 /\
                      read R12 s = r12_0 /\ read R13 s = r13_0 /\
                      read R14 s = r14_0 /\ read R15 s = r15_0 /\
                      vm_mem st s)
                 (\s. let res = eq_guard_scan_spec (nsteps_fn i) fuel_en first_occ vm_fuel vm_fuel_dec same_f poss_f
                                  sl_id sl_label sl_schema sl_space sl_next
                                  slot_opened nsl opened_fn (seen_ptr_fn i) (seen_fn_arr i)
                                  (g_kind i) (g_space i) (g_a i) (g_num i) st in
                      read RIP s = ret /\
                      read RSP s = word_add sp_lo (word 8) /\
                      read RAX s = FST res /\
                      read RBX s = rbx0 /\ read RBP s = rbp0 /\
                      read R12 s = r12_0 /\ read R13 s = r13_0 /\
                      read R14 s = r14_0 /\ read R15 s = r15_0 /\
                      vm_mem (SND res) s)
                 (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
                  MAYCHANGE SOME_FLAGS ,,
                  MAYCHANGE [memory :> bytes (word_sub sp_lo (word 352), 352)] ,,
                  eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                              nnodes capbind capenv captrail capwork mask cap_uf cc_ok ,,
                  MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPECL
    [`(nsteps_fn:num->num) i`; `pc:num`; `vm:int64`; `eqv:int64`;
     `word_add guards (word (40 * i)):int64`; `slots:int64`; `slot_opened:int64`;
     `(seen_ptr_fn:num->int64) i`;
     `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
     `uf:int64`; `active_apps:int64`; `touched:int64`;
     `nslots:num`; `nsl:int64`; `(nseen_fn:num->num) i`;
     `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
     `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
     `fuel_en:int32`; `first_occ:int32`;
     `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
     `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
     `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
     `sl_space:int32->int32`; `sl_next:int32->int32`;
     `opened_fn:int32->int32`; `(seen_fn_arr:num->num->int64) i`;
     `(g_kind:num->int32) i`; `(g_space:num->int32) i`; `(g_a:num->int32) i`; `(g_num:num->int64) i`;
     `st:A`;
     `sp_lo:int64`; `ret:int64`;
     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
    TCALC_X86_EQ_GUARD_SCAN_CORRECT) THEN
  ANTS_TAC THENL [
    REWRITE_TAC[eq_guard_scan_halts] THEN REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[COND_ID];
    ALL_TAC
  ] THEN
  REWRITE_TAC[eq_gs_write_frame] THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
  REPEAT CONJ_TAC THENL [
    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (fun th ->
      if is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_gs_ro_mem")) (concl th) then
        MATCH_MP_TAC (SPECL [`st:A`; `i:num`; `s:x86state`] th) THEN ASM_REWRITE_TAC[]
      else fail());
    MATCH_ACCEPT_TAC SUBSUMED_REFL;
    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
  ]);;

let TCALC_X86_EQ_DECIDE_GUARDS_MEETS_CONTRACT = prove
 (`!pc vm eqv guards nguards out_fail
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    vm_mem same_f poss_f arith_f scan_f
    g_kind g_a g_b sp_lo.
     40 * val nguards <= 2 EXP 64 /\
     (!st0:A a b. ~(FST (poss_f st0 a b) = word 0xffffffffffffffff)) /\
     eq_same_contract pc vm eqv same_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_poss_contract pc vm eqv poss_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_arith_contract pc vm arith_f vm_mem /\
     eq_guard_scan_contract pc vm eqv guards nguards scan_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     (!st0:A s. vm_mem st0 s ==> eq_dg_ro_mem guards nguards g_kind g_a g_b s) /\
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp_lo (word 448), 448);
                    memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     eq_dg_nonoverlap pc vm eqv guards nguards out_fail
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nnodes capbind capenv captrail capwork mask cap_uf cc_ok sp_lo
     ==> !st:A out_fail0:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
           ensures x86
             (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RIP s = word (pc + 0x1129) /\
                  read RSP s = sp_lo /\
                  read (memory :> bytes64 sp_lo) s = ret /\
                  read RDI s = vm /\ read RSI s = eqv /\
                  read RDX s = guards /\ read RCX s = nguards /\ read R8 s = out_fail /\
                  read RBX s = rbx0 /\ read RBP s = rbp0 /\
                  read R12 s = r12_0 /\ read R13 s = r13_0 /\
                  read R14 s = r14_0 /\ read R15 s = r15_0 /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  vm_mem st s)
             (\s. let res = eq_decide_guards_spec same_f poss_f arith_f scan_f g_kind g_a g_b nguards st in
                  read RIP s = ret /\
                  read RSP s = word_add sp_lo (word 8) /\
                  read RAX s = FST res /\
                  read RBX s = rbx0 /\ read RBP s = rbp0 /\
                  read R12 s = r12_0 /\ read R13 s = r13_0 /\
                  read R14 s = r14_0 /\ read R15 s = r15_0 /\
                  (~(out_fail = word 0)
                   ==> read (memory :> bytes64 out_fail) s =
                       if FST (SND res) then word (FST (SND (SND res))) else out_fail0) /\
                  vm_mem (SND (SND (SND res))) s)
             (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
              MAYCHANGE SOME_FLAGS ,,
              MAYCHANGE [memory :> bytes (word_sub sp_lo (word 448), 448);
                         memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
              eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                          nnodes capbind capenv captrail capwork mask cap_uf cc_ok ,,
              MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL
    [`pc:num`; `vm:int64`; `eqv:int64`; `guards:int64`; `nguards:int64`; `out_fail:int64`; `out_fail0:int64`;
     `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
     `uf:int64`; `active_apps:int64`; `touched:int64`;
     `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
     `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
     `vm_mem:A->x86state->bool`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
     `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
     `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`; `st:A`;
     `sp_lo:int64`; `ret:int64`;
     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
    TCALC_X86_EQ_DECIDE_GUARDS_CORRECT) THEN
  ASM_REWRITE_TAC[eq_dg_write_frame] THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
  REPEAT CONJ_TAC THENL [
    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (fun th ->
      if is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_dg_ro_mem")) (concl th) then
        MATCH_MP_TAC (SPECL [`st:A`; `s:x86state`] th) THEN ASM_REWRITE_TAC[]
      else fail());
    MATCH_ACCEPT_TAC SUBSUMED_REFL;
    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
  ]);;

(* ========================================================================= *)
(* Read-only step memory, frame, non-overlap, and pure specification         *)
(* ========================================================================= *)

let eq_step_ro_mem = new_definition
 `eq_step_ro_mem (eqv:int64) (step:int64)
               (pat:int64) (lab:int64) (tells:int64) (guards:int64) (apart:int64)
               (nuse:int64) (ntells:int64) (nguards:int64) (napart:int64)
               (ask_cut:int32) (bubble_en:int32)
               (pat_fn:num->int32) (lab_fn:num->int32)
               (tell_l:num->int32) (tell_r:num->int32) (s:x86state) <=>
    read (memory :> bytes32 (word_add eqv (word 44))) s = bubble_en /\
    read (memory :> bytes64 step) s = pat /\
    read (memory :> bytes64 (word_add step (word 8))) s = lab /\
    read (memory :> bytes64 (word_add step (word 16))) s = tells /\
    read (memory :> bytes64 (word_add step (word 24))) s = guards /\
    read (memory :> bytes64 (word_add step (word 32))) s = apart /\
    read (memory :> bytes64 (word_add step (word 40))) s = nuse /\
    read (memory :> bytes64 (word_add step (word 48))) s = ntells /\
    read (memory :> bytes64 (word_add step (word 56))) s = nguards /\
    read (memory :> bytes64 (word_add step (word 64))) s = napart /\
    read (memory :> bytes32 (word_add step (word 72))) s = ask_cut /\
    (!i:num. i < val nuse
       ==> read (memory :> bytes32 (word_add pat (word (4 * i)))) s = pat_fn i /\
           read (memory :> bytes32 (word_add lab (word (4 * i)))) s = lab_fn i) /\
    (!i:num. i < val ntells
       ==> read (memory :> bytes32 (word_add tells (word (8 * i)))) s = tell_l i /\
           read (memory :> bytes32 (word_add tells (word (8 * i + 4)))) s = tell_r i)`;;
let () = ro_mem_defs := eq_step_ro_mem :: !ro_mem_defs;;

let eq_ds_write_frame = new_definition
 `eq_ds_write_frame (stackpointer:int64) (out_fail:int64) (vm:int64)
                    (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                    (work:int64) (pairs:int64) (uf:int64) (active_apps:int64) (touched:int64)
                    (nnodes:int32) (capbind:int32) (capenv:int32) (captrail:num)
                    (capwork:int64) (mask:int64) (cap_uf:int64) (cc_ok:bool) =
    MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes (word_sub stackpointer (word 560), 560);
               memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
    eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                nnodes capbind capenv captrail capwork mask cap_uf cc_ok ,,
    MAYCHANGE [events]`;;

let eq_ds_nonoverlap = new_definition
 `eq_ds_nonoverlap (pc:num) (vm:int64) (eqv:int64) (step:int64)
                   (pat:int64) (lab:int64) (tells:int64) (out_fail:int64)
                   (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                   (work:int64) (pairs:int64) (uf:int64) (active_apps:int64) (touched:int64)
                   (nuse:int64) (ntells:int64)
                   (nnodes:int32) (capbind:int32) (capenv:int32) (captrail:num)
                   (capwork:int64) (mask:int64) (cap_uf:int64) (cc_ok:bool)
                   (stackpointer:int64) <=>
    let code_r = (word pc:int64, 5475) in
    let sp_r = (word_sub stackpointer (word 560), 568) in
    let vm_r = (vm, 232) in
    let eqv_r = (eqv, 96) in
    let step_r = (step, 80) in
    let pat_r = (pat, 4 * val nuse) in
    let lab_r = (lab, 4 * val nuse) in
    let tells_r = (tells, 8 * val ntells) in
    let b_r = (bind_p, 4 * val capbind) in
    let e_r = (env_p, 4 * val capenv) in
    let t_r = (trail_p, 8 * captrail) in
    let s_r = (seen, 4 * val nnodes) in
    let w_r = (work, 4 * val capwork) in
    let p_r = (pairs, 16 * (val mask + 1)) in
    let u_r = (uf, if cc_ok then 4 * val cap_uf else 0) in
    let a_r = (active_apps, if cc_ok then 4 * val cap_uf else 0) in
    let tc_r = (touched, if cc_ok then 4 * val cap_uf else 0) in
    nonoverlapping code_r sp_r /\ nonoverlapping code_r vm_r /\
    nonoverlapping code_r b_r /\ nonoverlapping code_r e_r /\ nonoverlapping code_r t_r /\
    nonoverlapping code_r s_r /\ nonoverlapping code_r w_r /\ nonoverlapping code_r p_r /\
    nonoverlapping code_r u_r /\ nonoverlapping code_r a_r /\ nonoverlapping code_r tc_r /\
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r eqv_r /\ nonoverlapping sp_r step_r /\
    nonoverlapping sp_r pat_r /\ nonoverlapping sp_r lab_r /\ nonoverlapping sp_r tells_r /\
    nonoverlapping sp_r b_r /\ nonoverlapping sp_r e_r /\ nonoverlapping sp_r t_r /\
    nonoverlapping sp_r s_r /\ nonoverlapping sp_r w_r /\ nonoverlapping sp_r p_r /\
    nonoverlapping sp_r u_r /\ nonoverlapping sp_r a_r /\ nonoverlapping sp_r tc_r /\
    nonoverlapping vm_r eqv_r /\ nonoverlapping vm_r step_r /\
    nonoverlapping vm_r pat_r /\ nonoverlapping vm_r lab_r /\ nonoverlapping vm_r tells_r /\
    nonoverlapping vm_r b_r /\ nonoverlapping vm_r e_r /\ nonoverlapping vm_r t_r /\
    nonoverlapping vm_r s_r /\ nonoverlapping vm_r w_r /\ nonoverlapping vm_r p_r /\
    nonoverlapping vm_r u_r /\ nonoverlapping vm_r a_r /\ nonoverlapping vm_r tc_r /\
    nonoverlapping eqv_r b_r /\ nonoverlapping eqv_r e_r /\ nonoverlapping eqv_r t_r /\
    nonoverlapping eqv_r s_r /\ nonoverlapping eqv_r w_r /\ nonoverlapping eqv_r p_r /\
    nonoverlapping eqv_r u_r /\ nonoverlapping eqv_r a_r /\ nonoverlapping eqv_r tc_r /\
    nonoverlapping step_r b_r /\ nonoverlapping step_r e_r /\ nonoverlapping step_r t_r /\
    nonoverlapping step_r s_r /\ nonoverlapping step_r w_r /\ nonoverlapping step_r p_r /\
    nonoverlapping step_r u_r /\ nonoverlapping step_r a_r /\ nonoverlapping step_r tc_r /\
    nonoverlapping pat_r b_r /\ nonoverlapping pat_r e_r /\ nonoverlapping pat_r t_r /\
    nonoverlapping pat_r s_r /\ nonoverlapping pat_r w_r /\ nonoverlapping pat_r p_r /\
    nonoverlapping pat_r u_r /\ nonoverlapping pat_r a_r /\ nonoverlapping pat_r tc_r /\
    nonoverlapping lab_r b_r /\ nonoverlapping lab_r e_r /\ nonoverlapping lab_r t_r /\
    nonoverlapping lab_r s_r /\ nonoverlapping lab_r w_r /\ nonoverlapping lab_r p_r /\
    nonoverlapping lab_r u_r /\ nonoverlapping lab_r a_r /\ nonoverlapping lab_r tc_r /\
    nonoverlapping tells_r b_r /\ nonoverlapping tells_r e_r /\ nonoverlapping tells_r t_r /\
    nonoverlapping tells_r s_r /\ nonoverlapping tells_r w_r /\ nonoverlapping tells_r p_r /\
    nonoverlapping tells_r u_r /\ nonoverlapping tells_r a_r /\ nonoverlapping tells_r tc_r /\
    (~(out_fail = word 0)
     ==> nonoverlapping (out_fail, 8) code_r /\ nonoverlapping (out_fail, 8) sp_r /\
         nonoverlapping (out_fail, 8) vm_r /\ nonoverlapping (out_fail, 8) eqv_r /\
         nonoverlapping (out_fail, 8) step_r /\ nonoverlapping (out_fail, 8) pat_r /\
         nonoverlapping (out_fail, 8) lab_r /\ nonoverlapping (out_fail, 8) tells_r /\
         nonoverlapping (out_fail, 8) b_r /\ nonoverlapping (out_fail, 8) e_r /\
         nonoverlapping (out_fail, 8) t_r /\ nonoverlapping (out_fail, 8) s_r /\
         nonoverlapping (out_fail, 8) w_r /\ nonoverlapping (out_fail, 8) p_r /\
         nonoverlapping (out_fail, 8) u_r /\ nonoverlapping (out_fail, 8) a_r /\
         nonoverlapping (out_fail, 8) tc_r)`;;

let EQ_DS_RO_PRESERVED = prove
 (`!pc vm eqv step pat lab tells out_fail
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nuse ntells nguards napart ask_cut bubble_en pat_fn lab_fn tell_l tell_r guards apart
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer s s'.
     eq_ds_nonoverlap pc vm eqv step pat lab tells out_fail
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nuse ntells nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer /\
     eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
       pat_fn lab_fn tell_l tell_r s /\
     eq_ds_write_frame stackpointer out_fail vm bind_p env_p trail_p seen work pairs uf active_apps touched
       nnodes capbind capenv captrail capwork mask cap_uf cc_ok s s'
     ==> eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
           pat_fn lab_fn tell_l tell_r s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_ds_nonoverlap; eq_step_ro_mem; eq_ds_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; EQ_MAYCHANGE_PAIR_BYTES_0; EQ_MAYCHANGE_BYTES_0]) THEN
    REPEAT CONJ_TAC THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
         ((SUBGOAL_THEN `4 * i + 4 <= 4 * val (nuse:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) ORELSE
          (SUBGOAL_THEN `8 * i + 8 <= 8 * val (ntells:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC])) THEN
         CONJ_TAC) THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM (fun h -> if concl h = `~(out_fail:int64 = word 0)` then RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h else fail()) THEN
    REPEAT CONJ_TAC THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
         ((SUBGOAL_THEN `4 * i + 4 <= 4 * val (nuse:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) ORELSE
          (SUBGOAL_THEN `8 * i + 8 <= 8 * val (ntells:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC])) THEN
         CONJ_TAC) THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
  ]);;

let eq_ds_unify_seq = new_recursive_definition num_RECURSION
 `(eq_ds_unify_seq 0 (unify_f:A->int32->int32->int64#A) (a_fn:num->int32) (b_fn:num->int32) (i:num) (st:A) =
     (word 1:int64, st)) /\
  (eq_ds_unify_seq (SUC cnt) unify_f a_fn b_fn i st =
     let r = unify_f st (a_fn i) (b_fn i) in
     if FST r = word 1 then eq_ds_unify_seq cnt unify_f a_fn b_fn (SUC i) (SND r)
     else r)`;;

let eq_ds_rollback_grow = new_definition
 `eq_ds_rollback_grow (undo_f:A->int64->A) (set_fuel:A->int64->A)
                      (set_told:A->int64->A) (set_ntold:A->int64->A)
                      (entry_mark:int64) (entry_fuel:int64) (entry_told:int64) (entry_ntold:int64)
                      (rc:int64) (st:A) : int64#A =
    (rc, set_ntold (set_told (set_fuel (undo_f st entry_mark) entry_fuel) entry_told) entry_ntold)`;;

let eq_ds_rollback_keep = new_definition
 `eq_ds_rollback_keep (undo_f:A->int64->A)
                      (set_told:A->int64->A) (set_ntold:A->int64->A)
                      (entry_mark:int64) (entry_told:int64) (entry_ntold:int64)
                      (rc:int64) (st:A) : int64#A =
    (rc, set_ntold (set_told (undo_f st entry_mark) entry_told) entry_ntold)`;;

let eq_ds_finish_err = new_definition
 `eq_ds_finish_err (undo_f:A->int64->A) (set_fuel:A->int64->A)
                   (set_told:A->int64->A) (set_ntold:A->int64->A)
                   (entry_mark:int64) (entry_fuel:int64) (entry_told:int64) (entry_ntold:int64)
                   (rc:int64) (st:A) : int64#A =
    if ~(rc = word 0xfffffffffffffff8) /\ ival rc <= --(&3) then
      eq_ds_rollback_grow undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold rc st
    else
      eq_ds_rollback_keep undo_f set_told set_ntold entry_mark entry_told entry_ntold rc st`;;

let eq_decide_step_spec = new_definition
 `eq_decide_step_spec
    (vm_ntrail:A->int64) (vm_fuel:A->int64) (vm_told:A->int64) (vm_ntold:A->int64)
    (set_fuel:A->int64->A) (set_told:A->int64->A) (set_ntold:A->int64->A)
    (cc_f:A->int64#A) (unify_f:A->int32->int32->int64#A) (sep_f:A->int64#A)
    (guards_f:A->int64#bool#num#A) (undo_f:A->int64->A)
    (pat_fn:num->int32) (lab_fn:num->int32) (tell_l:num->int32) (tell_r:num->int32)
    (apart:int64) (nuse:int64) (ntells:int64) (napart:int64)
    (ask_cut:int32) (bubble_en:int32) (st0:A) : int64#bool#num#A =
    let entry_mark = vm_ntrail st0 in
    let entry_fuel = vm_fuel st0 in
    let entry_told = vm_told st0 in
    let entry_ntold = vm_ntold st0 in
    let cc0 = if ~(bubble_en = word 0) then cc_f st0 else (word 1, st0) in
    if ival (FST cc0) < &0 then
      let f = eq_ds_rollback_grow undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST cc0) (SND cc0) in
      (FST f, F, 0, SND f)
    else
      let ur = eq_ds_unify_seq (val nuse) unify_f pat_fn lab_fn 0 (SND cc0) in
      if ~(FST ur = word 1) then
        let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST ur) (SND ur) in
        (FST f, F, 0, SND f)
      else if ask_cut = word 0 then
        let tr = eq_ds_unify_seq (val ntells) unify_f tell_l tell_r 0 (SND ur) in
        if ~(FST tr = word 1) then
          let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST tr) (SND tr) in
          (FST f, F, 0, SND f)
        else
          let cc1 = if ~(bubble_en = word 0) then cc_f (SND tr) else (word 1, SND tr) in
          if ival (FST cc1) < &0 then
            let f = eq_ds_rollback_grow undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST cc1) (SND cc1) in
            (FST f, F, 0, SND f)
          else
            let st_s = set_ntold (set_told (SND cc1) apart) napart in
            let sr = sep_f st_s in
            if ~(FST sr = word 1) then
              let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST sr) (SND sr) in
              (FST f, F, 0, SND f)
            else
              let gr = guards_f (SND sr) in
              let grc = FST gr in
              let gw = FST (SND gr) in
              let gidx = FST (SND (SND gr)) in
              let stg = SND (SND (SND gr)) in
              if grc = word 1 then
                (word 1, gw, gidx, set_ntold (set_told stg entry_told) entry_ntold)
              else
                let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold grc stg in
                (FST f, gw, gidx, SND f)
      else
        let cc1 = if ~(bubble_en = word 0) then cc_f (SND ur) else (word 1, SND ur) in
        if ival (FST cc1) < &0 then
          let f = eq_ds_rollback_grow undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST cc1) (SND cc1) in
          (FST f, F, 0, SND f)
        else
          let st_s1 = set_ntold (set_told (SND cc1) (word 0)) (word 0) in
          let sr1 = sep_f st_s1 in
          if ~(FST sr1 = word 1) then
            let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST sr1) (SND sr1) in
            (FST f, F, 0, SND f)
          else
            let gr = guards_f (SND sr1) in
            let grc = FST gr in
            let gw = FST (SND gr) in
            let gidx = FST (SND (SND gr)) in
            let stg = SND (SND (SND gr)) in
            if ~(grc = word 1) then
              let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold grc stg in
              (FST f, gw, gidx, SND f)
            else
              let tr = eq_ds_unify_seq (val ntells) unify_f tell_l tell_r 0 stg in
              if ~(FST tr = word 1) then
                let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST tr) (SND tr) in
                (FST f, gw, gidx, SND f)
              else
                let cc2 = if ~(bubble_en = word 0) then cc_f (SND tr) else (word 1, SND tr) in
                if ival (FST cc2) < &0 then
                  let f = eq_ds_rollback_grow undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST cc2) (SND cc2) in
                  (FST f, gw, gidx, SND f)
                else
                  let st_s2 = set_ntold (set_told (SND cc2) apart) napart in
                  let sr2 = sep_f st_s2 in
                  if FST sr2 = word 1 then
                    (word 1, gw, gidx, set_ntold (set_told (SND sr2) entry_told) entry_ntold)
                  else
                    let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold (FST sr2) (SND sr2) in
                    (FST f, gw, gidx, SND f)`;;

(* Pure algebraic soundness & rollback theorem for eq_decide_step_spec:
   (1) Whenever the decision is not TC_TRUE (1), bindings are rolled back via undo_f to entry_mark
       and (told, ntold) are restored to entry values;
   (2) Whenever rc <= -3 and rc != -8 (grow/needs-host/UF capacity), entry_fuel is ALSO restored;
   (3) Whenever the decision IS TC_TRUE (1), (told, ntold) are restored to entry values. *)
let EQ_DECIDE_STEP_SPEC_ROLLBACK_SOUND = prove
 (`!vm_ntrail vm_fuel vm_told vm_ntold set_fuel set_told set_ntold
    cc_f unify_f sep_f guards_f undo_f
    pat_fn lab_fn tell_l tell_r apart nuse ntells napart ask_cut bubble_en (st0:A).
     let res = eq_decide_step_spec vm_ntrail vm_fuel vm_told vm_ntold
                 set_fuel set_told set_ntold cc_f unify_f sep_f guards_f undo_f
                 pat_fn lab_fn tell_l tell_r apart nuse ntells napart ask_cut bubble_en st0 in
     let rc = FST res in
     let st' = SND (SND (SND res)) in
     (rc = word 1
      ==> ?st_ok. st' = set_ntold (set_told st_ok (vm_told st0)) (vm_ntold st0)) /\
     (~(rc = word 1)
      ==> ?st_mid.
            st' = set_ntold (set_told (undo_f st_mid (vm_ntrail st0)) (vm_told st0)) (vm_ntold st0) \/
            st' = set_ntold (set_told (set_fuel (undo_f st_mid (vm_ntrail st0)) (vm_fuel st0))
                                      (vm_told st0)) (vm_ntold st0)) /\
     (~(rc = word 1) /\ ~(rc = word 0xfffffffffffffff8) /\ ival rc <= --(&3)
      ==> ?st_mid.
            st' = set_ntold (set_told (set_fuel (undo_f st_mid (vm_ntrail st0)) (vm_fuel st0))
                                      (vm_told st0)) (vm_ntold st0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_decide_step_spec; eq_ds_finish_err; eq_ds_rollback_grow; eq_ds_rollback_keep;
              LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `bubble_en:int32 = word 0` THEN ASM_REWRITE_TAC[FST; SND] THEN
  ASM_CASES_TAC `ask_cut:int32 = word 0` THEN ASM_REWRITE_TAC[FST; SND] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN
  REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
  TRY (FIRST (map MATCH_ACCEPT_TAC
    [prove (`!sn st (x:A) t n. ?y. sn (st x t) n = sn (st y t) n`,
            REPEAT GEN_TAC THEN EXISTS_TAC `x:A` THEN REFL_TAC);
     prove (`!sn st sf uf (x:A) m f t n.
               ?y. sn (st (uf x m) t) n = sn (st (uf y m) t) n \/
                   sn (st (uf x m) t) n = sn (st (sf (uf y m) f) t) n`,
            REPEAT GEN_TAC THEN EXISTS_TAC `x:A` THEN DISJ1_TAC THEN REFL_TAC);
     prove (`!sn st sf uf (x:A) m f t n.
               ?y. sn (st (sf (uf x m) f) t) n = sn (st (uf y m) t) n \/
                   sn (st (sf (uf x m) f) t) n = sn (st (sf (uf y m) f) t) n`,
            REPEAT GEN_TAC THEN EXISTS_TAC `x:A` THEN DISJ2_TAC THEN REFL_TAC);
     prove (`!sn st sf uf (x:A) m f t n.
               ?y. sn (st (sf (uf x m) f) t) n = sn (st (sf (uf y m) f) t) n`,
            REPEAT GEN_TAC THEN EXISTS_TAC `x:A` THEN REFL_TAC)])) THEN
  SUBGOAL_THEN `F` CONTR_TAC THEN
  REPEAT (POP_ASSUM MP_TAC) THEN
  TRY (CONV_TAC TAUT) THEN
  REWRITE_TAC[ival; GSYM VAL_EQ; VAL_WORD_1; VAL_WORD_0; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  TRY (CONV_TAC TAUT) THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* Shared Epilogue, Admit, Rollback-Keep, Rollback-Grow, and Check-Err       *)
(* ========================================================================= *)

let EQ_DS_WORD_SHL = prove
 (`(!i. word_shl (word i:int64) 2 = word (4 * i)) /\
   (!i. word_shl (word i:int64) 3 = word (8 * i)) /\
   (!a:int64 i. word_add (word_add a (word (8 * i))) (word 4) = word_add a (word (8 * i + 4)))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64;
                   ARITH_RULE `2 EXP 2 = 4 /\ 2 EXP 3 = 8`;
                   ARITH_RULE `a * 4 = 4 * a /\ a * 8 = 8 * a`] THEN
       CONV_TAC MOD_DOWN_CONV THEN REFL_TAC) THEN
  REWRITE_TAC[WORD_ADD; GSYM WORD_ADD_ASSOC]);;

let EQ_IVAL_WORD_NEG3 = prove
 (`ival (word 0xfffffffffffffffd:int64) = --(&3)`,
  REWRITE_TAC[ival; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let EQ_CMP64_JLE_NEG3 =
  REWRITE_RULE[EQ_IVAL_WORD_NEG3]
    (GEN `a:int64` (SPECL [`a:int64`; `word 0xfffffffffffffffd:int64`] EQ_CMP64_JLE_EQ));;

let TCALC_X86_EQ_DS_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x12ae)) tcalc_x86_eq_decide_step_mc /\
            read RIP s = word (pc + 0x1554) /\
            read RSP s = word_sub stackpointer (word 104) /\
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
  ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x2a6)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 678 = pc + 5460`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* .Lds_admit (pc + 0x14c6 = pc_ds + 0x218): restore told & ntold, return 1 *)
let TCALC_X86_EQ_DS_ADMIT = prove
 (`!pc vm stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0
    entry_told entry_ntold vm_mem set_told set_ntold (st:A).
     nonoverlapping (word pc, 5475) (vm, 232) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (vm, 232) /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 56))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 56), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_told st0 v) s') /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_ntold st0 v) s')
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x14c6) /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RBX s = vm /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                vm_mem st s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 1 /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (set_ntold (set_told st entry_told) entry_ntold) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add vm (word 56));
                       memory :> bytes64 (word_add vm (word 136))] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x14cf`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 104) /\
        read RBX s = vm /\
        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (vm_mem:A->x86state->bool) (set_told st entry_told) s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
    ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x218)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 536 = pc + 5318`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `set_told:A->int64->A`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
             SAFE_MONOTONE_MAYCHANGE_TAC
           else fail()) THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC;
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
    ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x221)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 545 = pc + 5327`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `set_ntold:A->int64->A`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
             SAFE_MONOTONE_MAYCHANGE_TAC
           else fail()) THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC
  ]);;

(* .Lds_rollback_keep_fuel (pc + 0x14f0 = pc_ds + 0x242) *)
let TCALC_X86_EQ_DS_ROLLBACK_KEEP = prove
 (`!pc vm bind_p env_p trail_p seen work pairs uf active_apps touched
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    vm_mem undo_f set_told set_ntold
    entry_mark entry_told entry_ntold rc (st:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     eq_undo_contract pc vm undo_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 112)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 56))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 56), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_told st0 v) s') /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_ntold st0 v) s') /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 112), 120) /\
     nonoverlapping (word pc, 5475) (vm, 232) /\
     nonoverlapping (word pc, 5475) (bind_p, 4 * val capbind) /\
     nonoverlapping (word pc, 5475) (env_p, 4 * val capenv) /\
     nonoverlapping (word pc, 5475) (trail_p, 8 * captrail) /\
     nonoverlapping (word pc, 5475) (seen, 4 * val nnodes) /\
     nonoverlapping (word pc, 5475) (work, 4 * val capwork) /\
     nonoverlapping (word pc, 5475) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (word pc, 5475) (uf, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word pc, 5475) (active_apps, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word pc, 5475) (touched, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (vm, 232) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (bind_p, 4 * val capbind) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (env_p, 4 * val capenv) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (trail_p, 8 * captrail) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (seen, 4 * val nnodes) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (work, 4 * val capwork) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (uf, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (active_apps, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (touched, if cc_ok then 4 * val cap_uf else 0)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x14f0) /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RAX s = rc /\ read RBX s = vm /\
                read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                vm_mem st s)
           (\s. let f = eq_ds_rollback_keep undo_f set_told set_ntold entry_mark entry_told entry_ntold rc st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST f /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND f) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 112)] ,,
            eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                        nnodes capbind capenv captrail capwork mask cap_uf cc_ok ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_ds_rollback_keep; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x1501`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 104) /\
        read RBX s = vm /\
        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (vm_mem:A->x86state->bool) (undo_f st entry_mark) s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x009b`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 112) /\
          read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word (pc + 0x1501) /\
          read RDI s = vm /\ read RSI s = entry_mark /\ read RBX s = vm /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
      ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x242)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 578 = pc + 5360`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY_CONJS_TAC [
        PRESERVE_EQ_BYTES_TAC;
        EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
        EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 595 = pc + 5377`];
        ALL_TAC
      ] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                can (find_term ((=) `112`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               STACK_MAYCHANGE_TAC `112`
             else fail()) THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `112`;
      GHOST_INTRO_TAC `rbp_c:int64` `read RBP` THEN
      GHOST_INTRO_TAC `r12_c:int64` `read R12` THEN
      GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
      GHOST_INTRO_TAC `r14_c:int64` `read R14` THEN
      GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
      FIRST_ASSUM (fun cth ->
        if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_undo_contract")) (concl cth) then
          let uc = SPECL [`st:A`; `entry_mark:int64`;
                          `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0x1501):int64`;
                          `vm:int64`; `rbp_c:int64`; `r12_c:int64`; `r13_c:int64`; `r14_c:int64`; `r15_c:int64`]
                         (REWRITE_RULE[eq_undo_contract] cth) in
          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE uc))
        else fail()) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
        REWRITE_TAC (stack_frame_rews `112`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
        NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ];
    ENSURES_SEQUENCE_TAC `pc + 0x150a`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 104) /\
          read RBX s = vm /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (vm_mem:A->x86state->bool) (set_told (undo_f st entry_mark) entry_told) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
      ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x253)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 595 = pc + 5377`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `set_told:A->int64->A`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
      ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x25c)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 604 = pc + 5386`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--12) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `set_ntold:A->int64->A`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

(* .Lds_rollback_grow (pc + 0x151d = pc_ds + 0x26f) *)
let TCALC_X86_EQ_DS_ROLLBACK_GROW = prove
 (`!pc vm bind_p env_p trail_p seen work pairs uf active_apps touched
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    vm_mem undo_f set_fuel set_told set_ntold
    entry_mark entry_fuel entry_told entry_ntold rc (st:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     eq_undo_contract pc vm undo_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 112)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_fuel st0 v) s') /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 56))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 56), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_told st0 v) s') /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_ntold st0 v) s') /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 112), 120) /\
     nonoverlapping (word pc, 5475) (vm, 232) /\
     nonoverlapping (word pc, 5475) (bind_p, 4 * val capbind) /\
     nonoverlapping (word pc, 5475) (env_p, 4 * val capenv) /\
     nonoverlapping (word pc, 5475) (trail_p, 8 * captrail) /\
     nonoverlapping (word pc, 5475) (seen, 4 * val nnodes) /\
     nonoverlapping (word pc, 5475) (work, 4 * val capwork) /\
     nonoverlapping (word pc, 5475) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (word pc, 5475) (uf, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word pc, 5475) (active_apps, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word pc, 5475) (touched, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (vm, 232) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (bind_p, 4 * val capbind) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (env_p, 4 * val capenv) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (trail_p, 8 * captrail) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (seen, 4 * val nnodes) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (work, 4 * val capwork) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (uf, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (active_apps, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (touched, if cc_ok then 4 * val cap_uf else 0)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x151d) /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RAX s = rc /\ read RBX s = vm /\
                read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                vm_mem st s)
           (\s. let f = eq_ds_rollback_grow undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold rc st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST f /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND f) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 112)] ,,
            eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                        nnodes capbind capenv captrail capwork mask cap_uf cc_ok ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_ds_rollback_grow; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x152e`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 104) /\
        read RBX s = vm /\
        read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (vm_mem:A->x86state->bool) (undo_f st entry_mark) s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x009b`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 112) /\
          read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word (pc + 0x152e) /\
          read RDI s = vm /\ read RSI s = entry_mark /\ read RBX s = vm /\
          read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
      ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x26f)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 623 = pc + 5405`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY_CONJS_TAC [
        PRESERVE_EQ_BYTES_TAC;
        EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
        EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 640 = pc + 5422`];
        ALL_TAC
      ] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                can (find_term ((=) `112`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               STACK_MAYCHANGE_TAC `112`
             else fail()) THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `112`;
      GHOST_INTRO_TAC `rbp_c:int64` `read RBP` THEN
      GHOST_INTRO_TAC `r12_c:int64` `read R12` THEN
      GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
      GHOST_INTRO_TAC `r14_c:int64` `read R14` THEN
      GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
      FIRST_ASSUM (fun cth ->
        if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_undo_contract")) (concl cth) then
          let uc = SPECL [`st:A`; `entry_mark:int64`;
                          `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0x152e):int64`;
                          `vm:int64`; `rbp_c:int64`; `r12_c:int64`; `r13_c:int64`; `r14_c:int64`; `r15_c:int64`]
                         (REWRITE_RULE[eq_undo_contract] cth) in
          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE uc))
        else fail()) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
        REWRITE_TAC (stack_frame_rews `112`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
        NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ];
    ENSURES_SEQUENCE_TAC `pc + 0x153a`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 104) /\
          read RBX s = vm /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (vm_mem:A->x86state->bool) (set_fuel (undo_f st entry_mark) entry_fuel) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
      ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x280)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 640 = pc + 5422`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `set_fuel:A->int64->A`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      ENSURES_SEQUENCE_TAC `pc + 0x1543`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 104) /\
            read RBX s = vm /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = rc /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (set_told (set_fuel (undo_f st entry_mark) entry_fuel) entry_told) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x28c)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 652 = pc + 5434`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `set_told:A->int64->A`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 REPEAT CONJ_TAC THENL [
                   FIRST_X_ASSUM (fun h ->
                     if is_comb (concl h) && is_comb (rator (concl h)) &&
                        rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
                     then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
                     else fail());
                   ASM_REWRITE_TAC[];
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 ]
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x295)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 661 = pc + 5443`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--11) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `set_ntold:A->int64->A`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ]
  ]);;

(* .Lds_check_err (pc + 0x14e4 = pc_ds + 0x236) *)
let TCALC_X86_EQ_DS_CHECK_ERR = prove
 (`!pc vm bind_p env_p trail_p seen work pairs uf active_apps touched
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    vm_mem undo_f set_fuel set_told set_ntold
    entry_mark entry_fuel entry_told entry_ntold rc (st:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     eq_undo_contract pc vm undo_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 112)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_fuel st0 v) s') /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 56))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 56), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_told st0 v) s') /\
     (!st0:A v s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_ntold st0 v) s') /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 112), 120) /\
     nonoverlapping (word pc, 5475) (vm, 232) /\
     nonoverlapping (word pc, 5475) (bind_p, 4 * val capbind) /\
     nonoverlapping (word pc, 5475) (env_p, 4 * val capenv) /\
     nonoverlapping (word pc, 5475) (trail_p, 8 * captrail) /\
     nonoverlapping (word pc, 5475) (seen, 4 * val nnodes) /\
     nonoverlapping (word pc, 5475) (work, 4 * val capwork) /\
     nonoverlapping (word pc, 5475) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (word pc, 5475) (uf, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word pc, 5475) (active_apps, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word pc, 5475) (touched, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (vm, 232) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (bind_p, 4 * val capbind) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (env_p, 4 * val capenv) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (trail_p, 8 * captrail) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (seen, 4 * val nnodes) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (work, 4 * val capwork) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (pairs, 16 * (val mask + 1)) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (uf, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (active_apps, if cc_ok then 4 * val cap_uf else 0) /\
     nonoverlapping (word_sub stackpointer (word 112), 120) (touched, if cc_ok then 4 * val cap_uf else 0)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x14e4) /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RAX s = rc /\ read RBX s = vm /\
                read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                vm_mem st s)
           (\s. let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold entry_mark entry_fuel entry_told entry_ntold rc st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST f /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND f) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 112)] ,,
            eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                        nnodes capbind capenv captrail capwork mask cap_uf cc_ok ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_ds_finish_err; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  let CALL_RB th =
    MP_TAC (SPECL
      [`pc:num`; `vm:int64`; `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
       `uf:int64`; `active_apps:int64`; `touched:int64`;
       `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
       `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`] th) in
  ASM_CASES_TAC `rc:int64 = word 0xfffffffffffffff8` THENL [
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x14f0`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 104) /\
          read RAX s = rc /\ read RBX s = vm /\
          read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
      ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x236)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 566 = pc + 5348`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                can (find_term ((=) `112`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      CALL_RB TCALC_X86_EQ_DS_ROLLBACK_KEEP THEN
      DISCH_THEN (MP_TAC o SPECL
        [`vm_mem:A->x86state->bool`; `undo_f:A->int64->A`; `set_told:A->int64->A`; `set_ntold:A->int64->A`;
         `entry_mark:int64`; `entry_told:int64`; `entry_ntold:int64`; `rc:int64`; `st:A`;
         `stackpointer:int64`; `returnaddress:int64`;
         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
      ASM_REWRITE_TAC[eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC
    ];
    ASM_CASES_TAC `ival (rc:int64) <= --(&3)` THENL [
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x151d`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 104) /\
            read RAX s = rc /\ read RBX s = vm /\
            read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
            read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x236)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 566 = pc + 5348`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[EQ_CMP64_JLE_NEG3; EQ_CMP64_JLE_EQ; EQ_IVAL_WORD_NEG3] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                  can (find_term ((=) `112`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        CALL_RB TCALC_X86_EQ_DS_ROLLBACK_GROW THEN
        DISCH_THEN (MP_TAC o SPECL
          [`vm_mem:A->x86state->bool`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`;
           `set_told:A->int64->A`; `set_ntold:A->int64->A`;
           `entry_mark:int64`; `entry_fuel:int64`; `entry_told:int64`; `entry_ntold:int64`; `rc:int64`; `st:A`;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
        ASM_REWRITE_TAC[eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC
      ];
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x14f0`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 104) /\
            read RAX s = rc /\ read RBX s = vm /\
            read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x236)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4782) + 566 = pc + 5348`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[EQ_CMP64_JLE_NEG3; EQ_CMP64_JLE_EQ; EQ_IVAL_WORD_NEG3] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                  can (find_term ((=) `112`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        CALL_RB TCALC_X86_EQ_DS_ROLLBACK_KEEP THEN
        DISCH_THEN (MP_TAC o SPECL
          [`vm_mem:A->x86state->bool`; `undo_f:A->int64->A`; `set_told:A->int64->A`; `set_ntold:A->int64->A`;
           `entry_mark:int64`; `entry_told:int64`; `entry_ntold:int64`; `rc:int64`; `st:A`;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
        ASM_REWRITE_TAC[eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Unified Unify-Loop Sublemma Generator (use_loop, at_tells, bt_tells)      *)
(* ========================================================================= *)

let prove_eq_ds_unify_loop ~loop_off ~exit_off ~ret_off ~is_tells =
  let loop_abs = 0x12ae + loop_off in
  let exit_abs = 0x12ae + exit_off in
  let ret_abs = 0x12ae + ret_off in
  let pre_steps = if is_tells then 8 else 9 in
  let a_var = if is_tells then `tell_l:num->int32` else `pat_fn:num->int32` in
  let b_var = if is_tells then `tell_r:num->int32` else `lab_fn:num->int32` in
  let n_var = if is_tells then `ntells:int64` else `nuse:int64` in
  let goal_tm =
    list_mk_forall
      ([`cnt:num`; `pc:num`; `vm:int64`; `eqv:int64`; `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`; `out_fail:int64`; `out_fail0:int64`;
        `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
        `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`; `bubble_en:int32`;
        `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
        `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`; `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
        `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`; `set_told:A->int64->A`; `set_ntold:A->int64->A`;
        `entry_mark:int64`; `entry_fuel:int64`; `entry_told:int64`; `entry_ntold:int64`; `i:num`; `st:A`;
        `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`],
       subst [mk_small_numeral loop_abs, `LOOP_ABS:num`;
              mk_small_numeral exit_abs, `EXIT_ABS:num`;
              a_var, `A_FN:num->int32`;
              b_var, `B_FN:num->int32`;
              n_var, `N_LIM:int64`]
    `    val N_LIM - i = cnt /\ i <= val N_LIM /\
         4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
         eq_unify_contract pc vm eqv unify_f vm_mem
           (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                        nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
         eq_undo_contract pc vm undo_f vm_mem
           (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                        nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
         (!st0:A s s'.
            vm_mem st0 s /\
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stackpointer (word 560), 560);
                        memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
             MAYCHANGE [events]) s s'
            ==> vm_mem st0 s') /\
         (!st0:A v s s'.
            vm_mem st0 s /\
            read (memory :> bytes64 (word_add vm (word 144))) s' = v /\
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
             MAYCHANGE [events]) s s'
            ==> vm_mem (set_fuel st0 v) s') /\
         (!st0:A v s s'.
            vm_mem st0 s /\
            read (memory :> bytes64 (word_add vm (word 56))) s' = v /\
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_add vm (word 56), 8)] ,,
             MAYCHANGE [events]) s s'
            ==> vm_mem (set_told st0 v) s') /\
         (!st0:A v s s'.
            vm_mem st0 s /\
            read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
             MAYCHANGE [events]) s s'
            ==> vm_mem (set_ntold st0 v) s') /\
         eq_ds_nonoverlap pc vm eqv step pat lab tells out_fail
           bind_p env_p trail_p seen work pairs uf active_apps touched
           nuse ntells nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer
         ==> ensures x86
               (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RIP s = word (pc + LOOP_ABS) /\
                    read RSP s = word_sub stackpointer (word 104) /\
                    read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
                    read R14 s = word i /\ read R15 s = N_LIM /\
                    read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                    eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
                      pat_fn lab_fn tell_l tell_r s /\
                    vm_mem st s)
               (\s. let ur = eq_ds_unify_seq cnt unify_f A_FN B_FN i st in
                    if FST ur = word 1 then
                      bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RIP s = word (pc + EXIT_ABS) /\
                      read RSP s = word_sub stackpointer (word 104) /\
                      read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
                      read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
                      read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
                      read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                      eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
                        pat_fn lab_fn tell_l tell_r s /\
                      vm_mem (SND ur) s
                    else
                      let f = eq_ds_finish_err undo_f set_fuel set_told set_ntold
                                entry_mark entry_fuel entry_told entry_ntold (FST ur) (SND ur) in
                      read RIP s = returnaddress /\
                      read RSP s = word_add stackpointer (word 8) /\
                      read RAX s = FST f /\
                      read RBX s = rbx0 /\ read RBP s = rbp0 /\
                      read R12 s = r12_0 /\ read R13 s = r13_0 /\
                      read R14 s = r14_0 /\ read R15 s = r15_0 /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                      vm_mem (SND f) s)
               (eq_ds_write_frame stackpointer out_fail vm bind_p env_p trail_p seen work pairs uf active_apps touched
                                  nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`) in
  let DS_VM_PRES =
    FIRST_ASSUM (fun pth ->
      if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
         can (find_term ((=) `560`)) (concl pth) then
        MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN CONJ_TAC THENL [
          FIRST_X_ASSUM (fun h ->
            if is_comb (concl h) && is_comb (rator (concl h)) &&
               rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
            then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
            else fail());
          ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `560`
        ]
      else fail()) in
  let DS_RO_PRES =
    MATCH_MP_TAC EQ_DS_RO_PRESERVED THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `vm:int64`; `out_fail:int64`;
                          `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`;
                          `work:int64`; `pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                          `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
                          `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`; `stackpointer:int64`; `s0:x86state`] THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[eq_ds_nonoverlap; LET_DEF; LET_END_DEF] THEN TRY (ASM_MESON_TAC[]);
      FIRST_X_ASSUM (fun h -> if is_comb (concl h) && fst (strip_comb (concl h)) = `eq_step_ro_mem` then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC else fail());
      REWRITE_TAC[eq_ds_write_frame; eq_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `560`
    ] in
  let DS_OUT_PRES =
    DISCH_THEN (fun h ->
      ASSUME_TAC h THEN
      EVERY_ASSUM (fun th ->
        if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
        then STRIP_ASSUME_TAC (MP th h)
        else ALL_TAC)) THEN
    FIRST_X_ASSUM (fun h -> if concl h = `~(out_fail:int64 = word 0)` then RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF; h]) THEN ASSUME_TAC h else fail()) THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] in
  prove
   (goal_tm,
    INDUCT_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[eq_ds_unify_seq; eq_ds_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
      (* Base case: cnt = 0 (i = val N_LIM) *)
      STRIP_TAC THEN
      SUBGOAL_THEN (subst [n_var, `N_LIM:int64`] `i = val (N_LIM:int64) /\ val (word i:int64) = i`) STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [SAFE_ARITH_TAC;
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
        MP_TAC (ISPEC n_var VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
      ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
      SUBGOAL_THEN (subst [mk_small_numeral loop_off, `LOFF:num`] `read RIP s0 = word (pc_ds + LOFF)`)
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (DS_RO_PRES THEN NO_TAC) THEN
      TRY (DS_VM_PRES THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `560`;
      (* Inductive step: cnt = SUC cnt' (i < val N_LIM) *)
      STRIP_TAC THEN
      SUBGOAL_THEN (subst [n_var, `N_LIM:int64`] `i < val (N_LIM:int64) /\ val (word i:int64) = i`) STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [SAFE_ARITH_TAC;
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
        MP_TAC (ISPEC n_var VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
      ABBREV_TAC (subst [a_var, `A_FN:num->int32`; b_var, `B_FN:num->int32`]
                    `ur0:int64#A = (unify_f:A->int32->int32->int64#A) (st:A) (A_FN (i:num)) (B_FN (i:num))`) THEN
      ABBREV_TUPLE_TAC "ur0" ["urc"; "st1"] THEN
      ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs))
       (subst [n_var, `N_LIM:int64`]
        `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RSP s = word_sub stackpointer (word 104) /\
             read RAX s = urc /\
             read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
             read R14 s = word i /\ read R15 s = N_LIM /\
             read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
             read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
             read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
             read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
             read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
             read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
             read (memory :> bytes64 stackpointer) s = returnaddress /\
             (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
             eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
               pat_fn lab_fn tell_l tell_r s /\
             (vm_mem:A->x86state->bool) (st1:A) s`) THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0b61`
         (subst [n_var, `N_LIM:int64`; a_var, `A_FN:num->int32`; b_var, `B_FN:num->int32`;
                 mk_small_numeral ret_abs, `RET_ABS:num`]
          `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
               read RSP s = word_sub stackpointer (word 112) /\
               read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word (pc + RET_ABS) /\
               read RDI s = vm /\ read RSI s = eqv /\ read EDX s = A_FN i /\ read ECX s = B_FN i /\
               read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
               read R14 s = word i /\ read R15 s = N_LIM /\
               read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
               eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
                 pat_fn lab_fn tell_l tell_r s /\
               (vm_mem:A->x86state->bool) (st:A) s`) THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_step_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[eq_step_ro_mem; LET_DEF; LET_END_DEF] th in
              let idx = if is_tells then 12 else 11 in
              STRIP_ASSUME_TAC d THEN
              STRIP_ASSUME_TAC (MP (SPEC `i:num` (el idx (CONJUNCTS d)))
                (ASSUME (subst [n_var, `N_LIM:int64`] `i < val (N_LIM:int64)`)))
            else fail()) THEN
          ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
          SUBGOAL_THEN (subst [mk_small_numeral loop_off, `LOFF:num`] `read RIP s0 = word (pc_ds + LOFF)`)
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (3--pre_steps) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[EQ_DS_WORD_SHL; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[EQ_DS_WORD_SHL; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          TRY_CONJS_TAC [
            PRESERVE_EQ_BYTES_TAC;
            EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
            PRESERVE_REG32_TAC EDX;
            PRESERVE_REG32_TAC ECX;
            ALL_TAC
          ] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (DS_OUT_PRES THEN NO_TAC) THEN
          TRY (DS_RO_PRES THEN NO_TAC) THEN
          TRY (DS_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `560`;
          GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
          FIRST_ASSUM (fun cth ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_unify_contract")) (concl cth) then
              let uc = SPECL [`st:A`; mk_comb (a_var, `i:num`); mk_comb (b_var, `i:num`);
                              `word_sub (stackpointer:int64) (word 112)`;
                              mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs));
                              `vm:int64`; `eqv:int64`; `step:int64`; `r13_c:int64`; `word i:int64`; n_var]
                             (REWRITE_RULE[eq_unify_contract] cth) in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE uc))
            else fail()) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
            REWRITE_TAC (stack_frame_rews `560`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
            NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            MAP_EVERY UNABBREV_TAC ["urc"; "st1"; "ur0"] THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (DS_OUT_PRES THEN NO_TAC) THEN
            DS_RO_PRES
          ]
        ];
        (* Branch on urc = 1 *)
        ASM_CASES_TAC `urc:int64 = word 1` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral loop_abs))
           (subst [n_var, `N_LIM:int64`]
            `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                 read RSP s = word_sub stackpointer (word 104) /\
                 read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
                 read R14 s = word (SUC i) /\ read R15 s = N_LIM /\
                 read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
                 read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
                 read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                 read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                 read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                 eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
                   pat_fn lab_fn tell_l tell_r s /\
                 (vm_mem:A->x86state->bool) (st1:A) s`) THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
            ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
            SUBGOAL_THEN (subst [mk_small_numeral ret_off, `ROFF:num`] `read RIP s0 = word (pc_ds + ROFF)`)
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (3--4) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (DS_RO_PRES THEN NO_TAC) THEN
            TRY (DS_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `560`;
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `vm:int64`; `eqv:int64`; `step:int64`;
               `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
               `out_fail:int64`; `out_fail0:int64`;
               `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
               `uf:int64`; `active_apps:int64`; `touched:int64`;
               `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`; `bubble_en:int32`;
               `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
               `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
               `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
               `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
               `set_fuel:A->int64->A`; `set_told:A->int64->A`; `set_ntold:A->int64->A`;
               `entry_mark:int64`; `entry_fuel:int64`; `entry_told:int64`; `entry_ntold:int64`;
               `SUC i`; `st1:A`;
               `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
            ASM_REWRITE_TAC[eq_ds_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
            ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ];
          (* urc != 1 -> jump to .Lds_check_err (pc + 0x14e4) *)
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x14e4`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RAX s = urc /\ read RBX s = vm /\
                read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                (vm_mem:A->x86state->bool) (st1:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
            ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
            SUBGOAL_THEN (subst [mk_small_numeral ret_off, `ROFF:num`] `read RIP s0 = word (pc_ds + ROFF)`)
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (DS_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `560`;
            MP_TAC (SPECL
              [`pc:num`; `vm:int64`; `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
               `uf:int64`; `active_apps:int64`; `touched:int64`;
               `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
               `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
               `vm_mem:A->x86state->bool`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`;
               `set_told:A->int64->A`; `set_ntold:A->int64->A`;
               `entry_mark:int64`; `entry_fuel:int64`; `entry_told:int64`; `entry_ntold:int64`;
               `urc:int64`; `st1:A`;
               `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
              TCALC_X86_EQ_DS_CHECK_ERR) THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              REPEAT CONJ_TAC THEN
              TRY (FIRST_ASSUM (fun pth ->
                     if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                        can (find_term ((=) `560`)) (concl pth) then
                       MAP_EVERY X_GEN_TAC [`st_m:A`; `s_m:x86state`; `s_m':x86state`] THEN STRIP_TAC THEN
                       MATCH_MP_TAC pth THEN EXISTS_TAC `s_m:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                       STACK_MAYCHANGE_TAC `560`
                     else fail()) THEN NO_TAC) THEN
              REWRITE_TAC (stack_frame_rews `560`) THEN NONOVERLAPPING_TAC;
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN REWRITE_TAC (stack_frame_rews `560`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
              NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ASM_REWRITE_TAC[FST; SND] THEN DS_OUT_PRES
            ]
          ]
        ]
      ]
    ]);;

let TCALC_X86_EQ_DS_USE_LOOP =
  prove_eq_ds_unify_loop ~loop_off:0x067 ~exit_off:0x097 ~ret_off:0x088 ~is_tells:false;;
let TCALC_X86_EQ_DS_AT_TELLS_LOOP =
  prove_eq_ds_unify_loop ~loop_off:0x0ab ~exit_off:0x0d8 ~ret_off:0x0c9 ~is_tells:true;;
let TCALC_X86_EQ_DS_BT_TELLS_LOOP =
  prove_eq_ds_unify_loop ~loop_off:0x1b3 ~exit_off:0x1dc ~ret_off:0x1d1 ~is_tells:true;;

(* ========================================================================= *)
(* Main Theorem: TCALC_X86_EQ_DECIDE_STEP_CORRECT                            *)
(* ========================================================================= *)

let TCALC_X86_EQ_DECIDE_STEP_CORRECT = prove
 (`!pc vm eqv step pat lab tells guards apart out_fail out_fail0
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nuse ntells nguards napart ask_cut bubble_en
    pat_fn lab_fn tell_l tell_r
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    vm_mem vm_ntrail vm_fuel vm_told vm_ntold
    set_fuel set_told set_ntold
    cc_f unify_f sep_f guards_f undo_f (st0:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
     eq_cc_close_contract pc vm eqv cc_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_unify_contract pc vm eqv unify_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_sep_contract pc vm eqv sep_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_decide_guards_contract pc vm eqv guards nguards out_fail guards_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_undo_contract pc vm undo_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     (!st:A s. vm_mem st s
        ==> read (memory :> bytes64 (word_add vm (word 112))) s = vm_ntrail st /\
            read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st /\
            read (memory :> bytes64 (word_add vm (word 56))) s = vm_told st /\
            read (memory :> bytes64 (word_add vm (word 136))) s = vm_ntold st) /\
     (!st:A s s'.
        vm_mem st s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 560), 560);
                    memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st s') /\
     (!st:A v s s'.
        vm_mem st s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_fuel st v) s') /\
     (!st:A v s s'.
        vm_mem st s /\
        read (memory :> bytes64 (word_add vm (word 56))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 56), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_told st v) s') /\
     (!st:A v s s'.
        vm_mem st s /\
        read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_ntold st v) s') /\
     eq_ds_nonoverlap pc vm eqv step pat lab tells out_fail
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nuse ntells nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x12ae) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\ read RDX s = step /\ read RCX s = out_fail /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
                  pat_fn lab_fn tell_l tell_r s /\
                vm_mem st0 s)
           (\s. let res = eq_decide_step_spec vm_ntrail vm_fuel vm_told vm_ntold
                            set_fuel set_told set_ntold cc_f unify_f sep_f guards_f undo_f
                            pat_fn lab_fn tell_l tell_r apart nuse ntells napart ask_cut bubble_en st0 in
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
           (eq_ds_write_frame stackpointer out_fail vm bind_p env_p trail_p seen work pairs uf active_apps touched
                              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_decide_step_spec; eq_ds_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ABBREV_TAC `entry_mark:int64 = (vm_ntrail:A->int64) st0` THEN
  ABBREV_TAC `entry_fuel:int64 = (vm_fuel:A->int64) st0` THEN
  ABBREV_TAC `entry_told:int64 = (vm_told:A->int64) st0` THEN
  ABBREV_TAC `entry_ntold:int64 = (vm_ntold:A->int64) st0` THEN
  let DS_VM_PRES =
    FIRST_ASSUM (fun pth ->
      if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
         can (find_term ((=) `560`)) (concl pth) then
        MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN CONJ_TAC THENL [
          FIRST_X_ASSUM (fun h ->
            if is_comb (concl h) && is_comb (rator (concl h)) &&
               rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
            then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
            else fail());
          ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `560`
        ]
      else fail()) in
  let DS_RO_PRES =
    MATCH_MP_TAC EQ_DS_RO_PRESERVED THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `vm:int64`; `out_fail:int64`;
                          `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`;
                          `work:int64`; `pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                          `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
                          `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`; `stackpointer:int64`; `s0:x86state`] THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[eq_ds_nonoverlap; LET_DEF; LET_END_DEF] THEN TRY (ASM_MESON_TAC[]);
      FIRST_X_ASSUM (fun h -> if is_comb (concl h) && fst (strip_comb (concl h)) = `eq_step_ro_mem` then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC else fail());
      REWRITE_TAC[eq_ds_write_frame; eq_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `560`
    ] in
  let DS_OUT_PRES =
    DISCH_THEN (fun h ->
      ASSUME_TAC h THEN
      EVERY_ASSUM (fun th ->
        if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
        then STRIP_ASSUME_TAC (MP th h)
        else ALL_TAC)) THEN
    FIRST_X_ASSUM (fun h -> if concl h = `~(out_fail:int64 = word 0)` then RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; eq_ds_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; h]) THEN ASSUME_TAC h else fail()) THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] in
  let DS_SUB_ANTS =
    ASM_REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
    REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
              can (find_term ((=) `560`)) (concl pth) then
             MAP_EVERY X_GEN_TAC [`st_m:A`; `s_m:x86state`; `s_m':x86state`] THEN STRIP_TAC THEN
             MATCH_MP_TAC pth THEN EXISTS_TAC `s_m:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
             STACK_MAYCHANGE_TAC `560`
           else fail()) THEN NO_TAC) THEN
    REWRITE_TAC (stack_frame_rews `560`) THEN NONOVERLAPPING_TAC in
  let DS_ADMIT_EXIT st_tm =
    MP_TAC (SPECL [`pc:num`; `vm:int64`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                   `entry_told:int64`; `entry_ntold:int64`;
                   `vm_mem:A->x86state->bool`; `set_told:A->int64->A`; `set_ntold:A->int64->A`; st_tm]
                  TCALC_X86_EQ_DS_ADMIT) THEN
    ANTS_TAC THENL [DS_SUB_ANTS; DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DS_OUT_PRES
    ] in
  let DS_CHECK_ERR_EXIT rc_tm st_tm =
    MP_TAC (SPECL
      [`pc:num`; `vm:int64`; `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
       `uf:int64`; `active_apps:int64`; `touched:int64`;
       `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
       `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
       `vm_mem:A->x86state->bool`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`;
       `set_told:A->int64->A`; `set_ntold:A->int64->A`;
       `entry_mark:int64`; `entry_fuel:int64`; `entry_told:int64`; `entry_ntold:int64`;
       rc_tm; st_tm;
       `stackpointer:int64`; `returnaddress:int64`;
       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
      TCALC_X86_EQ_DS_CHECK_ERR) THEN
    ANTS_TAC THENL [DS_SUB_ANTS; DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN REWRITE_TAC (stack_frame_rews `560`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
      NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DS_OUT_PRES
    ] in
  let DS_ROLLBACK_GROW_EXIT rc_tm st_tm =
    MP_TAC (SPECL
      [`pc:num`; `vm:int64`; `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
       `uf:int64`; `active_apps:int64`; `touched:int64`;
       `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
       `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
       `vm_mem:A->x86state->bool`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`;
       `set_told:A->int64->A`; `set_ntold:A->int64->A`;
       `entry_mark:int64`; `entry_fuel:int64`; `entry_told:int64`; `entry_ntold:int64`;
       rc_tm; st_tm;
       `stackpointer:int64`; `returnaddress:int64`;
       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
      TCALC_X86_EQ_DS_ROLLBACK_GROW) THEN
    ANTS_TAC THENL [DS_SUB_ANTS; DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN REWRITE_TAC (stack_frame_rews `560`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
      NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DS_OUT_PRES
    ] in
  let ds_state_pred out_val_tm st_tm =
    subst [out_val_tm, `OV:int64`; st_tm, `ST:A`]
    `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
         read RSP s = word_sub stackpointer (word 104) /\
         read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
         read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
         read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
         read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
         read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
         read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
         read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
         read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
         read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
         read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
         read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
         read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
         read (memory :> bytes64 stackpointer) s = returnaddress /\
         (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
         eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
           pat_fn lab_fn tell_l tell_r s /\
         (vm_mem:A->x86state->bool) ST s` in
  (* Helper tactic: optional cc_close from start_off -> done_off (or rollback_grow if < 0) *)
  let DS_OPT_CC_TAC ~start_off ~ret_off ~done_off ~cc_name ~cc_rc ~cc_st ~st_in ~out_val ~cont_tac =
    let ret_abs = 0x12ae + ret_off in
    let done_abs = 0x12ae + done_off in
    let rc_v = mk_var (cc_rc, `:int64`) in
    let st_v = mk_var (cc_st, `:A`) in
    ASM_CASES_TAC `bubble_en:int32 = word 0` THENL [
      TRY (FIRST_ASSUM (fun h -> if concl h = `~(bubble_en:int32 = word 0)` then CONTR_TAC (EQ_MP (EQF_INTRO h) (ASSUME `bubble_en:int32 = word 0`)) else fail())) THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      SUBGOAL_THEN `~(ival (word 1:int64) < &0)` (fun h -> REWRITE_TAC[h]) THENL
      [REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
      ABBREV_TAC (mk_eq (st_v, st_in)) THEN
      ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral done_abs))
        (ds_state_pred out_val st_v) THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_step_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `eq_step_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
        SUBGOAL_THEN (subst [mk_small_numeral start_off, `SOFF:num`] `read RIP s0 = word (pc_ds + SOFF)`)
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (DS_RO_PRES THEN NO_TAC) THEN
        TRY (DS_VM_PRES THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `560`;
        cont_tac
      ];
      TRY (FIRST_ASSUM (fun h -> if concl h = `bubble_en:int32 = word 0` then CONTR_TAC (EQ_MP (EQF_INTRO (ASSUME `~(bubble_en:int32 = word 0)`)) h) else fail())) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC (mk_eq (mk_var (cc_name, `:int64#A`), mk_comb (`cc_f:A->int64#A`, st_in))) THEN
      ABBREV_TUPLE_TAC cc_name [cc_rc; cc_st] THEN
      ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs))
       (subst [rc_v, `RCV:int64`; out_val, `OV:int64`; st_v, `STV:A`]
        `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RSP s = word_sub stackpointer (word 104) /\
             read RAX s = RCV /\
             read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
             read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
             read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
             read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
             read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
             read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
             read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
             read (memory :> bytes64 stackpointer) s = returnaddress /\
             (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
             eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
               pat_fn lab_fn tell_l tell_r s /\
             (vm_mem:A->x86state->bool) STV s`) THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x068d`
         (subst [mk_small_numeral ret_abs, `RET_ABS:num`; out_val, `OV:int64`; st_in, `STI:A`]
          `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
               read RSP s = word_sub stackpointer (word 112) /\
               read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word (pc + RET_ABS) /\
               read RDI s = vm /\ read RSI s = eqv /\
               read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
               read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
               read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
               eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
                 pat_fn lab_fn tell_l tell_r s /\
               (vm_mem:A->x86state->bool) STI s`) THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_step_ro_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `eq_step_ro_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
          SUBGOAL_THEN (subst [mk_small_numeral start_off, `SOFF:num`] `read RIP s0 = word (pc_ds + SOFF)`)
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (3--5) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          TRY_CONJS_TAC [
            PRESERVE_EQ_BYTES_TAC;
            EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
            ALL_TAC
          ] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (DS_OUT_PRES THEN NO_TAC) THEN
          TRY (DS_RO_PRES THEN NO_TAC) THEN
          TRY (DS_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `560`;
          GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
          GHOST_INTRO_TAC `r14_c:int64` `read R14` THEN
          GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
          FIRST_ASSUM (fun cth ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_cc_close_contract")) (concl cth) then
              let cc = SPECL [st_in; `word_sub (stackpointer:int64) (word 112)`;
                              mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs));
                              `vm:int64`; `eqv:int64`; `step:int64`; `r13_c:int64`; `r14_c:int64`; `r15_c:int64`]
                             (REWRITE_RULE[eq_cc_close_contract] cth) in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE cc))
            else fail()) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
            REWRITE_TAC (stack_frame_rews `560`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
            NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            MAP_EVERY UNABBREV_TAC [cc_rc; cc_st; cc_name] THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (DS_OUT_PRES THEN NO_TAC) THEN
            DS_RO_PRES
          ]
        ];
        ASM_CASES_TAC (mk_binop `(<):int->int->bool` (mk_comb (`ival:int64->int`, rc_v)) `&0:int`) THENL [
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x151d`
           (subst [rc_v, `RCV:int64`; out_val, `OV:int64`; st_v, `STV:A`]
            `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                 read RSP s = word_sub stackpointer (word 104) /\
                 read RAX s = RCV /\ read RBX s = vm /\
                 read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
                 read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
                 read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                 read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
                 (vm_mem:A->x86state->bool) STV s`) THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
            ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
            SUBGOAL_THEN (subst [mk_small_numeral ret_off, `ROFF:num`] `read RIP s0 = word (pc_ds + ROFF)`)
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (DS_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `560`;
            DS_ROLLBACK_GROW_EXIT rc_v st_v
          ];
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral done_abs))
            (ds_state_pred out_val st_v) THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
            ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
            SUBGOAL_THEN (subst [mk_small_numeral ret_off, `ROFF:num`] `read RIP s0 = word (pc_ds + ROFF)`)
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (DS_RO_PRES THEN NO_TAC) THEN
            TRY (DS_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `560`;
            cont_tac
          ]
        ]
      ]
    ] in
  (* Helper tactic: set (vm->told, vm->ntold), call separated_rational, check == 1 -> cont_tac *)
  let DS_SEP_TAC ~start_off ~mid1_off ~mid2_off ~ret_off ~next_off ~zero_told ~sep_name ~sep_rc ~sep_st ~st_in ~out_val ~cont_tac =
    let mid1_abs = 0x12ae + mid1_off in
    let mid2_abs = 0x12ae + mid2_off in
    let ret_abs = 0x12ae + ret_off in
    let next_abs = 0x12ae + next_off in
    let t_tm = if zero_told then `word 0:int64` else `apart:int64` in
    let n_tm = if zero_told then `word 0:int64` else `napart:int64` in
    let st_t = mk_comb (mk_comb (`set_told:A->int64->A`, st_in), t_tm) in
    let st_tn = mk_comb (mk_comb (`set_ntold:A->int64->A`, st_t), n_tm) in
    let s1_cnt = if zero_told then 1 else 2 in
    let s2_cnt = if zero_told then 1 else 2 in
    ABBREV_TAC (mk_eq (mk_var (sep_name, `:int64#A`), mk_comb (`sep_f:A->int64#A`, st_tn))) THEN
    ABBREV_TUPLE_TAC sep_name [sep_rc; sep_st] THEN
    let rc_v = mk_var (sep_rc, `:int64`) in
    let st_v = mk_var (sep_st, `:A`) in
    ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs))
     (subst [rc_v, `RCV:int64`; out_val, `OV:int64`; st_v, `STV:A`]
      `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
           read RSP s = word_sub stackpointer (word 104) /\
           read RAX s = RCV /\
           read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
           read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
           read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
           read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
           read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
           read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
           read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
           eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
             pat_fn lab_fn tell_l tell_r s /\
           (vm_mem:A->x86state->bool) STV s`) THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral mid1_abs))
        (ds_state_pred out_val st_t) THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_step_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `eq_step_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
        SUBGOAL_THEN (subst [mk_small_numeral start_off, `SOFF:num`] `read RIP s0 = word (pc_ds + SOFF)`)
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--s1_cnt) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (DS_OUT_PRES THEN NO_TAC) THEN
        TRY (DS_RO_PRES THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `set_told:A->int64->A`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 REPEAT CONJ_TAC THENL [
                   FIRST_X_ASSUM (fun h ->
                     if is_comb (concl h) && is_comb (rator (concl h)) &&
                        rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
                     then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
                     else fail());
                   ASM_REWRITE_TAC[];
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 ]
               else fail()) THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `560`;
        ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral mid2_abs))
          (ds_state_pred out_val st_tn) THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_step_ro_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `eq_step_ro_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
          SUBGOAL_THEN (subst [mk_small_numeral mid1_off, `M1OFF:num`] `read RIP s0 = word (pc_ds + M1OFF)`)
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--s2_cnt) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (DS_OUT_PRES THEN NO_TAC) THEN
          TRY (DS_RO_PRES THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `set_ntold:A->int64->A`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   REPEAT CONJ_TAC THENL [
                     FIRST_X_ASSUM (fun h ->
                       if is_comb (concl h) && is_comb (rator (concl h)) &&
                          rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
                       then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
                       else fail());
                     ASM_REWRITE_TAC[];
                     ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                   ]
                 else fail()) THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `560`;
          ENSURES_SEQUENCE_TAC `pc + 0x0e48`
           (subst [mk_small_numeral ret_abs, `RET_ABS:num`; out_val, `OV:int64`; st_tn, `STN:A`]
            `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                 read RSP s = word_sub stackpointer (word 112) /\
                 read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word (pc + RET_ABS) /\
                 read RDI s = vm /\ read RSI s = eqv /\
                 read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
                 read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
                 read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
                 read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
                 read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
                 read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
                 eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
                   pat_fn lab_fn tell_l tell_r s /\
                 (vm_mem:A->x86state->bool) STN s`) THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
            ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
            SUBGOAL_THEN (subst [mk_small_numeral mid2_off, `M2OFF:num`] `read RIP s0 = word (pc_ds + M2OFF)`)
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--3) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            TRY_CONJS_TAC [
              PRESERVE_EQ_BYTES_TAC;
              EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
              ALL_TAC
            ] THEN
            REPEAT CONJ_TAC THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (DS_OUT_PRES THEN NO_TAC) THEN
            TRY (DS_RO_PRES THEN NO_TAC) THEN
            TRY (DS_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `560`;
            GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
            GHOST_INTRO_TAC `r14_c:int64` `read R14` THEN
            GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
            FIRST_ASSUM (fun cth ->
              if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_sep_contract")) (concl cth) then
                let sc = SPECL [st_tn; `word_sub (stackpointer:int64) (word 112)`;
                                mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs));
                                `vm:int64`; `eqv:int64`; `step:int64`; `r13_c:int64`; `r14_c:int64`; `r15_c:int64`]
                               (REWRITE_RULE[eq_sep_contract] cth) in
                MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE sc))
              else fail()) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
              REWRITE_TAC (stack_frame_rews `560`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
              NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              MAP_EVERY UNABBREV_TAC [sep_rc; sep_st; sep_name] THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (DS_OUT_PRES THEN NO_TAC) THEN
              DS_RO_PRES
            ]
          ]
        ]
      ];
      ASM_CASES_TAC (mk_eq (rc_v, `word 1:int64`)) THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral next_abs))
          (ds_state_pred out_val st_v) THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
          ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
          SUBGOAL_THEN (subst [mk_small_numeral ret_off, `ROFF:num`] `read RIP s0 = word (pc_ds + ROFF)`)
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (DS_RO_PRES THEN NO_TAC) THEN
          TRY (DS_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `560`;
          cont_tac
        ];
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x14e4`
         (subst [rc_v, `RCV:int64`; out_val, `OV:int64`; st_v, `STV:A`]
          `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
               read RSP s = word_sub stackpointer (word 104) /\
               read RAX s = RCV /\ read RBX s = vm /\
               read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
               (vm_mem:A->x86state->bool) STV s`) THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
          ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
          SUBGOAL_THEN (subst [mk_small_numeral ret_off, `ROFF:num`] `read RIP s0 = word (pc_ds + ROFF)`)
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (DS_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `560`;
          DS_CHECK_ERR_EXIT rc_v st_v
        ]
      ]
    ] in
  (* Helper tactic: call decide_guards from start_off -> ret_off, check == 1 -> next_off (with jmp if is_at) *)
  let DS_GUARDS_TAC ~start_off ~ret_off ~next_off ~has_jmp ~st_in ~cont_tac =
    let ret_abs = 0x12ae + ret_off in
    let next_abs = 0x12ae + next_off in
    let ok_steps = if has_jmp then 3 else 2 in
    ABBREV_TAC (mk_eq (`gr:int64#bool#num#A`, mk_comb (`guards_f:A->int64#bool#num#A`, st_in))) THEN
    ABBREV_TUPLE_TAC "gr" ["grc"; "gw"; "gidx"; "stg"] THEN
    let out_after = `if gw then word (gidx:num) else out_fail0:int64` in
    ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs))
     (subst [out_after, `OA:int64`]
      `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
           read RSP s = word_sub stackpointer (word 104) /\
           read RAX s = grc /\
           read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
           read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
           read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
           read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
           read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
           read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
           read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OA) /\
           eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
             pat_fn lab_fn tell_l tell_r s /\
           (vm_mem:A->x86state->bool) (stg:A) s`) THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x1129`
       (subst [mk_small_numeral ret_abs, `RET_ABS:num`; st_in, `STI:A`]
        `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RSP s = word_sub stackpointer (word 112) /\
             read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word (pc + RET_ABS) /\
             read RDI s = vm /\ read RSI s = eqv /\
             read RDX s = guards /\ read RCX s = nguards /\ read R8 s = out_fail /\
             read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
             read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
             read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
             read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
             read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
             read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
             read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
             read (memory :> bytes64 stackpointer) s = returnaddress /\
             (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
             eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
               pat_fn lab_fn tell_l tell_r s /\
             (vm_mem:A->x86state->bool) STI s`) THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_step_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `eq_step_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
        SUBGOAL_THEN (subst [mk_small_numeral start_off, `SOFF:num`] `read RIP s0 = word (pc_ds + SOFF)`)
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--6) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        TRY_CONJS_TAC [
          PRESERVE_EQ_BYTES_TAC;
          EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (DS_OUT_PRES THEN NO_TAC) THEN
        TRY (DS_RO_PRES THEN NO_TAC) THEN
        TRY (DS_VM_PRES THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `560`;
        GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
        GHOST_INTRO_TAC `r14_c:int64` `read R14` THEN
        GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
        FIRST_ASSUM (fun cth ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_decide_guards_contract")) (concl cth) then
            let gc = SPECL [st_in; `out_fail0:int64`;
                            `word_sub (stackpointer:int64) (word 112)`;
                            mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs));
                            `vm:int64`; `eqv:int64`; `step:int64`; `r13_c:int64`; `r14_c:int64`; `r15_c:int64`]
                           (REWRITE_RULE[eq_decide_guards_contract] cth) in
            MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE gc))
          else fail()) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
          REWRITE_TAC (stack_frame_rews `560`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
          NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          MAP_EVERY UNABBREV_TAC ["grc"; "gw"; "gidx"; "stg"; "gr"] THEN
          ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
          REPEAT CONJ_TAC THEN
          TRY (DS_RO_PRES THEN NO_TAC) THEN
          (ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
            FIRST_X_ASSUM (fun h ->
              if concl h = `out_fail:int64 = word 0` then
                RULE_ASSUM_TAC (REWRITE_RULE[h; EQ_MAYCHANGE_PAIR_BYTES_0; EQ_MAYCHANGE_BYTES_0]) THEN ASSUME_TAC h
              else fail()) THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
            FIRST_X_ASSUM (fun h ->
              if concl h = `~(out_fail:int64 = word 0)` then
                RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h
              else fail()) THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
          ])
        ]
      ];
      ASM_CASES_TAC `grc:int64 = word 1` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral next_abs))
          (ds_state_pred out_after `stg:A`) THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
          ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
          SUBGOAL_THEN (subst [mk_small_numeral ret_off, `ROFF:num`] `read RIP s0 = word (pc_ds + ROFF)`)
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          (if has_jmp then X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC [3] else ALL_TAC) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (DS_RO_PRES THEN NO_TAC) THEN
          TRY (DS_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `560`;
          cont_tac
        ];
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x14e4`
         (subst [out_after, `OA:int64`]
          `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
               read RSP s = word_sub stackpointer (word 104) /\
               read RAX s = grc /\ read RBX s = vm /\
               read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OA) /\
               (vm_mem:A->x86state->bool) (stg:A) s`) THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
          ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
          SUBGOAL_THEN (subst [mk_small_numeral ret_off, `ROFF:num`] `read RIP s0 = word (pc_ds + ROFF)`)
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (DS_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `560`;
          DS_CHECK_ERR_EXIT `grc:int64` `stg:A`
        ]
      ]
    ] in
  (* Helper tactic: init r14=0, r15=n, run unify_loop_th, check == 1 -> cont_tac *)
  let DS_RUN_UNIFY_TAC ~init_off ~loop_off ~exit_off ~loop_th ~n_tm ~a_tm ~b_tm ~seq_name ~seq_rc ~seq_st ~st_in ~out_val ~cont_tac =
    let loop_abs = 0x12ae + loop_off in
    let exit_abs = 0x12ae + exit_off in
    ABBREV_TAC (mk_eq (mk_var (seq_name, `:int64#A`),
                       list_mk_comb (`eq_ds_unify_seq:(num->(A->int32->int32->int64#A)->(num->int32)->(num->int32)->num->A->int64#A)`,
                                     [mk_comb (`val:int64->num`, n_tm); `unify_f:A->int32->int32->int64#A`; a_tm; b_tm; `0`; st_in]))) THEN
    ABBREV_TUPLE_TAC seq_name [seq_rc; seq_st] THEN
    let rc_v = mk_var (seq_rc, `:int64`) in
    let st_v = mk_var (seq_st, `:A`) in
    ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral loop_abs))
     (subst [n_tm, `N_LIM:int64`; out_val, `OV:int64`; st_in, `STI:A`]
      `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
           read RSP s = word_sub stackpointer (word 104) /\
           read RBX s = vm /\ read RBP s = eqv /\ read R12 s = step /\
           read R14 s = word 0 /\ read R15 s = N_LIM /\
           read (memory :> bytes64 (word_sub stackpointer (word 104))) s = entry_mark /\
           read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_fuel /\
           read (memory :> bytes64 (word_sub stackpointer (word 88))) s = entry_told /\
           read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_ntold /\
           read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
           read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
           read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
           eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
             pat_fn lab_fn tell_l tell_r s /\
           (vm_mem:A->x86state->bool) STI s`) THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_step_ro_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `eq_step_ro_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
      SUBGOAL_THEN (subst [mk_small_numeral init_off, `IOFF:num`] `read RIP s0 = word (pc_ds + IOFF)`)
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (DS_RO_PRES THEN NO_TAC) THEN
      TRY (DS_VM_PRES THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `560`;
      ASM_CASES_TAC (mk_eq (rc_v, `word 1:int64`)) THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral exit_abs))
          (ds_state_pred out_val st_v) THEN
        CONJ_TAC THENL [
          MP_TAC (SPECL
            [mk_comb (`val:int64->num`, n_tm); `pc:num`; `vm:int64`; `eqv:int64`; `step:int64`;
             `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
             `out_fail:int64`; out_val;
             `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
             `uf:int64`; `active_apps:int64`; `touched:int64`;
             `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`; `bubble_en:int32`;
             `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
             `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
             `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
             `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
             `set_fuel:A->int64->A`; `set_told:A->int64->A`; `set_ntold:A->int64->A`;
             `entry_mark:int64`; `entry_fuel:int64`; `entry_told:int64`; `entry_ntold:int64`;
             `0`; st_in;
             `stackpointer:int64`; `returnaddress:int64`;
             `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
            loop_th) THEN
          ASM_REWRITE_TAC[eq_ds_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            MATCH_ACCEPT_TAC SUBSUMED_REFL;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            MAP_EVERY UNABBREV_TAC [seq_rc; seq_st; seq_name] THEN ASM_REWRITE_TAC[]
          ];
          cont_tac
        ];
        ASM_REWRITE_TAC[FST; SND] THEN
        MP_TAC (SPECL
          [mk_comb (`val:int64->num`, n_tm); `pc:num`; `vm:int64`; `eqv:int64`; `step:int64`;
           `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
           `out_fail:int64`; out_val;
           `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
           `uf:int64`; `active_apps:int64`; `touched:int64`;
           `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`; `bubble_en:int32`;
           `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
           `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
           `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
           `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
           `set_fuel:A->int64->A`; `set_told:A->int64->A`; `set_ntold:A->int64->A`;
           `entry_mark:int64`; `entry_fuel:int64`; `entry_told:int64`; `entry_ntold:int64`;
           `0`; st_in;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
          loop_th) THEN
        ASM_REWRITE_TAC[eq_ds_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_ACCEPT_TAC SUBSUMED_REFL;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          MAP_EVERY UNABBREV_TAC [seq_rc; seq_st; seq_name] THEN ASM_REWRITE_TAC[]
        ]
      ]
    ] in
  (* ---- Prologue: 0x12ae (+0x000) -> 0x12f3 (+0x045) ---- *)
  ENSURES_SEQUENCE_TAC `pc + 0x12f3` (ds_state_pred `out_fail0:int64` `st0:A`) THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[eq_ds_nonoverlap; LET_DEF; LET_END_DEF]) THEN
    SUBGOAL_THEN
      `read (memory :> bytes64 (word_add vm (word 112))) s0 = entry_mark /\
       read (memory :> bytes64 (word_add vm (word 144))) s0 = entry_fuel /\
       read (memory :> bytes64 (word_add vm (word 56))) s0 = entry_told /\
       read (memory :> bytes64 (word_add vm (word 136))) s0 = entry_ntold`
      STRIP_ASSUME_TAC THENL
    [MAP_EVERY EXPAND_TAC ["entry_mark"; "entry_fuel"; "entry_told"; "entry_ntold"] THEN
     FIRST_ASSUM (fun h ->
       if is_forall (concl h) && can (find_term ((=) `vm_ntrail:A->int64`)) (concl h) then
         MATCH_MP_TAC (SPECL [`st0:A`; `s0:x86state`] h) THEN ASM_REWRITE_TAC[]
       else fail()); ALL_TAC] THEN
    ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--19) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `560`)) THEN REWRITE_TAC (stack_frame_rews `560`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (DS_OUT_PRES THEN NO_TAC) THEN
    TRY (DS_RO_PRES THEN NO_TAC) THEN
    TRY (DS_VM_PRES THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `560`;
    (* ---- Optional Initial CC: +0x045 -> +0x05f (.Lds_use_init) ---- *)
    DS_OPT_CC_TAC ~start_off:0x045 ~ret_off:0x056 ~done_off:0x05f
      ~cc_name:"cc0" ~cc_rc:"cc0_rc" ~cc_st:"st_c0" ~st_in:`st0:A` ~out_val:`out_fail0:int64`
      ~cont_tac:(
        (* ---- Unify takes/reads: +0x05f -> +0x097 (.Lds_use_done) ---- *)
        DS_RUN_UNIFY_TAC ~init_off:0x05f ~loop_off:0x067 ~exit_off:0x097
          ~loop_th:TCALC_X86_EQ_DS_USE_LOOP ~n_tm:`nuse:int64`
          ~a_tm:`pat_fn:num->int32` ~b_tm:`lab_fn:num->int32`
          ~seq_name:"ur" ~seq_rc:"ur_rc" ~seq_st:"st_u" ~st_in:`st_c0:A` ~out_val:`out_fail0:int64`
          ~cont_tac:(
            (* ---- Branch on ask_cut = 0 (AskAfterTells) vs != 0 (AskBeforeTells) ---- *)
            ASM_CASES_TAC `ask_cut:int32 = word 0` THENL [
              (* === AskAfterTells: +0x097 -> +0x0a3 === *)
              ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x1351` (ds_state_pred `out_fail0:int64` `st_u:A`) THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_step_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `eq_step_ro_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x097)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (DS_RO_PRES THEN NO_TAC) THEN
                TRY (DS_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `560`;
                (* AT tells: +0x0a3 -> +0x0d8 *)
                DS_RUN_UNIFY_TAC ~init_off:0x0a3 ~loop_off:0x0ab ~exit_off:0x0d8
                  ~loop_th:TCALC_X86_EQ_DS_AT_TELLS_LOOP ~n_tm:`ntells:int64`
                  ~a_tm:`tell_l:num->int32` ~b_tm:`tell_r:num->int32`
                  ~seq_name:"tr" ~seq_rc:"tr_rc" ~seq_st:"st_t" ~st_in:`st_u:A` ~out_val:`out_fail0:int64`
                  ~cont_tac:(
                    (* AT cc: +0x0d8 -> +0x0f2 *)
                    DS_OPT_CC_TAC ~start_off:0x0d8 ~ret_off:0x0e9 ~done_off:0x0f2
                      ~cc_name:"cc1" ~cc_rc:"cc1_rc" ~cc_st:"st_c1" ~st_in:`st_t:A` ~out_val:`out_fail0:int64`
                      ~cont_tac:(
                        (* AT sep(apart, napart): +0x0f2 -> +0x11c *)
                        DS_SEP_TAC ~start_off:0x0f2 ~mid1_off:0x0fb ~mid2_off:0x107 ~ret_off:0x112 ~next_off:0x11c
                          ~zero_told:false ~sep_name:"sr" ~sep_rc:"sr_rc" ~sep_st:"st_s" ~st_in:`st_c1:A`
                          ~out_val:`out_fail0:int64`
                          ~cont_tac:(
                            (* AT decide_guards: +0x11c -> +0x136 -> .Lds_admit (+0x218) *)
                            DS_GUARDS_TAC ~start_off:0x11c ~ret_off:0x136 ~next_off:0x218 ~has_jmp:true
                              ~st_in:`st_s:A`
                              ~cont_tac:(DS_ADMIT_EXIT `stg:A`)
                          )
                      )
                  )
              ];
              (* === AskBeforeTells: +0x097 -> +0x145 === *)
              ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x13f3` (ds_state_pred `out_fail0:int64` `st_u:A`) THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_STEP) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_step_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `eq_step_ro_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_ds = pc + 0x12ae` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x097)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_STEP_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (DS_RO_PRES THEN NO_TAC) THEN
                TRY (DS_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `560`;
                (* BT cc1: +0x145 -> +0x15f *)
                DS_OPT_CC_TAC ~start_off:0x145 ~ret_off:0x156 ~done_off:0x15f
                  ~cc_name:"cc1" ~cc_rc:"cc1_rc" ~cc_st:"st_c1" ~st_in:`st_u:A` ~out_val:`out_fail0:int64`
                  ~cont_tac:(
                    (* BT sep1(0, 0): +0x15f -> +0x187 *)
                    DS_SEP_TAC ~start_off:0x15f ~mid1_off:0x167 ~mid2_off:0x172 ~ret_off:0x17d ~next_off:0x187
                      ~zero_told:true ~sep_name:"sr1" ~sep_rc:"sr1_rc" ~sep_st:"st_s1" ~st_in:`st_c1:A`
                      ~out_val:`out_fail0:int64`
                      ~cont_tac:(
                        (* BT decide_guards: +0x187 -> +0x1a1 -> +0x1ab *)
                        DS_GUARDS_TAC ~start_off:0x187 ~ret_off:0x1a1 ~next_off:0x1ab ~has_jmp:false
                          ~st_in:`st_s1:A`
                          ~cont_tac:(
                            (* BT tells: +0x1ab -> +0x1dc *)
                            DS_RUN_UNIFY_TAC ~init_off:0x1ab ~loop_off:0x1b3 ~exit_off:0x1dc
                              ~loop_th:TCALC_X86_EQ_DS_BT_TELLS_LOOP ~n_tm:`ntells:int64`
                              ~a_tm:`tell_l:num->int32` ~b_tm:`tell_r:num->int32`
                              ~seq_name:"tr" ~seq_rc:"tr_rc" ~seq_st:"st_t" ~st_in:`stg:A`
                              ~out_val:`if gw then word (gidx:num) else out_fail0:int64`
                              ~cont_tac:(
                                (* BT cc2: +0x1dc -> +0x1f2 *)
                                DS_OPT_CC_TAC ~start_off:0x1dc ~ret_off:0x1ed ~done_off:0x1f2
                                  ~cc_name:"cc2" ~cc_rc:"cc2_rc" ~cc_st:"st_c2" ~st_in:`st_t:A`
                                  ~out_val:`if gw then word (gidx:num) else out_fail0:int64`
                                  ~cont_tac:(
                                    (* BT sep2(apart, napart): +0x1f2 -> +0x218 (.Lds_admit) *)
                                    DS_SEP_TAC ~start_off:0x1f2 ~mid1_off:0x1fb ~mid2_off:0x207 ~ret_off:0x212 ~next_off:0x218
                                      ~zero_told:false ~sep_name:"sr2" ~sep_rc:"sr2_rc" ~sep_st:"st_s2" ~st_in:`st_c2:A`
                                      ~out_val:`if gw then word (gidx:num) else out_fail0:int64`
                                      ~cont_tac:(DS_ADMIT_EXIT `st_s2:A`)
                                  )
                              )
                          )
                      )
                  )
              ]
            ]
          )
      )
  ]);;

(* Combined machine-code + rollback soundness theorem for tcalc_x86_eq_decide_step *)
let TCALC_X86_EQ_DECIDE_STEP_SOUND_ROLLBACK = prove
 (`!pc vm eqv step pat lab tells guards apart out_fail out_fail0
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nuse ntells nguards napart ask_cut bubble_en
    pat_fn lab_fn tell_l tell_r
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    vm_mem vm_ntrail vm_fuel vm_told vm_ntold
    set_fuel set_told set_ntold
    cc_f unify_f sep_f guards_f undo_f (st0:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
     eq_cc_close_contract pc vm eqv cc_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_unify_contract pc vm eqv unify_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_sep_contract pc vm eqv sep_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_decide_guards_contract pc vm eqv guards nguards out_fail guards_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_undo_contract pc vm undo_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     (!st:A s. vm_mem st s
        ==> read (memory :> bytes64 (word_add vm (word 112))) s = vm_ntrail st /\
            read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st /\
            read (memory :> bytes64 (word_add vm (word 56))) s = vm_told st /\
            read (memory :> bytes64 (word_add vm (word 136))) s = vm_ntold st) /\
     (!st:A s s'.
        vm_mem st s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 560), 560);
                    memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st s') /\
     (!st:A v s s'.
        vm_mem st s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_fuel st v) s') /\
     (!st:A v s s'.
        vm_mem st s /\
        read (memory :> bytes64 (word_add vm (word 56))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 56), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_told st v) s') /\
     (!st:A v s s'.
        vm_mem st s /\
        read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (set_ntold st v) s') /\
     eq_ds_nonoverlap pc vm eqv step pat lab tells out_fail
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nuse ntells nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x12ae) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\ read RDX s = step /\ read RCX s = out_fail /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                eq_step_ro_mem eqv step pat lab tells guards apart nuse ntells nguards napart ask_cut bubble_en
                  pat_fn lab_fn tell_l tell_r s /\
                vm_mem st0 s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                (read RAX s = word 1
                 ==> ?st_ok. vm_mem (set_ntold (set_told st_ok (vm_told st0)) (vm_ntold st0)) s) /\
                (~(read RAX s = word 1)
                 ==> ?st_mid.
                       vm_mem (set_ntold (set_told (undo_f st_mid (vm_ntrail st0)) (vm_told st0)) (vm_ntold st0)) s \/
                       vm_mem (set_ntold (set_told (set_fuel (undo_f st_mid (vm_ntrail st0)) (vm_fuel st0))
                                                   (vm_told st0)) (vm_ntold st0)) s) /\
                (~(read RAX s = word 1) /\ ~(read RAX s = word 0xfffffffffffffff8) /\ ival (read RAX s) <= --(&3)
                 ==> ?st_mid.
                       vm_mem (set_ntold (set_told (set_fuel (undo_f st_mid (vm_ntrail st0)) (vm_fuel st0))
                                                   (vm_told st0)) (vm_ntold st0)) s))
           (eq_ds_write_frame stackpointer out_fail vm bind_p env_p trail_p seen work pairs uf active_apps touched
                              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL
    [`pc:num`; `vm:int64`; `eqv:int64`; `step:int64`;
     `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
     `out_fail:int64`; `out_fail0:int64`;
     `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
     `uf:int64`; `active_apps:int64`; `touched:int64`;
     `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`; `bubble_en:int32`;
     `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
     `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
     `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
     `vm_mem:A->x86state->bool`; `vm_ntrail:A->int64`; `vm_fuel:A->int64`;
     `vm_told:A->int64`; `vm_ntold:A->int64`;
     `set_fuel:A->int64->A`; `set_told:A->int64->A`; `set_ntold:A->int64->A`;
     `cc_f:A->int64#A`; `unify_f:A->int32->int32->int64#A`; `sep_f:A->int64#A`;
     `guards_f:A->int64#bool#num#A`; `undo_f:A->int64->A`; `st0:A`;
     `stackpointer:int64`; `returnaddress:int64`;
     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
    TCALC_X86_EQ_DECIDE_STEP_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
  REPEAT CONJ_TAC THENL [
    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_ACCEPT_TAC SUBSUMED_REFL;
    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC (SPECL
      [`vm_ntrail:A->int64`; `vm_fuel:A->int64`; `vm_told:A->int64`; `vm_ntold:A->int64`;
       `set_fuel:A->int64->A`; `set_told:A->int64->A`; `set_ntold:A->int64->A`;
       `cc_f:A->int64#A`; `unify_f:A->int32->int32->int64#A`; `sep_f:A->int64#A`;
       `guards_f:A->int64#bool#num#A`; `undo_f:A->int64->A`;
       `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
       `apart:int64`; `nuse:int64`; `ntells:int64`; `napart:int64`; `ask_cut:int32`; `bubble_en:int32`; `st0:A`]
      EQ_DECIDE_STEP_SPEC_ROLLBACK_SOUND) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_MESON_TAC[]
  ]);;

let () = Printf.printf "[PROVED] eq_decide_step (tcalc_x86_eq_decide_step 693B + rollback soundness)\n%!";;
