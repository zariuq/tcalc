(* ========================================================================= *)
(* HOL Light machine-code verification of .Leq_guard_scan and                *)
(* .Leq_decide_guards                                                        *)
(* Target: build/tcalc_x86_eq.o, section .text slices:                       *)
(*   Slice 19: [0x0f46 .. 0x1129) (483 bytes, .Leq_guard_scan)               *)
(*   Slice 20: [0x1129 .. 0x12ae) (389 bytes, .Leq_decide_guards)            *)
(* ========================================================================= *)

let tcalc_x86_eq_guard_scan_mc =
  assert_elf_slice "tcalc_x86_eq_guard_scan_mc" tcalc_x86_core_object 0x0f46
[
  0x53;                                     (* 0x0f46 (+0x000): push   %rbx *)
  0x55;                                     (* 0x0f47 (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x0f48 (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x0f4a (+0x004): push   %r13 *)
  0x41; 0x56;                               (* 0x0f4c (+0x006): push   %r14 *)
  0x41; 0x57;                               (* 0x0f4e (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                   (* 0x0f50 (+0x00a): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0x0f54 (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                         (* 0x0f57 (+0x011): mov    %rsi,%rbp *)
  0x49; 0x89; 0xd4;                         (* 0x0f5a (+0x014): mov    %rdx,%r12 *)
  0x48; 0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00; (* 0x0f5d (+0x017): movq $0x0,(%rsp) *)
  0xc7; 0x44; 0x24; 0x08; 0x00; 0x00; 0x00; 0x00; (* 0x0f65 (+0x01f): movl $0x0,0x8(%rsp) *)
  0x41; 0x83; 0x3c; 0x24; 0x09;             (* 0x0f6d (+0x027): cmpl   $0x9,(%r12) *)
  0x75; 0x14;                               (* 0x0f72 (+0x02c): jne    0x0f88 (+0x042) *)
  0x49; 0x83; 0x7c; 0x24; 0x10; 0x00;       (* 0x0f74 (+0x02e): cmpq   $0x0,0x10(%r12) *)
  0x74; 0x0c;                               (* 0x0f7a (+0x034): je     0x0f88 (+0x042) *)
  0x49; 0x83; 0x7c; 0x24; 0x20; 0x00;       (* 0x0f7c (+0x036): cmpq   $0x0,0x20(%r12) *)
  0x0f; 0x84; 0x75; 0x01; 0x00; 0x00;       (* 0x0f82 (+0x03c): je     0x10fd (+0x1b7) *)
  0x44; 0x8b; 0xab; 0xb8; 0x00; 0x00; 0x00; (* 0x0f88 (+0x042): mov    0xb8(%rbx),%r13d *)
  0x41; 0x83; 0xfd; 0xff;                   (* 0x0f8f (+0x049): cmp    $0xffffffff,%r13d *)
  0x0f; 0x84; 0x3b; 0x01; 0x00; 0x00;       (* 0x0f93 (+0x04d): je     0x10d4 (+0x18e) *)
  0x48; 0x89; 0xdf;                         (* 0x0f99 (+0x053): mov    %rbx,%rdi *)
  0xe8; 0x5f; 0xf0; 0xff; 0xff;             (* 0x0f9c (+0x056): call   0x0000 (.Leq_fuel_tick) *)
  0x85; 0xc0;                               (* 0x0fa1 (+0x05b): test   %eax,%eax *)
  0x0f; 0x84; 0x61; 0x01; 0x00; 0x00;       (* 0x0fa3 (+0x05d): je     0x110a (+0x1c4) *)
  0x44; 0x89; 0xe8;                         (* 0x0fa9 (+0x063): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                   (* 0x0fac (+0x066): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                   (* 0x0fb0 (+0x06a): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x7b; 0x58;                   (* 0x0fb4 (+0x06e): add    0x58(%rbx),%r15 *)
  0x41; 0x8b; 0x4c; 0x24; 0x04;             (* 0x0fb8 (+0x072): mov    0x4(%r12),%ecx *)
  0x83; 0xf9; 0xff;                         (* 0x0fbd (+0x077): cmp    $0xffffffff,%ecx *)
  0x74; 0x0a;                               (* 0x0fc0 (+0x07a): je     0x0fcc (+0x086) *)
  0x41; 0x3b; 0x4f; 0x10;                   (* 0x0fc2 (+0x07c): cmp    0x10(%r15),%ecx *)
  0x0f; 0x85; 0xf0; 0x00; 0x00; 0x00;       (* 0x0fc6 (+0x080): jne    0x10bc (+0x176) *)
  0x41; 0x83; 0x7f; 0x0c; 0x00;             (* 0x0fcc (+0x086): cmpl   $0x0,0xc(%r15) *)
  0x75; 0x58;                               (* 0x0fd1 (+0x08b): jne    0x102b (+0x0e5) *)
  0x45; 0x8b; 0x77; 0x08;                   (* 0x0fd3 (+0x08d): mov    0x8(%r15),%r14d *)
  0x48; 0x89; 0xdf;                         (* 0x0fd7 (+0x091): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x0fda (+0x094): mov    %rbp,%rsi *)
  0x41; 0x8b; 0x54; 0x24; 0x08;             (* 0x0fdd (+0x097): mov    0x8(%r12),%edx *)
  0x44; 0x89; 0xf1;                         (* 0x0fe2 (+0x09c): mov    %r14d,%ecx *)
  0xe8; 0xa7; 0xf9; 0xff; 0xff;             (* 0x0fe5 (+0x09f): call   0x0991 (same_rational) *)
  0x48; 0x85; 0xc0;                         (* 0x0fea (+0x0a4): test   %rax,%rax *)
  0x0f; 0x88; 0x27; 0x01; 0x00; 0x00;       (* 0x0fed (+0x0a7): js     0x111a (+0x1d4) *)
  0x0f; 0x85; 0x87; 0x00; 0x00; 0x00;       (* 0x0ff3 (+0x0ad): jne    0x1080 (+0x13a) *)
  0x41; 0x83; 0x3c; 0x24; 0x05;             (* 0x0ff9 (+0x0b3): cmpl   $0x5,(%r12) *)
  0x0f; 0x84; 0xb8; 0x00; 0x00; 0x00;       (* 0x0ffe (+0x0b8): je     0x10bc (+0x176) *)
  0x48; 0x89; 0xdf;                         (* 0x1004 (+0x0be): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x1007 (+0x0c1): mov    %rbp,%rsi *)
  0x41; 0x8b; 0x54; 0x24; 0x08;             (* 0x100a (+0x0c4): mov    0x8(%r12),%edx *)
  0x44; 0x89; 0xf1;                         (* 0x100f (+0x0c9): mov    %r14d,%ecx *)
  0xe8; 0xc2; 0xfe; 0xff; 0xff;             (* 0x1012 (+0x0cc): call   0x0ed9 (possible_rational) *)
  0x48; 0x85; 0xc0;                         (* 0x1017 (+0x0d1): test   %rax,%rax *)
  0x0f; 0x88; 0xfa; 0x00; 0x00; 0x00;       (* 0x101a (+0x0d4): js     0x111a (+0x1d4) *)
  0x0f; 0x85; 0xd7; 0x00; 0x00; 0x00;       (* 0x1020 (+0x0da): jne    0x10fd (+0x1b7) *)
  0xe9; 0x91; 0x00; 0x00; 0x00;             (* 0x1026 (+0x0e0): jmp    0x10bc (+0x176) *)
  0x41; 0x83; 0x3c; 0x24; 0x05;             (* 0x102b (+0x0e5): cmpl   $0x5,(%r12) *)
  0x0f; 0x84; 0x86; 0x00; 0x00; 0x00;       (* 0x1030 (+0x0ea): je     0x10bc (+0x176) *)
  0x48; 0x8b; 0x45; 0x38;                   (* 0x1036 (+0x0f0): mov    0x38(%rbp),%rax *)
  0x48; 0x85; 0xc0;                         (* 0x103a (+0x0f4): test   %rax,%rax *)
  0x0f; 0x84; 0xd0; 0x00; 0x00; 0x00;       (* 0x103d (+0x0f7): je     0x1113 (+0x1cd) *)
  0x44; 0x89; 0xe9;                         (* 0x1043 (+0x0fd): mov    %r13d,%ecx *)
  0x48; 0x3b; 0x4d; 0x40;                   (* 0x1046 (+0x100): cmp    0x40(%rbp),%rcx *)
  0x0f; 0x83; 0xc3; 0x00; 0x00; 0x00;       (* 0x104a (+0x104): jae    0x1113 (+0x1cd) *)
  0x8b; 0x0c; 0x88;                         (* 0x1050 (+0x10a): mov    (%rax,%rcx,4),%ecx *)
  0x85; 0xc9;                               (* 0x1053 (+0x10d): test   %ecx,%ecx *)
  0x0f; 0x84; 0xb8; 0x00; 0x00; 0x00;       (* 0x1055 (+0x10f): je     0x1113 (+0x1cd) *)
  0x48; 0x89; 0xdf;                         (* 0x105b (+0x115): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x105e (+0x118): mov    %rbp,%rsi *)
  0x41; 0x8b; 0x54; 0x24; 0x08;             (* 0x1061 (+0x11b): mov    0x8(%r12),%edx *)
  0xe8; 0x6e; 0xfe; 0xff; 0xff;             (* 0x1066 (+0x120): call   0x0ed9 (possible_rational) *)
  0x48; 0x85; 0xc0;                         (* 0x106b (+0x125): test   %rax,%rax *)
  0x0f; 0x88; 0xa6; 0x00; 0x00; 0x00;       (* 0x106e (+0x128): js     0x111a (+0x1d4) *)
  0x74; 0x46;                               (* 0x1074 (+0x12e): je     0x10bc (+0x176) *)
  0xc7; 0x44; 0x24; 0x08; 0x01; 0x00; 0x00; 0x00; (* 0x1076 (+0x130): movl $0x1,0x8(%rsp) *)
  0xeb; 0x3c;                               (* 0x107e (+0x138): jmp    0x10bc (+0x176) *)
  0x41; 0x8b; 0x04; 0x24;                   (* 0x1080 (+0x13a): mov    (%r12),%eax *)
  0x83; 0xf8; 0x05;                         (* 0x1084 (+0x13e): cmp    $0x5,%eax *)
  0x74; 0x6b;                               (* 0x1087 (+0x141): je     0x10f4 (+0x1ae) *)
  0x83; 0xf8; 0x01;                         (* 0x1089 (+0x143): cmp    $0x1,%eax *)
  0x74; 0x6f;                               (* 0x108c (+0x146): je     0x10fd (+0x1b7) *)
  0x83; 0xf8; 0x09;                         (* 0x108e (+0x148): cmp    $0x9,%eax *)
  0x75; 0x25;                               (* 0x1091 (+0x14b): jne    0x10b8 (+0x172) *)
  0x44; 0x89; 0xe8;                         (* 0x1093 (+0x14d): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                   (* 0x1096 (+0x150): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                   (* 0x109a (+0x154): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x7b; 0x58;                   (* 0x109e (+0x158): add    0x58(%rbx),%r15 *)
  0x49; 0x8b; 0x7c; 0x24; 0x20;             (* 0x10a2 (+0x15c): mov    0x20(%r12),%rdi *)
  0x49; 0x8b; 0x74; 0x24; 0x10;             (* 0x10a7 (+0x161): mov    0x10(%r12),%rsi *)
  0x49; 0x8b; 0x17;                         (* 0x10ac (+0x166): mov    (%r15),%rdx *)
  0xe8; 0x2f; 0xf3; 0xff; 0xff;             (* 0x10af (+0x169): call   0x03e3 (.Leq_bsearch_u64) *)
  0x85; 0xc0;                               (* 0x10b4 (+0x16e): test   %eax,%eax *)
  0x74; 0x45;                               (* 0x10b6 (+0x170): je     0x10fd (+0x1b7) *)
  0x48; 0xff; 0x04; 0x24;                   (* 0x10b8 (+0x172): incq   (%rsp) *)
  0x44; 0x89; 0xe8;                         (* 0x10bc (+0x176): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                   (* 0x10bf (+0x179): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                   (* 0x10c3 (+0x17d): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x7b; 0x58;                   (* 0x10c7 (+0x181): add    0x58(%rbx),%r15 *)
  0x45; 0x8b; 0x6f; 0x18;                   (* 0x10cb (+0x185): mov    0x18(%r15),%r13d *)
  0xe9; 0xbb; 0xfe; 0xff; 0xff;             (* 0x10cf (+0x189): jmp    0x0f8f (+0x049) *)
  0x41; 0x8b; 0x04; 0x24;                   (* 0x10d4 (+0x18e): mov    (%r12),%eax *)
  0x83; 0xf8; 0x05;                         (* 0x10d8 (+0x192): cmp    $0x5,%eax *)
  0x74; 0x20;                               (* 0x10db (+0x195): je     0x10fd (+0x1b7) *)
  0x83; 0x7c; 0x24; 0x08; 0x00;             (* 0x10dd (+0x197): cmpl   $0x0,0x8(%rsp) *)
  0x75; 0x1d;                               (* 0x10e2 (+0x19c): jne    0x1101 (+0x1bb) *)
  0x83; 0xf8; 0x01;                         (* 0x10e4 (+0x19e): cmp    $0x1,%eax *)
  0x74; 0x0b;                               (* 0x10e7 (+0x1a1): je     0x10f4 (+0x1ae) *)
  0x48; 0x8b; 0x0c; 0x24;                   (* 0x10e9 (+0x1a3): mov    (%rsp),%rcx *)
  0x49; 0x3b; 0x4c; 0x24; 0x10;             (* 0x10ed (+0x1a7): cmp    0x10(%r12),%rcx *)
  0x75; 0x09;                               (* 0x10f2 (+0x1ac): jne    0x10fd (+0x1b7) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x10f4 (+0x1ae): mov    $0x1,%rax *)
  0xeb; 0x1d;                               (* 0x10fb (+0x1b5): jmp    0x111a (+0x1d4) *)
  0x31; 0xc0;                               (* 0x10fd (+0x1b7): xor    %eax,%eax *)
  0xeb; 0x19;                               (* 0x10ff (+0x1b9): jmp    0x111a (+0x1d4) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff; (* 0x1101 (+0x1bb): mov    $-1,%rax *)
  0xeb; 0x10;                               (* 0x1108 (+0x1c2): jmp    0x111a (+0x1d4) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* 0x110a (+0x1c4): mov    $-2,%rax *)
  0xeb; 0x07;                               (* 0x1111 (+0x1cb): jmp    0x111a (+0x1d4) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 0x1113 (+0x1cd): mov    $-7,%rax *)
  0x48; 0x83; 0xc4; 0x18;                   (* 0x111a (+0x1d4): add    $0x18,%rsp *)
  0x41; 0x5f;                               (* 0x111e (+0x1d8): pop    %r15 *)
  0x41; 0x5e;                               (* 0x1120 (+0x1da): pop    %r14 *)
  0x41; 0x5d;                               (* 0x1122 (+0x1dc): pop    %r13 *)
  0x41; 0x5c;                               (* 0x1124 (+0x1de): pop    %r12 *)
  0x5d;                                     (* 0x1126 (+0x1e0): pop    %rbp *)
  0x5b;                                     (* 0x1127 (+0x1e1): pop    %rbx *)
  0xc3                                      (* 0x1128 (+0x1e2): ret *)
];;

let tcalc_x86_eq_decide_guards_mc =
  assert_elf_slice "tcalc_x86_eq_decide_guards_mc" tcalc_x86_core_object 0x1129
[
  0x53;                                     (* 0x1129 (+0x000): push   %rbx *)
  0x55;                                     (* 0x112a (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x112b (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x112d (+0x004): push   %r13 *)
  0x41; 0x56;                               (* 0x112f (+0x006): push   %r14 *)
  0x41; 0x57;                               (* 0x1131 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                   (* 0x1133 (+0x00a): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0x1137 (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                         (* 0x113a (+0x011): mov    %rsi,%rbp *)
  0x49; 0x89; 0xd4;                         (* 0x113d (+0x014): mov    %rdx,%r12 *)
  0x49; 0x89; 0xcd;                         (* 0x1140 (+0x017): mov    %rcx,%r13 *)
  0x4c; 0x89; 0x44; 0x24; 0x10;             (* 0x1143 (+0x01a): mov    %r8,0x10(%rsp) *)
  0xc7; 0x44; 0x24; 0x18; 0x00; 0x00; 0x00; 0x00; (* 0x1148 (+0x01f): movl $0x0,0x18(%rsp) *)
  0x45; 0x31; 0xf6;                         (* 0x1150 (+0x027): xor    %r14d,%r14d *)
  0x4d; 0x39; 0xee;                         (* 0x1153 (+0x02a): cmp    %r13,%r14 *)
  0x0f; 0x83; 0x23; 0x01; 0x00; 0x00;       (* 0x1156 (+0x02d): jae    0x127f (+0x156) *)
  0x4c; 0x89; 0xf0;                         (* 0x115c (+0x033): mov    %r14,%rax *)
  0x4c; 0x8d; 0x3c; 0x80;                   (* 0x115f (+0x036): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                   (* 0x1163 (+0x03a): shl    $0x3,%r15 *)
  0x4d; 0x01; 0xe7;                         (* 0x1167 (+0x03e): add    %r12,%r15 *)
  0x41; 0x8b; 0x07;                         (* 0x116a (+0x041): mov    (%r15),%eax *)
  0x83; 0xf8; 0x00;                         (* 0x116d (+0x044): cmp    $0x0,%eax *)
  0x74; 0x38;                               (* 0x1170 (+0x047): je     0x11aa (+0x081) *)
  0x83; 0xf8; 0x06;                         (* 0x1172 (+0x049): cmp    $0x6,%eax *)
  0x74; 0x4b;                               (* 0x1175 (+0x04c): je     0x11c2 (+0x099) *)
  0x83; 0xf8; 0x07;                         (* 0x1177 (+0x04e): cmp    $0x7,%eax *)
  0x74; 0x6d;                               (* 0x117a (+0x051): je     0x11e9 (+0x0c0) *)
  0x83; 0xf8; 0x08;                         (* 0x117c (+0x053): cmp    $0x8,%eax *)
  0x74; 0x68;                               (* 0x117f (+0x056): je     0x11e9 (+0x0c0) *)
  0x83; 0xf8; 0x01;                         (* 0x1181 (+0x058): cmp    $0x1,%eax *)
  0x0f; 0x84; 0xb2; 0x00; 0x00; 0x00;       (* 0x1184 (+0x05b): je     0x123c (+0x113) *)
  0x83; 0xf8; 0x02;                         (* 0x118a (+0x061): cmp    $0x2,%eax *)
  0x0f; 0x84; 0xa9; 0x00; 0x00; 0x00;       (* 0x118d (+0x064): je     0x123c (+0x113) *)
  0x83; 0xf8; 0x05;                         (* 0x1193 (+0x06a): cmp    $0x5,%eax *)
  0x0f; 0x84; 0xa0; 0x00; 0x00; 0x00;       (* 0x1196 (+0x06d): je     0x123c (+0x113) *)
  0x83; 0xf8; 0x09;                         (* 0x119c (+0x073): cmp    $0x9,%eax *)
  0x0f; 0x84; 0x97; 0x00; 0x00; 0x00;       (* 0x119f (+0x076): je     0x123c (+0x113) *)
  0xe9; 0xee; 0x00; 0x00; 0x00;             (* 0x11a5 (+0x07c): jmp    0x1298 (+0x16f) *)
  0x48; 0x89; 0xdf;                         (* 0x11aa (+0x081): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x11ad (+0x084): mov    %rbp,%rsi *)
  0x41; 0x8b; 0x57; 0x08;                   (* 0x11b0 (+0x087): mov    0x8(%r15),%edx *)
  0x41; 0x8b; 0x4f; 0x0c;                   (* 0x11b4 (+0x08b): mov    0xc(%r15),%ecx *)
  0xe8; 0xd4; 0xf7; 0xff; 0xff;             (* 0x11b8 (+0x08f): call   0x0991 (same_rational) *)
  0xe9; 0x88; 0x00; 0x00; 0x00;             (* 0x11bd (+0x094): jmp    0x124a (+0x121) *)
  0x48; 0x89; 0xdf;                         (* 0x11c2 (+0x099): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x11c5 (+0x09c): mov    %rbp,%rsi *)
  0x41; 0x8b; 0x57; 0x08;                   (* 0x11c8 (+0x09f): mov    0x8(%r15),%edx *)
  0x41; 0x8b; 0x4f; 0x0c;                   (* 0x11cc (+0x0a3): mov    0xc(%r15),%ecx *)
  0xe8; 0x04; 0xfd; 0xff; 0xff;             (* 0x11d0 (+0x0a7): call   0x0ed9 (possible_rational) *)
  0x48; 0x85; 0xc0;                         (* 0x11d5 (+0x0ac): test   %rax,%rax *)
  0x0f; 0x88; 0xc1; 0x00; 0x00; 0x00;       (* 0x11d8 (+0x0af): js     0x129f (+0x176) *)
  0x48; 0x85; 0xc0;                         (* 0x11de (+0x0b5): test   %rax,%rax *)
  0x0f; 0x94; 0xc0;                         (* 0x11e1 (+0x0b8): sete   %al *)
  0x0f; 0xb6; 0xc0;                         (* 0x11e4 (+0x0bb): movzbl %al,%eax *)
  0xeb; 0x61;                               (* 0x11e7 (+0x0be): jmp    0x124a (+0x121) *)
  0x48; 0x89; 0xdf;                         (* 0x11e9 (+0x0c0): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x77; 0x08;                   (* 0x11ec (+0x0c3): mov    0x8(%r15),%esi *)
  0x48; 0x8d; 0x14; 0x24;                   (* 0x11f0 (+0x0c7): lea    (%rsp),%rdx *)
  0xe8; 0x12; 0xf1; 0xff; 0xff;             (* 0x11f4 (+0x0cb): call   0x030b (.Leq_eval_arith) *)
  0x48; 0x83; 0xf8; 0xff;                   (* 0x11f9 (+0x0d0): cmp    $-1,%rax *)
  0x74; 0x5a;                               (* 0x11fd (+0x0d4): je     0x1259 (+0x130) *)
  0x48; 0x85; 0xc0;                         (* 0x11ff (+0x0d6): test   %rax,%rax *)
  0x74; 0x65;                               (* 0x1202 (+0x0d9): je     0x1269 (+0x140) *)
  0x48; 0x89; 0xdf;                         (* 0x1204 (+0x0db): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x77; 0x0c;                   (* 0x1207 (+0x0de): mov    0xc(%r15),%esi *)
  0x48; 0x8d; 0x54; 0x24; 0x08;             (* 0x120b (+0x0e2): lea    0x8(%rsp),%rdx *)
  0xe8; 0xf6; 0xf0; 0xff; 0xff;             (* 0x1210 (+0x0e7): call   0x030b (.Leq_eval_arith) *)
  0x48; 0x83; 0xf8; 0xff;                   (* 0x1215 (+0x0ec): cmp    $-1,%rax *)
  0x74; 0x3e;                               (* 0x1219 (+0x0f0): je     0x1259 (+0x130) *)
  0x48; 0x85; 0xc0;                         (* 0x121b (+0x0f2): test   %rax,%rax *)
  0x74; 0x49;                               (* 0x121e (+0x0f5): je     0x1269 (+0x140) *)
  0x48; 0x8b; 0x04; 0x24;                   (* 0x1220 (+0x0f7): mov    (%rsp),%rax *)
  0x41; 0x83; 0x3f; 0x07;                   (* 0x1224 (+0x0fb): cmpl   $0x7,(%r15) *)
  0x75; 0x09;                               (* 0x1228 (+0x0ff): jne    0x1233 (+0x10a) *)
  0x48; 0x3b; 0x44; 0x24; 0x08;             (* 0x122a (+0x101): cmp    0x8(%rsp),%rax *)
  0x7d; 0x38;                               (* 0x122f (+0x106): jge    0x1269 (+0x140) *)
  0xeb; 0x2e;                               (* 0x1231 (+0x108): jmp    0x1261 (+0x138) *)
  0x48; 0x3b; 0x44; 0x24; 0x08;             (* 0x1233 (+0x10a): cmp    0x8(%rsp),%rax *)
  0x7f; 0x2f;                               (* 0x1238 (+0x10f): jg     0x1269 (+0x140) *)
  0xeb; 0x25;                               (* 0x123a (+0x111): jmp    0x1261 (+0x138) *)
  0x48; 0x89; 0xdf;                         (* 0x123c (+0x113): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                         (* 0x123f (+0x116): mov    %rbp,%rsi *)
  0x4c; 0x89; 0xfa;                         (* 0x1242 (+0x119): mov    %r15,%rdx *)
  0xe8; 0xfc; 0xfc; 0xff; 0xff;             (* 0x1245 (+0x11c): call   0x0f46 (.Leq_guard_scan) *)
  0x48; 0x83; 0xf8; 0xff;                   (* 0x124a (+0x121): cmp    $-1,%rax *)
  0x74; 0x09;                               (* 0x124e (+0x125): je     0x1259 (+0x130) *)
  0x7c; 0x4d;                               (* 0x1250 (+0x127): jl     0x129f (+0x176) *)
  0x48; 0x85; 0xc0;                         (* 0x1252 (+0x129): test   %rax,%rax *)
  0x74; 0x12;                               (* 0x1255 (+0x12c): je     0x1269 (+0x140) *)
  0xeb; 0x08;                               (* 0x1257 (+0x12e): jmp    0x1261 (+0x138) *)
  0xc7; 0x44; 0x24; 0x18; 0x01; 0x00; 0x00; 0x00; (* 0x1259 (+0x130): movl $0x1,0x18(%rsp) *)
  0x49; 0xff; 0xc6;                         (* 0x1261 (+0x138): inc    %r14 *)
  0xe9; 0xea; 0xfe; 0xff; 0xff;             (* 0x1264 (+0x13b): jmp    0x1153 (+0x02a) *)
  0x48; 0x8b; 0x4c; 0x24; 0x10;             (* 0x1269 (+0x140): mov    0x10(%rsp),%rcx *)
  0x48; 0x85; 0xc9;                         (* 0x126e (+0x145): test   %rcx,%rcx *)
  0x74; 0x03;                               (* 0x1271 (+0x148): je     0x1276 (+0x14d) *)
  0x4c; 0x89; 0x31;                         (* 0x1273 (+0x14a): mov    %r14,(%rcx) *)
  0x48; 0xc7; 0xc0; 0xf8; 0xff; 0xff; 0xff; (* 0x1276 (+0x14d): mov    $-8,%rax *)
  0xeb; 0x20;                               (* 0x127d (+0x154): jmp    0x129f (+0x176) *)
  0x83; 0x7c; 0x24; 0x18; 0x00;             (* 0x127f (+0x156): cmpl   $0x0,0x18(%rsp) *)
  0x75; 0x09;                               (* 0x1284 (+0x15b): jne    0x128f (+0x166) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x1286 (+0x15d): mov    $0x1,%rax *)
  0xeb; 0x10;                               (* 0x128d (+0x164): jmp    0x129f (+0x176) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff; (* 0x128f (+0x166): mov    $-1,%rax *)
  0xeb; 0x07;                               (* 0x1296 (+0x16d): jmp    0x129f (+0x176) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 0x1298 (+0x16f): mov    $-7,%rax *)
  0x48; 0x83; 0xc4; 0x28;                   (* 0x129f (+0x176): add    $0x28,%rsp *)
  0x41; 0x5f;                               (* 0x12a3 (+0x17a): pop    %r15 *)
  0x41; 0x5e;                               (* 0x12a5 (+0x17c): pop    %r14 *)
  0x41; 0x5d;                               (* 0x12a7 (+0x17e): pop    %r13 *)
  0x41; 0x5c;                               (* 0x12a9 (+0x180): pop    %r12 *)
  0x5d;                                     (* 0x12ab (+0x182): pop    %rbp *)
  0x5b;                                     (* 0x12ac (+0x183): pop    %rbx *)
  0xc3                                      (* 0x12ad (+0x184): ret *)
];;

let TCALC_X86_EQ_GUARD_SCAN_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_guard_scan_mc;;
let TCALC_X86_EQ_DECIDE_GUARDS_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_decide_guards_mc;;
let BYTES_LOADED_EQ_GUARD_SCAN =
  prove_eq_slice_loaded 0x0f46 tcalc_x86_eq_guard_scan_mc;;
let BYTES_LOADED_EQ_DECIDE_GUARDS =
  prove_eq_slice_loaded 0x1129 tcalc_x86_eq_decide_guards_mc;;

(* ========================================================================= *)
(* Shared arithmetic, flag, workspace frame, and direct-call contracts       *)
(* ========================================================================= *)

let EQ_MAYCHANGE_BYTES_0 = prove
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

let EQ_MAYCHANGE_PAIR_BYTES_0 = prove
 (`!c (a:int64). MAYCHANGE [c; memory :> bytes (a, 0)] = MAYCHANGE [c]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
  MP_TAC (ISPEC `a:int64` EQ_MAYCHANGE_BYTES_0) THEN
  REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SEQ_ID]);;

let EQ_WORD_40_MUL_64 = prove
 (`(!i. word_shl (word_add (word i:int64) (word (4 * val (word i:int64)))) 3 = word (40 * i)) /\
   (!i. word_shl (word_add (word i:int64) (word (4 * i))) 3 = word (40 * i))`,
  CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64;
              ARITH_RULE `2 EXP 3 = 8`; ARITH_RULE `a * 8 = 8 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let EQ_WORD_40_MUL_ZX32 = prove
 (`!u:int32.
     word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3 =
     word (40 * val u)`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD_ADD; VAL_WORD_ZX_GEN; VAL_WORD;
              DIMINDEX_64; ARITH_RULE `2 EXP 3 = 8`; ARITH_RULE `a * 8 = 8 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let EQ_IVAL_SUB_LT_EQ = prove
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

let EQ_CMP64_JL_EQ = prove
 (`!(a:int64) (b:int64).
     (~(ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b))) <=> ival a < ival b) /\
     ((ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b))) <=> ~(ival a < ival b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EQ_IVAL_SUB_LT_EQ] THEN CONV_TAC TAUT);;

let EQ_CMP64_JG_EQ = prove
 (`!(a:int64) (b:int64).
     ((~(val (word_sub a b) = 0) /\
       (ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b)))) <=>
      ival b < ival a) /\
     ((ival b <= ival a /\ ~(val (word_sub a b) = 0)) <=> ival b < ival a) /\
     ((~(val (word_sub a b) = 0) /\ ival b <= ival a) <=> ival b < ival a) /\
     ((val (word_sub a b) = 0 \/
       ~(ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b)))) <=>
      ival a <= ival b) /\
     ((val (word_sub a b) = 0 \/ ival a < ival b) <=> ival a <= ival b) /\
     ((ival a < ival b \/ val (word_sub a b) = 0) <=> ival a <= ival b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EQ_CMP64_JL_EQ; VAL_WORD_SUB_EQ_0; VAL_EQ; GSYM IVAL_EQ] THEN INT_ARITH_TAC);;

let EQ_CMP64_JLE_EQ = prove
 (`!(a:int64) (b:int64).
     ((~(ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b))) \/
       val (word_sub a b) = 0) <=>
      ival a <= ival b) /\
     ((ival a < ival b \/ val (word_sub a b) = 0) <=> ival a <= ival b) /\
     ((val (word_sub a b) = 0 \/ ival a < ival b) <=> ival a <= ival b) /\
     ((ival b <= ival a /\ ~(val (word_sub a b) = 0)) <=> ival b < ival a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EQ_CMP64_JL_EQ; VAL_WORD_SUB_EQ_0; VAL_EQ; GSYM IVAL_EQ] THEN INT_ARITH_TAC);;

let EQ_TEST32_ZERO_EQ = prove
 (`!x:int64.
     (val (word_and (word_subword x (0,32):int32) (word_subword x (0,32))) = 0 <=>
      word_zx x:int32 = word 0)`,
  GEN_TAC THEN REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_AND_IDEM32; VAL_EQ_0]);;

(* Unified mutable workspace frame for all rational/EUF operations *)
let eq_ws_frame = new_definition
 `eq_ws_frame (vm:int64) (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
              (work:int64) (pairs:int64) (uf:int64) (active_apps:int64) (touched:int64)
              (nnodes:int32) (capbind:int32) (capenv:int32) (captrail:num)
              (capwork:int64) (mask:int64) (cap_uf:int64) (cc_ok:bool) =
    MAYCHANGE [memory :> bytes64 (word_add vm (word 56));
               memory :> bytes64 (word_add vm (word 112));
               memory :> bytes64 (word_add vm (word 136));
               memory :> bytes64 (word_add vm (word 144))] ,,
    MAYCHANGE [memory :> bytes32 (word_add vm (word 168));
               memory :> bytes32 (word_add vm (word 172))] ,,
    MAYCHANGE [memory :> bytes (bind_p, 4 * val capbind);
               memory :> bytes (env_p, 4 * val capenv);
               memory :> bytes (trail_p, 8 * captrail);
               memory :> bytes (seen, 4 * val nnodes);
               memory :> bytes (work, 4 * val capwork);
               memory :> bytes (pairs, 16 * (val mask + 1));
               memory :> bytes (uf, if cc_ok then 4 * val cap_uf else 0);
               memory :> bytes (active_apps, if cc_ok then 4 * val cap_uf else 0);
               memory :> bytes (touched, if cc_ok then 4 * val cap_uf else 0)]`;;

(* Direct-call compositional contracts for Slices 10, 15, 18, 19 *)
let eq_same_contract = new_definition
 `eq_same_contract (pc:num) (vm:int64) (eqv:int64)
                   (same_f:A->int32->int32->int64#A)
                   (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RIP s = word (pc + 0x0991) /\
             read RSP s = stk_p /\
             read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (same_f st a b) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem (SND (same_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word 112), 112)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let eq_poss_contract = new_definition
 `eq_poss_contract (pc:num) (vm:int64) (eqv:int64)
                   (poss_f:A->int32->int32->int64#A)
                   (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
             read RIP s = word (pc + 0x0ed9) /\
             read RSP s = stk_p /\
             read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = vm /\ read RSI s = eqv /\ read EDX s = a /\ read ECX s = b /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (poss_f st a b) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem (SND (poss_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word 272), 272)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let eq_arith_contract = new_definition
 `eq_arith_contract (pc:num) (vm:int64) (arith_f:A->int32->int64#int64)
                    (vm_mem:A->x86state->bool) <=>
    !st:A a:int32 out_p:int64 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      nonoverlapping (word_sub stk_p (word 48), 56) (out_p, 8)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                 read RIP s = word (pc + 0x030b) /\
                 read RSP s = stk_p /\
                 read (memory :> bytes64 stk_p) s = ret /\
                 read RDI s = vm /\ read ESI s = a /\ read RDX s = out_p /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem st s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add stk_p (word 8) /\
                 read RAX s = FST (arith_f st a) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (~(FST (arith_f st a) = word 0) /\ ~(FST (arith_f st a) = word 0xffffffffffffffff)
                  ==> read (memory :> bytes64 out_p) s = SND (arith_f st a)) /\
                 vm_mem st s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stk_p (word 48), 48);
                        memory :> bytes (out_p, 8)] ,,
             MAYCHANGE [events])`;;

let eq_guard_scan_contract = new_definition
 `eq_guard_scan_contract (pc:num) (vm:int64) (eqv:int64) (guards:int64) (nguards:int64)
                         (scan_f:A->num->int64#A)
                         (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A i:num stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      i < val nguards
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                 read RIP s = word (pc + 0x0f46) /\
                 read RSP s = stk_p /\
                 read (memory :> bytes64 stk_p) s = ret /\
                 read RDI s = vm /\ read RSI s = eqv /\
                 read RDX s = word_add guards (word (40 * i)) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem st s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add stk_p (word 8) /\
                 read RAX s = FST (scan_f st i) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem (SND (scan_f st i)) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stk_p (word 352), 352)] ,,
             ws_frame ,,
             MAYCHANGE [events])`;;

(* ========================================================================= *)
(* Slice 19: .Leq_guard_scan [0x0f46 .. 0x1129) (483 bytes)                  *)
(* ========================================================================= *)

let eq_gs_ro_mem = new_definition
 `eq_gs_ro_mem (vm:int64) (eqv:int64) (g:int64)
               (slots:int64) (slot_opened:int64) (seen_ptr:int64)
               (nslots:num) (nsl:int64) (nseen:num)
               (fuel_en:int32) (first_occ:int32)
               (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
               (sl_space:int32->int32) (sl_next:int32->int32)
               (opened_fn:int32->int32) (seen_fn:num->int64)
               (g_kind:int32) (g_space:int32) (g_a:int32) (g_num:int64) (s:x86state) <=>
    read (memory :> bytes64 (word_add vm (word 88))) s = slots /\
    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
    read (memory :> bytes64 (word_add eqv (word 56))) s = slot_opened /\
    read (memory :> bytes64 (word_add eqv (word 64))) s = nsl /\
    read (memory :> bytes32 g) s = g_kind /\
    read (memory :> bytes32 (word_add g (word 4))) s = g_space /\
    read (memory :> bytes32 (word_add g (word 8))) s = g_a /\
    read (memory :> bytes64 (word_add g (word 16))) s = g_num /\
    read (memory :> bytes64 (word_add g (word 32))) s = seen_ptr /\
    (!i:int32. val i < nslots
       ==> let stk_p = word_add slots (word (40 * val i)) in
           read (memory :> bytes64 stk_p) s = sl_id i /\
           read (memory :> bytes32 (word_add stk_p (word 8))) s = sl_label i /\
           read (memory :> bytes32 (word_add stk_p (word 12))) s = sl_schema i /\
           read (memory :> bytes32 (word_add stk_p (word 16))) s = sl_space i /\
           read (memory :> bytes32 (word_add stk_p (word 24))) s = sl_next i) /\
    (~(slot_opened = word 0)
       ==> !i:int32. val i < val nsl
             ==> read (memory :> bytes32 (word_add slot_opened (word (4 * val i)))) s = opened_fn i) /\
    (~(seen_ptr = word 0)
       ==> !j:num. j < nseen
             ==> read (memory :> bytes64 (word_add seen_ptr (word (8 * j)))) s = seen_fn j)`;;
let () = ro_mem_defs := eq_gs_ro_mem :: !ro_mem_defs;;

let eq_gs_write_frame = new_definition
 `eq_gs_write_frame (stackpointer:int64) (vm:int64)
                    (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                    (work:int64) (pairs:int64) (uf:int64) (active_apps:int64) (touched:int64)
                    (nnodes:int32) (capbind:int32) (capenv:int32) (captrail:num)
                    (capwork:int64) (mask:int64) (cap_uf:int64) (cc_ok:bool) =
    MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes (word_sub stackpointer (word 352), 352)] ,,
    eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                nnodes capbind capenv captrail capwork mask cap_uf cc_ok ,,
    MAYCHANGE [events]`;;

let eq_gs_nonoverlap = new_definition
 `eq_gs_nonoverlap (pc:num) (vm:int64) (eqv:int64) (g:int64)
                   (slots:int64) (slot_opened:int64) (seen_ptr:int64)
                   (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                   (work:int64) (pairs:int64) (uf:int64) (active_apps:int64) (touched:int64)
                   (nslots:num) (nsl:int64) (nseen:num)
                   (nnodes:int32) (capbind:int32) (capenv:int32) (captrail:num)
                   (capwork:int64) (mask:int64) (cap_uf:int64) (cc_ok:bool)
                   (stackpointer:int64) <=>
    let code_r = (word pc:int64, 5475) in
    let sp_r = (word_sub stackpointer (word 352), 360) in
    let vm_r = (vm, 232) in
    let eqv_r = (eqv, 96) in
    let g_r = (g, 40) in
    let sl_r = (slots, 40 * nslots) in
    let so_r = (slot_opened, 4 * val nsl) in
    let sn_r = (seen_ptr, 8 * nseen) in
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
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r eqv_r /\ nonoverlapping sp_r g_r /\
    nonoverlapping sp_r sl_r /\ nonoverlapping sp_r so_r /\ nonoverlapping sp_r sn_r /\
    nonoverlapping sp_r b_r /\ nonoverlapping sp_r e_r /\ nonoverlapping sp_r t_r /\
    nonoverlapping sp_r s_r /\ nonoverlapping sp_r w_r /\ nonoverlapping sp_r p_r /\
    nonoverlapping sp_r u_r /\ nonoverlapping sp_r a_r /\ nonoverlapping sp_r tc_r /\
    nonoverlapping vm_r eqv_r /\ nonoverlapping vm_r g_r /\ nonoverlapping vm_r sl_r /\
    nonoverlapping vm_r so_r /\ nonoverlapping vm_r sn_r /\
    nonoverlapping vm_r b_r /\ nonoverlapping vm_r e_r /\ nonoverlapping vm_r t_r /\
    nonoverlapping vm_r s_r /\ nonoverlapping vm_r w_r /\ nonoverlapping vm_r p_r /\
    nonoverlapping vm_r u_r /\ nonoverlapping vm_r a_r /\ nonoverlapping vm_r tc_r /\
    nonoverlapping eqv_r b_r /\ nonoverlapping eqv_r e_r /\ nonoverlapping eqv_r t_r /\
    nonoverlapping eqv_r s_r /\ nonoverlapping eqv_r w_r /\ nonoverlapping eqv_r p_r /\
    nonoverlapping eqv_r u_r /\ nonoverlapping eqv_r a_r /\ nonoverlapping eqv_r tc_r /\
    nonoverlapping g_r b_r /\ nonoverlapping g_r e_r /\ nonoverlapping g_r t_r /\
    nonoverlapping g_r s_r /\ nonoverlapping g_r w_r /\ nonoverlapping g_r p_r /\
    nonoverlapping g_r u_r /\ nonoverlapping g_r a_r /\ nonoverlapping g_r tc_r /\
    nonoverlapping sl_r b_r /\ nonoverlapping sl_r e_r /\ nonoverlapping sl_r t_r /\
    nonoverlapping sl_r s_r /\ nonoverlapping sl_r w_r /\ nonoverlapping sl_r p_r /\
    nonoverlapping sl_r u_r /\ nonoverlapping sl_r a_r /\ nonoverlapping sl_r tc_r /\
    nonoverlapping so_r b_r /\ nonoverlapping so_r e_r /\ nonoverlapping so_r t_r /\
    nonoverlapping so_r s_r /\ nonoverlapping so_r w_r /\ nonoverlapping so_r p_r /\
    nonoverlapping so_r u_r /\ nonoverlapping so_r a_r /\ nonoverlapping so_r tc_r /\
    nonoverlapping sn_r b_r /\ nonoverlapping sn_r e_r /\ nonoverlapping sn_r t_r /\
    nonoverlapping sn_r s_r /\ nonoverlapping sn_r w_r /\ nonoverlapping sn_r p_r /\
    nonoverlapping sn_r u_r /\ nonoverlapping sn_r a_r /\ nonoverlapping sn_r tc_r`;;

let EQ_GS_RO_PRESERVED = prove
 (`!pc vm eqv g slots slot_opened seen_ptr
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nslots nsl nseen nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    fuel_en first_occ sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn
    g_kind g_space g_a g_num stackpointer s s'.
     eq_gs_nonoverlap pc vm eqv g slots slot_opened seen_ptr
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nslots nsl nseen nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer /\
     eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
       sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
     eq_gs_write_frame stackpointer vm bind_p env_p trail_p seen work pairs uf active_apps touched
       nnodes capbind capenv captrail capwork mask cap_uf cc_ok s s'
     ==> eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
           sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_gs_nonoverlap; eq_gs_ro_mem; eq_gs_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  TRY (X_GEN_TAC `i:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY (DISCH_TAC THEN X_GEN_TAC `i:int32` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY (DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]);;

let eq_gs_loop_spec = new_recursive_definition num_RECURSION
 `(eq_gs_loop_spec 0 (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
      (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
      (sl_space:int32->int32) (sl_next:int32->int32)
      (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32) (seen_fn:num->int64)
      (g_kind:int32) (g_space:int32) (g_a:int32) (g_num:int64)
      (def_cnt:int64) (undet:int32) (cur:int32) (st:A) =
      (word 0xfffffffffffffffe:int64, st)) /\
  (eq_gs_loop_spec (SUC nsteps) fuel_en vm_fuel vm_fuel_dec same_f poss_f
      sl_id sl_label sl_schema sl_space sl_next
      slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
      def_cnt undet cur st =
      if cur = word 0xffffffff then
        if g_kind = word 5 then (word 0:int64, st)
        else if ~(undet = word 0) then (word 0xffffffffffffffff:int64, st)
        else if g_kind = word 1 then (word 1:int64, st)
        else ((if def_cnt = g_num then word 1 else word 0), st)
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then
        (word 0xfffffffffffffffe:int64, st)
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          eq_gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
            sl_id sl_label sl_schema sl_space sl_next
            slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
            def_cnt undet nxt st1
        else if ~(sl_schema cur = word 0) then
          if g_kind = word 5 then
            eq_gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
              sl_id sl_label sl_schema sl_space sl_next
              slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
              def_cnt undet nxt st1
          else if slot_opened = word 0 \/ val nsl <= val cur \/ opened_fn cur = word 0 then
            (word 0xfffffffffffffff9:int64, st1)
          else
            let pr = poss_f st1 g_a (opened_fn cur) in
            if ival (FST pr) < &0 then pr
            else
              let undet' = if FST pr = word 0 then undet else word 1 in
              eq_gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                def_cnt undet' nxt (SND pr)
        else
          let lbl = sl_label cur in
          let sr = same_f st1 g_a lbl in
          if ival (FST sr) < &0 then sr
          else if ~(FST sr = word 0) then
            if g_kind = word 5 then (word 1:int64, SND sr)
            else if g_kind = word 1 then (word 0:int64, SND sr)
            else if g_kind = word 9 /\ ~eq_bsearch_aux (val g_num) seen_fn (sl_id cur) 0 (val g_num) then
              (word 0:int64, SND sr)
            else
              eq_gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                (word_add def_cnt (word 1)) undet nxt (SND sr)
          else if g_kind = word 5 then
            eq_gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
              sl_id sl_label sl_schema sl_space sl_next
              slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
              def_cnt undet nxt (SND sr)
          else
            let pr = poss_f (SND sr) g_a lbl in
            if ival (FST pr) < &0 then pr
            else if ~(FST pr = word 0) then (word 0:int64, SND pr)
            else
              eq_gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                def_cnt undet nxt (SND pr))`;;

let eq_gs_loop_halts = new_recursive_definition num_RECURSION
 `(eq_gs_loop_halts 0 (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
      (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
      (sl_space:int32->int32) (sl_next:int32->int32)
      (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32) (seen_fn:num->int64)
      (g_kind:int32) (g_space:int32) (g_a:int32) (g_num:int64)
      (def_cnt:int64) (undet:int32) (cur:int32) (st:A) <=> F) /\
  (eq_gs_loop_halts (SUC nsteps) fuel_en vm_fuel vm_fuel_dec same_f poss_f
      sl_id sl_label sl_schema sl_space sl_next
      slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
      def_cnt undet cur st <=>
      if cur = word 0xffffffff then T
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then T
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          eq_gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
            sl_id sl_label sl_schema sl_space sl_next
            slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
            def_cnt undet nxt st1
        else if ~(sl_schema cur = word 0) then
          if g_kind = word 5 then
            eq_gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
              sl_id sl_label sl_schema sl_space sl_next
              slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
              def_cnt undet nxt st1
          else if slot_opened = word 0 \/ val nsl <= val cur \/ opened_fn cur = word 0 then T
          else
            let pr = poss_f st1 g_a (opened_fn cur) in
            if ival (FST pr) < &0 then T
            else
              let undet' = if FST pr = word 0 then undet else word 1 in
              eq_gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                def_cnt undet' nxt (SND pr)
        else
          let lbl = sl_label cur in
          let sr = same_f st1 g_a lbl in
          if ival (FST sr) < &0 then T
          else if ~(FST sr = word 0) then
            if g_kind = word 5 then T
            else if g_kind = word 1 then T
            else if g_kind = word 9 /\ ~eq_bsearch_aux (val g_num) seen_fn (sl_id cur) 0 (val g_num) then T
            else
              eq_gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                (word_add def_cnt (word 1)) undet nxt (SND sr)
          else if g_kind = word 5 then
            eq_gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
              sl_id sl_label sl_schema sl_space sl_next
              slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
              def_cnt undet nxt (SND sr)
          else
            let pr = poss_f (SND sr) g_a lbl in
            if ival (FST pr) < &0 then T
            else if ~(FST pr = word 0) then T
            else
              eq_gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                def_cnt undet nxt (SND pr))`;;

let eq_guard_scan_spec = new_definition
 `eq_guard_scan_spec nsteps fuel_en first_occ vm_fuel vm_fuel_dec same_f poss_f
                     sl_id sl_label sl_schema sl_space sl_next
                     slot_opened nsl opened_fn seen_ptr seen_fn
                     g_kind g_space g_a g_num (st:A) =
    if g_kind = word 9 /\ ~(g_num = word 0) /\ seen_ptr = word 0 then
      (word 0:int64, st)
    else
      eq_gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
        sl_id sl_label sl_schema sl_space sl_next
        slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
        (word 0) (word 0) first_occ st`;;

let eq_guard_scan_halts = new_definition
 `eq_guard_scan_halts nsteps fuel_en first_occ vm_fuel vm_fuel_dec same_f poss_f
                      sl_id sl_label sl_schema sl_space sl_next
                      slot_opened nsl opened_fn seen_ptr seen_fn
                      g_kind g_space g_a g_num (st:A) <=>
    if g_kind = word 9 /\ ~(g_num = word 0) /\ seen_ptr = word 0 then T
    else
      eq_gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
        sl_id sl_label sl_schema sl_space sl_next
        slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
        (word 0) (word 0) first_occ st`;;

(* Pure algebraic soundness: a non-schema POSSIBLE match immediately refutes
   NONE/COUNT/COLLECT even when undet != 0 from an earlier schema slot. *)
let EQ_GUARD_SCAN_POSSIBLE_REFUTES_BEATS_UNDET = prove
 (`!nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
    sl_id sl_label sl_schema sl_space sl_next
    slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
    def_cnt undet cur (st:A).
     ~(cur = word 0xffffffff) /\
     (fuel_en = word 0 \/ ~(vm_fuel st = word 0)) /\
     (g_space = word 0xffffffff \/ sl_space cur = g_space) /\
     sl_schema cur = word 0 /\
     ~(g_kind = word 5) /\
     (let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
      let sr = same_f st1 g_a (sl_label cur) in
      FST sr = word 0 /\
      let pr = poss_f (SND sr) g_a (sl_label cur) in
      ~(ival (FST pr) < &0) /\ ~(FST pr = word 0))
     ==> FST (eq_gs_loop_spec (SUC nsteps) fuel_en vm_fuel vm_fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                def_cnt undet cur st) = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_gs_loop_spec; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(~(fuel_en:int32 = word 0) /\ vm_fuel (st:A) = word 0)` (fun th -> REWRITE_TAC[th]) THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(~(g_space:int32 = word 0xffffffff) /\ ~(sl_space (cur:int32) = g_space))` (fun th -> REWRITE_TAC[th]) THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IVAL_WORD_0_NOT_LT_0; FST]);;

let TCALC_X86_EQ_GS_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0f46)) tcalc_x86_eq_guard_scan_mc /\
            read RIP s = word (pc + 0x111a) /\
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
       (MAYCHANGE [RSP; RIP; RBX; RBP; R12; R13; R14; R15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x1d4)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 468 = pc + 4378`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_EQ_GUARD_SCAN_LOOP = prove
 (`!nsteps pc vm eqv g slots slot_opened seen_ptr
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nslots nsl nseen nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    fuel_en first_occ
    vm_mem vm_fuel vm_fuel_dec same_f poss_f
    sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn
    g_kind g_space g_a g_num def_cnt undet cur st
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     eq_same_contract pc vm eqv same_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_poss_contract pc vm eqv poss_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 352), 352)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     (!st0:A s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 352), 352);
                    memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (vm_fuel_dec st0) s') /\
     (cur = word 0xffffffff \/ val cur < nslots) /\
     (!j:int32. val j < nslots ==> sl_next j = word 0xffffffff \/ val (sl_next j) < nslots) /\
     (g_kind = word 9 /\ ~(g_num = word 0) ==> ~(seen_ptr = word 0)) /\
     (g_kind = word 9 ==> val g_num = nseen) /\
     40 * nslots <= 2 EXP 64 /\ 4 * val nsl <= 2 EXP 64 /\ 8 * nseen <= 2 EXP 64 /\
     eq_gs_nonoverlap pc vm eqv g slots slot_opened seen_ptr
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nslots nsl nseen nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer /\
     eq_gs_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
       sl_id sl_label sl_schema sl_space sl_next
       slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num def_cnt undet cur st
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0f8f) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                read R13 s = word_zx (cur:int32) /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                  sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                vm_mem st s)
           (\s. let res = eq_gs_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec same_f poss_f
                            sl_id sl_label sl_schema sl_space sl_next
                            slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num def_cnt undet cur st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND res) s)
           (eq_gs_write_frame stackpointer vm bind_p env_p trail_p seen work pairs uf active_apps touched
                              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  let FST_SND_COND = prove
   (`(!b (x:A#B) y. FST (if b then x else y) = if b then FST x else FST y) /\
     (!b (x:A#B) y. SND (if b then x else y) = if b then SND x else SND y)`,
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]) in
  let UNABBREV_GS_LOCAL_TAC =
    EVERY (map (fun s -> TRY (UNABBREV_TAC s))
               ["st3"; "prc"; "pr"; "st2"; "src"; "sr"; "lbl"; "op_t"]) THEN
    TRY (FIRST_ASSUM (fun th ->
      if is_eq (concl th) && is_var (lhs (concl th)) && fst (dest_var (lhs (concl th))) = "st1"
      then RULE_ASSUM_TAC (PURE_REWRITE_RULE[th]) THEN PURE_REWRITE_TAC[th]
      else fail())) in
  let GS_EPILOGUE_DISCHARGE rv_tm =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; rv_tm]
                  TCALC_X86_EQ_GS_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_EQ_GUARD_SCAN THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[eq_gs_write_frame; eq_ws_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      UNABBREV_GS_LOCAL_TAC THEN
      ASM_REWRITE_TAC[FST_SND_COND; COND_ID; FST; SND] THEN
      FIRST_ASSUM (fun pth ->
        if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
           can (find_term ((=) `352`)) (concl pth) && not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl pth)) then
          MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
        else fail())
    ] in
  let GS_VM_PRES =
    FIRST_ASSUM (fun pth ->
      if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
         can (find_term ((=) `352`)) (concl pth) && not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl pth)) then
        MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN CONJ_TAC THENL [
          FIRST_X_ASSUM (fun h ->
            if is_comb (concl h) && is_comb (rator (concl h)) &&
               rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
            then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
            else fail());
          ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `352`
        ]
      else fail()) in
  let GS_RO_PRES =
    MATCH_MP_TAC EQ_GS_RO_PRESERVED THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`;
                          `work:int64`; `pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                          `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
                          `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`; `stackpointer:int64`; `s0:x86state`] THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[eq_gs_nonoverlap; LET_DEF; LET_END_DEF] THEN TRY (ASM_MESON_TAC[]);
      FIRST_X_ASSUM (fun h -> if is_comb (concl h) && fst (strip_comb (concl h)) = `eq_gs_ro_mem` then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC else fail());
      REWRITE_TAC[eq_gs_write_frame; eq_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `352`
    ] in
  let GS_NEXT_AND_IH dc_tm ud_tm st_tm =
    ENSURES_SEQUENCE_TAC `pc + 0x0f8f`
     (subst [dc_tm, `DC:int64`; ud_tm, `UD:int32`; st_tm, `ST:A`]
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
            read R13 s = word_zx ((sl_next:int32->int32) (cur:int32)) /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = DC /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = UD /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
              sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
            (vm_mem:A->x86state->bool) ST s`) THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `eq_gs_ro_mem`)) (concl th) then
          let d = REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] th in
          STRIP_ASSUME_TAC d THEN
          STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 10 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
        else fail()) THEN
      ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x176)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 374 = pc + 4284`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--4) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_40_MUL_ZX32; WORD_ADD_COMM_40]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (5--6) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (GS_RO_PRES THEN NO_TAC) THEN
      TRY (GS_VM_PRES THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `352`;
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `eqv:int64`; `g:int64`; `slots:int64`; `slot_opened:int64`; `seen_ptr:int64`;
         `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
         `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nslots:num`; `nsl:int64`; `nseen:num`; `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
         `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`; `fuel_en:int32`; `first_occ:int32`;
         `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
         `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
         `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
         `sl_space:int32->int32`; `sl_next:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
         `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`;
         dc_tm; ud_tm; `(sl_next:int32->int32) (cur:int32)`; st_tm;
         `stackpointer:int64`; `returnaddress:int64`;
         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
      ASM_REWRITE_TAC[eq_gs_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        REPEAT CONJ_TAC THEN
        TRY (ASM_REWRITE_TAC[eq_gs_nonoverlap; LET_DEF; LET_END_DEF] THEN NO_TAC) THEN
        TRY (FIRST_X_ASSUM (fun h ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_gs_loop_halts")) (concl h)
          then MP_TAC h THEN UNABBREV_GS_LOCAL_TAC THEN
               ASM_REWRITE_TAC[FST; SND; FST_SND_COND; COND_ID] THEN TRY (ASM_MESON_TAC[]) THEN NO_TAC
          else fail())) THEN
        ASM_MESON_TAC[];
        UNABBREV_GS_LOCAL_TAC THEN
        ASM_REWRITE_TAC[FST; SND; FST_SND_COND; COND_ID] THEN
        IH_ENSURES_TAC
      ]
    ] in
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[eq_gs_loop_spec; eq_gs_loop_halts; eq_gs_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF];
    REPEAT GEN_TAC THEN REWRITE_TAC[eq_gs_loop_spec; eq_gs_loop_halts; eq_gs_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_CASES_TAC `cur:int32 = word 0xffffffff` THENL [
      (* cur == TR_NIL -> .Lgs_done -> epilogue *)
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `rv_done:int64 =
        if (g_kind:int32) = word 5 then word 0
        else if ~(undet:int32 = word 0) then word 0xffffffffffffffff
        else if g_kind = word 1 then word 1
        else if (def_cnt:int64) = (g_num:int64) then word 1 else word 0` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x111a`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RAX s = rv_done /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        (let DONE_INIT =
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x049)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 73 = pc + 3983`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] in
        let DONE_FINISH =
          ENSURES_FINAL_STATE_TAC THEN EXPAND_DROP_TAC "rv_done" THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (GS_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `352` in
        ASM_CASES_TAC `g_kind:int32 = word 5` THENL [
          DONE_INIT THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--7) THEN DONE_FINISH;
          ASM_CASES_TAC `undet:int32 = word 0` THENL [
            ASM_CASES_TAC `g_kind:int32 = word 1` THENL [
              DONE_INIT THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--5) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--7) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (8--9) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (10--11) THEN DONE_FINISH;
              ASM_CASES_TAC `def_cnt:int64 = g_num` THENL [
                DONE_INIT THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--5) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--7) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (8--9) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (10--12) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (13--14) THEN DONE_FINISH;
                DONE_INIT THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--5) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--7) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (8--9) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (10--12) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (13--14) THEN DONE_FINISH
              ]
            ];
            DONE_INIT THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--5) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--7) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (8--9) THEN DONE_FINISH
          ]
        ]);
        GS_EPILOGUE_DISCHARGE `rv_done:int64`
      ];
      (* cur != TR_NIL -> val cur < nslots, call .Leq_fuel_tick *)
      SUBGOAL_THEN `val (cur:int32) < nslots` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `ft_ok:bool = ~(~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) (st:A) = word 0)` THEN
      ABBREV_TAC `st1:A = if ~(fuel_en:int32 = word 0) /\ ~((vm_fuel:A->int64) (st:A) = word 0) then vm_fuel_dec st else st` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0fa1`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RAX s = (if ft_ok then word 1 else word 0) /\
            read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
            read R13 s = word_zx (cur:int32) /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
              sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
            (vm_mem:A->x86state->bool) (st1:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc:num`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 80) /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0fa1) /\
              read RDI s = vm /\
              read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
              read R13 s = word_zx (cur:int32) /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x049)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 73 = pc + 3983`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--4) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          TRY_CONJS_TAC [
            PRESERVE_EQ_BYTES_TAC;
            EXPAND_TAC "pc_gs" THEN WORD_PC_TAC;
            ALL_TAC
          ] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (GS_RO_PRES THEN NO_TAC) THEN
          TRY (GS_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `352`;
          (* Call .Leq_fuel_tick: branch on whether fuel actually decrements *)
          ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ ~((vm_fuel:A->int64) (st:A) = word 0)` THENL [
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `(vm_fuel:A->int64) (st:A)`;
                           `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0fa1):int64`]
                          TCALC_X86_EQ_FUEL_TICK_CORRECT) THEN
            ANTS_TAC THENL [
              RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              REWRITE_TAC (stack_frame_rews `352`) THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_0] THEN
              REPEAT CONJ_TAC THEN
              TRY (MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EQ_FUEL_TICK) THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              ASM_MESON_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (UNABBREV_TAC "ft_ok" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (GS_RO_PRES THEN NO_TAC) THEN
              UNABBREV_TAC "st1" THEN ASM_REWRITE_TAC[] THEN
              FIRST_ASSUM (fun pth ->
                if is_forall (concl pth) && can (find_term ((=) `vm_fuel_dec:A->A`)) (concl pth) then
                  MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                  STACK_MAYCHANGE_TAC `352`
                else fail())
            ];
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `(vm_fuel:A->int64) (st:A)`;
                           `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0fa1):int64`]
                          TCALC_X86_EQ_FUEL_TICK_NOCHANGE) THEN
            ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_0] THEN
              REPEAT CONJ_TAC THEN
              TRY (MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EQ_FUEL_TICK) THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              ASM_MESON_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "ft_ok" THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (GS_RO_PRES THEN NO_TAC) THEN
              SUBGOAL_THEN `st1:A = st` SUBST1_TAC THENL
              [EXPAND_TAC "st1" THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
              GS_VM_PRES
            ]
          ]
        ];
        (* Branch on fuel exhausted (~ft_ok) vs fuel ok (ft_ok) *)
        ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) (st:A) = word 0` THENL [
          SUBGOAL_THEN `~ft_ok /\ st1:A = st` STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x111a`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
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
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
            ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x05b)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 91 = pc + 4001`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[EQ_TEST32_ZERO_EQ; WORD_ZX_WORD_32; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--4) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (GS_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `352`;
            GS_EPILOGUE_DISCHARGE `word 0xfffffffffffffffe:int64`
          ];
          (* Fuel OK: st1 = if fuel_en != 0 then vm_fuel_dec st else st *)
          SUBGOAL_THEN `ft_ok /\ st1:A = (if ~((fuel_en:int32) = word 0) then vm_fuel_dec st else st)` STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN
           COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          (* Space filter check *)
          ASM_CASES_TAC `~(g_space:int32 = word 0xffffffff) /\ ~(sl_space (cur:int32) = g_space)` THENL [
            FIRST_ASSUM STRIP_ASSUME_TAC THEN
            SUBGOAL_THEN `~(g_space:int32 = sl_space (cur:int32))` ASSUME_TAC THENL
            [ASM_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x10bc`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 72) /\
                  read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                  read R13 s = word_zx (cur:int32) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                    sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `eq_gs_ro_mem`)) (concl th) then
                  let d = REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC d THEN
                  STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 10 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                else fail()) THEN
              ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x05b)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 91 = pc + 4001`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[EQ_TEST32_ZERO_EQ; WORD_ZX_WORD_32; VAL_EQ; VAL_WORD_1; VAL_WORD_0; ARITH_RULE `~(1 = 0)`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--6) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_40_MUL_ZX32; WORD_ADD_COMM_40]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (7--9) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (10--11) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (GS_RO_PRES THEN NO_TAC) THEN
              TRY (GS_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `352`;
              GS_NEXT_AND_IH `def_cnt:int64` `undet:int32` `st1:A`
            ];
            (* Space matches -> reach .Lgs_chk_schema (pc + 0x0fcc) with R15 = slot ptr *)
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0fcc`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 72) /\
                  read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                  read R13 s = word_zx (cur:int32) /\
                  read R15 s = word_add slots (word (40 * val (cur:int32))) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                    sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ASM_CASES_TAC `g_space:int32 = word 0xffffffff` THENL [
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x05b)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 91 = pc + 4001`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[EQ_TEST32_ZERO_EQ; WORD_ZX_WORD_32; VAL_EQ; VAL_WORD_1; VAL_WORD_0; ARITH_RULE `~(1 = 0)`] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--6) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_40_MUL_ZX32; WORD_ADD_COMM_40]) THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (7--9) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (GS_RO_PRES THEN NO_TAC) THEN
                TRY (GS_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `352`;
                SUBGOAL_THEN `sl_space (cur:int32) = g_space` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `eq_gs_ro_mem`)) (concl th) then
                    let d = REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] th in
                    STRIP_ASSUME_TAC d THEN
                    STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 10 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                  else fail()) THEN
                ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x05b)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 91 = pc + 4001`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[EQ_TEST32_ZERO_EQ; WORD_ZX_WORD_32; VAL_EQ; VAL_WORD_1; VAL_WORD_0; ARITH_RULE `~(1 = 0)`] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--6) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_40_MUL_ZX32; WORD_ADD_COMM_40]) THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (7--9) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (10--11) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (GS_RO_PRES THEN NO_TAC) THEN
                TRY (GS_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `352`
              ];
              (* Branch on schema slot vs non-schema slot *)
              ASM_CASES_TAC `sl_schema (cur:int32) = word 0` THENL [
                (* Non-schema slot: call same_rational(vm, eqv, g_a, sl_label cur) *)
                ASM_REWRITE_TAC[] THEN
                ABBREV_TAC `lbl:int32 = sl_label (cur:int32)` THEN
                ABBREV_TAC `sr:int64#A = (same_f:A->int32->int32->int64#A) (st1:A) (g_a:int32) (lbl:int32)` THEN
                ABBREV_TUPLE_TAC "sr" ["src"; "st2"] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x0fea`
                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RSP s = word_sub stackpointer (word 72) /\
                      read RAX s = src /\
                      read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                      read R13 s = word_zx (cur:int32) /\ read R14 s = word_zx (lbl:int32) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                      read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                        sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                      (vm_mem:A->x86state->bool) (st2:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0x0991`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 80) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0fea) /\
                        read RDI s = vm /\ read RSI s = eqv /\ read EDX s = g_a /\ read ECX s = lbl /\
                        read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                        read R13 s = word_zx (cur:int32) /\ read R14 s = word_zx (lbl:int32) /\
                        read R15 s = word_add slots (word (40 * val (cur:int32))) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                          sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                        (vm_mem:A->x86state->bool) (st1:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                    FIRST_ASSUM (fun th ->
                      if can (find_term ((=) `eq_gs_ro_mem`)) (concl th) then
                        let d = REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] th in
                        STRIP_ASSUME_TAC d THEN
                        STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 10 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                      else fail()) THEN
                    ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x086)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 134 = pc + 4044`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--8) THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                    TRY_CONJS_TAC [
                      PRESERVE_EQ_BYTES_TAC;
                      EXPAND_TAC "pc_gs" THEN WORD_PC_TAC;
                      PRESERVE_REG32_TAC EDX;
                      PRESERVE_REG32_TAC ECX;
                      ALL_TAC
                    ] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (GS_RO_PRES THEN NO_TAC) THEN
                    TRY (GS_VM_PRES THEN NO_TAC) THEN
                    STACK_MAYCHANGE_TAC `352`;
                    FIRST_ASSUM (fun cth ->
                      if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_same_contract")) (concl cth) then
                        let sc = SPECL [`st1:A`; `g_a:int32`; `lbl:int32`;
                                        `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0fea):int64`;
                                        `vm:int64`; `eqv:int64`; `g:int64`;
                                        `word_zx (cur:int32):int64`; `word_zx (lbl:int32):int64`;
                                        `word_add slots (word (40 * val (cur:int32))):int64`]
                                       (REWRITE_RULE[eq_same_contract] cth) in
                        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE sc))
                      else fail()) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
                      REWRITE_TAC (stack_frame_rews `352`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
                      NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      MAP_EVERY UNABBREV_TAC ["src"; "st2"; "sr"] THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      GS_RO_PRES
                    ]
                  ];
                  (* Branch on src < 0, src != 0, or src == 0 *)
                  ASM_CASES_TAC `ival (src:int64) < &0` THENL [
                    ASM_REWRITE_TAC[] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x111a`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 72) /\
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
                      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                      ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0a4)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 164 = pc + 4074`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (GS_VM_PRES THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `352`;
                      GS_EPILOGUE_DISCHARGE `src:int64`
                    ];
                    ASM_CASES_TAC `src:int64 = word 0` THENL [
                      (* src == 0: if G_ANY -> next; else call possible_rational *)
                      ASM_REWRITE_TAC[] THEN
                      ASM_CASES_TAC `g_kind:int32 = word 5` THENL [
                        ASM_REWRITE_TAC[] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x10bc`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 72) /\
                              read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                              read R13 s = word_zx (cur:int32) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                              (vm_mem:A->x86state->bool) (st2:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                          ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0a4)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 164 = pc + 4074`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [3] THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (4--5) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                          TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                          TRY (GS_RO_PRES THEN NO_TAC) THEN
                          TRY (GS_VM_PRES THEN NO_TAC) THEN
                          STACK_MAYCHANGE_TAC `352`;
                          GS_NEXT_AND_IH `def_cnt:int64` `undet:int32` `st2:A`
                        ];
                        (* g_kind != 5: call possible_rational(vm, eqv, g_a, lbl) *)
                        ASM_REWRITE_TAC[] THEN
                        ABBREV_TAC `pr:int64#A = (poss_f:A->int32->int32->int64#A) (st2:A) (g_a:int32) (lbl:int32)` THEN
                        ABBREV_TUPLE_TAC "pr" ["prc"; "st3"] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x1017`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 72) /\
                              read RAX s = prc /\
                              read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                              read R13 s = word_zx (cur:int32) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                              (vm_mem:A->x86state->bool) (st3:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_SEQUENCE_TAC `pc + 0x0ed9`
                           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                read RSP s = word_sub stackpointer (word 80) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x1017) /\
                                read RDI s = vm /\ read RSI s = eqv /\ read EDX s = g_a /\ read ECX s = lbl /\
                                read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                                read R13 s = word_zx (cur:int32) /\ read R14 s = word_zx (lbl:int32) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                  sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                                (vm_mem:A->x86state->bool) (st2:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                            RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                              check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                            ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0a4)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 164 = pc + 4074`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [3] THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (4--5) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--10) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                            TRY_CONJS_TAC [
                              PRESERVE_EQ_BYTES_TAC;
                              EXPAND_TAC "pc_gs" THEN WORD_PC_TAC;
                              PRESERVE_REG32_TAC EDX;
                              PRESERVE_REG32_TAC ECX;
                              ALL_TAC
                            ] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            TRY (GS_RO_PRES THEN NO_TAC) THEN
                            TRY (GS_VM_PRES THEN NO_TAC) THEN
                            STACK_MAYCHANGE_TAC `352`;
                            GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
                            FIRST_ASSUM (fun cth ->
                              if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_poss_contract")) (concl cth) then
                                let pc_th = SPECL [`st2:A`; `g_a:int32`; `lbl:int32`;
                                                   `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x1017):int64`;
                                                   `vm:int64`; `eqv:int64`; `g:int64`;
                                                   `word_zx (cur:int32):int64`; `word_zx (lbl:int32):int64`; `r15_c:int64`]
                                                  (REWRITE_RULE[eq_poss_contract] cth) in
                                MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE pc_th))
                              else fail()) THEN
                            REPEAT CONJ_TAC THENL [
                              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
                              REWRITE_TAC (stack_frame_rews `352`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                              RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
                              NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                              MAP_EVERY UNABBREV_TAC ["prc"; "st3"; "pr"] THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              GS_RO_PRES
                            ]
                          ];
                          (* Branch on prc < 0, prc != 0 (-> 0), or prc == 0 (-> next) *)
                          ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x111a`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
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
                              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                              ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0d1)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 209 = pc + 4119`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                              TRY (GS_VM_PRES THEN NO_TAC) THEN
                              STACK_MAYCHANGE_TAC `352`;
                              GS_EPILOGUE_DISCHARGE `prc:int64`
                            ];
                            ASM_CASES_TAC `prc:int64 = word 0` THENL [
                              ASM_REWRITE_TAC[] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x10bc`
                               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                    read RSP s = word_sub stackpointer (word 72) /\
                                    read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                                    read R13 s = word_zx (cur:int32) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                      sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                                    (vm_mem:A->x86state->bool) (st3:A) s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                                ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0d1)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 209 = pc + 4119`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [3] THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [4] THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                TRY (GS_RO_PRES THEN NO_TAC) THEN
                                TRY (GS_VM_PRES THEN NO_TAC) THEN
                                STACK_MAYCHANGE_TAC `352`;
                                GS_NEXT_AND_IH `def_cnt:int64` `undet:int32` `st3:A`
                              ];
                              (* prc != 0: immediate refusal 0 *)
                              ASM_REWRITE_TAC[] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x111a`
                               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                    read RSP s = word_sub stackpointer (word 72) /\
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
                                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                                ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0d1)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 209 = pc + 4119`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [3] THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (4--5) THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                TRY (GS_VM_PRES THEN NO_TAC) THEN
                                STACK_MAYCHANGE_TAC `352`;
                                GS_EPILOGUE_DISCHARGE `word 0:int64`
                              ]
                            ]
                          ]
                        ]
                      ];
                      (* src != 0 and ~(ival src < &0) -> .Lgs_is_def (pc + 0x1080) *)
                      ASM_REWRITE_TAC[] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x1080`
                       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                            read RSP s = word_sub stackpointer (word 72) /\
                            read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                            read R13 s = word_zx (cur:int32) /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                              sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                            (vm_mem:A->x86state->bool) (st2:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                        ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0a4)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 164 = pc + 4074`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [3] THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                        TRY (GS_RO_PRES THEN NO_TAC) THEN
                        TRY (GS_VM_PRES THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `352`;
                        (* Inside .Lgs_is_def: G_ANY -> 1, G_NONE -> 0, G_COLLECT -> bsearch, else inc def_cnt *)
                        ASM_CASES_TAC `g_kind:int32 = word 5` THENL [
                          ASM_REWRITE_TAC[] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x111a`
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
                                (vm_mem:A->x86state->bool) (st2:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                              check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                            ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x13a)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 314 = pc + 4224`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--3) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (4--5) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (GS_VM_PRES THEN NO_TAC) THEN
                            STACK_MAYCHANGE_TAC `352`;
                            GS_EPILOGUE_DISCHARGE `word 1:int64`
                          ];
                          ASM_CASES_TAC `g_kind:int32 = word 1` THENL [
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x111a`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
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
                              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                                check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                              ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x13a)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 314 = pc + 4224`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--3) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (4--5) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--7) THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                              TRY (GS_VM_PRES THEN NO_TAC) THEN
                              STACK_MAYCHANGE_TAC `352`;
                              GS_EPILOGUE_DISCHARGE `word 0:int64`
                            ];
                            ASM_CASES_TAC `g_kind:int32 = word 9` THENL [
                              (* G_COLLECT: call .Leq_bsearch_u64 *)
                              ASM_REWRITE_TAC[] THEN
                              SUBGOAL_THEN `val (g_num:int64) = nseen /\ (nseen = 0 \/ ~(seen_ptr:int64 = word 0))` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL
                              [CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_CASES_TAC `g_num:int64 = word 0` THENL [DISJ1_TAC THEN ASM_MESON_TAC[VAL_WORD_0]; DISJ2_TAC THEN ASM_MESON_TAC[]]]; ALL_TAC] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x10b4`
                               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                    read RSP s = word_sub stackpointer (word 72) /\
                                    read RAX s = (if eq_bsearch_aux (val g_num) seen_fn (sl_id cur) 0 (val g_num) then word 1 else word 0) /\
                                    read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                                    read R13 s = word_zx (cur:int32) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                      sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                                    (vm_mem:A->x86state->bool) (st2:A) s` THEN
                              CONJ_TAC THENL [
                                ENSURES_SEQUENCE_TAC `pc + 0x03e3`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                      read RSP s = word_sub stackpointer (word 80) /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x10b4) /\
                                      read RDI s = seen_ptr /\ read RSI s = g_num /\ read RDX s = sl_id cur /\
                                      read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                                      read R13 s = word_zx (cur:int32) /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                        sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                                      (vm_mem:A->x86state->bool) (st2:A) s` THEN
                                CONJ_TAC THENL [
                                  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                                  RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                  FIRST_ASSUM (fun th ->
                                    if can (find_term ((=) `eq_gs_ro_mem`)) (concl th) then
                                      let d = REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] th in
                                      STRIP_ASSUME_TAC d THEN
                                      STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 10 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                                    else fail()) THEN
                                  ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x13a)`
                                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 314 = pc + 4224`]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--3) THEN
                                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (4--5) THEN
                                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--7) THEN
                                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (8--11) THEN
                                  RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_WORD_40_MUL_ZX32; WORD_ADD_COMM_40]) THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (12--15) THEN
                                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                  TRY_CONJS_TAC [
                                    PRESERVE_EQ_BYTES_TAC;
                                    EXPAND_TAC "pc_gs" THEN WORD_PC_TAC;
                                    ALL_TAC
                                  ] THEN
                                  REPEAT CONJ_TAC THEN
                                  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                  TRY (GS_RO_PRES THEN NO_TAC) THEN
                                  TRY (GS_VM_PRES THEN NO_TAC) THEN
                                  STACK_MAYCHANGE_TAC `352`;
                                  (* Call TCALC_X86_EQ_BSEARCH_U64_CORRECT *)
                                  MP_TAC (SPECL [`pc:num`; `seen_ptr:int64`; `val (g_num:int64)`; `seen_fn:num->int64`;
                                                 `(sl_id:int32->int64) (cur:int32)`;
                                                 `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x10b4):int64`]
                                                TCALC_X86_EQ_BSEARCH_U64_CORRECT) THEN
                                  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
                                  REPEAT CONJ_TAC THENL [
                                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[WORD_VAL] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (MATCH_MP_TAC BYTES_LOADED_EQ_BSEARCH_U64 THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                                      check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                                    SUBGOAL_THEN `~(seen_ptr:int64 = word 0)` ASSUME_TAC THENL
                                    [DISJ_CASES_TAC (ASSUME `nseen = 0 \/ ~(seen_ptr:int64 = word 0)`) THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
                                     ASM_MESON_TAC[]];
                                    REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                    NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (GS_RO_PRES THEN NO_TAC) THEN
                                    GS_VM_PRES
                                  ]
                                ];
                                (* Branch on bsearch result *)
                                ASM_CASES_TAC `eq_bsearch_aux (val (g_num:int64)) seen_fn (sl_id (cur:int32)) 0 (val g_num)` THENL [
                                  ASM_REWRITE_TAC[] THEN
                                  ENSURES_SEQUENCE_TAC `pc + 0x10bc`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                        read RSP s = word_sub stackpointer (word 72) /\
                                        read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                                        read R13 s = word_zx (cur:int32) /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word_add def_cnt (word 1) /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                          sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                                        (vm_mem:A->x86state->bool) (st2:A) s` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                                    RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                    ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x16e)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 366 = pc + 4276`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                                    RESOLVE_RIP_TAC[EQ_TEST32_ZERO_EQ; WORD_ZX_WORD_32; VAL_EQ; VAL_WORD_1; VAL_WORD_0; ARITH_RULE `~(1 = 0)`] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [3] THEN
                                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (GS_RO_PRES THEN NO_TAC) THEN
                                    TRY (GS_VM_PRES THEN NO_TAC) THEN
                                    STACK_MAYCHANGE_TAC `352`;
                                    GS_NEXT_AND_IH `word_add (def_cnt:int64) (word 1)` `undet:int32` `st2:A`
                                  ];
                                  ASM_REWRITE_TAC[] THEN
                                  ENSURES_SEQUENCE_TAC `pc + 0x111a`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                        read RSP s = word_sub stackpointer (word 72) /\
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
                                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                                    ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x16e)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 366 = pc + 4276`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                                    RESOLVE_RIP_TAC[EQ_TEST32_ZERO_EQ; WORD_ZX_WORD_32; VAL_WORD_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--4) THEN
                                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                    TRY (GS_VM_PRES THEN NO_TAC) THEN
                                    STACK_MAYCHANGE_TAC `352`;
                                    GS_EPILOGUE_DISCHARGE `word 0:int64`
                                  ]
                                ]
                              ];
                              (* G_COUNT (not 5, 1, 9): inc def_cnt -> next *)
                              ASM_REWRITE_TAC[] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x10bc`
                               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                    read RSP s = word_sub stackpointer (word 72) /\
                                    read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                                    read R13 s = word_zx (cur:int32) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word_add def_cnt (word 1) /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                      sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                                    (vm_mem:A->x86state->bool) (st2:A) s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                                RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                                  check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                                ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x13a)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 314 = pc + 4224`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--3) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (4--5) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--7) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [8] THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (GS_RO_PRES THEN NO_TAC) THEN
                                TRY (GS_VM_PRES THEN NO_TAC) THEN
                                STACK_MAYCHANGE_TAC `352`;
                                GS_NEXT_AND_IH `word_add (def_cnt:int64) (word 1)` `undet:int32` `st2:A`
                              ]
                            ]
                          ]
                        ]
                      ]
                    ]
                  ]
                ];
                (* Schema slot (sl_schema cur != 0) -> .Lgs_schema_slot (pc + 0x102b) *)
                ASM_REWRITE_TAC[] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x102b`
                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RSP s = word_sub stackpointer (word 72) /\
                      read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                      read R13 s = word_zx (cur:int32) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                      read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                        sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                      (vm_mem:A->x86state->bool) (st1:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                  FIRST_ASSUM (fun th ->
                    if can (find_term ((=) `eq_gs_ro_mem`)) (concl th) then
                      let d = REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] th in
                      STRIP_ASSUME_TAC d THEN
                      STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (el 10 (CONJUNCTS d))) (ASSUME `val (cur:int32) < nslots`))
                    else fail()) THEN
                  ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x086)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 134 = pc + 4044`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                  TRY (GS_RO_PRES THEN NO_TAC) THEN
                  TRY (GS_VM_PRES THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `352`;
                  (* Inside .Lgs_schema_slot *)
                  ASM_CASES_TAC `g_kind:int32 = word 5` THENL [
                    ASM_REWRITE_TAC[] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x10bc`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 72) /\
                          read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                          read R13 s = word_zx (cur:int32) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                          read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                            sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                          (vm_mem:A->x86state->bool) (st1:A) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                      ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0e5)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 229 = pc + 4139`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (GS_RO_PRES THEN NO_TAC) THEN
                      TRY (GS_VM_PRES THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `352`;
                      GS_NEXT_AND_IH `def_cnt:int64` `undet:int32` `st1:A`
                    ];
                    ASM_CASES_TAC `slot_opened:int64 = word 0 \/ val (nsl:int64) <= val (cur:int32) \/ opened_fn cur = word 0` THENL [
                      (* NEEDS_HOST (-7) *)
                      ASM_REWRITE_TAC[] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x111a`
                       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                            read RSP s = word_sub stackpointer (word 72) /\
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
                        (let HOST_INIT extra_s0_tac =
                          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                          extra_s0_tac THEN
                          ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0e5)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 229 = pc + 4139`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] in
                        let HOST_END =
                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                          TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                          TRY (GS_VM_PRES THEN NO_TAC) THEN
                          STACK_MAYCHANGE_TAC `352` in
                        ASM_CASES_TAC `slot_opened:int64 = word 0` THENL [
                          HOST_INIT ALL_TAC THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--5) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [6] THEN HOST_END;
                          ASM_CASES_TAC `val (nsl:int64) <= val (cur:int32)` THENL [
                            HOST_INIT ALL_TAC THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--5) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--8) THEN
                            RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [9] THEN HOST_END;
                            SUBGOAL_THEN `val (cur:int32) < val (nsl:int64) /\ opened_fn (cur:int32) = word 0` STRIP_ASSUME_TAC THENL
                            [CONJ_TAC THENL [SAFE_ARITH_TAC; ASM_MESON_TAC[]]; ALL_TAC] THEN
                            HOST_INIT
                              (SUBGOAL_THEN `read (memory :> bytes32 (word_add slot_opened (word (4 * val (word_zx (cur:int32):int64))))) s0 = word 0` ASSUME_TAC THENL
                               [REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_MESON_TAC[]; ALL_TAC]) THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--5) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--8) THEN
                            RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
                            RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (9--11) THEN
                            RESOLVE_RIP_TAC[EQ_TEST32_ZERO_EQ; WORD_ZX_32_64_32; VAL_WORD_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [12] THEN HOST_END
                          ]
                        ]);
                        GS_EPILOGUE_DISCHARGE `word 0xfffffffffffffff9:int64`
                      ];
                      (* Valid opened schema slot: call possible_rational(vm, eqv, g_a, opened_fn cur) *)
                      SUBGOAL_THEN `~(slot_opened:int64 = word 0) /\ val (cur:int32) < val (nsl:int64) /\ ~(opened_fn (cur:int32) = word 0)` STRIP_ASSUME_TAC THENL
                      [REWRITE_TAC[GSYM NOT_LE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
                      ASM_REWRITE_TAC[] THEN
                      ABBREV_TAC `op_t:int32 = opened_fn (cur:int32)` THEN
                      ABBREV_TAC `pr:int64#A = (poss_f:A->int32->int32->int64#A) (st1:A) (g_a:int32) (op_t:int32)` THEN
                      ABBREV_TUPLE_TAC "pr" ["prc"; "st2"] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x106b`
                       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                            read RSP s = word_sub stackpointer (word 72) /\
                            read RAX s = prc /\
                            read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                            read R13 s = word_zx (cur:int32) /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                              sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                            (vm_mem:A->x86state->bool) (st2:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_SEQUENCE_TAC `pc + 0x0ed9`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 80) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x106b) /\
                              read RDI s = vm /\ read RSI s = eqv /\ read EDX s = g_a /\ read ECX s = op_t /\
                              read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                              read R13 s = word_zx (cur:int32) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                              (vm_mem:A->x86state->bool) (st1:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
                          SUBGOAL_THEN `read (memory :> bytes32 (word_add slot_opened (word (4 * val (word_zx (cur:int32):int64))))) s0 = op_t` ASSUME_TAC THENL
                          [REWRITE_TAC[VAL_WORD_ZX_32_64] THEN EXPAND_TAC "op_t" THEN ASM_MESON_TAC[]; ALL_TAC] THEN
                          SUBGOAL_THEN `~(op_t:int32 = word 0)` ASSUME_TAC THENL
                          [EXPAND_TAC "op_t" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                          ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x0e5)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 229 = pc + 4139`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (3--5) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (6--8) THEN
                          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (9--11) THEN
                          RESOLVE_RIP_TAC[EQ_TEST32_ZERO_EQ; WORD_ZX_32_64_32; VAL_EQ_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (12--15) THEN
                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_EQ_BYTES_TAC;
                            EXPAND_TAC "pc_gs" THEN WORD_PC_TAC;
                            PRESERVE_REG32_TAC EDX;
                            PRESERVE_REG32_TAC ECX;
                            ALL_TAC
                          ] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (GS_RO_PRES THEN NO_TAC) THEN
                          TRY (GS_VM_PRES THEN NO_TAC) THEN
                          STACK_MAYCHANGE_TAC `352`;
                          GHOST_INTRO_TAC `r14_c:int64` `read R14` THEN
                          GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
                          FIRST_ASSUM (fun cth ->
                            if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_poss_contract")) (concl cth) then
                              let pc_th = SPECL [`st1:A`; `g_a:int32`; `op_t:int32`;
                                                 `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x106b):int64`;
                                                 `vm:int64`; `eqv:int64`; `g:int64`;
                                                 `word_zx (cur:int32):int64`; `r14_c:int64`; `r15_c:int64`]
                                                (REWRITE_RULE[eq_poss_contract] cth) in
                              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE pc_th))
                            else fail()) THEN
                          REPEAT CONJ_TAC THENL [
                            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                            NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
                            REWRITE_TAC (stack_frame_rews `352`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                            RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
                            NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                            MAP_EVERY UNABBREV_TAC ["prc"; "st2"; "pr"] THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            GS_RO_PRES
                          ]
                        ];
                        (* Branch on schema possible_rational result *)
                        ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
                          ASM_REWRITE_TAC[] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x111a`
                           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                read RSP s = word_sub stackpointer (word 72) /\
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
                            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                            ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x125)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 293 = pc + 4203`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (GS_VM_PRES THEN NO_TAC) THEN
                            STACK_MAYCHANGE_TAC `352`;
                            GS_EPILOGUE_DISCHARGE `prc:int64`
                          ];
                          ASM_CASES_TAC `prc:int64 = word 0` THENL [
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x10bc`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
                                  read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                                  read R13 s = word_zx (cur:int32) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = undet /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                    sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                              ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x125)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 293 = pc + 4203`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [3] THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                              TRY (GS_RO_PRES THEN NO_TAC) THEN
                              TRY (GS_VM_PRES THEN NO_TAC) THEN
                              STACK_MAYCHANGE_TAC `352`;
                              GS_NEXT_AND_IH `def_cnt:int64` `undet:int32` `st2:A`
                            ];
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x10bc`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 72) /\
                                  read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
                                  read R13 s = word_zx (cur:int32) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = def_cnt /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 1 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                                    sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
                              RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                              ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x125)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN REWRITE_TAC[ARITH_RULE `(pc + 3910) + 293 = pc + 4203`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [3] THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (4--5) THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
                              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              TRY (GS_RO_PRES THEN NO_TAC) THEN
                              TRY (GS_VM_PRES THEN NO_TAC) THEN
                              STACK_MAYCHANGE_TAC `352`;
                              GS_NEXT_AND_IH `def_cnt:int64` `word 1:int32` `st2:A`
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

let TCALC_X86_EQ_GUARD_SCAN_CORRECT = prove
 (`!nsteps pc vm eqv g slots slot_opened seen_ptr
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nslots nsl nseen nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    fuel_en first_occ
    vm_mem vm_fuel vm_fuel_dec same_f poss_f
    sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn
    g_kind g_space g_a g_num st
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     eq_same_contract pc vm eqv same_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     eq_poss_contract pc vm eqv poss_f vm_mem
       (eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                    nnodes capbind capenv captrail capwork mask cap_uf cc_ok) /\
     (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 352), 352)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     (!st0:A s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 352), 352);
                    memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem (vm_fuel_dec st0) s') /\
     (first_occ = word 0xffffffff \/ val first_occ < nslots) /\
     (!j:int32. val j < nslots ==> sl_next j = word 0xffffffff \/ val (sl_next j) < nslots) /\
     (g_kind = word 9 ==> val g_num = nseen) /\
     40 * nslots <= 2 EXP 64 /\ 4 * val nsl <= 2 EXP 64 /\ 8 * nseen <= 2 EXP 64 /\
     eq_gs_nonoverlap pc vm eqv g slots slot_opened seen_ptr
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nslots nsl nseen nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer /\
     eq_guard_scan_halts nsteps fuel_en first_occ vm_fuel vm_fuel_dec same_f poss_f
       sl_id sl_label sl_schema sl_space sl_next
       slot_opened nsl opened_fn seen_ptr seen_fn g_kind g_space g_a g_num st
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0f46) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\ read RDX s = g /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
                  sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
                vm_mem st s)
           (\s. let res = eq_guard_scan_spec nsteps fuel_en first_occ vm_fuel vm_fuel_dec same_f poss_f
                            sl_id sl_label sl_schema sl_space sl_next
                            slot_opened nsl opened_fn seen_ptr seen_fn g_kind g_space g_a g_num st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND res) s)
           (eq_gs_write_frame stackpointer vm bind_p env_p trail_p seen work pairs uf active_apps touched
                              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_guard_scan_spec; eq_guard_scan_halts; eq_gs_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let GS_PRO_VM =
    FIRST_ASSUM (fun pth ->
      if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
         can (find_term ((=) `352`)) (concl pth) && not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl pth)) then
        MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
        STACK_MAYCHANGE_TAC `352`
      else fail()) in
  let GS_PRO_RO =
    MATCH_MP_TAC EQ_GS_RO_PRESERVED THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`;
                          `work:int64`; `pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                          `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
                          `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`; `stackpointer:int64`; `s0:x86state`] THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[eq_gs_nonoverlap; LET_DEF; LET_END_DEF] THEN TRY (ASM_MESON_TAC[]);
      FIRST_X_ASSUM (fun h -> if is_comb (concl h) && fst (strip_comb (concl h)) = `eq_gs_ro_mem` then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC else fail());
      REWRITE_TAC[eq_gs_write_frame; eq_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `352`
    ] in
  ASM_CASES_TAC `g_kind:int32 = word 9 /\ ~(g_num:int64 = word 0) /\ seen_ptr:int64 = word 0` THENL [
    FIRST_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x111a`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 72) /\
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
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--14) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (15--16) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (17--18) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (19--20) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (GS_PRO_VM THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `352`;
      MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; `word 0:int64`]
                    TCALC_X86_EQ_GS_EPILOGUE) THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC BYTES_LOADED_EQ_GUARD_SCAN THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN GS_PRO_VM
      ]
    ];
    (* Otherwise enter .Lgs_loop (pc + 0x0f8f) *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0f8f`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 72) /\
          read RBX s = vm /\ read RBP s = eqv /\ read R12 s = g /\
          read R13 s = word_zx (first_occ:int32) /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
          read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          eq_gs_ro_mem vm eqv g slots slot_opened seen_ptr nslots nsl nseen fuel_en first_occ
            sl_id sl_label sl_schema sl_space sl_next opened_fn seen_fn g_kind g_space g_a g_num s /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      (let PRO_INIT =
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_GUARD_SCAN) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[eq_gs_nonoverlap; LET_DEF; LET_END_DEF]) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_gs_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `eq_gs_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_gs = pc + 0x0f46` THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (1--14) in
      let PRO_END =
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_gs" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `352`)) THEN REWRITE_TAC (stack_frame_rews `352`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (GS_PRO_RO THEN NO_TAC) THEN
        TRY (GS_PRO_VM THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `352` in
      ASM_CASES_TAC `g_kind:int32 = word 9` THENL [
        ASM_CASES_TAC `g_num:int64 = word 0` THENL [
          PRO_INIT THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (15--16) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [17] THEN PRO_END;
          SUBGOAL_THEN `~(seen_ptr:int64 = word 0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          PRO_INIT THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (15--16) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC (17--18) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [19] THEN PRO_END
        ];
        PRO_INIT THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_GUARD_SCAN_EXEC [15] THEN PRO_END
      ]);
      MP_TAC (SPECL
        [`nsteps:num`; `pc:num`; `vm:int64`; `eqv:int64`; `g:int64`; `slots:int64`; `slot_opened:int64`; `seen_ptr:int64`;
         `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
         `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nslots:num`; `nsl:int64`; `nseen:num`; `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
         `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`; `fuel_en:int32`; `first_occ:int32`;
         `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
         `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
         `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
         `sl_space:int32->int32`; `sl_next:int32->int32`; `opened_fn:int32->int32`; `seen_fn:num->int64`;
         `g_kind:int32`; `g_space:int32`; `g_a:int32`; `g_num:int64`;
         `word 0:int64`; `word 0:int32`; `first_occ:int32`; `st:A`;
         `stackpointer:int64`; `returnaddress:int64`;
         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
        TCALC_X86_EQ_GUARD_SCAN_LOOP) THEN
      ASM_REWRITE_TAC[eq_gs_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        REPEAT CONJ_TAC THEN
        TRY (ASM_REWRITE_TAC[eq_gs_nonoverlap; LET_DEF; LET_END_DEF] THEN NO_TAC) THEN
        TRY (FIRST_X_ASSUM (fun h ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_gs_loop_halts")) (concl h)
          then MP_TAC h THEN ASM_REWRITE_TAC[] THEN NO_TAC
          else fail())) THEN
        ASM_MESON_TAC[];
        IH_ENSURES_TAC
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 20: .Leq_decide_guards [0x1129 .. 0x12ae) (389 bytes)               *)
(* ========================================================================= *)

let eq_dg_ro_mem = new_definition
 `eq_dg_ro_mem (guards:int64) (nguards:int64)
               (g_kind:num->int32) (g_a:num->int32) (g_b:num->int32) (s:x86state) <=>
    !i:num. i < val nguards
       ==> let p = word_add guards (word (40 * i)) in
           read (memory :> bytes32 p) s = g_kind i /\
           read (memory :> bytes32 (word_add p (word 8))) s = g_a i /\
           read (memory :> bytes32 (word_add p (word 12))) s = g_b i`;;
let () = ro_mem_defs := eq_dg_ro_mem :: !ro_mem_defs;;

let eq_dg_write_frame = new_definition
 `eq_dg_write_frame (stackpointer:int64) (out_fail:int64) (vm:int64)
                    (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                    (work:int64) (pairs:int64) (uf:int64) (active_apps:int64) (touched:int64)
                    (nnodes:int32) (capbind:int32) (capenv:int32) (captrail:num)
                    (capwork:int64) (mask:int64) (cap_uf:int64) (cc_ok:bool) =
    MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes (word_sub stackpointer (word 448), 448);
               memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
    eq_ws_frame vm bind_p env_p trail_p seen work pairs uf active_apps touched
                nnodes capbind capenv captrail capwork mask cap_uf cc_ok ,,
    MAYCHANGE [events]`;;

let eq_dg_nonoverlap = new_definition
 `eq_dg_nonoverlap (pc:num) (vm:int64) (eqv:int64) (guards:int64) (nguards:int64) (out_fail:int64)
                   (bind_p:int64) (env_p:int64) (trail_p:int64) (seen:int64)
                   (work:int64) (pairs:int64) (uf:int64) (active_apps:int64) (touched:int64)
                   (nnodes:int32) (capbind:int32) (capenv:int32) (captrail:num)
                   (capwork:int64) (mask:int64) (cap_uf:int64) (cc_ok:bool)
                   (stackpointer:int64) <=>
    let code_r = (word pc:int64, 5475) in
    let sp_r = (word_sub stackpointer (word 448), 456) in
    let vm_r = (vm, 232) in
    let g_r = (guards, 40 * val nguards) in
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
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r g_r /\
    nonoverlapping sp_r b_r /\ nonoverlapping sp_r e_r /\ nonoverlapping sp_r t_r /\
    nonoverlapping sp_r s_r /\ nonoverlapping sp_r w_r /\ nonoverlapping sp_r p_r /\
    nonoverlapping sp_r u_r /\ nonoverlapping sp_r a_r /\ nonoverlapping sp_r tc_r /\
    nonoverlapping vm_r g_r /\
    nonoverlapping vm_r b_r /\ nonoverlapping vm_r e_r /\ nonoverlapping vm_r t_r /\
    nonoverlapping vm_r s_r /\ nonoverlapping vm_r w_r /\ nonoverlapping vm_r p_r /\
    nonoverlapping vm_r u_r /\ nonoverlapping vm_r a_r /\ nonoverlapping vm_r tc_r /\
    nonoverlapping g_r b_r /\ nonoverlapping g_r e_r /\ nonoverlapping g_r t_r /\
    nonoverlapping g_r s_r /\ nonoverlapping g_r w_r /\ nonoverlapping g_r p_r /\
    nonoverlapping g_r u_r /\ nonoverlapping g_r a_r /\ nonoverlapping g_r tc_r /\
    (~(out_fail = word 0) ==>
       nonoverlapping (out_fail, 8) code_r /\ nonoverlapping (out_fail, 8) sp_r /\
       nonoverlapping (out_fail, 8) vm_r /\ nonoverlapping (out_fail, 8) g_r /\
       nonoverlapping (out_fail, 8) b_r /\ nonoverlapping (out_fail, 8) e_r /\
       nonoverlapping (out_fail, 8) t_r /\ nonoverlapping (out_fail, 8) s_r /\
       nonoverlapping (out_fail, 8) w_r /\ nonoverlapping (out_fail, 8) p_r /\
       nonoverlapping (out_fail, 8) u_r /\ nonoverlapping (out_fail, 8) a_r /\
       nonoverlapping (out_fail, 8) tc_r)`;;

let EQ_DG_RO_PRESERVED = prove
 (`!pc vm eqv guards nguards out_fail
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    g_kind g_a g_b stackpointer s s'.
     eq_dg_nonoverlap pc vm eqv guards nguards out_fail
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer /\
     eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
     eq_dg_write_frame stackpointer out_fail vm bind_p env_p trail_p seen work pairs uf active_apps touched
       nnodes capbind capenv captrail capwork mask cap_uf cc_ok s s'
     ==> eq_dg_ro_mem guards nguards g_kind g_a g_b s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_dg_nonoverlap; eq_dg_ro_mem; eq_dg_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; EQ_MAYCHANGE_PAIR_BYTES_0; EQ_MAYCHANGE_BYTES_0]) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `40 * i + 40 <= 40 * val (nguards:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM (fun h -> if concl h = `~(out_fail:int64 = word 0)` then RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h else fail()) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `40 * i + 40 <= 40 * val (nguards:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
  ]);;

(* Pure mathematical spec for .Leq_decide_guards *)
let eq_eval_one_guard_spec = new_definition
 `eq_eval_one_guard_spec (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
                         (arith_f:A->int32->int64#int64) (scan_f:A->num->int64#A)
                         (g_kind:num->int32) (g_a:num->int32) (g_b:num->int32)
                         (i:num) (st:A) : int64#A =
    let k = g_kind i in
    if k = word 0 then same_f st (g_a i) (g_b i)
    else if k = word 6 then
      let pr = poss_f st (g_a i) (g_b i) in
      ((if ival (FST pr) < &0 then FST pr else if FST pr = word 0 then word 1 else word 0), SND pr)
    else if k = word 7 \/ k = word 8 then
      let ea = arith_f st (g_a i) in
      if FST ea = word 0xffffffffffffffff then (word 0xffffffffffffffff, st)
      else if FST ea = word 0 then (word 0, st)
      else
        let eb = arith_f st (g_b i) in
        if FST eb = word 0xffffffffffffffff then (word 0xffffffffffffffff, st)
        else if FST eb = word 0 then (word 0, st)
        else
          ((if k = word 7 then (if ival (SND ea) < ival (SND eb) then word 1 else word 0)
            else (if ival (SND ea) <= ival (SND eb) then word 1 else word 0)), st)
    else if k = word 1 \/ k = word 2 \/ k = word 5 \/ k = word 9 then
      scan_f st i
    else
      (word 0xfffffffffffffff9, st)`;;

let eq_decide_guards_loop_spec = new_recursive_definition num_RECURSION
 `(eq_decide_guards_loop_spec 0 same_f poss_f arith_f scan_f g_kind g_a g_b (i:num) (any_undet:bool) (st:A) =
     ((if any_undet then word 0xffffffffffffffff else word 1):int64, F, 0, st)) /\
  (eq_decide_guards_loop_spec (SUC cnt) same_f poss_f arith_f scan_f g_kind g_a g_b i any_undet st =
     let r = eq_eval_one_guard_spec same_f poss_f arith_f scan_f g_kind g_a g_b i st in
     let rc = FST r in
     let st1 = SND r in
     if rc = word 0xffffffffffffffff then
       eq_decide_guards_loop_spec cnt same_f poss_f arith_f scan_f g_kind g_a g_b (SUC i) T st1
     else if ival rc < --(&1) then
       (rc, F, 0, st1)
     else if rc = word 0 then
       (word 0xfffffffffffffff8:int64, T, i, st1)
     else
       eq_decide_guards_loop_spec cnt same_f poss_f arith_f scan_f g_kind g_a g_b (SUC i) any_undet st1)`;;

let eq_decide_guards_spec = new_definition
 `eq_decide_guards_spec same_f poss_f arith_f scan_f g_kind g_a g_b (nguards:int64) (st:A) =
    eq_decide_guards_loop_spec (val nguards) same_f poss_f arith_f scan_f g_kind g_a g_b 0 F st`;;

(* Pure algebraic soundness: guard failure (-8) records exact failing index
   and beats any earlier undetermined (-1) guard. *)
let EQ_DECIDE_GUARDS_REFUSAL_BEATS_UNDET = prove
 (`!cnt same_f poss_f arith_f scan_f g_kind g_a g_b i any_undet (st:A).
     let res = eq_decide_guards_loop_spec cnt same_f poss_f arith_f scan_f g_kind g_a g_b i any_undet st in
     (FST res = word 1 ==> ~any_undet /\ ~FST (SND res)) /\
     (FST res = word 0xffffffffffffffff ==> ~FST (SND res)) /\
     (FST (SND res) ==> FST res = word 0xfffffffffffffff8 /\ i <= FST (SND (SND res)) /\ FST (SND (SND res)) < i + cnt)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_decide_guards_loop_spec; LET_DEF; LET_END_DEF; FST; SND] THENL [
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THENL [
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
         `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
         `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
         `SUC i`; `T`; `SND (eq_eval_one_guard_spec same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A))`]) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      ABBREV_TAC `r_ih = eq_decide_guards_loop_spec cnt same_f poss_f arith_f scan_f g_kind g_a g_b (SUC i) T
                           (SND (eq_eval_one_guard_spec same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A)))` THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL [
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        SUBGOAL_THEN `FST (r_ih:int64#bool#num#A) = word 0xfffffffffffffff8 /\
                      SUC i <= FST (SND (SND r_ih)) /\
                      FST (SND (SND r_ih)) < SUC i + cnt`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]
      ];
      SUBGOAL_THEN `~(FST (eq_eval_one_guard_spec same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A)) = word 1)` ASSUME_TAC THENL
      [DISCH_TAC THEN UNDISCH_TAC `ival (FST (eq_eval_one_guard_spec same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A))) < --(&1)` THEN
       ASM_REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
       ASM_REWRITE_TAC[]];
      REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_REDUCE_CONV) THEN ARITH_TAC;
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
         `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
         `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
         `SUC i`; `any_undet:bool`; `SND (eq_eval_one_guard_spec same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A))`]) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      ABBREV_TAC `r_ih = eq_decide_guards_loop_spec cnt same_f poss_f arith_f scan_f g_kind g_a g_b (SUC i) any_undet
                           (SND (eq_eval_one_guard_spec same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A)))` THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL [
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        SUBGOAL_THEN `FST (r_ih:int64#bool#num#A) = word 0xfffffffffffffff8 /\
                      SUC i <= FST (SND (SND r_ih)) /\
                      FST (SND (SND r_ih)) < SUC i + cnt`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]
      ]
    ]
  ]);;

let TCALC_X86_EQ_DG_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x1129)) tcalc_x86_eq_decide_guards_mc /\
            read RIP s = word (pc + 0x129f) /\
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
       (MAYCHANGE [RSP; RIP; RBX; RBP; R12; R13; R14; R15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_dg = pc + 0x1129` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x176)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 374 = pc + 4767`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_EQ_DG_FAIL_EXIT = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 out_fail idx.
     (~(out_fail = word 0)
      ==> nonoverlapping (word (pc + 0x1129), 389) (out_fail, 8) /\
          nonoverlapping (word_sub stackpointer (word 88), 96) (out_fail, 8))
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x1129)) tcalc_x86_eq_decide_guards_mc /\
                read RIP s = word (pc + 0x1269) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read R14 s = idx /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 0xfffffffffffffff8 /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = idx))
           (MAYCHANGE [RSP; RIP; RAX; RCX; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN DISCH_TAC THEN
  ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
    ASM_REWRITE_TAC[EQ_MAYCHANGE_BYTES_0] THEN
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_dg = pc + 0x1129` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x140)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 320 = pc + 4713`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (4--13) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM (fun h -> if concl h = `~(out_fail:int64 = word 0)` then RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h else fail()) THEN
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_dg = pc + 0x1129` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x140)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 320 = pc + 4713`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (4--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `88`)) THEN REWRITE_TAC (stack_frame_rews `88`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC
  ]);;

let TCALC_X86_EQ_DECIDE_GUARDS_LOOP = prove
 (`!cnt pc vm eqv guards nguards out_fail out_fail0
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    vm_mem same_f poss_f arith_f scan_f
    g_kind g_a g_b i any_undet st
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     val nguards - i = cnt /\ i <= val nguards /\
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
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 448), 448);
                    memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     eq_dg_nonoverlap pc vm eqv guards nguards out_fail
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x1153) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                read R13 s = nguards /\ read R14 s = word i /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                vm_mem st s)
           (\s. let res = eq_decide_guards_loop_spec cnt same_f poss_f arith_f scan_f g_kind g_a g_b i any_undet st in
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
           (eq_dg_write_frame stackpointer out_fail vm bind_p env_p trail_p seen work pairs uf active_apps touched
                              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  let DG_VM_PRES =
    FIRST_ASSUM (fun pth ->
      if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
         can (find_term ((=) `448`)) (concl pth) then
        MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN CONJ_TAC THENL [
          FIRST_X_ASSUM (fun h ->
            if is_comb (concl h) && is_comb (rator (concl h)) &&
               rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
            then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
            else fail());
          ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `448`
        ]
      else fail()) in
  let DG_RO_PRES =
    MATCH_MP_TAC EQ_DG_RO_PRESERVED THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `vm:int64`; `eqv:int64`; `out_fail:int64`;
                          `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`;
                          `work:int64`; `pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                          `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
                          `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`; `stackpointer:int64`; `s0:x86state`] THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[eq_dg_nonoverlap; LET_DEF; LET_END_DEF] THEN TRY (ASM_MESON_TAC[]);
      FIRST_X_ASSUM (fun h -> if is_comb (concl h) && fst (strip_comb (concl h)) = `eq_dg_ro_mem` then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC else fail());
      REWRITE_TAC[eq_dg_write_frame; eq_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `448`
    ] in
  let DG_OUT_PRES =
    DISCH_THEN (fun h ->
      ASSUME_TAC h THEN
      EVERY_ASSUM (fun th ->
        if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
        then STRIP_ASSUME_TAC (MP th h)
        else ALL_TAC)) THEN
    FIRST_X_ASSUM (fun h -> if concl h = `~(out_fail:int64 = word 0)` then RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF; h]) THEN ASSUME_TAC h else fail()) THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] in
  let FST_SND_COND_DG = prove
   (`(!b (x:A#B) y. FST (if b then x else y) = if b then FST x else FST y) /\
     (!b (x:A#B) y. SND (if b then x else y) = if b then SND x else SND y)`,
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]) in
  let DG_EPILOGUE_DISCHARGE rv_tm =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; rv_tm]
                  TCALC_X86_EQ_DG_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_EQ_DECIDE_GUARDS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[eq_dg_write_frame; eq_ws_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[FST_SND_COND_DG; COND_ID; FST; SND] THEN
      REPEAT CONJ_TAC THEN
      TRY (DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      DG_VM_PRES
    ] in
  let DG_FAIL_DISCHARGE =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                   `out_fail:int64`; `word i:int64`]
                  TCALC_X86_EQ_DG_FAIL_EXIT) THEN
    ANTS_TAC THENL [
      DISCH_TAC THEN FIRST_X_ASSUM (fun h -> if concl h = `~(out_fail:int64 = word 0)` then RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF; h]) THEN ASSUME_TAC h else fail()) THEN
      REWRITE_TAC (stack_frame_rews `448`) THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
    ] THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_EQ_DECIDE_GUARDS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[eq_dg_write_frame; eq_ws_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DG_VM_PRES
    ] in
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_decide_guards_loop_spec; eq_dg_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    (* Base case: cnt = 0 (i = val nguards) -> .Ldg_done *)
    STRIP_TAC THEN
    SUBGOAL_THEN `i = val (nguards:int64) /\ val (word i:int64) = i` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [SAFE_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `nguards:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    ABBREV_TAC `rv_done:int64 = if any_undet then word 0xffffffffffffffff else word 1` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x129f`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RAX s = rv_done /\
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
       ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
       ABBREV_TAC `pc_dg = pc + 0x1129` THEN
       SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x02a)`
         (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 42 = pc + 4435`]; ALL_TAC] THEN
       X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN
       RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
       X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--4) THEN
       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_1; VAL_WORD_0; ARITH_RULE `~(1 = 0)`] THEN
       X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (5--6) THEN
       ENSURES_FINAL_STATE_TAC THEN EXPAND_DROP_TAC "rv_done" THEN ASM_REWRITE_TAC[] THEN
       REPEAT CONJ_TAC THEN
       TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
       TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
       TRY (DG_VM_PRES THEN NO_TAC) THEN
       STACK_MAYCHANGE_TAC `448`);
      DG_EPILOGUE_DISCHARGE `rv_done:int64`
    ];
    (* Inductive step: cnt = SUC cnt' (i < val nguards) *)
    STRIP_TAC THEN
    SUBGOAL_THEN `i < val (nguards:int64) /\ val (word i:int64) = i` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [SAFE_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `nguards:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ABBREV_TAC `r_ev:int64#A = eq_eval_one_guard_spec same_f poss_f arith_f scan_f g_kind g_a g_b i (st:A)` THEN
    ABBREV_TUPLE_TAC "r_ev" ["grc"; "st1"] THEN
    let DG_IH ud_tm =
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `eqv:int64`; `guards:int64`; `nguards:int64`; `out_fail:int64`; `out_fail0:int64`;
         `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
         `uf:int64`; `active_apps:int64`; `touched:int64`;
         `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
         `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
         `vm_mem:A->x86state->bool`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
         `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
         `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
         `SUC i`; ud_tm; `st1:A`;
         `stackpointer:int64`; `returnaddress:int64`;
         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
      ASM_REWRITE_TAC[eq_dg_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC] in
    let DG_FROM_CHECK_RC =
      (* From pc + 0x124a (.Ldg_check_rc) with RAX = grc, vm_mem st1 *)
      ASM_CASES_TAC `grc:int64 = word 0xffffffffffffffff` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x1153`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
              read R13 s = nguards /\ read R14 s = word (SUC i) /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 1 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
              eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
              (vm_mem:A->x86state->bool) (st1:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
          ABBREV_TAC `pc_dg = pc + 0x1129` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x121)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 289 = pc + 4682`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--5) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (DG_OUT_PRES THEN NO_TAC) THEN
          TRY (DG_RO_PRES THEN NO_TAC) THEN
          TRY (DG_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `448`;
          DG_IH `T`
        ];
        ASM_CASES_TAC `ival (grc:int64) < --(&1)` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x129f`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RAX s = grc /\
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
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
            ABBREV_TAC `pc_dg = pc + 0x1129` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x121)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 289 = pc + 4682`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC [3] THEN
            RESOLVE_RIP_TAC[EQ_CMP64_JL_EQ; EQ_IVAL_WORD_NEG1] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (DG_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `448`;
            DG_EPILOGUE_DISCHARGE `grc:int64`
          ];
          ASM_CASES_TAC `grc:int64 = word 0` THENL [
            ASM_REWRITE_TAC[FST; SND] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x1269`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read R14 s = word i /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
              ABBREV_TAC `pc_dg = pc + 0x1129` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x121)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 289 = pc + 4682`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC [3] THEN
              RESOLVE_RIP_TAC[EQ_CMP64_JL_EQ; EQ_IVAL_WORD_NEG1] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (4--5) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (DG_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `448`;
              DG_FAIL_DISCHARGE
            ];
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x1153`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                  read R13 s = nguards /\ read R14 s = word (SUC i) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
              ABBREV_TAC `pc_dg = pc + 0x1129` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x121)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 289 = pc + 4682`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC [3] THEN
              RESOLVE_RIP_TAC[EQ_CMP64_JL_EQ; EQ_IVAL_WORD_NEG1] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (4--5) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (6--8) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (DG_RO_PRES THEN NO_TAC) THEN
              TRY (DG_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `448`;
              DG_IH `any_undet:bool`
            ]
          ]
        ]
      ] in
    let DG_DISPATCH_INIT =
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `eq_dg_ro_mem`)) (concl th) then
          STRIP_ASSUME_TAC (MP (SPEC `i:num` (REWRITE_RULE[eq_dg_ro_mem; LET_DEF; LET_END_DEF] th)) (ASSUME `i < val (nguards:int64)`))
        else fail()) THEN
      ABBREV_TAC `pc_dg = pc + 0x1129` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x02a)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 42 = pc + 4435`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--6) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[EQ_WORD_40_MUL_64; WORD_ADD_COMM_40]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC [7] in
    (* Dispatch by guard kind *)
    ASM_CASES_TAC `g_kind (i:num):int32 = word 0` THENL [
      (* G_EQUAL (0) -> call same_rational -> .Ldg_check_rc *)
      SUBGOAL_THEN `r_ev:int64#A = same_f (st:A) ((g_a:num->int32) (i:num)) ((g_b:num->int32) i)` ASSUME_TAC THENL
      [EXPAND_TAC "r_ev" THEN REWRITE_TAC[eq_eval_one_guard_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x124a`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RAX s = grc /\
            read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
            read R13 s = nguards /\ read R14 s = word i /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
            eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
            (vm_mem:A->x86state->bool) (st1:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x11bd`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RAX s = grc /\
              read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
              read R13 s = nguards /\ read R14 s = word i /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
              eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
              (vm_mem:A->x86state->bool) (st1:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x0991`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 96) /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x11bd) /\
                read RDI s = vm /\ read RSI s = eqv /\ read EDX s = g_a i /\ read ECX s = g_b i /\
                read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                read R13 s = nguards /\ read R14 s = word i /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                (vm_mem:A->x86state->bool) (st:A) s` THEN
          CONJ_TAC THENL [
            DG_DISPATCH_INIT THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (8--9) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (10--14) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            TRY_CONJS_TAC [
              PRESERVE_EQ_BYTES_TAC;
              EXPAND_TAC "pc_dg" THEN WORD_PC_TAC;
              PRESERVE_REG32_TAC EDX;
              PRESERVE_REG32_TAC ECX;
              ALL_TAC
            ] THEN
            REPEAT CONJ_TAC THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (DG_OUT_PRES THEN NO_TAC) THEN
            TRY (DG_RO_PRES THEN NO_TAC) THEN
            TRY (DG_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `448`;
            GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
            FIRST_ASSUM (fun cth ->
              if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_same_contract")) (concl cth) then
                let sc = SPECL [`st:A`; `(g_a:num->int32) i`; `(g_b:num->int32) i`;
                                `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x11bd):int64`;
                                `vm:int64`; `eqv:int64`; `guards:int64`; `nguards:int64`; `word i:int64`; `r15_c:int64`]
                               (REWRITE_RULE[eq_same_contract] cth) in
                MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE sc))
              else fail()) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
              REWRITE_TAC (stack_frame_rews `448`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
              NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              MAP_EVERY UNABBREV_TAC ["grc"; "st1"] THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (DG_OUT_PRES THEN NO_TAC) THEN
              DG_RO_PRES
            ]
          ];
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
          ABBREV_TAC `pc_dg = pc + 0x1129` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x094)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 148 = pc + 4541`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC [1] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (DG_RO_PRES THEN NO_TAC) THEN
          TRY (DG_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `448`
        ];
        DG_FROM_CHECK_RC
      ];
      ASM_CASES_TAC `g_kind (i:num):int32 = word 6` THENL [
        (* G_DIFFERENT (6) -> call possible_rational; if <0 ret, else (rax==0?1:0) -> .Ldg_check_rc *)
        ABBREV_TAC `pr:int64#A = (poss_f:A->int32->int32->int64#A) (st:A) (g_a (i:num)) (g_b (i:num))` THEN
        ABBREV_TUPLE_TAC "pr" ["prc"; "pst"] THEN
        SUBGOAL_THEN `grc:int64 = (if ival prc < &0 then prc else if prc = word 0 then word 1 else word 0) /\ st1:A = pst` STRIP_ASSUME_TAC THENL
        [MAP_EVERY UNABBREV_TAC ["grc"; "st1"; "r_ev"] THEN REWRITE_TAC[eq_eval_one_guard_spec; LET_DEF; LET_END_DEF] THEN
         ASM_REWRITE_TAC[] THEN MAP_EVERY UNABBREV_TAC ["prc"; "pst"; "pr"] THEN REWRITE_TAC[FST; SND]; ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x11d5`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RAX s = prc /\
              read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
              read R13 s = nguards /\ read R14 s = word i /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
              eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
              (vm_mem:A->x86state->bool) (st1:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x0ed9`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 96) /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x11d5) /\
                read RDI s = vm /\ read RSI s = eqv /\ read EDX s = g_a i /\ read ECX s = g_b i /\
                read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                read R13 s = nguards /\ read R14 s = word i /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                (vm_mem:A->x86state->bool) (st:A) s` THEN
          CONJ_TAC THENL [
            DG_DISPATCH_INIT THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (8--9) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (10--11) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (12--16) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            TRY_CONJS_TAC [
              PRESERVE_EQ_BYTES_TAC;
              EXPAND_TAC "pc_dg" THEN WORD_PC_TAC;
              PRESERVE_REG32_TAC EDX;
              PRESERVE_REG32_TAC ECX;
              ALL_TAC
            ] THEN
            REPEAT CONJ_TAC THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (DG_OUT_PRES THEN NO_TAC) THEN
            TRY (DG_RO_PRES THEN NO_TAC) THEN
            TRY (DG_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `448`;
            GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
            FIRST_ASSUM (fun cth ->
              if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_poss_contract")) (concl cth) then
                let pc_th = SPECL [`st:A`; `(g_a:num->int32) i`; `(g_b:num->int32) i`;
                                   `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x11d5):int64`;
                                   `vm:int64`; `eqv:int64`; `guards:int64`; `nguards:int64`; `word i:int64`; `r15_c:int64`]
                                  (REWRITE_RULE[eq_poss_contract] cth) in
                MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE pc_th))
              else fail()) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
              REWRITE_TAC (stack_frame_rews `448`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
              NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
              MAP_EVERY UNABBREV_TAC ["prc"; "pst"; "pr"] THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (DG_OUT_PRES THEN NO_TAC) THEN
              DG_RO_PRES
            ]
          ];
          ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
            FIRST_X_ASSUM (MP_TAC o check (fun h -> is_eq (concl h) && lhs (concl h) = `grc:int64` && can (find_term is_cond) (rhs (concl h)))) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
            ASM_CASES_TAC `prc:int64 = word 0xffffffffffffffff` THENL [
              SUBGOAL_THEN `F` CONTR_TAC THEN
              FIRST_X_ASSUM (MP_TAC o SPECL [`st:A`; `(g_a:num->int32) i`; `(g_b:num->int32) i`] o
                check (fun th -> can (find_term ((=) `poss_f:A->int32->int32->int64#A`)) (concl th) &&
                                 can (find_term ((=) `word 0xffffffffffffffff:int64`)) (concl th))) THEN
              ASM_REWRITE_TAC[];
              SUBGOAL_THEN `ival (prc:int64) < --(&1)` ASSUME_TAC THENL
              [UNDISCH_TAC `~(prc:int64 = word 0xffffffffffffffff)` THEN UNDISCH_TAC `ival (prc:int64) < &0` THEN
               REWRITE_TAC[GSYM IVAL_EQ; EQ_IVAL_WORD_NEG1] THEN INT_ARITH_TAC; ALL_TAC] THEN
              ASM_REWRITE_TAC[FST; SND] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x129f`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 88) /\
                    read RAX s = prc /\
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
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
                ABBREV_TAC `pc_dg = pc + 0x1129` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0ac)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 172 = pc + 4565`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (DG_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `448`;
                DG_EPILOGUE_DISCHARGE `prc:int64`
              ]
            ];
            (* ~(ival prc < &0): sete %al; movzbl %al, %eax; jmp .Ldg_check_rc *)
            SUBGOAL_THEN `grc:int64 = (if prc:int64 = word 0 then word 1 else word 0)` ASSUME_TAC THENL
            [ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x124a`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RAX s = grc /\
                  read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                  read R13 s = nguards /\ read R14 s = word i /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
              ABBREV_TAC `pc_dg = pc + 0x1129` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0ac)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 172 = pc + 4565`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EQ_BIT63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--6) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_AND_IDEM64; VAL_EQ_0; SETCC_JOIN_ZBL_64] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (DG_RO_PRES THEN NO_TAC) THEN
              TRY (DG_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `448`;
              REPEAT (FIRST_X_ASSUM (fun h ->
                if is_eq (concl h) && lhs (concl h) = `grc:int64` && can (find_term is_cond) (rhs (concl h))
                then ALL_TAC else fail())) THEN
              DG_FROM_CHECK_RC
            ]
          ]
        ];
        (* G_LESS (7) / G_LE (8) *)
        ASM_CASES_TAC `g_kind (i:num):int32 = word 7 \/ g_kind i = word 8` THENL [
          ABBREV_TAC `ea:int64#int64 = (arith_f:A->int32->int64#int64) (st:A) (g_a (i:num))` THEN
          ABBREV_TAC `eb:int64#int64 = (arith_f:A->int32->int64#int64) (st:A) (g_b (i:num))` THEN
          SUBGOAL_THEN `st1:A = st /\ grc:int64 =
            (if FST (ea:int64#int64) = word 0xffffffffffffffff then word 0xffffffffffffffff
             else if FST ea = word 0 then word 0
             else if FST (eb:int64#int64) = word 0xffffffffffffffff then word 0xffffffffffffffff
             else if FST eb = word 0 then word 0
             else if (g_kind:num->int32) i = word 7 then (if ival (SND ea) < ival (SND eb) then word 1 else word 0)
             else (if ival (SND ea) <= ival (SND eb) then word 1 else word 0))` STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["grc"; "st1"; "r_ev"] THEN
           REWRITE_TAC[eq_eval_one_guard_spec; LET_DEF; LET_END_DEF] THEN
           ASM_REWRITE_TAC[] THEN
           ASM_CASES_TAC `FST (ea:int64#int64) = word 0xffffffffffffffff` THEN ASM_REWRITE_TAC[FST; SND] THEN
           ASM_CASES_TAC `FST (ea:int64#int64) = word 0` THEN ASM_REWRITE_TAC[FST; SND] THEN
           ASM_CASES_TAC `FST (eb:int64#int64) = word 0xffffffffffffffff` THEN ASM_REWRITE_TAC[FST; SND] THEN
           ASM_CASES_TAC `FST (eb:int64#int64) = word 0` THEN ASM_REWRITE_TAC[FST; SND] THEN
           ASM_CASES_TAC `(g_kind:num->int32) i = word 7` THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
          (* Call eval_arith(vm, g_a i, rsp) -> pc + 0x11f9 *)
          ENSURES_SEQUENCE_TAC `pc + 0x11f9`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RAX s = FST ea /\
                read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                read R13 s = nguards /\ read R14 s = word i /\
                read R15 s = word_add guards (word (40 * i)) /\
                (~(FST ea = word 0) /\ ~(FST ea = word 0xffffffffffffffff)
                 ==> read (memory :> bytes64 (word_sub stackpointer (word 88))) s = SND ea) /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                (vm_mem:A->x86state->bool) (st:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x030b`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 96) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x11f9) /\
                  read RDI s = vm /\ read ESI s = g_a i /\ read RDX s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                  read R13 s = nguards /\ read R14 s = word i /\
                  read R15 s = word_add guards (word (40 * i)) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                  (vm_mem:A->x86state->bool) (st:A) s` THEN
            CONJ_TAC THENL [
              DISJ_CASES_TAC (ASSUME `g_kind (i:num):int32 = word 7 \/ g_kind i = word 8`) THENL [
                DG_DISPATCH_INIT THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (8--9) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (10--11) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (12--13) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (14--17) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                TRY_CONJS_TAC [PRESERVE_EQ_BYTES_TAC; EXPAND_TAC "pc_dg" THEN WORD_PC_TAC; PRESERVE_REG32_TAC ESI; ALL_TAC] THEN
                REPEAT CONJ_TAC THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (DG_OUT_PRES THEN NO_TAC) THEN TRY (DG_RO_PRES THEN NO_TAC) THEN TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`;
                DG_DISPATCH_INIT THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (8--9) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (10--11) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (12--13) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(8 MOD 2 EXP 32 = 7 MOD 2 EXP 32)`] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (14--15) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (16--19) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                TRY_CONJS_TAC [PRESERVE_EQ_BYTES_TAC; EXPAND_TAC "pc_dg" THEN WORD_PC_TAC; PRESERVE_REG32_TAC ESI; ALL_TAC] THEN
                REPEAT CONJ_TAC THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (DG_OUT_PRES THEN NO_TAC) THEN TRY (DG_RO_PRES THEN NO_TAC) THEN TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`
              ];
              FIRST_ASSUM (fun cth ->
                if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_arith_contract")) (concl cth) then
                  let ac = SPECL [`st:A`; `(g_a:num->int32) i`; `word_sub (stackpointer:int64) (word 88)`;
                                  `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x11f9):int64`;
                                  `vm:int64`; `eqv:int64`; `guards:int64`; `nguards:int64`; `word i:int64`;
                                  `word_add guards (word (40 * i)):int64`]
                                 (REWRITE_RULE[eq_arith_contract] cth) in
                  MP_TAC (NORM_STACK_RULE ac) THEN ANTS_TAC THENL
                  [REWRITE_TAC (stack_frame_rews `448`) THEN NONOVERLAPPING_TAC;
                   DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))]
                else fail()) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN REWRITE_TAC (stack_frame_rews `448`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                EXPAND_TAC "ea" THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (DG_OUT_PRES THEN NO_TAC) THEN
                DG_RO_PRES
              ]
            ];
            (* Branch on FST ea = -1, FST ea = 0, else call eval_arith(vm, g_b i, rsp+8) *)
            ASM_CASES_TAC `FST (ea:int64#int64) = word 0xffffffffffffffff` THENL [
              SUBGOAL_THEN `grc:int64 = word 0xffffffffffffffff` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x1153`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 88) /\
                    read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                    read R13 s = nguards /\ read R14 s = word (SUC i) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 1 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                    eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                    (vm_mem:A->x86state->bool) (st1:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                ABBREV_TAC `pc_dg = pc + 0x1129` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0d0)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 208 = pc + 4601`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--5) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (DG_OUT_PRES THEN NO_TAC) THEN TRY (DG_RO_PRES THEN NO_TAC) THEN TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`;
                DG_IH `T`
              ];
              ASM_CASES_TAC `FST (ea:int64#int64) = word 0` THENL [
                SUBGOAL_THEN `grc:int64 = word 0 /\ ~(grc = word 0xffffffffffffffff) /\ ~(ival grc < --(&1))` STRIP_ASSUME_TAC THENL
                [ASM_REWRITE_TAC[EQ_IVAL_WORD_0] THEN CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; INT_ARITH_TAC]; ALL_TAC] THEN
                ASM_REWRITE_TAC[FST; SND] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x1269`
                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RSP s = word_sub stackpointer (word 88) /\
                      read R14 s = word i /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (vm_mem:A->x86state->bool) (st1:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
                  ABBREV_TAC `pc_dg = pc + 0x1129` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0d0)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 208 = pc + 4601`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--4) THEN RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`;
                  DG_FAIL_DISCHARGE
                ];
                (* FST ea != 0, -1 -> call eval_arith(vm, g_b i, rsp+8) -> pc + 0x1215 *)
                ENSURES_SEQUENCE_TAC `pc + 0x1215`
                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RSP s = word_sub stackpointer (word 88) /\
                      read RAX s = FST eb /\
                      read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                      read R13 s = nguards /\ read R14 s = word i /\
                      read R15 s = word_add guards (word (40 * i)) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 88))) s = SND ea /\
                      (~(FST eb = word 0) /\ ~(FST eb = word 0xffffffffffffffff)
                       ==> read (memory :> bytes64 (word_sub stackpointer (word 80))) s = SND eb) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                      read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                      eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                      (vm_mem:A->x86state->bool) (st:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0x030b`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 96) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x1215) /\
                        read RDI s = vm /\ read ESI s = g_b i /\ read RDX s = word_sub stackpointer (word 80) /\
                        read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                        read R13 s = nguards /\ read R14 s = word i /\
                        read R15 s = word_add guards (word (40 * i)) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = SND ea /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                        eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                        (vm_mem:A->x86state->bool) (st:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                    FIRST_ASSUM (fun th ->
                      if can (find_term ((=) `eq_dg_ro_mem`)) (concl th) then
                        STRIP_ASSUME_TAC (MP (SPEC `i:num` (REWRITE_RULE[eq_dg_ro_mem; LET_DEF; LET_END_DEF] th)) (ASSUME `i < val (nguards:int64)`))
                      else fail()) THEN
                    ABBREV_TAC `pc_dg = pc + 0x1129` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0d0)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 208 = pc + 4601`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--4) THEN RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (5--8) THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                    TRY_CONJS_TAC [PRESERVE_EQ_BYTES_TAC; EXPAND_TAC "pc_dg" THEN WORD_PC_TAC; PRESERVE_REG32_TAC ESI; ALL_TAC] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (DG_OUT_PRES THEN NO_TAC) THEN TRY (DG_RO_PRES THEN NO_TAC) THEN TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`;
                    FIRST_ASSUM (fun cth ->
                      if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_arith_contract")) (concl cth) then
                        let ac = SPECL [`st:A`; `(g_b:num->int32) i`; `word_sub (stackpointer:int64) (word 80)`;
                                        `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x1215):int64`;
                                        `vm:int64`; `eqv:int64`; `guards:int64`; `nguards:int64`; `word i:int64`;
                                        `word_add guards (word (40 * i)):int64`]
                                       (REWRITE_RULE[eq_arith_contract] cth) in
                        MP_TAC (NORM_STACK_RULE ac) THEN ANTS_TAC THENL
                        [REWRITE_TAC (stack_frame_rews `448`) THEN NONOVERLAPPING_TAC;
                         DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))]
                      else fail()) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN REWRITE_TAC (stack_frame_rews `448`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                      NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      EXPAND_TAC "eb" THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (DG_OUT_PRES THEN NO_TAC) THEN
                      DG_RO_PRES
                    ]
                  ];
                  (* Branch on FST eb = -1, FST eb = 0, else compare SND ea vs SND eb *)
                  ASM_CASES_TAC `FST (eb:int64#int64) = word 0xffffffffffffffff` THENL [
                    SUBGOAL_THEN `grc:int64 = word 0xffffffffffffffff` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x1153`
                     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                          read RSP s = word_sub stackpointer (word 88) /\
                          read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                          read R13 s = nguards /\ read R14 s = word (SUC i) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                          read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 1 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                          eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                          (vm_mem:A->x86state->bool) (st1:A) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                      ABBREV_TAC `pc_dg = pc + 0x1129` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0ec)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 236 = pc + 4629`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--5) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
                      REPEAT CONJ_TAC THEN TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (DG_OUT_PRES THEN NO_TAC) THEN TRY (DG_RO_PRES THEN NO_TAC) THEN TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`;
                      DG_IH `T`
                    ];
                    ASM_CASES_TAC `FST (eb:int64#int64) = word 0` THENL [
                      SUBGOAL_THEN `grc:int64 = word 0 /\ ~(grc = word 0xffffffffffffffff) /\ ~(ival grc < --(&1))` STRIP_ASSUME_TAC THENL
                      [ASM_REWRITE_TAC[EQ_IVAL_WORD_0] THEN CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; INT_ARITH_TAC]; ALL_TAC] THEN
                      ASM_REWRITE_TAC[FST; SND] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x1269`
                       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                            read RSP s = word_sub stackpointer (word 88) /\
                            read R14 s = word i /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            (vm_mem:A->x86state->bool) (st1:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
                        ABBREV_TAC `pc_dg = pc + 0x1129` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0ec)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 236 = pc + 4629`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--4) THEN RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`;
                        DG_FAIL_DISCHARGE
                      ];
                      (* Both evaluated: compare SND ea < SND eb (G_LESS) or <= (G_LE) *)
                      let CMP_BRANCH cond_tm is_less =
                        ASM_CASES_TAC cond_tm THENL [
                          SUBGOAL_THEN `grc:int64 = word 1 /\ ~(grc = word 0xffffffffffffffff) /\ ~(ival grc < --(&1)) /\ ~(grc = word 0)` STRIP_ASSUME_TAC THENL
                          [ASM_REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_REDUCE_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
                          ASM_REWRITE_TAC[] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x1153`
                           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                read RSP s = word_sub stackpointer (word 88) /\
                                read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                                read R13 s = nguards /\ read R14 s = word (SUC i) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                                eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                                (vm_mem:A->x86state->bool) (st1:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
                            FIRST_ASSUM (fun th ->
                              if can (find_term ((=) `eq_dg_ro_mem`)) (concl th) then
                                STRIP_ASSUME_TAC (MP (SPEC `i:num` (REWRITE_RULE[eq_dg_ro_mem; LET_DEF; LET_END_DEF] th)) (ASSUME `i < val (nguards:int64)`))
                              else fail()) THEN
                            ABBREV_TAC `pc_dg = pc + 0x1129` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0ec)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 236 = pc + 4629`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--4) THEN RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (5--7) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(8 MOD 2 EXP 32 = 7 MOD 2 EXP 32)`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (8--9) THEN
                            (if is_less then RESOLVE_RIP_TAC[EQ_CMP64_JL_EQ] else RESOLVE_RIP_TAC[EQ_CMP64_JG_EQ; INT_ARITH `~(ival (SND (eb:int64#int64)) < ival (SND (ea:int64#int64))) <=> ival (SND ea) <= ival (SND eb)`]) THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (10--12) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
                            REPEAT CONJ_TAC THEN TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (DG_RO_PRES THEN NO_TAC) THEN TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`;
                            DG_IH `any_undet:bool`
                          ];
                          SUBGOAL_THEN `grc:int64 = word 0 /\ ~(grc = word 0xffffffffffffffff) /\ ~(ival grc < --(&1))` STRIP_ASSUME_TAC THENL
                          [ASM_REWRITE_TAC[EQ_IVAL_WORD_0] THEN CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; INT_ARITH_TAC]; ALL_TAC] THEN
                          ASM_REWRITE_TAC[FST; SND] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x1269`
                           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                read RSP s = word_sub stackpointer (word 88) /\
                                read R14 s = word i /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                (vm_mem:A->x86state->bool) (st1:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
                            FIRST_ASSUM (fun th ->
                              if can (find_term ((=) `eq_dg_ro_mem`)) (concl th) then
                                STRIP_ASSUME_TAC (MP (SPEC `i:num` (REWRITE_RULE[eq_dg_ro_mem; LET_DEF; LET_END_DEF] th)) (ASSUME `i < val (nguards:int64)`))
                              else fail()) THEN
                            ABBREV_TAC `pc_dg = pc + 0x1129` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x0ec)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN REWRITE_TAC[ARITH_RULE `(pc + 4393) + 236 = pc + 4629`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (3--4) THEN RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (5--7) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(8 MOD 2 EXP 32 = 7 MOD 2 EXP 32)`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (8--9) THEN
                            (if is_less then RESOLVE_RIP_TAC[EQ_CMP64_JL_EQ] else RESOLVE_RIP_TAC[EQ_CMP64_JG_EQ; INT_ARITH `ival (SND (eb:int64#int64)) < ival (SND (ea:int64#int64)) <=> ~(ival (SND ea) <= ival (SND eb))`]) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`;
                            DG_FAIL_DISCHARGE
                          ]
                        ] in
                      DISJ_CASES_TAC (ASSUME `g_kind (i:num):int32 = word 7 \/ g_kind i = word 8`) THENL [
                        CMP_BRANCH `ival (SND (ea:int64#int64)) < ival (SND (eb:int64#int64))` true;
                        SUBGOAL_THEN `~(g_kind (i:num):int32 = word 7)` ASSUME_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
                        CMP_BRANCH `ival (SND (ea:int64#int64)) <= ival (SND (eb:int64#int64))` false
                      ]
                    ]
                  ]
                ]
              ]
            ]
          ];
          (* G_NONE (1) / G_COUNT (2) / G_ANY (5) / G_COLLECT (9) -> call .Leq_guard_scan -> .Ldg_check_rc *)
          ASM_CASES_TAC `g_kind (i:num):int32 = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5 \/ g_kind i = word 9` THENL [
            SUBGOAL_THEN `r_ev:int64#A = scan_f (st:A) (i:num)` ASSUME_TAC THENL
            [EXPAND_TAC "r_ev" THEN REWRITE_TAC[eq_eval_one_guard_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x124a`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RAX s = grc /\
                  read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                  read R13 s = nguards /\ read R14 s = word i /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x0f46`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 96) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x124a) /\
                    read RDI s = vm /\ read RSI s = eqv /\ read RDX s = word_add guards (word (40 * i)) /\
                    read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
                    read R13 s = nguards /\ read R14 s = word i /\
                    read R15 s = word_add guards (word (40 * i)) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = (if any_undet then word 1 else word 0) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                    eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                    (vm_mem:A->x86state->bool) (st:A) s` THEN
              CONJ_TAC THENL [
                (let SCAN_DISP extra =
                  DG_DISPATCH_INIT THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (8--9) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (10--11) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (12--13) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (14--15) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  extra THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  TRY_CONJS_TAC [PRESERVE_EQ_BYTES_TAC; EXPAND_TAC "pc_dg" THEN WORD_PC_TAC; ALL_TAC] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (DG_OUT_PRES THEN NO_TAC) THEN TRY (DG_RO_PRES THEN NO_TAC) THEN TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448` in
                REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (ASSUME `g_kind (i:num):int32 = word 1 \/ g_kind i = word 2 \/ g_kind i = word 5 \/ g_kind i = word 9`) THENL [
                  SCAN_DISP (X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (16--17) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (18--21));
                  SCAN_DISP (X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (16--17) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(2 MOD 2 EXP 32 = 1 MOD 2 EXP 32)`] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (18--19) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (20--23));
                  SCAN_DISP (X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (16--17) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(5 MOD 2 EXP 32 = 1 MOD 2 EXP 32)`] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (18--19) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(5 MOD 2 EXP 32 = 2 MOD 2 EXP 32)`] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (20--21) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (22--25));
                  SCAN_DISP (X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (16--17) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(9 MOD 2 EXP 32 = 1 MOD 2 EXP 32)`] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (18--19) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(9 MOD 2 EXP 32 = 2 MOD 2 EXP 32)`] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (20--21) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(9 MOD 2 EXP 32 = 5 MOD 2 EXP 32)`] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (22--23) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (24--27))
                ]);
                FIRST_ASSUM (fun cth ->
                  if can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_guard_scan_contract")) (concl cth) then
                    let gsc = MP (SPECL [`st:A`; `i:num`; `word_sub (stackpointer:int64) (word 96)`;
                                         `word (pc + 0x124a):int64`;
                                         `vm:int64`; `eqv:int64`; `guards:int64`; `nguards:int64`; `word i:int64`;
                                         `word_add guards (word (40 * i)):int64`]
                                        (REWRITE_RULE[eq_guard_scan_contract] cth))
                                 (ASSUME `i < val (nguards:int64)`) in
                    MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE gsc))
                  else fail()) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[eq_ws_frame; SOME_FLAGS] THEN
                  REWRITE_TAC (stack_frame_rews `448`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[eq_ws_frame; SOME_FLAGS]) THEN
                  NORM_STACK_ASSUMS_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
                  MAP_EVERY UNABBREV_TAC ["grc"; "st1"] THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (DG_OUT_PRES THEN NO_TAC) THEN
                  DG_RO_PRES
                ]
              ];
              DG_FROM_CHECK_RC
            ];
            (* Unknown guard kind -> TC_NEEDS_HOST (-7) *)
            SUBGOAL_THEN `~(g_kind (i:num):int32 = word 7) /\ ~(g_kind i = word 8) /\ ~(g_kind i = word 1) /\ ~(g_kind i = word 2) /\ ~(g_kind i = word 5) /\ ~(g_kind i = word 9)` STRIP_ASSUME_TAC THENL
            [ASM_MESON_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN `grc:int64 = word 0xfffffffffffffff9 /\ st1:A = st /\ ~(grc = word 0xffffffffffffffff) /\ ival grc < --(&1)` STRIP_ASSUME_TAC THENL
            [SUBGOAL_THEN `grc:int64 = word 0xfffffffffffffff9 /\ st1:A = st` STRIP_ASSUME_TAC THENL
             [MAP_EVERY UNABBREV_TAC ["grc"; "st1"; "r_ev"] THEN REWRITE_TAC[eq_eval_one_guard_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND];
              ASM_REWRITE_TAC[ival; VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]]; ALL_TAC] THEN
            ASM_REWRITE_TAC[FST; SND] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x129f`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RAX s = word 0xfffffffffffffff9 /\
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
              DG_DISPATCH_INIT THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (8--9) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (10--11) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (12--13) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (14--15) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (16--17) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (18--19) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (20--21) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (22--23) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (24--25) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (DG_VM_PRES THEN NO_TAC) THEN STACK_MAYCHANGE_TAC `448`;
              DG_EPILOGUE_DISCHARGE `word 0xfffffffffffffff9:int64`
            ]
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_EQ_DECIDE_GUARDS_CORRECT = prove
 (`!pc vm eqv guards nguards out_fail out_fail0
    bind_p env_p trail_p seen work pairs uf active_apps touched
    nnodes capbind capenv captrail capwork mask cap_uf cc_ok
    vm_mem same_f poss_f arith_f scan_f
    g_kind g_a g_b st
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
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
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 448), 448);
                    memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     eq_dg_nonoverlap pc vm eqv guards nguards out_fail
       bind_p env_p trail_p seen work pairs uf active_apps touched
       nnodes capbind capenv captrail capwork mask cap_uf cc_ok stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x1129) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = eqv /\ read RDX s = guards /\
                read RCX s = nguards /\ read R8 s = out_fail /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
                vm_mem st s)
           (\s. let res = eq_decide_guards_spec same_f poss_f arith_f scan_f g_kind g_a g_b nguards st in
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
           (eq_dg_write_frame stackpointer out_fail vm bind_p env_p trail_p seen work pairs uf active_apps touched
                              nnodes capbind capenv captrail capwork mask cap_uf cc_ok)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_decide_guards_spec; eq_dg_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x1153`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 88) /\
        read RBX s = vm /\ read RBP s = eqv /\ read R12 s = guards /\
        read R13 s = nguards /\ read R14 s = word 0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = out_fail /\
        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
        eq_dg_ro_mem guards nguards g_kind g_a g_b s /\
        (vm_mem:A->x86state->bool) (st:A) s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_DECIDE_GUARDS) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF]) THEN
    ABBREV_TAC `pc_dg = pc + 0x1129` THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_DECIDE_GUARDS_EXEC (1--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_dg" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (DISCH_THEN (fun h ->
           ASSUME_TAC h THEN
           EVERY_ASSUM (fun th ->
             if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
             then STRIP_ASSUME_TAC (MP th h)
             else ALL_TAC)) THEN
         FIRST_X_ASSUM (fun h -> if concl h = `~(out_fail:int64 = word 0)` then RULE_ASSUM_TAC (REWRITE_RULE[eq_dg_nonoverlap; LET_DEF; LET_END_DEF; h]) THEN ASSUME_TAC h else fail()) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `448`)) THEN REWRITE_TAC (stack_frame_rews `448`) THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC EQ_DG_RO_PRESERVED THEN
         MAP_EVERY EXISTS_TAC [`pc:num`; `vm:int64`; `eqv:int64`; `out_fail:int64`;
                               `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`;
                               `work:int64`; `pairs:int64`; `uf:int64`; `active_apps:int64`; `touched:int64`;
                               `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
                               `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`; `stackpointer:int64`; `s0:x86state`] THEN
         REPEAT CONJ_TAC THENL [
           ASM_REWRITE_TAC[eq_dg_nonoverlap; LET_DEF; LET_END_DEF] THEN TRY (ASM_MESON_TAC[]);
           FIRST_X_ASSUM (fun h -> if is_comb (concl h) && fst (strip_comb (concl h)) = `eq_dg_ro_mem` then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC else fail());
           REWRITE_TAC[eq_dg_write_frame; eq_ws_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `448`
         ] THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
              can (find_term ((=) `448`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `448`
           else fail()) THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `448`;
    MP_TAC (SPECL
      [`val (nguards:int64)`; `pc:num`; `vm:int64`; `eqv:int64`; `guards:int64`; `nguards:int64`;
       `out_fail:int64`; `out_fail0:int64`;
       `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
       `uf:int64`; `active_apps:int64`; `touched:int64`;
       `nnodes:int32`; `capbind:int32`; `capenv:int32`; `captrail:num`;
       `capwork:int64`; `mask:int64`; `cap_uf:int64`; `cc_ok:bool`;
       `vm_mem:A->x86state->bool`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
       `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
       `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
       `0`; `F`; `st:A`;
       `stackpointer:int64`; `returnaddress:int64`;
       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
      TCALC_X86_EQ_DECIDE_GUARDS_LOOP) THEN
    ASM_REWRITE_TAC[eq_dg_write_frame; eq_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
    IH_ENSURES_TAC
  ]);;

let () = Printf.printf "[PROVED] eq_guards (.Leq_guard_scan 483B + .Leq_decide_guards 389B)\n%!";;
