(* ========================================================================= *)
(* HOL Light / s2n-bignum machine-code verification of higher-order WHNF     *)
(* deref and alpha-beta-eta / pair-beta-eta equivalence:                     *)
(*   Slice 13: [0x0bc1 .. 0x0ec7) (774B, tcalc_x86_ho_deref)                 *)
(*   Slice 14: [0x0ec7 .. 0x122b) (868B, tcalc_x86_ho_same)                  *)
(*                                                                           *)
(* Target: build/tcalc_x86_ho.o, 1,642 bytes total.                          *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Slice 13: tcalc_x86_ho_deref [0x0bc1 .. 0x0ec7) (774 bytes)               *)
(* ========================================================================= *)

let tcalc_x86_ho_deref_mc =
  assert_elf_slice "tcalc_x86_ho_deref_mc" tcalc_x86_core_object 0x0bc1
[
  0x31; 0xd2;                                          (* 0x0bc1 (+0x000): xor    %edx,%edx *)
  0x3b; 0x97; 0xb8; 0x01; 0x00; 0x00;                  (* 0x0bc3 (+0x002): cmp    0x1b8(%rdi),%edx *)
  0x0f; 0x87; 0xf0; 0x02; 0x00; 0x00;                  (* 0x0bc9 (+0x008): ja     0x0ebf (+0x2fe) *)
  0x53;                                                (* 0x0bcf (+0x00e): push   %rbx *)
  0x55;                                                (* 0x0bd0 (+0x00f): push   %rbp *)
  0x41; 0x54;                                          (* 0x0bd1 (+0x010): push   %r12 *)
  0x41; 0x55;                                          (* 0x0bd3 (+0x012): push   %r13 *)
  0x41; 0x56;                                          (* 0x0bd5 (+0x014): push   %r14 *)
  0x41; 0x57;                                          (* 0x0bd7 (+0x016): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                              (* 0x0bd9 (+0x018): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x0bdd (+0x01c): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x0be0 (+0x01f): mov    %esi,%r12d *)
  0x89; 0x14; 0x24;                                    (* 0x0be3 (+0x022): mov    %edx,(%rsp) *)
  0x44; 0x89; 0xe0;                                    (* 0x0be6 (+0x025): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x2c; 0x80;                              (* 0x0be9 (+0x028): lea    (%rax,%rax,4),%r13 *)
  0x49; 0xc1; 0xe5; 0x03;                              (* 0x0bed (+0x02c): shl    $0x3,%r13 *)
  0x4c; 0x03; 0x2b;                                    (* 0x0bf1 (+0x030): add    (%rbx),%r13 *)
  0x41; 0x0f; 0xb6; 0x4d; 0x00;                        (* 0x0bf4 (+0x033): movzbl 0x0(%r13),%ecx *)
  0x83; 0xf9; 0x03;                                    (* 0x0bf9 (+0x038): cmp    $0x3,%ecx *)
  0x0f; 0x84; 0x5e; 0x02; 0x00; 0x00;                  (* 0x0bfc (+0x03b): je     0x0e60 (+0x29f) *)
  0x83; 0xf9; 0x04;                                    (* 0x0c02 (+0x041): cmp    $0x4,%ecx *)
  0x0f; 0x84; 0x77; 0x02; 0x00; 0x00;                  (* 0x0c05 (+0x044): je     0x0e82 (+0x2c1) *)
  0x83; 0xf9; 0x00;                                    (* 0x0c0b (+0x04a): cmp    $0x0,%ecx *)
  0x0f; 0x85; 0x90; 0x02; 0x00; 0x00;                  (* 0x0c0e (+0x04d): jne    0x0ea4 (+0x2e3) *)
  0x45; 0x8b; 0x75; 0x04;                              (* 0x0c14 (+0x053): mov    0x4(%r13),%r14d *)
  0x41; 0x83; 0xfe; 0x01;                              (* 0x0c18 (+0x057): cmp    $0x1,%r14d *)
  0x0f; 0x82; 0x9e; 0x01; 0x00; 0x00;                  (* 0x0c1c (+0x05b): jb     0x0dc0 (+0x1ff) *)
  0x49; 0x8b; 0x75; 0x18;                              (* 0x0c22 (+0x061): mov    0x18(%r13),%rsi *)
  0x48; 0x89; 0xdf;                                    (* 0x0c26 (+0x065): mov    %rbx,%rdi *)
  0xe8; 0xd3; 0xf4; 0xff; 0xff;                        (* 0x0c29 (+0x068): call   0x0101 (.Lho_is_apply) *)
  0x85; 0xc0;                                          (* 0x0c2e (+0x06d): test   %eax,%eax *)
  0x0f; 0x84; 0x8a; 0x01; 0x00; 0x00;                  (* 0x0c30 (+0x06f): je     0x0dc0 (+0x1ff) *)
  0x41; 0x8b; 0x6d; 0x08;                              (* 0x0c36 (+0x075): mov    0x8(%r13),%ebp *)
  0x48; 0x8b; 0x43; 0x08;                              (* 0x0c3a (+0x079): mov    0x8(%rbx),%rax *)
  0x44; 0x8b; 0x3c; 0xa8;                              (* 0x0c3e (+0x07d): mov    (%rax,%rbp,4),%r15d *)
  0x48; 0x89; 0xdf;                                    (* 0x0c42 (+0x081): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                                    (* 0x0c45 (+0x084): mov    %r15d,%esi *)
  0x8b; 0x14; 0x24;                                    (* 0x0c48 (+0x087): mov    (%rsp),%edx *)
  0xff; 0xc2;                                          (* 0x0c4b (+0x08a): inc    %edx *)
  0xe8; 0x71; 0xff; 0xff; 0xff;                        (* 0x0c4d (+0x08c): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x0c52 (+0x091): test   %rax,%rax *)
  0x0f; 0x88; 0x55; 0x02; 0x00; 0x00;                  (* 0x0c55 (+0x094): js     0x0eb0 (+0x2ef) *)
  0x89; 0xc2;                                          (* 0x0c5b (+0x09a): mov    %eax,%edx *)
  0x48; 0x8d; 0x0c; 0x92;                              (* 0x0c5d (+0x09c): lea    (%rdx,%rdx,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x0c61 (+0x0a0): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x0c65 (+0x0a4): add    (%rbx),%rcx *)
  0x41; 0x83; 0xfe; 0x01;                              (* 0x0c68 (+0x0a7): cmp    $0x1,%r14d *)
  0x75; 0x12;                                          (* 0x0c6c (+0x0ab): jne    0x0c80 (+0x0bf) *)
  0x80; 0x39; 0x03;                                    (* 0x0c6e (+0x0ad): cmpb   $0x3,(%rcx) *)
  0x74; 0x3f;                                          (* 0x0c71 (+0x0b0): je     0x0cb2 (+0x0f1) *)
  0x80; 0x39; 0x04;                                    (* 0x0c73 (+0x0b2): cmpb   $0x4,(%rcx) *)
  0x74; 0x3a;                                          (* 0x0c76 (+0x0b5): je     0x0cb2 (+0x0f1) *)
  0x41; 0x89; 0xd4;                                    (* 0x0c78 (+0x0b7): mov    %edx,%r12d *)
  0xe9; 0x66; 0xff; 0xff; 0xff;                        (* 0x0c7b (+0x0ba): jmp    0x0be6 (+0x025) *)
  0x80; 0x39; 0x08;                                    (* 0x0c80 (+0x0bf): cmpb   $0x8,(%rcx) *)
  0x0f; 0x84; 0xb8; 0x00; 0x00; 0x00;                  (* 0x0c83 (+0x0c2): je     0x0d41 (+0x180) *)
  0x80; 0x39; 0x00;                                    (* 0x0c89 (+0x0c8): cmpb   $0x0,(%rcx) *)
  0x75; 0x24;                                          (* 0x0c8c (+0x0cb): jne    0x0cb2 (+0x0f1) *)
  0x83; 0x79; 0x04; 0x00;                              (* 0x0c8e (+0x0cd): cmpl   $0x0,0x4(%rcx) *)
  0x74; 0x1e;                                          (* 0x0c92 (+0x0d1): je     0x0cb2 (+0x0f1) *)
  0x48; 0x8b; 0x71; 0x18;                              (* 0x0c94 (+0x0d3): mov    0x18(%rcx),%rsi *)
  0x48; 0x89; 0xdf;                                    (* 0x0c98 (+0x0d7): mov    %rbx,%rdi *)
  0x52;                                                (* 0x0c9b (+0x0da): push   %rdx *)
  0x48; 0x83; 0xec; 0x08;                              (* 0x0c9c (+0x0db): sub    $0x8,%rsp *)
  0xe8; 0x5c; 0xf4; 0xff; 0xff;                        (* 0x0ca0 (+0x0df): call   0x0101 (.Lho_is_apply) *)
  0x48; 0x83; 0xc4; 0x08;                              (* 0x0ca5 (+0x0e4): add    $0x8,%rsp *)
  0x5a;                                                (* 0x0ca9 (+0x0e8): pop    %rdx *)
  0x85; 0xc0;                                          (* 0x0caa (+0x0e9): test   %eax,%eax *)
  0x0f; 0x85; 0x8f; 0x00; 0x00; 0x00;                  (* 0x0cac (+0x0eb): jne    0x0d41 (+0x180) *)
  0x44; 0x39; 0xfa;                                    (* 0x0cb2 (+0x0f1): cmp    %r15d,%edx *)
  0x0f; 0x84; 0xe9; 0x01; 0x00; 0x00;                  (* 0x0cb5 (+0x0f4): je     0x0ea4 (+0x2e3) *)
  0x4c; 0x8b; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x0cbb (+0x0fa): mov    0x190(%rbx),%r8 *)
  0x4c; 0x89; 0x44; 0x24; 0x08;                        (* 0x0cc2 (+0x101): mov    %r8,0x8(%rsp) *)
  0x4b; 0x8d; 0x04; 0x30;                              (* 0x0cc7 (+0x106): lea    (%r8,%r14,1),%rax *)
  0x48; 0x3b; 0x83; 0x98; 0x01; 0x00; 0x00;            (* 0x0ccb (+0x10a): cmp    0x198(%rbx),%rax *)
  0x0f; 0x87; 0xd1; 0x01; 0x00; 0x00;                  (* 0x0cd2 (+0x111): ja     0x0ea9 (+0x2e8) *)
  0x48; 0x89; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x0cd8 (+0x117): mov    %rax,0x190(%rbx) *)
  0x4c; 0x8b; 0x8b; 0x88; 0x01; 0x00; 0x00;            (* 0x0cdf (+0x11e): mov    0x188(%rbx),%r9 *)
  0x4f; 0x8d; 0x0c; 0x81;                              (* 0x0ce6 (+0x125): lea    (%r9,%r8,4),%r9 *)
  0x41; 0x89; 0x11;                                    (* 0x0cea (+0x129): mov    %edx,(%r9) *)
  0x4c; 0x8b; 0x53; 0x08;                              (* 0x0ced (+0x12c): mov    0x8(%rbx),%r10 *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x0cf1 (+0x130): mov    $0x1,%ecx *)
  0x44; 0x39; 0xf1;                                    (* 0x0cf6 (+0x135): cmp    %r14d,%ecx *)
  0x73; 0x10;                                          (* 0x0cf9 (+0x138): jae    0x0d0b (+0x14a) *)
  0x8d; 0x44; 0x0d; 0x00;                              (* 0x0cfb (+0x13a): lea    0x0(%rbp,%rcx,1),%eax *)
  0x41; 0x8b; 0x04; 0x82;                              (* 0x0cff (+0x13e): mov    (%r10,%rax,4),%eax *)
  0x41; 0x89; 0x04; 0x89;                              (* 0x0d03 (+0x142): mov    %eax,(%r9,%rcx,4) *)
  0xff; 0xc1;                                          (* 0x0d07 (+0x146): inc    %ecx *)
  0xeb; 0xeb;                                          (* 0x0d09 (+0x148): jmp    0x0cf6 (+0x135) *)
  0x44; 0x89; 0xe0;                                    (* 0x0d0b (+0x14a): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x0d0e (+0x14d): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x0d12 (+0x151): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x0d16 (+0x155): add    (%rbx),%rax *)
  0x48; 0x8b; 0x50; 0x18;                              (* 0x0d19 (+0x158): mov    0x18(%rax),%rdx *)
  0x48; 0x89; 0xdf;                                    (* 0x0d1d (+0x15c): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x0d20 (+0x15f): mov    $0x0,%esi *)
  0x44; 0x89; 0xf1;                                    (* 0x0d25 (+0x164): mov    %r14d,%ecx *)
  0x4d; 0x89; 0xc8;                                    (* 0x0d28 (+0x167): mov    %r9,%r8 *)
  0xe8; 0x27; 0xf5; 0xff; 0xff;                        (* 0x0d2b (+0x16a): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x8b; 0x4c; 0x24; 0x08;                        (* 0x0d30 (+0x16f): mov    0x8(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x0d35 (+0x174): mov    %rcx,0x190(%rbx) *)
  0xe9; 0x6f; 0x01; 0x00; 0x00;                        (* 0x0d3c (+0x17b): jmp    0x0eb0 (+0x2ef) *)
  0x44; 0x89; 0xf1;                                    (* 0x0d41 (+0x180): mov    %r14d,%ecx *)
  0xff; 0xc9;                                          (* 0x0d44 (+0x183): dec    %ecx *)
  0x4c; 0x8b; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x0d46 (+0x185): mov    0x190(%rbx),%r8 *)
  0x4c; 0x89; 0x44; 0x24; 0x08;                        (* 0x0d4d (+0x18c): mov    %r8,0x8(%rsp) *)
  0x49; 0x8d; 0x04; 0x08;                              (* 0x0d52 (+0x191): lea    (%r8,%rcx,1),%rax *)
  0x48; 0x3b; 0x83; 0x98; 0x01; 0x00; 0x00;            (* 0x0d56 (+0x195): cmp    0x198(%rbx),%rax *)
  0x0f; 0x87; 0x46; 0x01; 0x00; 0x00;                  (* 0x0d5d (+0x19c): ja     0x0ea9 (+0x2e8) *)
  0x48; 0x89; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x0d63 (+0x1a2): mov    %rax,0x190(%rbx) *)
  0x4c; 0x8b; 0x8b; 0x88; 0x01; 0x00; 0x00;            (* 0x0d6a (+0x1a9): mov    0x188(%rbx),%r9 *)
  0x4f; 0x8d; 0x0c; 0x81;                              (* 0x0d71 (+0x1b0): lea    (%r9,%r8,4),%r9 *)
  0x4c; 0x8b; 0x53; 0x08;                              (* 0x0d75 (+0x1b4): mov    0x8(%rbx),%r10 *)
  0x31; 0xf6;                                          (* 0x0d79 (+0x1b8): xor    %esi,%esi *)
  0x8d; 0x44; 0x35; 0x01;                              (* 0x0d7b (+0x1ba): lea    0x1(%rbp,%rsi,1),%eax *)
  0x41; 0x8b; 0x04; 0x82;                              (* 0x0d7f (+0x1be): mov    (%r10,%rax,4),%eax *)
  0x41; 0x89; 0x04; 0xb1;                              (* 0x0d83 (+0x1c2): mov    %eax,(%r9,%rsi,4) *)
  0xff; 0xc6;                                          (* 0x0d87 (+0x1c6): inc    %esi *)
  0x39; 0xce;                                          (* 0x0d89 (+0x1c8): cmp    %ecx,%esi *)
  0x72; 0xee;                                          (* 0x0d8b (+0x1ca): jb     0x0d7b (+0x1ba) *)
  0x48; 0x89; 0xdf;                                    (* 0x0d8d (+0x1cc): mov    %rbx,%rdi *)
  0x89; 0xd6;                                          (* 0x0d90 (+0x1cf): mov    %edx,%esi *)
  0x4c; 0x89; 0xca;                                    (* 0x0d92 (+0x1d1): mov    %r9,%rdx *)
  0xe8; 0x17; 0xfc; 0xff; 0xff;                        (* 0x0d95 (+0x1d4): call   0x09b1 (tcalc_x86_ho_beta_reduce) *)
  0x48; 0x8b; 0x4c; 0x24; 0x08;                        (* 0x0d9a (+0x1d9): mov    0x8(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x0d9f (+0x1de): mov    %rcx,0x190(%rbx) *)
  0x48; 0x85; 0xc0;                                    (* 0x0da6 (+0x1e5): test   %rax,%rax *)
  0x0f; 0x88; 0x01; 0x01; 0x00; 0x00;                  (* 0x0da9 (+0x1e8): js     0x0eb0 (+0x2ef) *)
  0x44; 0x39; 0xe0;                                    (* 0x0daf (+0x1ee): cmp    %r12d,%eax *)
  0x0f; 0x84; 0xec; 0x00; 0x00; 0x00;                  (* 0x0db2 (+0x1f1): je     0x0ea4 (+0x2e3) *)
  0x41; 0x89; 0xc4;                                    (* 0x0db8 (+0x1f7): mov    %eax,%r12d *)
  0xe9; 0x26; 0xfe; 0xff; 0xff;                        (* 0x0dbb (+0x1fa): jmp    0x0be6 (+0x025) *)
  0x83; 0xbb; 0x64; 0x01; 0x00; 0x00; 0x00;            (* 0x0dc0 (+0x1ff): cmpl   $0x0,0x164(%rbx) *)
  0x0f; 0x84; 0xd7; 0x00; 0x00; 0x00;                  (* 0x0dc7 (+0x206): je     0x0ea4 (+0x2e3) *)
  0x41; 0x83; 0xfe; 0x01;                              (* 0x0dcd (+0x20c): cmp    $0x1,%r14d *)
  0x0f; 0x85; 0xcd; 0x00; 0x00; 0x00;                  (* 0x0dd1 (+0x210): jne    0x0ea4 (+0x2e3) *)
  0x4d; 0x8b; 0x7d; 0x18;                              (* 0x0dd7 (+0x216): mov    0x18(%r13),%r15 *)
  0x8b; 0x83; 0x6c; 0x01; 0x00; 0x00;                  (* 0x0ddb (+0x21a): mov    0x16c(%rbx),%eax *)
  0x41; 0x39; 0xc7;                                    (* 0x0de1 (+0x220): cmp    %eax,%r15d *)
  0x74; 0x0f;                                          (* 0x0de4 (+0x223): je     0x0df5 (+0x234) *)
  0x8b; 0x83; 0x70; 0x01; 0x00; 0x00;                  (* 0x0de6 (+0x225): mov    0x170(%rbx),%eax *)
  0x41; 0x39; 0xc7;                                    (* 0x0dec (+0x22b): cmp    %eax,%r15d *)
  0x0f; 0x85; 0xaf; 0x00; 0x00; 0x00;                  (* 0x0def (+0x22e): jne    0x0ea4 (+0x2e3) *)
  0x83; 0xbb; 0x68; 0x01; 0x00; 0x00; 0xff;            (* 0x0df5 (+0x234): cmpl   $0xffffffff,0x168(%rbx) *)
  0x0f; 0x84; 0xa2; 0x00; 0x00; 0x00;                  (* 0x0dfc (+0x23b): je     0x0ea4 (+0x2e3) *)
  0x41; 0x8b; 0x4d; 0x08;                              (* 0x0e02 (+0x241): mov    0x8(%r13),%ecx *)
  0x48; 0x8b; 0x53; 0x08;                              (* 0x0e06 (+0x245): mov    0x8(%rbx),%rdx *)
  0x8b; 0x34; 0x8a;                                    (* 0x0e0a (+0x249): mov    (%rdx,%rcx,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x0e0d (+0x24c): mov    %rbx,%rdi *)
  0x8b; 0x14; 0x24;                                    (* 0x0e10 (+0x24f): mov    (%rsp),%edx *)
  0xff; 0xc2;                                          (* 0x0e13 (+0x252): inc    %edx *)
  0xe8; 0xa9; 0xfd; 0xff; 0xff;                        (* 0x0e15 (+0x254): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x0e1a (+0x259): test   %rax,%rax *)
  0x0f; 0x88; 0x8d; 0x00; 0x00; 0x00;                  (* 0x0e1d (+0x25c): js     0x0eb0 (+0x2ef) *)
  0x48; 0x8d; 0x0c; 0x80;                              (* 0x0e23 (+0x262): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x0e27 (+0x266): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x0e2b (+0x26a): add    (%rbx),%rcx *)
  0x80; 0x39; 0x00;                                    (* 0x0e2e (+0x26d): cmpb   $0x0,(%rcx) *)
  0x75; 0x71;                                          (* 0x0e31 (+0x270): jne    0x0ea4 (+0x2e3) *)
  0x83; 0x79; 0x04; 0x02;                              (* 0x0e33 (+0x272): cmpl   $0x2,0x4(%rcx) *)
  0x75; 0x6b;                                          (* 0x0e37 (+0x276): jne    0x0ea4 (+0x2e3) *)
  0x8b; 0x93; 0x68; 0x01; 0x00; 0x00;                  (* 0x0e39 (+0x278): mov    0x168(%rbx),%edx *)
  0x48; 0x39; 0x51; 0x18;                              (* 0x0e3f (+0x27e): cmp    %rdx,0x18(%rcx) *)
  0x75; 0x5f;                                          (* 0x0e43 (+0x282): jne    0x0ea4 (+0x2e3) *)
  0x8b; 0x41; 0x08;                                    (* 0x0e45 (+0x284): mov    0x8(%rcx),%eax *)
  0x44; 0x3b; 0xbb; 0x70; 0x01; 0x00; 0x00;            (* 0x0e48 (+0x287): cmp    0x170(%rbx),%r15d *)
  0x75; 0x02;                                          (* 0x0e4f (+0x28e): jne    0x0e53 (+0x292) *)
  0xff; 0xc0;                                          (* 0x0e51 (+0x290): inc    %eax *)
  0x48; 0x8b; 0x53; 0x08;                              (* 0x0e53 (+0x292): mov    0x8(%rbx),%rdx *)
  0x44; 0x8b; 0x24; 0x82;                              (* 0x0e57 (+0x296): mov    (%rdx,%rax,4),%r12d *)
  0xe9; 0x86; 0xfd; 0xff; 0xff;                        (* 0x0e5b (+0x29a): jmp    0x0be6 (+0x025) *)
  0x49; 0x8b; 0x55; 0x18;                              (* 0x0e60 (+0x29f): mov    0x18(%r13),%rdx *)
  0x8b; 0x8b; 0xa0; 0x00; 0x00; 0x00;                  (* 0x0e64 (+0x2a3): mov    0xa0(%rbx),%ecx *)
  0x48; 0x39; 0xca;                                    (* 0x0e6a (+0x2a9): cmp    %rcx,%rdx *)
  0x73; 0x35;                                          (* 0x0e6d (+0x2ac): jae    0x0ea4 (+0x2e3) *)
  0x48; 0x8b; 0x4b; 0x10;                              (* 0x0e6f (+0x2ae): mov    0x10(%rbx),%rcx *)
  0x8b; 0x04; 0x91;                                    (* 0x0e73 (+0x2b2): mov    (%rcx,%rdx,4),%eax *)
  0x85; 0xc0;                                          (* 0x0e76 (+0x2b5): test   %eax,%eax *)
  0x74; 0x2a;                                          (* 0x0e78 (+0x2b7): je     0x0ea4 (+0x2e3) *)
  0x41; 0x89; 0xc4;                                    (* 0x0e7a (+0x2b9): mov    %eax,%r12d *)
  0xe9; 0x64; 0xfd; 0xff; 0xff;                        (* 0x0e7d (+0x2bc): jmp    0x0be6 (+0x025) *)
  0x49; 0x8b; 0x55; 0x18;                              (* 0x0e82 (+0x2c1): mov    0x18(%r13),%rdx *)
  0x8b; 0x8b; 0xa4; 0x00; 0x00; 0x00;                  (* 0x0e86 (+0x2c5): mov    0xa4(%rbx),%ecx *)
  0x48; 0x39; 0xca;                                    (* 0x0e8c (+0x2cb): cmp    %rcx,%rdx *)
  0x73; 0x13;                                          (* 0x0e8f (+0x2ce): jae    0x0ea4 (+0x2e3) *)
  0x48; 0x8b; 0x4b; 0x18;                              (* 0x0e91 (+0x2d0): mov    0x18(%rbx),%rcx *)
  0x8b; 0x04; 0x91;                                    (* 0x0e95 (+0x2d4): mov    (%rcx,%rdx,4),%eax *)
  0x85; 0xc0;                                          (* 0x0e98 (+0x2d7): test   %eax,%eax *)
  0x74; 0x08;                                          (* 0x0e9a (+0x2d9): je     0x0ea4 (+0x2e3) *)
  0x41; 0x89; 0xc4;                                    (* 0x0e9c (+0x2db): mov    %eax,%r12d *)
  0xe9; 0x42; 0xfd; 0xff; 0xff;                        (* 0x0e9f (+0x2de): jmp    0x0be6 (+0x025) *)
  0x44; 0x89; 0xe0;                                    (* 0x0ea4 (+0x2e3): mov    %r12d,%eax *)
  0xeb; 0x07;                                          (* 0x0ea7 (+0x2e6): jmp    0x0eb0 (+0x2ef) *)
  0x48; 0xc7; 0xc0; 0xf0; 0xff; 0xff; 0xff;            (* 0x0ea9 (+0x2e8): mov    $-16,%rax *)
  0x48; 0x83; 0xc4; 0x18;                              (* 0x0eb0 (+0x2ef): add    $0x18,%rsp *)
  0x41; 0x5f;                                          (* 0x0eb4 (+0x2f3): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x0eb6 (+0x2f5): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x0eb8 (+0x2f7): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x0eba (+0x2f9): pop    %r12 *)
  0x5d;                                                (* 0x0ebc (+0x2fb): pop    %rbp *)
  0x5b;                                                (* 0x0ebd (+0x2fc): pop    %rbx *)
  0xc3;                                                (* 0x0ebe (+0x2fd): ret *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x0ebf (+0x2fe): mov    $-7,%rax *)
  0xc3                                                 (* 0x0ec6 (+0x305): ret *)
];;

let TCALC_X86_HO_DEREF_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_deref_mc;;
let BYTES_LOADED_HO_DEREF = prove_ho_slice_loaded 0x0bc1 tcalc_x86_ho_deref_mc;;
let HO_DEREF_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x0bc1 tcalc_x86_ho_deref_mc;;

(* ========================================================================= *)
(* Slice 14: tcalc_x86_ho_same [0x0ec7 .. 0x122b) (868 bytes)                *)
(* ========================================================================= *)

let tcalc_x86_ho_same_mc =
  assert_elf_slice "tcalc_x86_ho_same_mc" tcalc_x86_core_object 0x0ec7
[
  0x31; 0xc9;                                          (* 0x0ec7 (+0x000): xor    %ecx,%ecx *)
  0x3b; 0x8f; 0xb8; 0x01; 0x00; 0x00;                  (* 0x0ec9 (+0x002): cmp    0x1b8(%rdi),%ecx *)
  0x0f; 0x87; 0x4e; 0x03; 0x00; 0x00;                  (* 0x0ecf (+0x008): ja     0x1223 (+0x35c) *)
  0x53;                                                (* 0x0ed5 (+0x00e): push   %rbx *)
  0x55;                                                (* 0x0ed6 (+0x00f): push   %rbp *)
  0x41; 0x54;                                          (* 0x0ed7 (+0x010): push   %r12 *)
  0x41; 0x55;                                          (* 0x0ed9 (+0x012): push   %r13 *)
  0x41; 0x56;                                          (* 0x0edb (+0x014): push   %r14 *)
  0x41; 0x57;                                          (* 0x0edd (+0x016): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                              (* 0x0edf (+0x018): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x0ee3 (+0x01c): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x0ee6 (+0x01f): mov    %esi,%r12d *)
  0x41; 0x89; 0xd5;                                    (* 0x0ee9 (+0x022): mov    %edx,%r13d *)
  0x89; 0x0c; 0x24;                                    (* 0x0eec (+0x025): mov    %ecx,(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x0eef (+0x028): mov    %rbx,%rdi *)
  0xe8; 0x5e; 0xf1; 0xff; 0xff;                        (* 0x0ef2 (+0x02b): call   0x0055 (.Lho_fuel_tick) *)
  0x48; 0x85; 0xc0;                                    (* 0x0ef7 (+0x030): test   %rax,%rax *)
  0x0f; 0x88; 0x14; 0x03; 0x00; 0x00;                  (* 0x0efa (+0x033): js     0x1214 (+0x34d) *)
  0x48; 0x89; 0xdf;                                    (* 0x0f00 (+0x039): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                                    (* 0x0f03 (+0x03c): mov    %r12d,%esi *)
  0x31; 0xd2;                                          (* 0x0f06 (+0x03f): xor    %edx,%edx *)
  0xe8; 0xb6; 0xfc; 0xff; 0xff;                        (* 0x0f08 (+0x041): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x0f0d (+0x046): test   %rax,%rax *)
  0x0f; 0x88; 0xfe; 0x02; 0x00; 0x00;                  (* 0x0f10 (+0x049): js     0x1214 (+0x34d) *)
  0x41; 0x89; 0xc4;                                    (* 0x0f16 (+0x04f): mov    %eax,%r12d *)
  0x48; 0x89; 0xdf;                                    (* 0x0f19 (+0x052): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x0f1c (+0x055): mov    %r13d,%esi *)
  0x31; 0xd2;                                          (* 0x0f1f (+0x058): xor    %edx,%edx *)
  0xe8; 0x9d; 0xfc; 0xff; 0xff;                        (* 0x0f21 (+0x05a): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x0f26 (+0x05f): test   %rax,%rax *)
  0x0f; 0x88; 0xe5; 0x02; 0x00; 0x00;                  (* 0x0f29 (+0x062): js     0x1214 (+0x34d) *)
  0x41; 0x89; 0xc5;                                    (* 0x0f2f (+0x068): mov    %eax,%r13d *)
  0x45; 0x39; 0xec;                                    (* 0x0f32 (+0x06b): cmp    %r13d,%r12d *)
  0x0f; 0x84; 0xc9; 0x02; 0x00; 0x00;                  (* 0x0f35 (+0x06e): je     0x1204 (+0x33d) *)
  0x44; 0x89; 0xe0;                                    (* 0x0f3b (+0x074): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x34; 0x80;                              (* 0x0f3e (+0x077): lea    (%rax,%rax,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                              (* 0x0f42 (+0x07b): shl    $0x3,%r14 *)
  0x4c; 0x03; 0x33;                                    (* 0x0f46 (+0x07f): add    (%rbx),%r14 *)
  0x44; 0x89; 0xe8;                                    (* 0x0f49 (+0x082): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                              (* 0x0f4c (+0x085): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                              (* 0x0f50 (+0x089): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x3b;                                    (* 0x0f54 (+0x08d): add    (%rbx),%r15 *)
  0x41; 0x0f; 0xb6; 0x06;                              (* 0x0f57 (+0x090): movzbl (%r14),%eax *)
  0x41; 0x0f; 0xb6; 0x17;                              (* 0x0f5b (+0x094): movzbl (%r15),%edx *)
  0x83; 0xf8; 0x08;                                    (* 0x0f5f (+0x098): cmp    $0x8,%eax *)
  0x0f; 0x85; 0xc3; 0x00; 0x00; 0x00;                  (* 0x0f62 (+0x09b): jne    0x102b (+0x164) *)
  0x83; 0xfa; 0x08;                                    (* 0x0f68 (+0x0a1): cmp    $0x8,%edx *)
  0x75; 0x26;                                          (* 0x0f6b (+0x0a4): jne    0x0f93 (+0x0cc) *)
  0x41; 0x8b; 0x4e; 0x08;                              (* 0x0f6d (+0x0a6): mov    0x8(%r14),%ecx *)
  0x41; 0x8b; 0x57; 0x08;                              (* 0x0f71 (+0x0aa): mov    0x8(%r15),%edx *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x0f75 (+0x0ae): mov    0x8(%rbx),%r8 *)
  0x41; 0x8b; 0x34; 0x88;                              (* 0x0f79 (+0x0b2): mov    (%r8,%rcx,4),%esi *)
  0x41; 0x8b; 0x14; 0x90;                              (* 0x0f7d (+0x0b6): mov    (%r8,%rdx,4),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x0f81 (+0x0ba): mov    %rbx,%rdi *)
  0x8b; 0x0c; 0x24;                                    (* 0x0f84 (+0x0bd): mov    (%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x0f87 (+0x0c0): inc    %ecx *)
  0xe8; 0x3b; 0xff; 0xff; 0xff;                        (* 0x0f89 (+0x0c2): call   0x0ec9 (.Lho_same_rec) *)
  0xe9; 0x81; 0x02; 0x00; 0x00;                        (* 0x0f8e (+0x0c7): jmp    0x1214 (+0x34d) *)
  0x83; 0xbb; 0x60; 0x01; 0x00; 0x00; 0x00;            (* 0x0f93 (+0x0cc): cmpl   $0x0,0x160(%rbx) *)
  0x0f; 0x84; 0x6d; 0x02; 0x00; 0x00;                  (* 0x0f9a (+0x0d3): je     0x120d (+0x346) *)
  0x48; 0x89; 0xdf;                                    (* 0x0fa0 (+0x0d9): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x0fa3 (+0x0dc): mov    %r13d,%esi *)
  0xba; 0x01; 0x00; 0x00; 0x00;                        (* 0x0fa6 (+0x0df): mov    $0x1,%edx *)
  0x31; 0xc9;                                          (* 0x0fab (+0x0e4): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x0fad (+0x0e6): xor    %r8d,%r8d *)
  0xe8; 0xec; 0xf5; 0xff; 0xff;                        (* 0x0fb0 (+0x0e9): call   0x05a1 (.Lho_shift_bvar_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x0fb5 (+0x0ee): test   %rax,%rax *)
  0x0f; 0x88; 0x56; 0x02; 0x00; 0x00;                  (* 0x0fb8 (+0x0f1): js     0x1214 (+0x34d) *)
  0x89; 0xc5;                                          (* 0x0fbe (+0x0f7): mov    %eax,%ebp *)
  0x48; 0x89; 0xdf;                                    (* 0x0fc0 (+0x0f9): mov    %rbx,%rdi *)
  0xbe; 0x07; 0x00; 0x00; 0x00;                        (* 0x0fc3 (+0x0fc): mov    $0x7,%esi *)
  0x31; 0xd2;                                          (* 0x0fc8 (+0x101): xor    %edx,%edx *)
  0x31; 0xc9;                                          (* 0x0fca (+0x103): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x0fcc (+0x105): xor    %r8d,%r8d *)
  0xe8; 0x83; 0xf2; 0xff; 0xff;                        (* 0x0fcf (+0x108): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x85; 0xc0;                                    (* 0x0fd4 (+0x10d): test   %rax,%rax *)
  0x0f; 0x88; 0x37; 0x02; 0x00; 0x00;                  (* 0x0fd7 (+0x110): js     0x1214 (+0x34d) *)
  0x89; 0x44; 0x24; 0x04;                              (* 0x0fdd (+0x116): mov    %eax,0x4(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x0fe1 (+0x11a): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x0fe4 (+0x11d): mov    %ebp,%esi *)
  0x48; 0x8d; 0x54; 0x24; 0x04;                        (* 0x0fe6 (+0x11f): lea    0x4(%rsp),%rdx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x0feb (+0x124): mov    $0x1,%ecx *)
  0xe8; 0xbc; 0xf9; 0xff; 0xff;                        (* 0x0ff0 (+0x129): call   0x09b1 (tcalc_x86_ho_beta_reduce) *)
  0x48; 0x85; 0xc0;                                    (* 0x0ff5 (+0x12e): test   %rax,%rax *)
  0x0f; 0x88; 0x16; 0x02; 0x00; 0x00;                  (* 0x0ff8 (+0x131): js     0x1214 (+0x34d) *)
  0x89; 0xc2;                                          (* 0x0ffe (+0x137): mov    %eax,%edx *)
  0x44; 0x89; 0xe0;                                    (* 0x1000 (+0x139): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x1003 (+0x13c): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x1007 (+0x140): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x100b (+0x144): add    (%rbx),%rax *)
  0x8b; 0x48; 0x08;                                    (* 0x100e (+0x147): mov    0x8(%rax),%ecx *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x1011 (+0x14a): mov    0x8(%rbx),%r8 *)
  0x41; 0x8b; 0x34; 0x88;                              (* 0x1015 (+0x14e): mov    (%r8,%rcx,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x1019 (+0x152): mov    %rbx,%rdi *)
  0x8b; 0x0c; 0x24;                                    (* 0x101c (+0x155): mov    (%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x101f (+0x158): inc    %ecx *)
  0xe8; 0xa3; 0xfe; 0xff; 0xff;                        (* 0x1021 (+0x15a): call   0x0ec9 (.Lho_same_rec) *)
  0xe9; 0xe9; 0x01; 0x00; 0x00;                        (* 0x1026 (+0x15f): jmp    0x1214 (+0x34d) *)
  0x83; 0xfa; 0x08;                                    (* 0x102b (+0x164): cmp    $0x8,%edx *)
  0x75; 0x23;                                          (* 0x102e (+0x167): jne    0x1053 (+0x18c) *)
  0x83; 0xbb; 0x60; 0x01; 0x00; 0x00; 0x00;            (* 0x1030 (+0x169): cmpl   $0x0,0x160(%rbx) *)
  0x0f; 0x84; 0xd0; 0x01; 0x00; 0x00;                  (* 0x1037 (+0x170): je     0x120d (+0x346) *)
  0x48; 0x89; 0xdf;                                    (* 0x103d (+0x176): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x1040 (+0x179): mov    %r13d,%esi *)
  0x44; 0x89; 0xe2;                                    (* 0x1043 (+0x17c): mov    %r12d,%edx *)
  0x8b; 0x0c; 0x24;                                    (* 0x1046 (+0x17f): mov    (%rsp),%ecx *)
  0xe8; 0x7b; 0xfe; 0xff; 0xff;                        (* 0x1049 (+0x182): call   0x0ec9 (.Lho_same_rec) *)
  0xe9; 0xc1; 0x01; 0x00; 0x00;                        (* 0x104e (+0x187): jmp    0x1214 (+0x34d) *)
  0x83; 0xbb; 0x64; 0x01; 0x00; 0x00; 0x00;            (* 0x1053 (+0x18c): cmpl   $0x0,0x164(%rbx) *)
  0x0f; 0x84; 0x3c; 0x01; 0x00; 0x00;                  (* 0x105a (+0x193): je     0x119c (+0x2d5) *)
  0x8b; 0x8b; 0x68; 0x01; 0x00; 0x00;                  (* 0x1060 (+0x199): mov    0x168(%rbx),%ecx *)
  0x83; 0xf9; 0xff;                                    (* 0x1066 (+0x19f): cmp    $0xffffffff,%ecx *)
  0x0f; 0x84; 0x2d; 0x01; 0x00; 0x00;                  (* 0x1069 (+0x1a2): je     0x119c (+0x2d5) *)
  0x83; 0xbb; 0x6c; 0x01; 0x00; 0x00; 0xff;            (* 0x106f (+0x1a8): cmpl   $0xffffffff,0x16c(%rbx) *)
  0x0f; 0x84; 0x20; 0x01; 0x00; 0x00;                  (* 0x1076 (+0x1af): je     0x119c (+0x2d5) *)
  0x83; 0xbb; 0x70; 0x01; 0x00; 0x00; 0xff;            (* 0x107c (+0x1b5): cmpl   $0xffffffff,0x170(%rbx) *)
  0x0f; 0x84; 0x13; 0x01; 0x00; 0x00;                  (* 0x1083 (+0x1bc): je     0x119c (+0x2d5) *)
  0x83; 0xf8; 0x00;                                    (* 0x1089 (+0x1c2): cmp    $0x0,%eax *)
  0x0f; 0x85; 0xe5; 0x00; 0x00; 0x00;                  (* 0x108c (+0x1c5): jne    0x1177 (+0x2b0) *)
  0x41; 0x83; 0x7e; 0x04; 0x02;                        (* 0x1092 (+0x1cb): cmpl   $0x2,0x4(%r14) *)
  0x0f; 0x85; 0xda; 0x00; 0x00; 0x00;                  (* 0x1097 (+0x1d0): jne    0x1177 (+0x2b0) *)
  0x49; 0x39; 0x4e; 0x18;                              (* 0x109d (+0x1d6): cmp    %rcx,0x18(%r14) *)
  0x0f; 0x85; 0xd0; 0x00; 0x00; 0x00;                  (* 0x10a1 (+0x1da): jne    0x1177 (+0x2b0) *)
  0x83; 0xfa; 0x00;                                    (* 0x10a7 (+0x1e0): cmp    $0x0,%edx *)
  0x75; 0x11;                                          (* 0x10aa (+0x1e3): jne    0x10bd (+0x1f6) *)
  0x41; 0x83; 0x7f; 0x04; 0x02;                        (* 0x10ac (+0x1e5): cmpl   $0x2,0x4(%r15) *)
  0x75; 0x0a;                                          (* 0x10b1 (+0x1ea): jne    0x10bd (+0x1f6) *)
  0x49; 0x39; 0x4f; 0x18;                              (* 0x10b3 (+0x1ec): cmp    %rcx,0x18(%r15) *)
  0x0f; 0x84; 0xdf; 0x00; 0x00; 0x00;                  (* 0x10b7 (+0x1f0): je     0x119c (+0x2d5) *)
  0x44; 0x89; 0x6c; 0x24; 0x04;                        (* 0x10bd (+0x1f6): mov    %r13d,0x4(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x10c2 (+0x1fb): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x10c5 (+0x1fe): mov    $0x0,%esi *)
  0x8b; 0x93; 0x6c; 0x01; 0x00; 0x00;                  (* 0x10ca (+0x203): mov    0x16c(%rbx),%edx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x10d0 (+0x209): mov    $0x1,%ecx *)
  0x4c; 0x8d; 0x44; 0x24; 0x04;                        (* 0x10d5 (+0x20e): lea    0x4(%rsp),%r8 *)
  0xe8; 0x78; 0xf1; 0xff; 0xff;                        (* 0x10da (+0x213): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x85; 0xc0;                                    (* 0x10df (+0x218): test   %rax,%rax *)
  0x0f; 0x88; 0x2c; 0x01; 0x00; 0x00;                  (* 0x10e2 (+0x21b): js     0x1214 (+0x34d) *)
  0x89; 0xc5;                                          (* 0x10e8 (+0x221): mov    %eax,%ebp *)
  0x44; 0x89; 0xe0;                                    (* 0x10ea (+0x223): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x10ed (+0x226): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x10f1 (+0x22a): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x10f5 (+0x22e): add    (%rbx),%rax *)
  0x8b; 0x48; 0x08;                                    (* 0x10f8 (+0x231): mov    0x8(%rax),%ecx *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x10fb (+0x234): mov    0x8(%rbx),%r8 *)
  0x41; 0x8b; 0x34; 0x88;                              (* 0x10ff (+0x238): mov    (%r8,%rcx,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x1103 (+0x23c): mov    %rbx,%rdi *)
  0x89; 0xea;                                          (* 0x1106 (+0x23f): mov    %ebp,%edx *)
  0x8b; 0x0c; 0x24;                                    (* 0x1108 (+0x241): mov    (%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x110b (+0x244): inc    %ecx *)
  0xe8; 0xb7; 0xfd; 0xff; 0xff;                        (* 0x110d (+0x246): call   0x0ec9 (.Lho_same_rec) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x1112 (+0x24b): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xf8; 0x00; 0x00; 0x00;                  (* 0x1116 (+0x24f): jne    0x1214 (+0x34d) *)
  0x44; 0x89; 0x6c; 0x24; 0x04;                        (* 0x111c (+0x255): mov    %r13d,0x4(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x1121 (+0x25a): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x1124 (+0x25d): mov    $0x0,%esi *)
  0x8b; 0x93; 0x70; 0x01; 0x00; 0x00;                  (* 0x1129 (+0x262): mov    0x170(%rbx),%edx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x112f (+0x268): mov    $0x1,%ecx *)
  0x4c; 0x8d; 0x44; 0x24; 0x04;                        (* 0x1134 (+0x26d): lea    0x4(%rsp),%r8 *)
  0xe8; 0x19; 0xf1; 0xff; 0xff;                        (* 0x1139 (+0x272): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x85; 0xc0;                                    (* 0x113e (+0x277): test   %rax,%rax *)
  0x0f; 0x88; 0xcd; 0x00; 0x00; 0x00;                  (* 0x1141 (+0x27a): js     0x1214 (+0x34d) *)
  0x89; 0xc5;                                          (* 0x1147 (+0x280): mov    %eax,%ebp *)
  0x44; 0x89; 0xe0;                                    (* 0x1149 (+0x282): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x114c (+0x285): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x1150 (+0x289): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x1154 (+0x28d): add    (%rbx),%rax *)
  0x8b; 0x48; 0x08;                                    (* 0x1157 (+0x290): mov    0x8(%rax),%ecx *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x115a (+0x293): mov    0x8(%rbx),%r8 *)
  0x41; 0x8b; 0x74; 0x88; 0x04;                        (* 0x115e (+0x297): mov    0x4(%r8,%rcx,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x1163 (+0x29c): mov    %rbx,%rdi *)
  0x89; 0xea;                                          (* 0x1166 (+0x29f): mov    %ebp,%edx *)
  0x8b; 0x0c; 0x24;                                    (* 0x1168 (+0x2a1): mov    (%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x116b (+0x2a4): inc    %ecx *)
  0xe8; 0x57; 0xfd; 0xff; 0xff;                        (* 0x116d (+0x2a6): call   0x0ec9 (.Lho_same_rec) *)
  0xe9; 0x9d; 0x00; 0x00; 0x00;                        (* 0x1172 (+0x2ab): jmp    0x1214 (+0x34d) *)
  0x83; 0xfa; 0x00;                                    (* 0x1177 (+0x2b0): cmp    $0x0,%edx *)
  0x75; 0x20;                                          (* 0x117a (+0x2b3): jne    0x119c (+0x2d5) *)
  0x41; 0x83; 0x7f; 0x04; 0x02;                        (* 0x117c (+0x2b5): cmpl   $0x2,0x4(%r15) *)
  0x75; 0x19;                                          (* 0x1181 (+0x2ba): jne    0x119c (+0x2d5) *)
  0x49; 0x39; 0x4f; 0x18;                              (* 0x1183 (+0x2bc): cmp    %rcx,0x18(%r15) *)
  0x75; 0x13;                                          (* 0x1187 (+0x2c0): jne    0x119c (+0x2d5) *)
  0x48; 0x89; 0xdf;                                    (* 0x1189 (+0x2c2): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x118c (+0x2c5): mov    %r13d,%esi *)
  0x44; 0x89; 0xe2;                                    (* 0x118f (+0x2c8): mov    %r12d,%edx *)
  0x8b; 0x0c; 0x24;                                    (* 0x1192 (+0x2cb): mov    (%rsp),%ecx *)
  0xe8; 0x2f; 0xfd; 0xff; 0xff;                        (* 0x1195 (+0x2ce): call   0x0ec9 (.Lho_same_rec) *)
  0xeb; 0x78;                                          (* 0x119a (+0x2d3): jmp    0x1214 (+0x34d) *)
  0x83; 0xf8; 0x00;                                    (* 0x119c (+0x2d5): cmp    $0x0,%eax *)
  0x75; 0x6c;                                          (* 0x119f (+0x2d8): jne    0x120d (+0x346) *)
  0x83; 0xfa; 0x00;                                    (* 0x11a1 (+0x2da): cmp    $0x0,%edx *)
  0x75; 0x67;                                          (* 0x11a4 (+0x2dd): jne    0x120d (+0x346) *)
  0x49; 0x8b; 0x4e; 0x18;                              (* 0x11a6 (+0x2df): mov    0x18(%r14),%rcx *)
  0x49; 0x3b; 0x4f; 0x18;                              (* 0x11aa (+0x2e3): cmp    0x18(%r15),%rcx *)
  0x75; 0x5d;                                          (* 0x11ae (+0x2e7): jne    0x120d (+0x346) *)
  0x41; 0x8b; 0x6e; 0x04;                              (* 0x11b0 (+0x2e9): mov    0x4(%r14),%ebp *)
  0x41; 0x3b; 0x6f; 0x04;                              (* 0x11b4 (+0x2ed): cmp    0x4(%r15),%ebp *)
  0x75; 0x53;                                          (* 0x11b8 (+0x2f1): jne    0x120d (+0x346) *)
  0x41; 0x8b; 0x46; 0x08;                              (* 0x11ba (+0x2f3): mov    0x8(%r14),%eax *)
  0x89; 0x44; 0x24; 0x04;                              (* 0x11be (+0x2f7): mov    %eax,0x4(%rsp) *)
  0x41; 0x8b; 0x47; 0x08;                              (* 0x11c2 (+0x2fb): mov    0x8(%r15),%eax *)
  0x89; 0x44; 0x24; 0x08;                              (* 0x11c6 (+0x2ff): mov    %eax,0x8(%rsp) *)
  0x45; 0x31; 0xf6;                                    (* 0x11ca (+0x303): xor    %r14d,%r14d *)
  0x41; 0x39; 0xee;                                    (* 0x11cd (+0x306): cmp    %ebp,%r14d *)
  0x73; 0x32;                                          (* 0x11d0 (+0x309): jae    0x1204 (+0x33d) *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x11d2 (+0x30b): mov    0x8(%rbx),%r8 *)
  0x8b; 0x44; 0x24; 0x04;                              (* 0x11d6 (+0x30f): mov    0x4(%rsp),%eax *)
  0x44; 0x01; 0xf0;                                    (* 0x11da (+0x313): add    %r14d,%eax *)
  0x41; 0x8b; 0x34; 0x80;                              (* 0x11dd (+0x316): mov    (%r8,%rax,4),%esi *)
  0x8b; 0x44; 0x24; 0x08;                              (* 0x11e1 (+0x31a): mov    0x8(%rsp),%eax *)
  0x44; 0x01; 0xf0;                                    (* 0x11e5 (+0x31e): add    %r14d,%eax *)
  0x41; 0x8b; 0x14; 0x80;                              (* 0x11e8 (+0x321): mov    (%r8,%rax,4),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x11ec (+0x325): mov    %rbx,%rdi *)
  0x8b; 0x0c; 0x24;                                    (* 0x11ef (+0x328): mov    (%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x11f2 (+0x32b): inc    %ecx *)
  0xe8; 0xd0; 0xfc; 0xff; 0xff;                        (* 0x11f4 (+0x32d): call   0x0ec9 (.Lho_same_rec) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x11f9 (+0x332): cmp    $0x1,%rax *)
  0x75; 0x15;                                          (* 0x11fd (+0x336): jne    0x1214 (+0x34d) *)
  0x41; 0xff; 0xc6;                                    (* 0x11ff (+0x338): inc    %r14d *)
  0xeb; 0xc9;                                          (* 0x1202 (+0x33b): jmp    0x11cd (+0x306) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;            (* 0x1204 (+0x33d): mov    $0x1,%rax *)
  0xeb; 0x07;                                          (* 0x120b (+0x344): jmp    0x1214 (+0x34d) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00;            (* 0x120d (+0x346): mov    $0x0,%rax *)
  0x48; 0x83; 0xc4; 0x18;                              (* 0x1214 (+0x34d): add    $0x18,%rsp *)
  0x41; 0x5f;                                          (* 0x1218 (+0x351): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x121a (+0x353): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x121c (+0x355): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x121e (+0x357): pop    %r12 *)
  0x5d;                                                (* 0x1220 (+0x359): pop    %rbp *)
  0x5b;                                                (* 0x1221 (+0x35a): pop    %rbx *)
  0xc3;                                                (* 0x1222 (+0x35b): ret *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x1223 (+0x35c): mov    $-7,%rax *)
  0xc3                                                 (* 0x122a (+0x363): ret *)
];;

let TCALC_X86_HO_SAME_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_same_mc;;
let BYTES_LOADED_HO_SAME = prove_ho_slice_loaded 0x0ec7 tcalc_x86_ho_same_mc;;
let HO_SAME_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x0ec7 tcalc_x86_ho_same_mc;;

(* ========================================================================= *)
(* Compositional callee contracts for .Lho_deref_rec and .Lho_same_rec       *)
(* ========================================================================= *)

let ho_deref_contract = new_definition
 `ho_deref_contract (pc:num) (ho:int64) (st_sz:num)
                    (deref_f:A->int32->int32->int64#A)
                    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A t:int32 depth:int32 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x0bc3) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read ESI s = t /\ read EDX s = depth /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (deref_f st t depth) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (deref_f st t depth)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_same_contract = new_definition
 `ho_same_contract (pc:num) (ho:int64) (st_sz:num)
                   (same_f:A->int32->int32->int32->int64#A)
                   (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 depth:int32 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x0ec9) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\ read ECX s = depth /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (same_f st a b depth) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (same_f st a b depth)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

(* ========================================================================= *)
(* Machine-code proofs for tcalc_x86_ho_deref (Slice 13)                     *)
(* ========================================================================= *)

let TCALC_X86_HO_DEREF_ENTRY = prove
 (`!pc ho t stackpointer returnaddress.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0bc1)) tcalc_x86_ho_deref_mc /\
            read RIP s = word (pc + 0x0bc1) /\
            read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = t)
       (\s. read RIP s = word (pc + 0x0bc3) /\
            read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = t /\ read RDX s = word 0)
       (MAYCHANGE [RIP; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
  EXPAND_TAC "pc_dr" THEN WORD_PC_TAC);;

let TCALC_X86_HO_DEREF_DEPTH = prove
 (`!pc ho t depth depth_lim stackpointer returnaddress.
     val depth_lim < val depth
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0bc1)) tcalc_x86_ho_deref_mc /\
                read RIP s = word (pc + 0x0bc3) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = t /\ read EDX s = depth /\
                read (memory :> bytes32 (word_add ho (word 440))) s = depth_lim)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 0xfffffffffffffff9)
           (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x002)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (1--2) THEN
  RESOLVE_RIP_TAC[CMP32_CF_EQ; JA_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (3--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_DEREF_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0bc1)) tcalc_x86_ho_deref_mc /\
            read RIP s = word (pc + 0x0eb0) /\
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
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x2ef)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Pure variable / local deref chain specification *)
let ho_deref_var_chain = new_recursive_definition num_RECURSION
 `(ho_deref_var_chain 0 (nk:int32->byte) (nv:int32->int64)
                      (capbind:int32) (capenv:int32)
                      (bind_fn:int32->int32) (env_fn:int32->int32) (t:int32) = t) /\
  (ho_deref_var_chain (SUC n) nk nv capbind capenv bind_fn env_fn t =
     if nk t = word 3 /\ val (nv t) < val capbind /\ ~(bind_fn (word_zx (nv t)) = word 0) then
       ho_deref_var_chain n nk nv capbind capenv bind_fn env_fn (bind_fn (word_zx (nv t)))
     else if nk t = word 4 /\ val (nv t) < val capenv /\ ~(env_fn (word_zx (nv t)) = word 0) then
       ho_deref_var_chain n nk nv capbind capenv bind_fn env_fn (env_fn (word_zx (nv t)))
     else t)`;;

let ho_deref_var_stopped = new_definition
 `ho_deref_var_stopped (nk:int32->byte) (nv:int32->int64)
                       (capbind:int32) (capenv:int32)
                       (bind_fn:int32->int32) (env_fn:int32->int32) (t:int32) <=>
    ~(nk t = word 0) /\
    (nk t = word 3 ==> val capbind <= val (nv t) \/ bind_fn (word_zx (nv t)) = word 0) /\
    (nk t = word 4 ==> val capenv <= val (nv t) \/ env_fn (word_zx (nv t)) = word 0)`;;

(* Full inductive verification of the .Lhd_loop var/local dereferencing chain *)
let TCALC_X86_HO_DEREF_VAR_CHAIN = prove
 (`!(n:num) (pc:num) (ho:int64) (nodes:int64) (bind_p:int64) (env_p:int64)
    (capbind:int32) (capenv:int32)
    (nk:int32->byte) (nv:int32->int64) (bind_fn:int32->int32) (env_fn:int32->int32)
    (t:int32) (stackpointer:int64) (returnaddress:int64) (rbx0:int64) (rbp0:int64)
    (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     ho_deref_var_stopped nk nv capbind capenv bind_fn env_fn
       (ho_deref_var_chain n nk nv capbind capenv bind_fn env_fn t)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0bc1)) tcalc_x86_ho_deref_mc /\
                read RIP s = word (pc + 0x0be6) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = ho /\ read R12 s = word_zx t /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 ho) s = nodes /\
                read (memory :> bytes64 (word_add ho (word 16))) s = bind_p /\
                read (memory :> bytes64 (word_add ho (word 24))) s = env_p /\
                read (memory :> bytes32 (word_add ho (word 160))) s = capbind /\
                read (memory :> bytes32 (word_add ho (word 164))) s = capenv /\
                (!u:int32. read (memory :> bytes8 (word_add nodes (word (40 * val u)))) s = nk u /\
                           read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s = nv u) /\
                ho_bind_mem bind_p capbind bind_fn s /\
                ho_env_mem env_p capenv env_fn s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word_zx (ho_deref_var_chain n nk nv capbind capenv bind_fn env_fn t) /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ho_deref_var_chain; ho_deref_var_stopped; SOME_FLAGS] THEN STRIP_TAC THENL [
    (* Base case: t is already stopped (unbound VAR/LOCAL or non-APP/VAR/LOCAL leaf) *)
    ASM_CASES_TAC `(nk:int32->byte) t = word 3` THENL [
      ASM_CASES_TAC `val (capbind:int32) <= val ((nv:int32->int64) t)` THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `nk:int32->byte`)) (concl th) && can (find_term ((=) `s0:x86state`)) (concl th) then STRIP_ASSUME_TAC (SPEC `t:int32` th) else fail()) THEN
        ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x025)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (5--7) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (8--11) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (12--21) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
        SUBGOAL_THEN `val ((nv:int32->int64) t) < val (capbind:int32) /\
                      val (word_zx (nv t):int32) = val (nv t) /\
                      bind_fn (word_zx (nv t)) = word 0` STRIP_ASSUME_TAC THENL
        [SUBGOAL_THEN `val ((nv:int32->int64) t) < val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         REPEAT CONJ_TAC THENL [
           ASM_REWRITE_TAC[];
           REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
           MP_TAC (ISPEC `capbind:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC;
           ASM_MESON_TAC[NOT_LE]
         ]; ALL_TAC] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `nk:int32->byte`)) (concl th) && can (find_term ((=) `s0:x86state`)) (concl th) then STRIP_ASSUME_TAC (SPEC `t:int32` th) else fail()) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ho_bind_mem`)) (concl th) then
            ASSUME_TAC (REWRITE_RULE[ASSUME `val (word_zx ((nv:int32->int64) t):int32) = val (nv t)`]
                          (MP (SPEC `word_zx ((nv:int32->int64) t):int32` (REWRITE_RULE[ho_bind_mem] th))
                              (REWRITE_RULE[GSYM (ASSUME `val (word_zx ((nv:int32->int64) t):int32) = val (nv t)`)] (ASSUME `val ((nv:int32->int64) t) < val (capbind:int32)`))))
          else fail()) THEN
        ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x025)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (5--7) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (8--11) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (12--15) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (16--25) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]
      ];
      ASM_CASES_TAC `(nk:int32->byte) t = word 4` THENL [
        ASM_CASES_TAC `val (capenv:int32) <= val ((nv:int32->int64) t)` THENL [
          ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `nk:int32->byte`)) (concl th) && can (find_term ((=) `s0:x86state`)) (concl th) then STRIP_ASSUME_TAC (SPEC `t:int32` th) else fail()) THEN
        ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x025)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (1--4) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (5--7) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (8--9) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (10--13) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (14--23) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
          SUBGOAL_THEN `val ((nv:int32->int64) t) < val (capenv:int32) /\
                        val (word_zx (nv t):int32) = val (nv t) /\
                        env_fn (word_zx (nv t)) = word 0` STRIP_ASSUME_TAC THENL
          [SUBGOAL_THEN `val ((nv:int32->int64) t) < val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
           REPEAT CONJ_TAC THENL [
             ASM_REWRITE_TAC[];
             REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
             MP_TAC (ISPEC `capenv:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC;
             ASM_MESON_TAC[NOT_LE]
           ]; ALL_TAC] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `nk:int32->byte`)) (concl th) && can (find_term ((=) `s0:x86state`)) (concl th) then STRIP_ASSUME_TAC (SPEC `t:int32` th) else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ho_env_mem`)) (concl th) then
              ASSUME_TAC (REWRITE_RULE[ASSUME `val (word_zx ((nv:int32->int64) t):int32) = val (nv t)`]
                            (MP (SPEC `word_zx ((nv:int32->int64) t):int32` (REWRITE_RULE[ho_env_mem] th))
                                (REWRITE_RULE[GSYM (ASSUME `val (word_zx ((nv:int32->int64) t):int32) = val (nv t)`)] (ASSUME `val ((nv:int32->int64) t) < val (capenv:int32)`))))
            else fail()) THEN
          ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x025)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (1--4) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (5--7) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (8--9) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (10--13) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (14--17) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (18--27) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]
        ];
        (* Non-VAR, non-LOCAL, non-APP leaf: return t immediately *)
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `nk:int32->byte`)) (concl th) && can (find_term ((=) `s0:x86state`)) (concl th) then STRIP_ASSUME_TAC (SPEC `t:int32` th) else fail()) THEN
        ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x025)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (5--7) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (8--9) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (10--11) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (12--21) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]
      ]
    ];
    (* Inductive step: follow bound VAR or bound LOCAL, or delegate to n=0 stopped case *)
    ASM_CASES_TAC `(nk:int32->byte) t = word 3 /\ val ((nv:int32->int64) t) < val (capbind:int32) /\
                   ~((bind_fn:int32->int32) (word_zx (nv t):int32) = word 0)` THENL [
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `t1:int32 = (bind_fn:int32->int32) (word_zx ((nv:int32->int64) t):int32)` THEN
      SUBGOAL_THEN `val (word_zx ((nv:int32->int64) t):int32) = val (nv t)` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
       MP_TAC (ISPEC `capbind:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0be6`
       `\s. bytes_loaded s (word (pc + 0x0bc1)) tcalc_x86_ho_deref_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RBX s = ho /\ read R12 s = word_zx t1 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 ho) s = nodes /\
            read (memory :> bytes64 (word_add ho (word 16))) s = bind_p /\
            read (memory :> bytes64 (word_add ho (word 24))) s = env_p /\
            read (memory :> bytes32 (word_add ho (word 160))) s = capbind /\
            read (memory :> bytes32 (word_add ho (word 164))) s = capenv /\
            (!u:int32. read (memory :> bytes8 (word_add nodes (word (40 * val u)))) s = nk u /\
                       read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s = nv u) /\
            ho_bind_mem bind_p capbind bind_fn s /\
            ho_env_mem env_p capenv env_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `nk:int32->byte`)) (concl th) && can (find_term ((=) `s0:x86state`)) (concl th) then STRIP_ASSUME_TAC (SPEC `t:int32` th) else fail()) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ho_bind_mem`)) (concl th) then
            ASSUME_TAC (REWRITE_RULE[ASSUME `val (word_zx ((nv:int32->int64) t):int32) = val (nv t)`]
                          (MP (SPEC `word_zx ((nv:int32->int64) t):int32` (REWRITE_RULE[ho_bind_mem] th))
                              (REWRITE_RULE[GSYM (ASSUME `val (word_zx ((nv:int32->int64) t):int32) = val (nv t)`)]
                                (CONJUNCT1 (CONJUNCT2 (ASSUME `(nk:int32->byte) t = word 3 /\ val ((nv:int32->int64) t) < val (capbind:int32) /\ ~((bind_fn:int32->int32) (word_zx (nv t):int32) = word 0)`))))))
          else fail()) THEN
        ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x025)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (5--7) THEN
        RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (8--11) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (12--15) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (16--17) THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_ADD_NORM]) THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ADD_ADD_NORM] THEN
        EXPAND_TAC "pc_dr" THEN WORD_PC_TAC;
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `ho:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
           `capbind:int32`; `capenv:int32`; `nk:int32->byte`; `nv:int32->int64`;
           `bind_fn:int32->int32`; `env_fn:int32->int32`; `t1:int32`;
           `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `(nk:int32->byte) t = word 3 /\ val ((nv:int32->int64) t) < val (capbind:int32) /\ ~(t1:int32 = word 0)`]) THEN
        ASM_REWRITE_TAC[ho_deref_var_stopped; SOME_FLAGS] THEN IH_ENSURES_TAC
      ];
      ASM_CASES_TAC `(nk:int32->byte) t = word 4 /\ val ((nv:int32->int64) t) < val (capenv:int32) /\
                     ~((env_fn:int32->int32) (word_zx (nv t):int32) = word 0)` THENL [
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `t1:int32 = (env_fn:int32->int32) (word_zx ((nv:int32->int64) t):int32)` THEN
        SUBGOAL_THEN `val (word_zx ((nv:int32->int64) t):int32) = val (nv t) /\ ~((nk:int32->byte) t = word 3)` STRIP_ASSUME_TAC THENL
        [CONJ_TAC THENL [
           REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
           MP_TAC (ISPEC `capenv:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC;
           ASM_REWRITE_TAC[prove (`~(word 4:byte = word 3)`, CONV_TAC WORD_BLAST)]
         ]; ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x0be6`
         `\s. bytes_loaded s (word (pc + 0x0bc1)) tcalc_x86_ho_deref_mc /\
              read RSP s = word_sub stackpointer (word 72) /\
              read RBX s = ho /\ read R12 s = word_zx t1 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 ho) s = nodes /\
              read (memory :> bytes64 (word_add ho (word 16))) s = bind_p /\
              read (memory :> bytes64 (word_add ho (word 24))) s = env_p /\
              read (memory :> bytes32 (word_add ho (word 160))) s = capbind /\
              read (memory :> bytes32 (word_add ho (word 164))) s = capenv /\
              (!u:int32. read (memory :> bytes8 (word_add nodes (word (40 * val u)))) s = nk u /\
                         read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s = nv u) /\
              ho_bind_mem bind_p capbind bind_fn s /\
              ho_env_mem env_p capenv env_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `nk:int32->byte`)) (concl th) && can (find_term ((=) `s0:x86state`)) (concl th) then STRIP_ASSUME_TAC (SPEC `t:int32` th) else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ho_env_mem`)) (concl th) then
              ASSUME_TAC (REWRITE_RULE[ASSUME `val (word_zx ((nv:int32->int64) t):int32) = val (nv t)`]
                            (MP (SPEC `word_zx ((nv:int32->int64) t):int32` (REWRITE_RULE[ho_env_mem] th))
                                (REWRITE_RULE[GSYM (ASSUME `val (word_zx ((nv:int32->int64) t):int32) = val (nv t)`)]
                                  (CONJUNCT1 (CONJUNCT2 (ASSUME `(nk:int32->byte) t = word 4 /\ val ((nv:int32->int64) t) < val (capenv:int32) /\ ~((env_fn:int32->int32) (word_zx (nv t):int32) = word 0)`))))))
            else fail()) THEN
          ABBREV_TAC `pc_dr = pc + 0x0bc1` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dr + 0x025)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dr" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (1--4) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (5--7) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (8--9) THEN
          RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (10--13) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (14--17) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_DEREF_EXEC (18--19) THEN
          ENSURES_FINAL_STATE_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_ADD_NORM]) THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ADD_ADD_NORM] THEN
          EXPAND_TAC "pc_dr" THEN WORD_PC_TAC;
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `ho:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
             `capbind:int32`; `capenv:int32`; `nk:int32->byte`; `nv:int32->int64`;
             `bind_fn:int32->int32`; `env_fn:int32->int32`; `t1:int32`;
             `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~((nk:int32->byte) t = word 3 /\ val ((nv:int32->int64) t) < val (capbind:int32) /\ ~((bind_fn:int32->int32) (word_zx (nv t):int32) = word 0))`;
                                       ASSUME `(nk:int32->byte) t = word 4 /\ val ((nv:int32->int64) t) < val (capenv:int32) /\ ~(t1:int32 = word 0)`]) THEN
          ASM_REWRITE_TAC[ho_deref_var_stopped; SOME_FLAGS] THEN IH_ENSURES_TAC
        ];
        (* Neither bound VAR nor bound LOCAL: stopped immediately -> delegate to IH at 0 or direct *)
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `ho_deref_var_chain n nk nv capbind capenv bind_fn env_fn t = t`
          (fun h -> ONCE_REWRITE_TAC[GSYM h] THEN
                    FIRST_X_ASSUM (MP_TAC o SPECL
                      [`pc:num`; `ho:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                       `capbind:int32`; `capenv:int32`; `nk:int32->byte`; `nv:int32->int64`;
                       `bind_fn:int32->int32`; `env_fn:int32->int32`; `t:int32`;
                       `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~((nk:int32->byte) t = word 3 /\ val ((nv:int32->int64) t) < val (capbind:int32) /\ ~((bind_fn:int32->int32) (word_zx (nv t):int32) = word 0))`;
                                                 ASSUME `~((nk:int32->byte) t = word 4 /\ val ((nv:int32->int64) t) < val (capenv:int32) /\ ~((env_fn:int32->int32) (word_zx (nv t):int32) = word 0))`]) THEN
                    REWRITE_TAC[h; ho_deref_var_stopped; SOME_FLAGS] THEN ASM_REWRITE_TAC[]) THEN
        SPEC_TAC (`n:num`, `k:num`) THEN INDUCT_TAC THEN REWRITE_TAC[ho_deref_var_chain] THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Machine-code proofs for tcalc_x86_ho_same (Slice 14)                      *)
(* ========================================================================= *)

let TCALC_X86_HO_SAME_ENTRY = prove
 (`!pc ho a b stackpointer returnaddress.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0ec7)) tcalc_x86_ho_same_mc /\
            read RIP s = word (pc + 0x0ec7) /\
            read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = a /\ read EDX s = b)
       (\s. read RIP s = word (pc + 0x0ec9) /\
            read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\ read RCX s = word 0)
       (MAYCHANGE [RIP; RCX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_sm = pc + 0x0ec7` THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
  EXPAND_TAC "pc_sm" THEN WORD_PC_TAC);;

let TCALC_X86_HO_SAME_DEPTH = prove
 (`!pc ho a b depth depth_lim stackpointer returnaddress.
     val depth_lim < val depth
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0ec7)) tcalc_x86_ho_same_mc /\
                read RIP s = word (pc + 0x0ec9) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\ read ECX s = depth /\
                read (memory :> bytes32 (word_add ho (word 440))) s = depth_lim)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 0xfffffffffffffff9)
           (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_sm = pc + 0x0ec7` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_sm + 0x002)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sm" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (1--2) THEN
  RESOLVE_RIP_TAC[CMP32_CF_EQ; JA_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (3--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_SAME_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0ec7)) tcalc_x86_ho_same_mc /\
            read RIP s = word (pc + 0x1214) /\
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
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_sm = pc + 0x0ec7` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_sm + 0x34d)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sm" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Pure APP children comparison loop specification *)
let ho_same_app_loop_spec = new_recursive_definition num_RECURSION
 `(ho_same_app_loop_spec 0 (same_f:A->int32->int32->int32->int64#A)
                         (argv_of:A->num->int32) (ax_v:int32) (ay:int32)
                         (i:num) (depth:int32) (st:A) =
     (word 1:int64, st)) /\
  (ho_same_app_loop_spec (SUC rem_n) same_f argv_of ax_v ay i depth st =
     let r = same_f st (argv_of st (val (word_add ax_v (word i))))
                       (argv_of st (val (word_add ay (word i))))
                       (word_add depth (word 1)) in
     if FST r = word 1 then ho_same_app_loop_spec rem_n same_f argv_of ax_v ay (SUC i) depth (SND r)
     else r)`;;

(* Full inductive verification of the .Lhsm_aloop child-comparison loop (+0x306 -> ret) *)
let TCALC_X86_HO_SAME_APP_LOOP = prove
 (`!(rem_n:num) (pc:num) (ho:int64) (st_sz:num) (nargs:int32) (ax_v:int32) (ay:int32)
    (i:num) (depth:int32) (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (argv_of:A->num->int32)
    (same_f:A->int32->int32->int32->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     i + rem_n = val nargs /\
     is_mem_ws_frame ws_frame /\
     ho_same_contract pc ho st_sz same_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word (80 + st_sz)), st_sz)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 48) \/ a = word_sub stackpointer (word 40) \/
                 a = word_sub stackpointer (word 32) \/ a = word_sub stackpointer (word 24) \/
                 a = word_sub stackpointer (word 16) \/ a = word_sub stackpointer (word 8) \/ a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (80 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 72) \/ a = word_sub stackpointer (word 68) \/ a = word_sub stackpointer (word 64)) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (80 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes32 a) s1 = read (memory :> bytes32 a) s0) /\
     (!st0 j s. ho_mem st0 s ==>
        let argv = read (memory :> bytes64 (word_add ho (word 8))) s in
        read (memory :> bytes32 (word_add argv (word (4 * j)))) s = argv_of st0 j) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 80), 8)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     nonoverlapping (word (pc + 0x0ec7), 868) (word_sub stackpointer (word 80), 88) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 80), 88)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x11cd) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = ho /\ read RBP s = word_zx nargs /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = word i /\ read R15 s = r15_0 /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s = depth /\
                read (memory :> bytes32 (word_sub stackpointer (word 68))) s = ax_v /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = ay /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_mem st s)
           (\s. let res = ho_same_app_loop_spec rem_n same_f argv_of ax_v ay i depth st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (80 + st_sz)), 8 + st_sz)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ho_same_app_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    (* Base case: i = val nargs -> return 1 *)
    SUBGOAL_THEN `val (word i:int32) = val (nargs:int32)` ASSUME_TAC THENL
    [SUBGOAL_THEN `i = val (nargs:int32)` SUBST1_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
     MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SAME) THEN
    ABBREV_TAC `pc_sm = pc + 0x0ec7` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_sm + 0x306)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sm" THEN WORD_PC_TAC; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; LE_REFL] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (3--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
              can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
             ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
           else fail()) THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC;
    (* Inductive step: i < val nargs -> call .Lho_same_rec on child i *)
    SUBGOAL_THEN `i < val (nargs:int32) /\ i < 2 EXP 32 /\ SUC i < 2 EXP 32 /\
                  val (word i:int32) = i` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
     REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `cx_v:int32 = (argv_of:A->num->int32) st (val (word_add (ax_v:int32) (word i)))` THEN
    ABBREV_TAC `cy:int32 = (argv_of:A->num->int32) st (val (word_add (ay:int32) (word i)))` THEN
    ABBREV_TAC `sr:int64#A = (same_f:A->int32->int32->int32->int64#A) st cx_v cy (word_add depth (word 1))` THEN
    ABBREV_TUPLE_TAC "sr" ["src"; "st1"] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x11f9`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 72) /\
          read RAX s = src /\
          read RBX s = ho /\ read RBP s = word_zx nargs /\
          read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = word i /\ read R15 s = r15_0 /\
          read (memory :> bytes32 (word_sub stackpointer (word 72))) s = depth /\
          read (memory :> bytes32 (word_sub stackpointer (word 68))) s = ax_v /\
          read (memory :> bytes32 (word_sub stackpointer (word 64))) s = ay /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ho_mem st1 s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x0ec9`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 80) /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x11f9) /\
            read RDI s = ho /\ read ESI s = cx_v /\ read EDX s = cy /\ read ECX s = word_add depth (word 1) /\
            read RBX s = ho /\ read RBP s = word_zx nargs /\
          read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = word i /\ read R15 s = r15_0 /\
            read (memory :> bytes32 (word_sub stackpointer (word 72))) s = depth /\
            read (memory :> bytes32 (word_sub stackpointer (word 68))) s = ax_v /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = ay /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ho_mem st s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SAME) THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) &&
             can (find_term ((=) `argv_of:A->num->int32`)) (concl th) then
            ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
              (MP (SPECL [`st:A`; `val (word_add (ax_v:int32) (word i))`; `s0:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st s0`))) THEN
            ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
              (MP (SPECL [`st:A`; `val (word_add (ay:int32) (word i))`; `s0:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st s0`)))
          else fail()) THEN
        ABBREV_TAC `argv:int64 = read (memory :> bytes64 (word_add ho (word 8))) s0` THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (word_zx (word_add (ax_v:int32) (word i)):int64))))) s0 = cx_v /\
                      read (memory :> bytes32 (word_add argv (word (4 * val (word_zx (word_add (ay:int32) (word i)):int64))))) s0 = cy` STRIP_ASSUME_TAC THENL
        [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
        ABBREV_TAC `pc_sm = pc + 0x0ec7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sm + 0x306)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sm" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (3--13) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; VAL_WORD_ZX_32_64] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_sm" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        (SUBGOAL_THEN `word_sub (stackpointer:int64) (word 80) = word_add (word_sub stackpointer (word (80 + st_sz))) (word st_sz)`
           (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
         [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
         SAFE_MONOTONE_MAYCHANGE_TAC);
        (* Call .Lho_same_rec via ho_same_contract *)
        FIRST_ASSUM (fun cth ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_same_contract")) (concl cth) then
            let sc = SPECL [`st:A`; `cx_v:int32`; `cy:int32`; `word_add (depth:int32) (word 1)`;
                            `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x11f9):int64`;
                            `ho:int64`; `word_zx (nargs:int32):int64`; `r12_0:int64`; `r13_0:int64`;
                            `word i:int64`; `r15_0:int64`]
                           (REWRITE_RULE[ho_same_contract] cth) in
            MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE sc))
          else fail()) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS; WORD_SUB_SUB_NORM] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS; WORD_SUB_SUB_NORM]) THEN
          NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["src"; "st1"; "sr"] THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl h)) &&
                    can (find_term ((=) `tcalc_x86_ho_mc`)) (concl h) then
                   MP_TAC (SPECL [`s0:x86state`; `s1:x86state`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
                 else fail()) THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl h)) &&
                    can (find_term ((=) `word 72:int64`)) (concl h) && can (find_term ((=) `word 68:int64`)) (concl h) then
                   W (fun (_, w) ->
                     let a_tm = rand (rand (lhand (lhs w))) in
                     MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
                 else fail()) THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl h)) &&
                    can (find_term ((=) `word 48:int64`)) (concl h) then
                   W (fun (_, w) ->
                     let a_tm = rand (rand (lhand (lhs w))) in
                     MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
                 else fail()) THEN NO_TAC)
        ]
      ];
      (* Branch on src = word 1 *)
      ASM_CASES_TAC `src:int64 = word 1` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x11cd`
         `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
              read RSP s = word_sub stackpointer (word 72) /\
              read RBX s = ho /\ read RBP s = word_zx nargs /\
              read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = word (SUC i) /\ read R15 s = r15_0 /\
              read (memory :> bytes32 (word_sub stackpointer (word 72))) s = depth /\
              read (memory :> bytes32 (word_sub stackpointer (word 68))) s = ax_v /\
              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = ay /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              ho_mem st1 s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SAME) THEN
          ABBREV_TAC `pc_sm = pc + 0x0ec7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sm + 0x332)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sm" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (3--4) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32] THEN
          REPEAT CONJ_TAC THEN
          TRY (EXPAND_TAC "pc_sm" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
                    can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 else fail()) THEN NO_TAC) THEN
          TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; VAL_WORD_1; DIMINDEX_32; DIMINDEX_64] THEN
               SUBGOAL_THEN `i MOD 2 EXP 32 = i /\ 1 MOD 2 EXP 32 = 1 /\ (i + 1) MOD 2 EXP 32 = SUC i /\ SUC i MOD 2 EXP 64 = SUC i`
                 (fun th -> REWRITE_TAC[th]) THEN
               REPEAT CONJ_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ARITH_TAC;
                 REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
                 MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC] THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `ho:int64`; `st_sz:num`; `nargs:int32`; `ax_v:int32`; `ay:int32`;
             `SUC i`; `depth:int32`; `stackpointer:int64`; `returnaddress:int64`;
             `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
             `argv_of:A->num->int32`; `same_f:A->int32->int32->int32->int64#A`;
             `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st1:A`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC]
        ];
        (* Early exit: src != 1 -> epilogue *)
        ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SAME) THEN
        ABBREV_TAC `pc_sm = pc + 0x0ec7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sm + 0x332)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sm" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SAME_EXEC (3--10) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ]
  ]);;

let () = Printf.printf "[PROVED] ho_deref_same (Slices 13..14 [0x0bc1..0x122b), 1,642B)\n%!";;
