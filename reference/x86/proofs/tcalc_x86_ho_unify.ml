(* ========================================================================= *)
(* HOL Light / s2n-bignum machine-code verification of higher-order Miller   *)
(* unification, persistent+step disequation separation, and transactional    *)
(* possibility checking:                                                     *)
(*   Slice 20: [0x1c5d .. 0x26b3) (2,646B, tcalc_x86_ho_unify)               *)
(*   Slice 21: [0x26b3 .. 0x2749) (  150B, tcalc_x86_ho_separated)           *)
(*   Slice 22: [0x2749 .. 0x279f) (   86B, tcalc_x86_ho_possible)            *)
(*                                                                           *)
(* Target: build/tcalc_x86_ho.o, 2,882 bytes total.                          *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Slice 20: tcalc_x86_ho_unify [0x1c5d .. 0x26b3) (2,646 bytes)             *)
(* ========================================================================= *)

let tcalc_x86_ho_unify_mc =
  assert_elf_slice "tcalc_x86_ho_unify_mc" tcalc_x86_core_object 0x1c5d
[
  0x53;                                                (* 0x1c5d (+0x000): push   %rbx *)
  0x41; 0x54;                                          (* 0x1c5e (+0x001): push   %r12 *)
  0x41; 0x55;                                          (* 0x1c60 (+0x003): push   %r13 *)
  0x41; 0x56;                                          (* 0x1c62 (+0x005): push   %r14 *)
  0x48; 0x83; 0xec; 0x08;                              (* 0x1c64 (+0x007): sub    $0x8,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x1c68 (+0x00b): mov    %rdi,%rbx *)
  0x4c; 0x8b; 0x63; 0x70;                              (* 0x1c6b (+0x00e): mov    0x70(%rbx),%r12 *)
  0x44; 0x8b; 0xab; 0x5c; 0x01; 0x00; 0x00;            (* 0x1c6f (+0x012): mov    0x15c(%rbx),%r13d *)
  0x4c; 0x8b; 0xb3; 0x90; 0x01; 0x00; 0x00;            (* 0x1c76 (+0x019): mov    0x190(%rbx),%r14 *)
  0x31; 0xc9;                                          (* 0x1c7d (+0x020): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x1c7f (+0x022): xor    %r8d,%r8d *)
  0xe8; 0x31; 0x00; 0x00; 0x00;                        (* 0x1c82 (+0x025): call   0x1cb8 (.Lho_unify_rec) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x1c87 (+0x02a): cmp    $0x1,%rax *)
  0x74; 0x1f;                                          (* 0x1c8b (+0x02e): je     0x1cac (+0x04f) *)
  0x4c; 0x89; 0xb3; 0x90; 0x01; 0x00; 0x00;            (* 0x1c8d (+0x030): mov    %r14,0x190(%rbx) *)
  0x50;                                                (* 0x1c94 (+0x037): push   %rax *)
  0x48; 0x83; 0xec; 0x08;                              (* 0x1c95 (+0x038): sub    $0x8,%rsp *)
  0x48; 0x89; 0xdf;                                    (* 0x1c99 (+0x03c): mov    %rbx,%rdi *)
  0x4c; 0x89; 0xe6;                                    (* 0x1c9c (+0x03f): mov    %r12,%rsi *)
  0x44; 0x89; 0xea;                                    (* 0x1c9f (+0x042): mov    %r13d,%edx *)
  0xe8; 0x59; 0xe3; 0xff; 0xff;                        (* 0x1ca2 (+0x045): call   0x0000 (.Lho_undo) *)
  0x48; 0x83; 0xc4; 0x08;                              (* 0x1ca7 (+0x04a): add    $0x8,%rsp *)
  0x58;                                                (* 0x1cab (+0x04e): pop    %rax *)
  0x48; 0x83; 0xc4; 0x08;                              (* 0x1cac (+0x04f): add    $0x8,%rsp *)
  0x41; 0x5e;                                          (* 0x1cb0 (+0x053): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x1cb2 (+0x055): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x1cb4 (+0x057): pop    %r12 *)
  0x5b;                                                (* 0x1cb6 (+0x059): pop    %rbx *)
  0xc3;                                                (* 0x1cb7 (+0x05a): ret *)
  0x44; 0x3b; 0x87; 0xb8; 0x01; 0x00; 0x00;            (* 0x1cb8 (+0x05b): cmp    0x1b8(%rdi),%r8d *)
  0x0f; 0x87; 0xe6; 0x09; 0x00; 0x00;                  (* 0x1cbf (+0x062): ja     0x26ab (+0xa4e) *)
  0x53;                                                (* 0x1cc5 (+0x068): push   %rbx *)
  0x55;                                                (* 0x1cc6 (+0x069): push   %rbp *)
  0x41; 0x54;                                          (* 0x1cc7 (+0x06a): push   %r12 *)
  0x41; 0x55;                                          (* 0x1cc9 (+0x06c): push   %r13 *)
  0x41; 0x56;                                          (* 0x1ccb (+0x06e): push   %r14 *)
  0x41; 0x57;                                          (* 0x1ccd (+0x070): push   %r15 *)
  0x48; 0x81; 0xec; 0x48; 0x02; 0x00; 0x00;            (* 0x1ccf (+0x072): sub    $0x248,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x1cd6 (+0x079): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x1cd9 (+0x07c): mov    %esi,%r12d *)
  0x41; 0x89; 0xd5;                                    (* 0x1cdc (+0x07f): mov    %edx,%r13d *)
  0x89; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x1cdf (+0x082): mov    %ecx,0x218(%rsp) *)
  0x44; 0x89; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x1ce6 (+0x089): mov    %r8d,0x21c(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x1cee (+0x091): mov    %rbx,%rdi *)
  0xe8; 0x5f; 0xe3; 0xff; 0xff;                        (* 0x1cf1 (+0x094): call   0x0055 (.Lho_fuel_tick) *)
  0x48; 0x85; 0xc0;                                    (* 0x1cf6 (+0x099): test   %rax,%rax *)
  0x0f; 0x88; 0x9a; 0x09; 0x00; 0x00;                  (* 0x1cf9 (+0x09c): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x1cff (+0x0a2): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                                    (* 0x1d02 (+0x0a5): mov    %r12d,%esi *)
  0x31; 0xd2;                                          (* 0x1d05 (+0x0a8): xor    %edx,%edx *)
  0xe8; 0xb7; 0xee; 0xff; 0xff;                        (* 0x1d07 (+0x0aa): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x1d0c (+0x0af): test   %rax,%rax *)
  0x0f; 0x88; 0x84; 0x09; 0x00; 0x00;                  (* 0x1d0f (+0x0b2): js     0x2699 (+0xa3c) *)
  0x41; 0x89; 0xc4;                                    (* 0x1d15 (+0x0b8): mov    %eax,%r12d *)
  0x48; 0x89; 0xdf;                                    (* 0x1d18 (+0x0bb): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x1d1b (+0x0be): mov    %r13d,%esi *)
  0x31; 0xd2;                                          (* 0x1d1e (+0x0c1): xor    %edx,%edx *)
  0xe8; 0x9e; 0xee; 0xff; 0xff;                        (* 0x1d20 (+0x0c3): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x1d25 (+0x0c8): test   %rax,%rax *)
  0x0f; 0x88; 0x6b; 0x09; 0x00; 0x00;                  (* 0x1d28 (+0x0cb): js     0x2699 (+0xa3c) *)
  0x41; 0x89; 0xc5;                                    (* 0x1d2e (+0x0d1): mov    %eax,%r13d *)
  0x45; 0x39; 0xec;                                    (* 0x1d31 (+0x0d4): cmp    %r13d,%r12d *)
  0x0f; 0x84; 0x4f; 0x09; 0x00; 0x00;                  (* 0x1d34 (+0x0d7): je     0x2689 (+0xa2c) *)
  0x8b; 0x83; 0x60; 0x01; 0x00; 0x00;                  (* 0x1d3a (+0x0dd): mov    0x160(%rbx),%eax *)
  0x0b; 0x83; 0x64; 0x01; 0x00; 0x00;                  (* 0x1d40 (+0x0e3): or     0x164(%rbx),%eax *)
  0x74; 0x23;                                          (* 0x1d46 (+0x0e9): je     0x1d6b (+0x10e) *)
  0x48; 0x89; 0xdf;                                    (* 0x1d48 (+0x0eb): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                                    (* 0x1d4b (+0x0ee): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                                    (* 0x1d4e (+0x0f1): mov    %r13d,%edx *)
  0x31; 0xc9;                                          (* 0x1d51 (+0x0f4): xor    %ecx,%ecx *)
  0xe8; 0x71; 0xf1; 0xff; 0xff;                        (* 0x1d53 (+0x0f6): call   0x0ec9 (.Lho_same_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x1d58 (+0x0fb): test   %rax,%rax *)
  0x0f; 0x88; 0x38; 0x09; 0x00; 0x00;                  (* 0x1d5b (+0x0fe): js     0x2699 (+0xa3c) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x1d61 (+0x104): cmp    $0x1,%rax *)
  0x0f; 0x84; 0x1e; 0x09; 0x00; 0x00;                  (* 0x1d65 (+0x108): je     0x2689 (+0xa2c) *)
  0x48; 0x89; 0xdf;                                    (* 0x1d6b (+0x10e): mov    %rbx,%rdi *)
  0x8b; 0xb4; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x1d6e (+0x111): mov    0x218(%rsp),%esi *)
  0x44; 0x89; 0xe2;                                    (* 0x1d75 (+0x118): mov    %r12d,%edx *)
  0x48; 0x8d; 0x0c; 0x24;                              (* 0x1d78 (+0x11b): lea    (%rsp),%rcx *)
  0xe8; 0xaa; 0xf4; 0xff; 0xff;                        (* 0x1d7c (+0x11f): call   0x122b (.Lho_as_miller_flex) *)
  0x48; 0x85; 0xc0;                                    (* 0x1d81 (+0x124): test   %rax,%rax *)
  0x0f; 0x88; 0x0f; 0x09; 0x00; 0x00;                  (* 0x1d84 (+0x127): js     0x2699 (+0xa3c) *)
  0x89; 0x84; 0x24; 0x20; 0x02; 0x00; 0x00;            (* 0x1d8a (+0x12d): mov    %eax,0x220(%rsp) *)
  0x89; 0x94; 0x24; 0x24; 0x02; 0x00; 0x00;            (* 0x1d91 (+0x134): mov    %edx,0x224(%rsp) *)
  0x89; 0x8c; 0x24; 0x38; 0x02; 0x00; 0x00;            (* 0x1d98 (+0x13b): mov    %ecx,0x238(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x1d9f (+0x142): mov    %rbx,%rdi *)
  0x8b; 0xb4; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x1da2 (+0x145): mov    0x218(%rsp),%esi *)
  0x44; 0x89; 0xea;                                    (* 0x1da9 (+0x14c): mov    %r13d,%edx *)
  0x48; 0x8d; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;      (* 0x1dac (+0x14f): lea    0x80(%rsp),%rcx *)
  0xe8; 0x72; 0xf4; 0xff; 0xff;                        (* 0x1db4 (+0x157): call   0x122b (.Lho_as_miller_flex) *)
  0x48; 0x85; 0xc0;                                    (* 0x1db9 (+0x15c): test   %rax,%rax *)
  0x0f; 0x88; 0xd7; 0x08; 0x00; 0x00;                  (* 0x1dbc (+0x15f): js     0x2699 (+0xa3c) *)
  0x89; 0x84; 0x24; 0x28; 0x02; 0x00; 0x00;            (* 0x1dc2 (+0x165): mov    %eax,0x228(%rsp) *)
  0x89; 0x94; 0x24; 0x2c; 0x02; 0x00; 0x00;            (* 0x1dc9 (+0x16c): mov    %edx,0x22c(%rsp) *)
  0x89; 0x8c; 0x24; 0x3c; 0x02; 0x00; 0x00;            (* 0x1dd0 (+0x173): mov    %ecx,0x23c(%rsp) *)
  0x44; 0x8b; 0xb4; 0x24; 0x20; 0x02; 0x00; 0x00;      (* 0x1dd7 (+0x17a): mov    0x220(%rsp),%r14d *)
  0x44; 0x8b; 0xbc; 0x24; 0x28; 0x02; 0x00; 0x00;      (* 0x1ddf (+0x182): mov    0x228(%rsp),%r15d *)
  0x45; 0x85; 0xf6;                                    (* 0x1de7 (+0x18a): test   %r14d,%r14d *)
  0x0f; 0x84; 0x4d; 0x03; 0x00; 0x00;                  (* 0x1dea (+0x18d): je     0x213d (+0x4e0) *)
  0x45; 0x85; 0xff;                                    (* 0x1df0 (+0x193): test   %r15d,%r15d *)
  0x0f; 0x84; 0x72; 0x03; 0x00; 0x00;                  (* 0x1df3 (+0x196): je     0x216b (+0x50e) *)
  0x8b; 0x84; 0x24; 0x38; 0x02; 0x00; 0x00;            (* 0x1df9 (+0x19c): mov    0x238(%rsp),%eax *)
  0x3b; 0x84; 0x24; 0x3c; 0x02; 0x00; 0x00;            (* 0x1e00 (+0x1a3): cmp    0x23c(%rsp),%eax *)
  0x74; 0x0d;                                          (* 0x1e07 (+0x1aa): je     0x1e16 (+0x1b9) *)
  0x85; 0xc0;                                          (* 0x1e09 (+0x1ac): test   %eax,%eax *)
  0x0f; 0x84; 0x5a; 0x03; 0x00; 0x00;                  (* 0x1e0b (+0x1ae): je     0x216b (+0x50e) *)
  0xe9; 0x30; 0x03; 0x00; 0x00;                        (* 0x1e11 (+0x1b4): jmp    0x2146 (+0x4e9) *)
  0x45; 0x39; 0xfe;                                    (* 0x1e16 (+0x1b9): cmp    %r15d,%r14d *)
  0x0f; 0x84; 0x75; 0x02; 0x00; 0x00;                  (* 0x1e19 (+0x1bc): je     0x2094 (+0x437) *)
  0x8b; 0x8c; 0x24; 0x24; 0x02; 0x00; 0x00;            (* 0x1e1f (+0x1c2): mov    0x224(%rsp),%ecx *)
  0x8b; 0x94; 0x24; 0x2c; 0x02; 0x00; 0x00;            (* 0x1e26 (+0x1c9): mov    0x22c(%rsp),%edx *)
  0x41; 0xb8; 0x01; 0x00; 0x00; 0x00;                  (* 0x1e2d (+0x1d0): mov    $0x1,%r8d *)
  0x31; 0xf6;                                          (* 0x1e33 (+0x1d6): xor    %esi,%esi *)
  0x39; 0xd6;                                          (* 0x1e35 (+0x1d8): cmp    %edx,%esi *)
  0x73; 0x2a;                                          (* 0x1e37 (+0x1da): jae    0x1e63 (+0x206) *)
  0x8b; 0x84; 0xb4; 0x80; 0x00; 0x00; 0x00;            (* 0x1e39 (+0x1dc): mov    0x80(%rsp,%rsi,4),%eax *)
  0x31; 0xff;                                          (* 0x1e40 (+0x1e3): xor    %edi,%edi *)
  0x39; 0xcf;                                          (* 0x1e42 (+0x1e5): cmp    %ecx,%edi *)
  0x73; 0x1a;                                          (* 0x1e44 (+0x1e7): jae    0x1e60 (+0x203) *)
  0x3b; 0x04; 0xbc;                                    (* 0x1e46 (+0x1e9): cmp    (%rsp,%rdi,4),%eax *)
  0x74; 0x04;                                          (* 0x1e49 (+0x1ec): je     0x1e4f (+0x1f2) *)
  0xff; 0xc7;                                          (* 0x1e4b (+0x1ee): inc    %edi *)
  0xeb; 0xf3;                                          (* 0x1e4d (+0x1f0): jmp    0x1e42 (+0x1e5) *)
  0x89; 0xc8;                                          (* 0x1e4f (+0x1f2): mov    %ecx,%eax *)
  0xff; 0xc8;                                          (* 0x1e51 (+0x1f4): dec    %eax *)
  0x29; 0xf8;                                          (* 0x1e53 (+0x1f6): sub    %edi,%eax *)
  0x89; 0x84; 0xb4; 0x00; 0x01; 0x00; 0x00;            (* 0x1e55 (+0x1f8): mov    %eax,0x100(%rsp,%rsi,4) *)
  0xff; 0xc6;                                          (* 0x1e5c (+0x1ff): inc    %esi *)
  0xeb; 0xd5;                                          (* 0x1e5e (+0x201): jmp    0x1e35 (+0x1d8) *)
  0x45; 0x31; 0xc0;                                    (* 0x1e60 (+0x203): xor    %r8d,%r8d *)
  0x41; 0xb9; 0x01; 0x00; 0x00; 0x00;                  (* 0x1e63 (+0x206): mov    $0x1,%r9d *)
  0x31; 0xf6;                                          (* 0x1e69 (+0x20c): xor    %esi,%esi *)
  0x39; 0xce;                                          (* 0x1e6b (+0x20e): cmp    %ecx,%esi *)
  0x73; 0x2a;                                          (* 0x1e6d (+0x210): jae    0x1e99 (+0x23c) *)
  0x8b; 0x04; 0xb4;                                    (* 0x1e6f (+0x212): mov    (%rsp,%rsi,4),%eax *)
  0x31; 0xff;                                          (* 0x1e72 (+0x215): xor    %edi,%edi *)
  0x39; 0xd7;                                          (* 0x1e74 (+0x217): cmp    %edx,%edi *)
  0x73; 0x1e;                                          (* 0x1e76 (+0x219): jae    0x1e96 (+0x239) *)
  0x3b; 0x84; 0xbc; 0x80; 0x00; 0x00; 0x00;            (* 0x1e78 (+0x21b): cmp    0x80(%rsp,%rdi,4),%eax *)
  0x74; 0x04;                                          (* 0x1e7f (+0x222): je     0x1e85 (+0x228) *)
  0xff; 0xc7;                                          (* 0x1e81 (+0x224): inc    %edi *)
  0xeb; 0xef;                                          (* 0x1e83 (+0x226): jmp    0x1e74 (+0x217) *)
  0x89; 0xd0;                                          (* 0x1e85 (+0x228): mov    %edx,%eax *)
  0xff; 0xc8;                                          (* 0x1e87 (+0x22a): dec    %eax *)
  0x29; 0xf8;                                          (* 0x1e89 (+0x22c): sub    %edi,%eax *)
  0x89; 0x84; 0xb4; 0x80; 0x01; 0x00; 0x00;            (* 0x1e8b (+0x22e): mov    %eax,0x180(%rsp,%rsi,4) *)
  0xff; 0xc6;                                          (* 0x1e92 (+0x235): inc    %esi *)
  0xeb; 0xd5;                                          (* 0x1e94 (+0x237): jmp    0x1e6b (+0x20e) *)
  0x45; 0x31; 0xc9;                                    (* 0x1e96 (+0x239): xor    %r9d,%r9d *)
  0x44; 0x89; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x1e99 (+0x23c): mov    %r8d,0x230(%rsp) *)
  0x44; 0x89; 0x8c; 0x24; 0x34; 0x02; 0x00; 0x00;      (* 0x1ea1 (+0x244): mov    %r9d,0x234(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x1ea9 (+0x24c): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x1eac (+0x24f): mov    %r14d,%esi *)
  0xe8; 0xd0; 0xe1; 0xff; 0xff;                        (* 0x1eaf (+0x252): call   0x0084 (.Lho_var_level) *)
  0x89; 0xc5;                                          (* 0x1eb4 (+0x257): mov    %eax,%ebp *)
  0x48; 0x89; 0xdf;                                    (* 0x1eb6 (+0x259): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                                    (* 0x1eb9 (+0x25c): mov    %r15d,%esi *)
  0xe8; 0xc3; 0xe1; 0xff; 0xff;                        (* 0x1ebc (+0x25f): call   0x0084 (.Lho_var_level) *)
  0x44; 0x8b; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x1ec1 (+0x264): mov    0x230(%rsp),%r8d *)
  0x44; 0x8b; 0x8c; 0x24; 0x34; 0x02; 0x00; 0x00;      (* 0x1ec9 (+0x26c): mov    0x234(%rsp),%r9d *)
  0x31; 0xc9;                                          (* 0x1ed1 (+0x274): xor    %ecx,%ecx *)
  0x45; 0x85; 0xc0;                                    (* 0x1ed3 (+0x276): test   %r8d,%r8d *)
  0x74; 0x09;                                          (* 0x1ed6 (+0x279): je     0x1ee1 (+0x284) *)
  0x39; 0xe8;                                          (* 0x1ed8 (+0x27b): cmp    %ebp,%eax *)
  0x77; 0x05;                                          (* 0x1eda (+0x27d): ja     0x1ee1 (+0x284) *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x1edc (+0x27f): mov    $0x1,%ecx *)
  0x31; 0xd2;                                          (* 0x1ee1 (+0x284): xor    %edx,%edx *)
  0x45; 0x85; 0xc9;                                    (* 0x1ee3 (+0x286): test   %r9d,%r9d *)
  0x74; 0x09;                                          (* 0x1ee6 (+0x289): je     0x1ef1 (+0x294) *)
  0x39; 0xc5;                                          (* 0x1ee8 (+0x28b): cmp    %eax,%ebp *)
  0x77; 0x05;                                          (* 0x1eea (+0x28d): ja     0x1ef1 (+0x294) *)
  0xba; 0x01; 0x00; 0x00; 0x00;                        (* 0x1eec (+0x28f): mov    $0x1,%edx *)
  0x85; 0xc9;                                          (* 0x1ef1 (+0x294): test   %ecx,%ecx *)
  0x74; 0x2d;                                          (* 0x1ef3 (+0x296): je     0x1f22 (+0x2c5) *)
  0x85; 0xd2;                                          (* 0x1ef5 (+0x298): test   %edx,%edx *)
  0x0f; 0x84; 0x1d; 0x01; 0x00; 0x00;                  (* 0x1ef7 (+0x29a): je     0x201a (+0x3bd) *)
  0x50;                                                (* 0x1efd (+0x2a0): push   %rax *)
  0x48; 0x83; 0xec; 0x08;                              (* 0x1efe (+0x2a1): sub    $0x8,%rsp *)
  0x48; 0x89; 0xdf;                                    (* 0x1f02 (+0x2a5): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x1f05 (+0x2a8): mov    %r14d,%esi *)
  0x44; 0x89; 0xfa;                                    (* 0x1f08 (+0x2ab): mov    %r15d,%edx *)
  0xe8; 0x8e; 0xe2; 0xff; 0xff;                        (* 0x1f0b (+0x2ae): call   0x019e (.Lho_bind_first) *)
  0x48; 0x83; 0xc4; 0x08;                              (* 0x1f10 (+0x2b3): add    $0x8,%rsp *)
  0x5a;                                                (* 0x1f14 (+0x2b7): pop    %rdx *)
  0x85; 0xc0;                                          (* 0x1f15 (+0x2b8): test   %eax,%eax *)
  0x0f; 0x85; 0xfd; 0x00; 0x00; 0x00;                  (* 0x1f17 (+0x2ba): jne    0x201a (+0x3bd) *)
  0xe9; 0x35; 0x01; 0x00; 0x00;                        (* 0x1f1d (+0x2c0): jmp    0x2057 (+0x3fa) *)
  0x85; 0xd2;                                          (* 0x1f22 (+0x2c5): test   %edx,%edx *)
  0x0f; 0x85; 0x2d; 0x01; 0x00; 0x00;                  (* 0x1f24 (+0x2c7): jne    0x2057 (+0x3fa) *)
  0x39; 0xe8;                                          (* 0x1f2a (+0x2cd): cmp    %ebp,%eax *)
  0x73; 0x02;                                          (* 0x1f2c (+0x2cf): jae    0x1f30 (+0x2d3) *)
  0x89; 0xc5;                                          (* 0x1f2e (+0x2d1): mov    %eax,%ebp *)
  0x48; 0x89; 0xdf;                                    (* 0x1f30 (+0x2d3): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x1f33 (+0x2d6): mov    %ebp,%esi *)
  0xe8; 0xa4; 0xe2; 0xff; 0xff;                        (* 0x1f35 (+0x2d8): call   0x01de (.Lho_fresh_local) *)
  0x48; 0x85; 0xc0;                                    (* 0x1f3a (+0x2dd): test   %rax,%rax *)
  0x0f; 0x88; 0x56; 0x07; 0x00; 0x00;                  (* 0x1f3d (+0x2e0): js     0x2699 (+0xa3c) *)
  0x89; 0xc5;                                          (* 0x1f43 (+0x2e6): mov    %eax,%ebp *)
  0x8b; 0x8c; 0x24; 0x24; 0x02; 0x00; 0x00;            (* 0x1f45 (+0x2e8): mov    0x224(%rsp),%ecx *)
  0x8b; 0x94; 0x24; 0x2c; 0x02; 0x00; 0x00;            (* 0x1f4c (+0x2ef): mov    0x22c(%rsp),%edx *)
  0x31; 0xf6;                                          (* 0x1f53 (+0x2f6): xor    %esi,%esi *)
  0x45; 0x31; 0xd2;                                    (* 0x1f55 (+0x2f8): xor    %r10d,%r10d *)
  0x39; 0xce;                                          (* 0x1f58 (+0x2fb): cmp    %ecx,%esi *)
  0x73; 0x3f;                                          (* 0x1f5a (+0x2fd): jae    0x1f9b (+0x33e) *)
  0x8b; 0x04; 0xb4;                                    (* 0x1f5c (+0x2ff): mov    (%rsp,%rsi,4),%eax *)
  0x31; 0xff;                                          (* 0x1f5f (+0x302): xor    %edi,%edi *)
  0x39; 0xd7;                                          (* 0x1f61 (+0x304): cmp    %edx,%edi *)
  0x73; 0x32;                                          (* 0x1f63 (+0x306): jae    0x1f97 (+0x33a) *)
  0x3b; 0x84; 0xbc; 0x80; 0x00; 0x00; 0x00;            (* 0x1f65 (+0x308): cmp    0x80(%rsp,%rdi,4),%eax *)
  0x74; 0x04;                                          (* 0x1f6c (+0x30f): je     0x1f72 (+0x315) *)
  0xff; 0xc7;                                          (* 0x1f6e (+0x311): inc    %edi *)
  0xeb; 0xef;                                          (* 0x1f70 (+0x313): jmp    0x1f61 (+0x304) *)
  0x41; 0x89; 0xc8;                                    (* 0x1f72 (+0x315): mov    %ecx,%r8d *)
  0x41; 0xff; 0xc8;                                    (* 0x1f75 (+0x318): dec    %r8d *)
  0x41; 0x29; 0xf0;                                    (* 0x1f78 (+0x31b): sub    %esi,%r8d *)
  0x46; 0x89; 0x84; 0x94; 0x00; 0x01; 0x00; 0x00;      (* 0x1f7b (+0x31e): mov    %r8d,0x100(%rsp,%r10,4) *)
  0x41; 0x89; 0xd0;                                    (* 0x1f83 (+0x326): mov    %edx,%r8d *)
  0x41; 0xff; 0xc8;                                    (* 0x1f86 (+0x329): dec    %r8d *)
  0x41; 0x29; 0xf8;                                    (* 0x1f89 (+0x32c): sub    %edi,%r8d *)
  0x46; 0x89; 0x84; 0x94; 0x80; 0x01; 0x00; 0x00;      (* 0x1f8c (+0x32f): mov    %r8d,0x180(%rsp,%r10,4) *)
  0x41; 0xff; 0xc2;                                    (* 0x1f94 (+0x337): inc    %r10d *)
  0xff; 0xc6;                                          (* 0x1f97 (+0x33a): inc    %esi *)
  0xeb; 0xbd;                                          (* 0x1f99 (+0x33c): jmp    0x1f58 (+0x2fb) *)
  0x44; 0x89; 0x94; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x1f9b (+0x33e): mov    %r10d,0x230(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x1fa3 (+0x346): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x1fa6 (+0x349): mov    %ebp,%esi *)
  0x8b; 0x94; 0x24; 0x24; 0x02; 0x00; 0x00;            (* 0x1fa8 (+0x34b): mov    0x224(%rsp),%edx *)
  0x48; 0x8d; 0x8c; 0x24; 0x00; 0x01; 0x00; 0x00;      (* 0x1faf (+0x352): lea    0x100(%rsp),%rcx *)
  0x45; 0x89; 0xd0;                                    (* 0x1fb7 (+0x35a): mov    %r10d,%r8d *)
  0xe8; 0x58; 0xf5; 0xff; 0xff;                        (* 0x1fba (+0x35d): call   0x1517 (.Lho_build_proj) *)
  0x48; 0x85; 0xc0;                                    (* 0x1fbf (+0x362): test   %rax,%rax *)
  0x0f; 0x88; 0xd1; 0x06; 0x00; 0x00;                  (* 0x1fc2 (+0x365): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x1fc8 (+0x36b): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x1fcb (+0x36e): mov    %r14d,%esi *)
  0x89; 0xc2;                                          (* 0x1fce (+0x371): mov    %eax,%edx *)
  0xe8; 0x49; 0xe1; 0xff; 0xff;                        (* 0x1fd0 (+0x373): call   0x011e (.Lho_bind_node) *)
  0x48; 0x85; 0xc0;                                    (* 0x1fd5 (+0x378): test   %rax,%rax *)
  0x0f; 0x88; 0xbb; 0x06; 0x00; 0x00;                  (* 0x1fd8 (+0x37b): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x1fde (+0x381): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x1fe1 (+0x384): mov    %ebp,%esi *)
  0x8b; 0x94; 0x24; 0x2c; 0x02; 0x00; 0x00;            (* 0x1fe3 (+0x386): mov    0x22c(%rsp),%edx *)
  0x48; 0x8d; 0x8c; 0x24; 0x80; 0x01; 0x00; 0x00;      (* 0x1fea (+0x38d): lea    0x180(%rsp),%rcx *)
  0x44; 0x8b; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x1ff2 (+0x395): mov    0x230(%rsp),%r8d *)
  0xe8; 0x18; 0xf5; 0xff; 0xff;                        (* 0x1ffa (+0x39d): call   0x1517 (.Lho_build_proj) *)
  0x48; 0x85; 0xc0;                                    (* 0x1fff (+0x3a2): test   %rax,%rax *)
  0x0f; 0x88; 0x91; 0x06; 0x00; 0x00;                  (* 0x2002 (+0x3a5): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x2008 (+0x3ab): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                                    (* 0x200b (+0x3ae): mov    %r15d,%esi *)
  0x89; 0xc2;                                          (* 0x200e (+0x3b1): mov    %eax,%edx *)
  0xe8; 0x09; 0xe1; 0xff; 0xff;                        (* 0x2010 (+0x3b3): call   0x011e (.Lho_bind_node) *)
  0xe9; 0x7f; 0x06; 0x00; 0x00;                        (* 0x2015 (+0x3b8): jmp    0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x201a (+0x3bd): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                                    (* 0x201d (+0x3c0): mov    %r15d,%esi *)
  0x8b; 0x94; 0x24; 0x24; 0x02; 0x00; 0x00;            (* 0x2020 (+0x3c3): mov    0x224(%rsp),%edx *)
  0x48; 0x8d; 0x8c; 0x24; 0x00; 0x01; 0x00; 0x00;      (* 0x2027 (+0x3ca): lea    0x100(%rsp),%rcx *)
  0x44; 0x8b; 0x84; 0x24; 0x2c; 0x02; 0x00; 0x00;      (* 0x202f (+0x3d2): mov    0x22c(%rsp),%r8d *)
  0xe8; 0xdb; 0xf4; 0xff; 0xff;                        (* 0x2037 (+0x3da): call   0x1517 (.Lho_build_proj) *)
  0x48; 0x85; 0xc0;                                    (* 0x203c (+0x3df): test   %rax,%rax *)
  0x0f; 0x88; 0x54; 0x06; 0x00; 0x00;                  (* 0x203f (+0x3e2): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x2045 (+0x3e8): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x2048 (+0x3eb): mov    %r14d,%esi *)
  0x89; 0xc2;                                          (* 0x204b (+0x3ee): mov    %eax,%edx *)
  0xe8; 0xcc; 0xe0; 0xff; 0xff;                        (* 0x204d (+0x3f0): call   0x011e (.Lho_bind_node) *)
  0xe9; 0x42; 0x06; 0x00; 0x00;                        (* 0x2052 (+0x3f5): jmp    0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x2057 (+0x3fa): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x205a (+0x3fd): mov    %r14d,%esi *)
  0x8b; 0x94; 0x24; 0x2c; 0x02; 0x00; 0x00;            (* 0x205d (+0x400): mov    0x22c(%rsp),%edx *)
  0x48; 0x8d; 0x8c; 0x24; 0x80; 0x01; 0x00; 0x00;      (* 0x2064 (+0x407): lea    0x180(%rsp),%rcx *)
  0x44; 0x8b; 0x84; 0x24; 0x24; 0x02; 0x00; 0x00;      (* 0x206c (+0x40f): mov    0x224(%rsp),%r8d *)
  0xe8; 0x9e; 0xf4; 0xff; 0xff;                        (* 0x2074 (+0x417): call   0x1517 (.Lho_build_proj) *)
  0x48; 0x85; 0xc0;                                    (* 0x2079 (+0x41c): test   %rax,%rax *)
  0x0f; 0x88; 0x17; 0x06; 0x00; 0x00;                  (* 0x207c (+0x41f): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x2082 (+0x425): mov    %rbx,%rdi *)
  0x44; 0x89; 0xfe;                                    (* 0x2085 (+0x428): mov    %r15d,%esi *)
  0x89; 0xc2;                                          (* 0x2088 (+0x42b): mov    %eax,%edx *)
  0xe8; 0x8f; 0xe0; 0xff; 0xff;                        (* 0x208a (+0x42d): call   0x011e (.Lho_bind_node) *)
  0xe9; 0x05; 0x06; 0x00; 0x00;                        (* 0x208f (+0x432): jmp    0x2699 (+0xa3c) *)
  0x8b; 0x8c; 0x24; 0x24; 0x02; 0x00; 0x00;            (* 0x2094 (+0x437): mov    0x224(%rsp),%ecx *)
  0x3b; 0x8c; 0x24; 0x2c; 0x02; 0x00; 0x00;            (* 0x209b (+0x43e): cmp    0x22c(%rsp),%ecx *)
  0x0f; 0x85; 0xea; 0x05; 0x00; 0x00;                  (* 0x20a2 (+0x445): jne    0x2692 (+0xa35) *)
  0x31; 0xf6;                                          (* 0x20a8 (+0x44b): xor    %esi,%esi *)
  0x45; 0x31; 0xd2;                                    (* 0x20aa (+0x44d): xor    %r10d,%r10d *)
  0x39; 0xce;                                          (* 0x20ad (+0x450): cmp    %ecx,%esi *)
  0x73; 0x21;                                          (* 0x20af (+0x452): jae    0x20d2 (+0x475) *)
  0x8b; 0x04; 0xb4;                                    (* 0x20b1 (+0x454): mov    (%rsp,%rsi,4),%eax *)
  0x3b; 0x84; 0xb4; 0x80; 0x00; 0x00; 0x00;            (* 0x20b4 (+0x457): cmp    0x80(%rsp,%rsi,4),%eax *)
  0x75; 0x11;                                          (* 0x20bb (+0x45e): jne    0x20ce (+0x471) *)
  0x89; 0xca;                                          (* 0x20bd (+0x460): mov    %ecx,%edx *)
  0xff; 0xca;                                          (* 0x20bf (+0x462): dec    %edx *)
  0x29; 0xf2;                                          (* 0x20c1 (+0x464): sub    %esi,%edx *)
  0x42; 0x89; 0x94; 0x94; 0x00; 0x01; 0x00; 0x00;      (* 0x20c3 (+0x466): mov    %edx,0x100(%rsp,%r10,4) *)
  0x41; 0xff; 0xc2;                                    (* 0x20cb (+0x46e): inc    %r10d *)
  0xff; 0xc6;                                          (* 0x20ce (+0x471): inc    %esi *)
  0xeb; 0xdb;                                          (* 0x20d0 (+0x473): jmp    0x20ad (+0x450) *)
  0x41; 0x39; 0xca;                                    (* 0x20d2 (+0x475): cmp    %ecx,%r10d *)
  0x0f; 0x84; 0xae; 0x05; 0x00; 0x00;                  (* 0x20d5 (+0x478): je     0x2689 (+0xa2c) *)
  0x44; 0x89; 0x94; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x20db (+0x47e): mov    %r10d,0x230(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x20e3 (+0x486): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x20e6 (+0x489): mov    %r14d,%esi *)
  0xe8; 0x96; 0xdf; 0xff; 0xff;                        (* 0x20e9 (+0x48c): call   0x0084 (.Lho_var_level) *)
  0x48; 0x89; 0xdf;                                    (* 0x20ee (+0x491): mov    %rbx,%rdi *)
  0x89; 0xc6;                                          (* 0x20f1 (+0x494): mov    %eax,%esi *)
  0xe8; 0xe6; 0xe0; 0xff; 0xff;                        (* 0x20f3 (+0x496): call   0x01de (.Lho_fresh_local) *)
  0x48; 0x85; 0xc0;                                    (* 0x20f8 (+0x49b): test   %rax,%rax *)
  0x0f; 0x88; 0x98; 0x05; 0x00; 0x00;                  (* 0x20fb (+0x49e): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x2101 (+0x4a4): mov    %rbx,%rdi *)
  0x89; 0xc6;                                          (* 0x2104 (+0x4a7): mov    %eax,%esi *)
  0x8b; 0x94; 0x24; 0x24; 0x02; 0x00; 0x00;            (* 0x2106 (+0x4a9): mov    0x224(%rsp),%edx *)
  0x48; 0x8d; 0x8c; 0x24; 0x00; 0x01; 0x00; 0x00;      (* 0x210d (+0x4b0): lea    0x100(%rsp),%rcx *)
  0x44; 0x8b; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x2115 (+0x4b8): mov    0x230(%rsp),%r8d *)
  0xe8; 0xf5; 0xf3; 0xff; 0xff;                        (* 0x211d (+0x4c0): call   0x1517 (.Lho_build_proj) *)
  0x48; 0x85; 0xc0;                                    (* 0x2122 (+0x4c5): test   %rax,%rax *)
  0x0f; 0x88; 0x6e; 0x05; 0x00; 0x00;                  (* 0x2125 (+0x4c8): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x212b (+0x4ce): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x212e (+0x4d1): mov    %r14d,%esi *)
  0x89; 0xc2;                                          (* 0x2131 (+0x4d4): mov    %eax,%edx *)
  0xe8; 0xe6; 0xdf; 0xff; 0xff;                        (* 0x2133 (+0x4d6): call   0x011e (.Lho_bind_node) *)
  0xe9; 0x5c; 0x05; 0x00; 0x00;                        (* 0x2138 (+0x4db): jmp    0x2699 (+0xa3c) *)
  0x45; 0x85; 0xff;                                    (* 0x213d (+0x4e0): test   %r15d,%r15d *)
  0x0f; 0x84; 0xee; 0x01; 0x00; 0x00;                  (* 0x2140 (+0x4e3): je     0x2334 (+0x6d7) *)
  0x48; 0x89; 0xdf;                                    (* 0x2146 (+0x4e9): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x2149 (+0x4ec): mov    %r13d,%esi *)
  0x44; 0x89; 0xe2;                                    (* 0x214c (+0x4ef): mov    %r12d,%edx *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x214f (+0x4f2): mov    0x218(%rsp),%ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x2156 (+0x4f9): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x215e (+0x501): inc    %r8d *)
  0xe8; 0x52; 0xfb; 0xff; 0xff;                        (* 0x2161 (+0x504): call   0x1cb8 (.Lho_unify_rec) *)
  0xe9; 0x2e; 0x05; 0x00; 0x00;                        (* 0x2166 (+0x509): jmp    0x2699 (+0xa3c) *)
  0x83; 0xbb; 0x64; 0x01; 0x00; 0x00; 0x00;            (* 0x216b (+0x50e): cmpl   $0x0,0x164(%rbx) *)
  0x0f; 0x84; 0x19; 0x01; 0x00; 0x00;                  (* 0x2172 (+0x515): je     0x2291 (+0x634) *)
  0x83; 0xbc; 0x24; 0x24; 0x02; 0x00; 0x00; 0x00;      (* 0x2178 (+0x51b): cmpl   $0x0,0x224(%rsp) *)
  0x0f; 0x85; 0x0b; 0x01; 0x00; 0x00;                  (* 0x2180 (+0x523): jne    0x2291 (+0x634) *)
  0x8b; 0x8b; 0x68; 0x01; 0x00; 0x00;                  (* 0x2186 (+0x529): mov    0x168(%rbx),%ecx *)
  0x83; 0xf9; 0xff;                                    (* 0x218c (+0x52f): cmp    $0xffffffff,%ecx *)
  0x0f; 0x84; 0xfc; 0x00; 0x00; 0x00;                  (* 0x218f (+0x532): je     0x2291 (+0x634) *)
  0x44; 0x89; 0xe8;                                    (* 0x2195 (+0x538): mov    %r13d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x2198 (+0x53b): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x219c (+0x53f): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x21a0 (+0x543): add    (%rbx),%rax *)
  0x80; 0x38; 0x00;                                    (* 0x21a3 (+0x546): cmpb   $0x0,(%rax) *)
  0x0f; 0x85; 0xe5; 0x00; 0x00; 0x00;                  (* 0x21a6 (+0x549): jne    0x2291 (+0x634) *)
  0x83; 0x78; 0x04; 0x02;                              (* 0x21ac (+0x54f): cmpl   $0x2,0x4(%rax) *)
  0x0f; 0x85; 0xdb; 0x00; 0x00; 0x00;                  (* 0x21b0 (+0x553): jne    0x2291 (+0x634) *)
  0x48; 0x39; 0x48; 0x18;                              (* 0x21b6 (+0x559): cmp    %rcx,0x18(%rax) *)
  0x0f; 0x85; 0xd1; 0x00; 0x00; 0x00;                  (* 0x21ba (+0x55d): jne    0x2291 (+0x634) *)
  0x48; 0x89; 0xdf;                                    (* 0x21c0 (+0x563): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x21c3 (+0x566): mov    %r14d,%esi *)
  0x44; 0x89; 0xea;                                    (* 0x21c6 (+0x569): mov    %r13d,%edx *)
  0x31; 0xc9;                                          (* 0x21c9 (+0x56c): xor    %ecx,%ecx *)
  0xe8; 0x9e; 0xf1; 0xff; 0xff;                        (* 0x21cb (+0x56e): call   0x136e (.Lho_occurs_pair_mode) *)
  0x48; 0x85; 0xc0;                                    (* 0x21d0 (+0x573): test   %rax,%rax *)
  0x0f; 0x88; 0xc0; 0x04; 0x00; 0x00;                  (* 0x21d3 (+0x576): js     0x2699 (+0xa3c) *)
  0x83; 0xf8; 0x02;                                    (* 0x21d9 (+0x57c): cmp    $0x2,%eax *)
  0x0f; 0x84; 0xb0; 0x04; 0x00; 0x00;                  (* 0x21dc (+0x57f): je     0x2692 (+0xa35) *)
  0x83; 0xf8; 0x01;                                    (* 0x21e2 (+0x585): cmp    $0x1,%eax *)
  0x0f; 0x85; 0xa6; 0x00; 0x00; 0x00;                  (* 0x21e5 (+0x588): jne    0x2291 (+0x634) *)
  0x48; 0x89; 0xdf;                                    (* 0x21eb (+0x58e): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x21ee (+0x591): mov    %r14d,%esi *)
  0xe8; 0x8e; 0xde; 0xff; 0xff;                        (* 0x21f1 (+0x594): call   0x0084 (.Lho_var_level) *)
  0x89; 0xc5;                                          (* 0x21f6 (+0x599): mov    %eax,%ebp *)
  0x48; 0x89; 0xdf;                                    (* 0x21f8 (+0x59b): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x21fb (+0x59e): mov    %ebp,%esi *)
  0xe8; 0xdc; 0xdf; 0xff; 0xff;                        (* 0x21fd (+0x5a0): call   0x01de (.Lho_fresh_local) *)
  0x48; 0x85; 0xc0;                                    (* 0x2202 (+0x5a5): test   %rax,%rax *)
  0x0f; 0x88; 0x8e; 0x04; 0x00; 0x00;                  (* 0x2205 (+0x5a8): js     0x2699 (+0xa3c) *)
  0x89; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;            (* 0x220b (+0x5ae): mov    %eax,0x230(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x2212 (+0x5b5): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x2215 (+0x5b8): mov    %ebp,%esi *)
  0xe8; 0xc2; 0xdf; 0xff; 0xff;                        (* 0x2217 (+0x5ba): call   0x01de (.Lho_fresh_local) *)
  0x48; 0x85; 0xc0;                                    (* 0x221c (+0x5bf): test   %rax,%rax *)
  0x0f; 0x88; 0x74; 0x04; 0x00; 0x00;                  (* 0x221f (+0x5c2): js     0x2699 (+0xa3c) *)
  0x89; 0x84; 0x24; 0x34; 0x02; 0x00; 0x00;            (* 0x2225 (+0x5c8): mov    %eax,0x234(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x222c (+0x5cf): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x222f (+0x5d2): mov    $0x0,%esi *)
  0x8b; 0x93; 0x68; 0x01; 0x00; 0x00;                  (* 0x2234 (+0x5d7): mov    0x168(%rbx),%edx *)
  0xb9; 0x02; 0x00; 0x00; 0x00;                        (* 0x223a (+0x5dd): mov    $0x2,%ecx *)
  0x4c; 0x8d; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x223f (+0x5e2): lea    0x230(%rsp),%r8 *)
  0xe8; 0x0b; 0xe0; 0xff; 0xff;                        (* 0x2247 (+0x5ea): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x85; 0xc0;                                    (* 0x224c (+0x5ef): test   %rax,%rax *)
  0x0f; 0x88; 0x44; 0x04; 0x00; 0x00;                  (* 0x224f (+0x5f2): js     0x2699 (+0xa3c) *)
  0x89; 0xc5;                                          (* 0x2255 (+0x5f8): mov    %eax,%ebp *)
  0x48; 0x89; 0xdf;                                    (* 0x2257 (+0x5fa): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x225a (+0x5fd): mov    %r14d,%esi *)
  0x89; 0xea;                                          (* 0x225d (+0x600): mov    %ebp,%edx *)
  0xe8; 0xba; 0xde; 0xff; 0xff;                        (* 0x225f (+0x602): call   0x011e (.Lho_bind_node) *)
  0x48; 0x85; 0xc0;                                    (* 0x2264 (+0x607): test   %rax,%rax *)
  0x0f; 0x88; 0x2c; 0x04; 0x00; 0x00;                  (* 0x2267 (+0x60a): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x226d (+0x610): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x2270 (+0x613): mov    %ebp,%esi *)
  0x44; 0x89; 0xea;                                    (* 0x2272 (+0x615): mov    %r13d,%edx *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x2275 (+0x618): mov    0x218(%rsp),%ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x227c (+0x61f): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x2284 (+0x627): inc    %r8d *)
  0xe8; 0x2c; 0xfa; 0xff; 0xff;                        (* 0x2287 (+0x62a): call   0x1cb8 (.Lho_unify_rec) *)
  0xe9; 0x08; 0x04; 0x00; 0x00;                        (* 0x228c (+0x62f): jmp    0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x2291 (+0x634): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x2294 (+0x637): mov    %r14d,%esi *)
  0xe8; 0xe8; 0xdd; 0xff; 0xff;                        (* 0x2297 (+0x63a): call   0x0084 (.Lho_var_level) *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x229c (+0x63f): mov    0x218(%rsp),%ecx *)
  0x83; 0xbc; 0x24; 0x38; 0x02; 0x00; 0x00; 0x00;      (* 0x22a3 (+0x646): cmpl   $0x0,0x238(%rsp) *)
  0x75; 0x02;                                          (* 0x22ab (+0x64e): jne    0x22af (+0x652) *)
  0x31; 0xc9;                                          (* 0x22ad (+0x650): xor    %ecx,%ecx *)
  0x89; 0x8c; 0x24; 0x00; 0x02; 0x00; 0x00;            (* 0x22af (+0x652): mov    %ecx,0x200(%rsp) *)
  0x8b; 0x8c; 0x24; 0x24; 0x02; 0x00; 0x00;            (* 0x22b6 (+0x659): mov    0x224(%rsp),%ecx *)
  0x89; 0x8c; 0x24; 0x04; 0x02; 0x00; 0x00;            (* 0x22bd (+0x660): mov    %ecx,0x204(%rsp) *)
  0x44; 0x89; 0xb4; 0x24; 0x08; 0x02; 0x00; 0x00;      (* 0x22c4 (+0x667): mov    %r14d,0x208(%rsp) *)
  0x89; 0x84; 0x24; 0x0c; 0x02; 0x00; 0x00;            (* 0x22cc (+0x66f): mov    %eax,0x20c(%rsp) *)
  0x48; 0x8d; 0x0c; 0x24;                              (* 0x22d3 (+0x676): lea    (%rsp),%rcx *)
  0x48; 0x89; 0x8c; 0x24; 0x10; 0x02; 0x00; 0x00;      (* 0x22d7 (+0x67a): mov    %rcx,0x210(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x22df (+0x682): mov    %rbx,%rdi *)
  0x48; 0x8d; 0xb4; 0x24; 0x00; 0x02; 0x00; 0x00;      (* 0x22e2 (+0x685): lea    0x200(%rsp),%rsi *)
  0x31; 0xd2;                                          (* 0x22ea (+0x68d): xor    %edx,%edx *)
  0x44; 0x89; 0xe9;                                    (* 0x22ec (+0x68f): mov    %r13d,%ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x22ef (+0x692): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x22f7 (+0x69a): inc    %r8d *)
  0xe8; 0x48; 0xf3; 0xff; 0xff;                        (* 0x22fa (+0x69d): call   0x1647 (.Lho_prune_rename) *)
  0x48; 0x85; 0xc0;                                    (* 0x22ff (+0x6a2): test   %rax,%rax *)
  0x0f; 0x8e; 0x91; 0x03; 0x00; 0x00;                  (* 0x2302 (+0x6a5): jle    0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x2308 (+0x6ab): mov    %rbx,%rdi *)
  0x8b; 0xb4; 0x24; 0x24; 0x02; 0x00; 0x00;            (* 0x230b (+0x6ae): mov    0x224(%rsp),%esi *)
  0x89; 0xc2;                                          (* 0x2312 (+0x6b5): mov    %eax,%edx *)
  0xe8; 0xb1; 0xf1; 0xff; 0xff;                        (* 0x2314 (+0x6b7): call   0x14ca (.Lho_wrap_lams) *)
  0x48; 0x85; 0xc0;                                    (* 0x2319 (+0x6bc): test   %rax,%rax *)
  0x0f; 0x88; 0x77; 0x03; 0x00; 0x00;                  (* 0x231c (+0x6bf): js     0x2699 (+0xa3c) *)
  0x48; 0x89; 0xdf;                                    (* 0x2322 (+0x6c5): mov    %rbx,%rdi *)
  0x44; 0x89; 0xf6;                                    (* 0x2325 (+0x6c8): mov    %r14d,%esi *)
  0x89; 0xc2;                                          (* 0x2328 (+0x6cb): mov    %eax,%edx *)
  0xe8; 0xef; 0xdd; 0xff; 0xff;                        (* 0x232a (+0x6cd): call   0x011e (.Lho_bind_node) *)
  0xe9; 0x65; 0x03; 0x00; 0x00;                        (* 0x232f (+0x6d2): jmp    0x2699 (+0xa3c) *)
  0x44; 0x89; 0xe0;                                    (* 0x2334 (+0x6d7): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x34; 0x80;                              (* 0x2337 (+0x6da): lea    (%rax,%rax,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                              (* 0x233b (+0x6de): shl    $0x3,%r14 *)
  0x4c; 0x03; 0x33;                                    (* 0x233f (+0x6e2): add    (%rbx),%r14 *)
  0x44; 0x89; 0xe8;                                    (* 0x2342 (+0x6e5): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                              (* 0x2345 (+0x6e8): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                              (* 0x2349 (+0x6ec): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x3b;                                    (* 0x234d (+0x6f0): add    (%rbx),%r15 *)
  0x41; 0x0f; 0xb6; 0x06;                              (* 0x2350 (+0x6f3): movzbl (%r14),%eax *)
  0x41; 0x0f; 0xb6; 0x17;                              (* 0x2354 (+0x6f7): movzbl (%r15),%edx *)
  0x83; 0xf8; 0x08;                                    (* 0x2358 (+0x6fb): cmp    $0x8,%eax *)
  0x0f; 0x85; 0xe7; 0x00; 0x00; 0x00;                  (* 0x235b (+0x6fe): jne    0x2448 (+0x7eb) *)
  0x83; 0xfa; 0x08;                                    (* 0x2361 (+0x704): cmp    $0x8,%edx *)
  0x75; 0x35;                                          (* 0x2364 (+0x707): jne    0x239b (+0x73e) *)
  0x41; 0x8b; 0x4e; 0x08;                              (* 0x2366 (+0x709): mov    0x8(%r14),%ecx *)
  0x41; 0x8b; 0x57; 0x08;                              (* 0x236a (+0x70d): mov    0x8(%r15),%edx *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x236e (+0x711): mov    0x8(%rbx),%r8 *)
  0x41; 0x8b; 0x34; 0x88;                              (* 0x2372 (+0x715): mov    (%r8,%rcx,4),%esi *)
  0x41; 0x8b; 0x14; 0x90;                              (* 0x2376 (+0x719): mov    (%r8,%rdx,4),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x237a (+0x71d): mov    %rbx,%rdi *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x237d (+0x720): mov    0x218(%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x2384 (+0x727): inc    %ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x2386 (+0x729): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x238e (+0x731): inc    %r8d *)
  0xe8; 0x22; 0xf9; 0xff; 0xff;                        (* 0x2391 (+0x734): call   0x1cb8 (.Lho_unify_rec) *)
  0xe9; 0xfe; 0x02; 0x00; 0x00;                        (* 0x2396 (+0x739): jmp    0x2699 (+0xa3c) *)
  0x83; 0xbb; 0x60; 0x01; 0x00; 0x00; 0x00;            (* 0x239b (+0x73e): cmpl   $0x0,0x160(%rbx) *)
  0x0f; 0x84; 0xea; 0x02; 0x00; 0x00;                  (* 0x23a2 (+0x745): je     0x2692 (+0xa35) *)
  0x48; 0x89; 0xdf;                                    (* 0x23a8 (+0x74b): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x23ab (+0x74e): mov    %r13d,%esi *)
  0xba; 0x01; 0x00; 0x00; 0x00;                        (* 0x23ae (+0x751): mov    $0x1,%edx *)
  0x31; 0xc9;                                          (* 0x23b3 (+0x756): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x23b5 (+0x758): xor    %r8d,%r8d *)
  0xe8; 0xe4; 0xe1; 0xff; 0xff;                        (* 0x23b8 (+0x75b): call   0x05a1 (.Lho_shift_bvar_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x23bd (+0x760): test   %rax,%rax *)
  0x0f; 0x88; 0xd3; 0x02; 0x00; 0x00;                  (* 0x23c0 (+0x763): js     0x2699 (+0xa3c) *)
  0x89; 0xc5;                                          (* 0x23c6 (+0x769): mov    %eax,%ebp *)
  0x48; 0x89; 0xdf;                                    (* 0x23c8 (+0x76b): mov    %rbx,%rdi *)
  0xbe; 0x07; 0x00; 0x00; 0x00;                        (* 0x23cb (+0x76e): mov    $0x7,%esi *)
  0x31; 0xd2;                                          (* 0x23d0 (+0x773): xor    %edx,%edx *)
  0x31; 0xc9;                                          (* 0x23d2 (+0x775): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x23d4 (+0x777): xor    %r8d,%r8d *)
  0xe8; 0x7b; 0xde; 0xff; 0xff;                        (* 0x23d7 (+0x77a): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x85; 0xc0;                                    (* 0x23dc (+0x77f): test   %rax,%rax *)
  0x0f; 0x88; 0xb4; 0x02; 0x00; 0x00;                  (* 0x23df (+0x782): js     0x2699 (+0xa3c) *)
  0x89; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;            (* 0x23e5 (+0x788): mov    %eax,0x230(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x23ec (+0x78f): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x23ef (+0x792): mov    %ebp,%esi *)
  0x48; 0x8d; 0x94; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x23f1 (+0x794): lea    0x230(%rsp),%rdx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x23f9 (+0x79c): mov    $0x1,%ecx *)
  0xe8; 0xae; 0xe5; 0xff; 0xff;                        (* 0x23fe (+0x7a1): call   0x09b1 (tcalc_x86_ho_beta_reduce) *)
  0x48; 0x85; 0xc0;                                    (* 0x2403 (+0x7a6): test   %rax,%rax *)
  0x0f; 0x88; 0x8d; 0x02; 0x00; 0x00;                  (* 0x2406 (+0x7a9): js     0x2699 (+0xa3c) *)
  0x89; 0xc2;                                          (* 0x240c (+0x7af): mov    %eax,%edx *)
  0x44; 0x89; 0xe0;                                    (* 0x240e (+0x7b1): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x2411 (+0x7b4): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x2415 (+0x7b8): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x2419 (+0x7bc): add    (%rbx),%rax *)
  0x8b; 0x48; 0x08;                                    (* 0x241c (+0x7bf): mov    0x8(%rax),%ecx *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x241f (+0x7c2): mov    0x8(%rbx),%r8 *)
  0x41; 0x8b; 0x34; 0x88;                              (* 0x2423 (+0x7c6): mov    (%r8,%rcx,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x2427 (+0x7ca): mov    %rbx,%rdi *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x242a (+0x7cd): mov    0x218(%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x2431 (+0x7d4): inc    %ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x2433 (+0x7d6): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x243b (+0x7de): inc    %r8d *)
  0xe8; 0x75; 0xf8; 0xff; 0xff;                        (* 0x243e (+0x7e1): call   0x1cb8 (.Lho_unify_rec) *)
  0xe9; 0x51; 0x02; 0x00; 0x00;                        (* 0x2443 (+0x7e6): jmp    0x2699 (+0xa3c) *)
  0x83; 0xfa; 0x08;                                    (* 0x2448 (+0x7eb): cmp    $0x8,%edx *)
  0x75; 0x32;                                          (* 0x244b (+0x7ee): jne    0x247f (+0x822) *)
  0x83; 0xbb; 0x60; 0x01; 0x00; 0x00; 0x00;            (* 0x244d (+0x7f0): cmpl   $0x0,0x160(%rbx) *)
  0x0f; 0x84; 0x38; 0x02; 0x00; 0x00;                  (* 0x2454 (+0x7f7): je     0x2692 (+0xa35) *)
  0x48; 0x89; 0xdf;                                    (* 0x245a (+0x7fd): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x245d (+0x800): mov    %r13d,%esi *)
  0x44; 0x89; 0xe2;                                    (* 0x2460 (+0x803): mov    %r12d,%edx *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x2463 (+0x806): mov    0x218(%rsp),%ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x246a (+0x80d): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x2472 (+0x815): inc    %r8d *)
  0xe8; 0x3e; 0xf8; 0xff; 0xff;                        (* 0x2475 (+0x818): call   0x1cb8 (.Lho_unify_rec) *)
  0xe9; 0x1a; 0x02; 0x00; 0x00;                        (* 0x247a (+0x81d): jmp    0x2699 (+0xa3c) *)
  0x83; 0xbb; 0x64; 0x01; 0x00; 0x00; 0x00;            (* 0x247f (+0x822): cmpl   $0x0,0x164(%rbx) *)
  0x0f; 0x84; 0x74; 0x01; 0x00; 0x00;                  (* 0x2486 (+0x829): je     0x2600 (+0x9a3) *)
  0x8b; 0x8b; 0x68; 0x01; 0x00; 0x00;                  (* 0x248c (+0x82f): mov    0x168(%rbx),%ecx *)
  0x83; 0xf9; 0xff;                                    (* 0x2492 (+0x835): cmp    $0xffffffff,%ecx *)
  0x0f; 0x84; 0x65; 0x01; 0x00; 0x00;                  (* 0x2495 (+0x838): je     0x2600 (+0x9a3) *)
  0x83; 0xbb; 0x6c; 0x01; 0x00; 0x00; 0xff;            (* 0x249b (+0x83e): cmpl   $0xffffffff,0x16c(%rbx) *)
  0x0f; 0x84; 0x58; 0x01; 0x00; 0x00;                  (* 0x24a2 (+0x845): je     0x2600 (+0x9a3) *)
  0x83; 0xbb; 0x70; 0x01; 0x00; 0x00; 0xff;            (* 0x24a8 (+0x84b): cmpl   $0xffffffff,0x170(%rbx) *)
  0x0f; 0x84; 0x4b; 0x01; 0x00; 0x00;                  (* 0x24af (+0x852): je     0x2600 (+0x9a3) *)
  0x83; 0xf8; 0x00;                                    (* 0x24b5 (+0x858): cmp    $0x0,%eax *)
  0x0f; 0x85; 0x0b; 0x01; 0x00; 0x00;                  (* 0x24b8 (+0x85b): jne    0x25c9 (+0x96c) *)
  0x41; 0x83; 0x7e; 0x04; 0x02;                        (* 0x24be (+0x861): cmpl   $0x2,0x4(%r14) *)
  0x0f; 0x85; 0x00; 0x01; 0x00; 0x00;                  (* 0x24c3 (+0x866): jne    0x25c9 (+0x96c) *)
  0x49; 0x39; 0x4e; 0x18;                              (* 0x24c9 (+0x86c): cmp    %rcx,0x18(%r14) *)
  0x0f; 0x85; 0xf6; 0x00; 0x00; 0x00;                  (* 0x24cd (+0x870): jne    0x25c9 (+0x96c) *)
  0x83; 0xfa; 0x00;                                    (* 0x24d3 (+0x876): cmp    $0x0,%edx *)
  0x75; 0x11;                                          (* 0x24d6 (+0x879): jne    0x24e9 (+0x88c) *)
  0x41; 0x83; 0x7f; 0x04; 0x02;                        (* 0x24d8 (+0x87b): cmpl   $0x2,0x4(%r15) *)
  0x75; 0x0a;                                          (* 0x24dd (+0x880): jne    0x24e9 (+0x88c) *)
  0x49; 0x39; 0x4f; 0x18;                              (* 0x24df (+0x882): cmp    %rcx,0x18(%r15) *)
  0x0f; 0x84; 0x17; 0x01; 0x00; 0x00;                  (* 0x24e3 (+0x886): je     0x2600 (+0x9a3) *)
  0x44; 0x89; 0xac; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x24e9 (+0x88c): mov    %r13d,0x230(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x24f1 (+0x894): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x24f4 (+0x897): mov    $0x0,%esi *)
  0x8b; 0x93; 0x6c; 0x01; 0x00; 0x00;                  (* 0x24f9 (+0x89c): mov    0x16c(%rbx),%edx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x24ff (+0x8a2): mov    $0x1,%ecx *)
  0x4c; 0x8d; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x2504 (+0x8a7): lea    0x230(%rsp),%r8 *)
  0xe8; 0x46; 0xdd; 0xff; 0xff;                        (* 0x250c (+0x8af): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x85; 0xc0;                                    (* 0x2511 (+0x8b4): test   %rax,%rax *)
  0x0f; 0x88; 0x7f; 0x01; 0x00; 0x00;                  (* 0x2514 (+0x8b7): js     0x2699 (+0xa3c) *)
  0x89; 0xc5;                                          (* 0x251a (+0x8bd): mov    %eax,%ebp *)
  0x44; 0x89; 0xe0;                                    (* 0x251c (+0x8bf): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x251f (+0x8c2): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x2523 (+0x8c6): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x2527 (+0x8ca): add    (%rbx),%rax *)
  0x8b; 0x48; 0x08;                                    (* 0x252a (+0x8cd): mov    0x8(%rax),%ecx *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x252d (+0x8d0): mov    0x8(%rbx),%r8 *)
  0x41; 0x8b; 0x34; 0x88;                              (* 0x2531 (+0x8d4): mov    (%r8,%rcx,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x2535 (+0x8d8): mov    %rbx,%rdi *)
  0x89; 0xea;                                          (* 0x2538 (+0x8db): mov    %ebp,%edx *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x253a (+0x8dd): mov    0x218(%rsp),%ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x2541 (+0x8e4): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x2549 (+0x8ec): inc    %r8d *)
  0xe8; 0x67; 0xf7; 0xff; 0xff;                        (* 0x254c (+0x8ef): call   0x1cb8 (.Lho_unify_rec) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2551 (+0x8f4): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x3e; 0x01; 0x00; 0x00;                  (* 0x2555 (+0x8f8): jne    0x2699 (+0xa3c) *)
  0x44; 0x89; 0xac; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x255b (+0x8fe): mov    %r13d,0x230(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x2563 (+0x906): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x2566 (+0x909): mov    $0x0,%esi *)
  0x8b; 0x93; 0x70; 0x01; 0x00; 0x00;                  (* 0x256b (+0x90e): mov    0x170(%rbx),%edx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x2571 (+0x914): mov    $0x1,%ecx *)
  0x4c; 0x8d; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;      (* 0x2576 (+0x919): lea    0x230(%rsp),%r8 *)
  0xe8; 0xd4; 0xdc; 0xff; 0xff;                        (* 0x257e (+0x921): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x85; 0xc0;                                    (* 0x2583 (+0x926): test   %rax,%rax *)
  0x0f; 0x88; 0x0d; 0x01; 0x00; 0x00;                  (* 0x2586 (+0x929): js     0x2699 (+0xa3c) *)
  0x89; 0xc5;                                          (* 0x258c (+0x92f): mov    %eax,%ebp *)
  0x44; 0x89; 0xe0;                                    (* 0x258e (+0x931): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x2591 (+0x934): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x2595 (+0x938): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x2599 (+0x93c): add    (%rbx),%rax *)
  0x8b; 0x48; 0x08;                                    (* 0x259c (+0x93f): mov    0x8(%rax),%ecx *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x259f (+0x942): mov    0x8(%rbx),%r8 *)
  0x41; 0x8b; 0x74; 0x88; 0x04;                        (* 0x25a3 (+0x946): mov    0x4(%r8,%rcx,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x25a8 (+0x94b): mov    %rbx,%rdi *)
  0x89; 0xea;                                          (* 0x25ab (+0x94e): mov    %ebp,%edx *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x25ad (+0x950): mov    0x218(%rsp),%ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x25b4 (+0x957): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x25bc (+0x95f): inc    %r8d *)
  0xe8; 0xf4; 0xf6; 0xff; 0xff;                        (* 0x25bf (+0x962): call   0x1cb8 (.Lho_unify_rec) *)
  0xe9; 0xd0; 0x00; 0x00; 0x00;                        (* 0x25c4 (+0x967): jmp    0x2699 (+0xa3c) *)
  0x83; 0xfa; 0x00;                                    (* 0x25c9 (+0x96c): cmp    $0x0,%edx *)
  0x75; 0x32;                                          (* 0x25cc (+0x96f): jne    0x2600 (+0x9a3) *)
  0x41; 0x83; 0x7f; 0x04; 0x02;                        (* 0x25ce (+0x971): cmpl   $0x2,0x4(%r15) *)
  0x75; 0x2b;                                          (* 0x25d3 (+0x976): jne    0x2600 (+0x9a3) *)
  0x49; 0x39; 0x4f; 0x18;                              (* 0x25d5 (+0x978): cmp    %rcx,0x18(%r15) *)
  0x75; 0x25;                                          (* 0x25d9 (+0x97c): jne    0x2600 (+0x9a3) *)
  0x48; 0x89; 0xdf;                                    (* 0x25db (+0x97e): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x25de (+0x981): mov    %r13d,%esi *)
  0x44; 0x89; 0xe2;                                    (* 0x25e1 (+0x984): mov    %r12d,%edx *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x25e4 (+0x987): mov    0x218(%rsp),%ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x25eb (+0x98e): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x25f3 (+0x996): inc    %r8d *)
  0xe8; 0xbd; 0xf6; 0xff; 0xff;                        (* 0x25f6 (+0x999): call   0x1cb8 (.Lho_unify_rec) *)
  0xe9; 0x99; 0x00; 0x00; 0x00;                        (* 0x25fb (+0x99e): jmp    0x2699 (+0xa3c) *)
  0x83; 0xf8; 0x00;                                    (* 0x2600 (+0x9a3): cmp    $0x0,%eax *)
  0x0f; 0x85; 0x89; 0x00; 0x00; 0x00;                  (* 0x2603 (+0x9a6): jne    0x2692 (+0xa35) *)
  0x83; 0xfa; 0x00;                                    (* 0x2609 (+0x9ac): cmp    $0x0,%edx *)
  0x0f; 0x85; 0x80; 0x00; 0x00; 0x00;                  (* 0x260c (+0x9af): jne    0x2692 (+0xa35) *)
  0x49; 0x8b; 0x4e; 0x18;                              (* 0x2612 (+0x9b5): mov    0x18(%r14),%rcx *)
  0x49; 0x3b; 0x4f; 0x18;                              (* 0x2616 (+0x9b9): cmp    0x18(%r15),%rcx *)
  0x75; 0x76;                                          (* 0x261a (+0x9bd): jne    0x2692 (+0xa35) *)
  0x41; 0x8b; 0x6e; 0x04;                              (* 0x261c (+0x9bf): mov    0x4(%r14),%ebp *)
  0x41; 0x3b; 0x6f; 0x04;                              (* 0x2620 (+0x9c3): cmp    0x4(%r15),%ebp *)
  0x75; 0x6c;                                          (* 0x2624 (+0x9c7): jne    0x2692 (+0xa35) *)
  0x41; 0x8b; 0x46; 0x08;                              (* 0x2626 (+0x9c9): mov    0x8(%r14),%eax *)
  0x89; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;            (* 0x262a (+0x9cd): mov    %eax,0x230(%rsp) *)
  0x41; 0x8b; 0x47; 0x08;                              (* 0x2631 (+0x9d4): mov    0x8(%r15),%eax *)
  0x89; 0x84; 0x24; 0x34; 0x02; 0x00; 0x00;            (* 0x2635 (+0x9d8): mov    %eax,0x234(%rsp) *)
  0x45; 0x31; 0xf6;                                    (* 0x263c (+0x9df): xor    %r14d,%r14d *)
  0x41; 0x39; 0xee;                                    (* 0x263f (+0x9e2): cmp    %ebp,%r14d *)
  0x73; 0x45;                                          (* 0x2642 (+0x9e5): jae    0x2689 (+0xa2c) *)
  0x4c; 0x8b; 0x43; 0x08;                              (* 0x2644 (+0x9e7): mov    0x8(%rbx),%r8 *)
  0x8b; 0x84; 0x24; 0x30; 0x02; 0x00; 0x00;            (* 0x2648 (+0x9eb): mov    0x230(%rsp),%eax *)
  0x44; 0x01; 0xf0;                                    (* 0x264f (+0x9f2): add    %r14d,%eax *)
  0x41; 0x8b; 0x34; 0x80;                              (* 0x2652 (+0x9f5): mov    (%r8,%rax,4),%esi *)
  0x8b; 0x84; 0x24; 0x34; 0x02; 0x00; 0x00;            (* 0x2656 (+0x9f9): mov    0x234(%rsp),%eax *)
  0x44; 0x01; 0xf0;                                    (* 0x265d (+0xa00): add    %r14d,%eax *)
  0x41; 0x8b; 0x14; 0x80;                              (* 0x2660 (+0xa03): mov    (%r8,%rax,4),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x2664 (+0xa07): mov    %rbx,%rdi *)
  0x8b; 0x8c; 0x24; 0x18; 0x02; 0x00; 0x00;            (* 0x2667 (+0xa0a): mov    0x218(%rsp),%ecx *)
  0x44; 0x8b; 0x84; 0x24; 0x1c; 0x02; 0x00; 0x00;      (* 0x266e (+0xa11): mov    0x21c(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x2676 (+0xa19): inc    %r8d *)
  0xe8; 0x3a; 0xf6; 0xff; 0xff;                        (* 0x2679 (+0xa1c): call   0x1cb8 (.Lho_unify_rec) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x267e (+0xa21): cmp    $0x1,%rax *)
  0x75; 0x15;                                          (* 0x2682 (+0xa25): jne    0x2699 (+0xa3c) *)
  0x41; 0xff; 0xc6;                                    (* 0x2684 (+0xa27): inc    %r14d *)
  0xeb; 0xb6;                                          (* 0x2687 (+0xa2a): jmp    0x263f (+0x9e2) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;            (* 0x2689 (+0xa2c): mov    $0x1,%rax *)
  0xeb; 0x07;                                          (* 0x2690 (+0xa33): jmp    0x2699 (+0xa3c) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00;            (* 0x2692 (+0xa35): mov    $0x0,%rax *)
  0x48; 0x81; 0xc4; 0x48; 0x02; 0x00; 0x00;            (* 0x2699 (+0xa3c): add    $0x248,%rsp *)
  0x41; 0x5f;                                          (* 0x26a0 (+0xa43): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x26a2 (+0xa45): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x26a4 (+0xa47): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x26a6 (+0xa49): pop    %r12 *)
  0x5d;                                                (* 0x26a8 (+0xa4b): pop    %rbp *)
  0x5b;                                                (* 0x26a9 (+0xa4c): pop    %rbx *)
  0xc3;                                                (* 0x26aa (+0xa4d): ret *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x26ab (+0xa4e): mov    $-7,%rax *)
  0xc3                                                 (* 0x26b2 (+0xa55): ret *)
];;

let TCALC_X86_HO_UNIFY_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_unify_mc;;
let BYTES_LOADED_HO_UNIFY = prove_ho_slice_loaded 0x1c5d tcalc_x86_ho_unify_mc;;
let HO_UNIFY_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x1c5d tcalc_x86_ho_unify_mc;;

(* ========================================================================= *)
(* Slice 21: tcalc_x86_ho_separated [0x26b3 .. 0x2749) (150 bytes)           *)
(* ========================================================================= *)

let tcalc_x86_ho_separated_mc =
  assert_elf_slice "tcalc_x86_ho_separated_mc" tcalc_x86_core_object 0x26b3
[
  0x53;                                                (* 0x26b3 (+0x000): push   %rbx *)
  0x41; 0x54;                                          (* 0x26b4 (+0x001): push   %r12 *)
  0x41; 0x55;                                          (* 0x26b6 (+0x003): push   %r13 *)
  0x48; 0x89; 0xfb;                                    (* 0x26b8 (+0x005): mov    %rdi,%rbx *)
  0x45; 0x31; 0xe4;                                    (* 0x26bb (+0x008): xor    %r12d,%r12d *)
  0x4c; 0x8b; 0xab; 0xa0; 0x01; 0x00; 0x00;            (* 0x26be (+0x00b): mov    0x1a0(%rbx),%r13 *)
  0x4d; 0x39; 0xec;                                    (* 0x26c5 (+0x012): cmp    %r13,%r12 *)
  0x73; 0x33;                                          (* 0x26c8 (+0x015): jae    0x26fd (+0x04a) *)
  0x48; 0x8b; 0x43; 0x40;                              (* 0x26ca (+0x017): mov    0x40(%rbx),%rax *)
  0x4c; 0x89; 0xe1;                                    (* 0x26ce (+0x01b): mov    %r12,%rcx *)
  0x48; 0xc1; 0xe1; 0x04;                              (* 0x26d1 (+0x01e): shl    $0x4,%rcx *)
  0x83; 0x7c; 0x08; 0x08; 0x00;                        (* 0x26d5 (+0x022): cmpl   $0x0,0x8(%rax,%rcx,1) *)
  0x74; 0x1c;                                          (* 0x26da (+0x027): je     0x26f8 (+0x045) *)
  0x8b; 0x34; 0x08;                                    (* 0x26dc (+0x029): mov    (%rax,%rcx,1),%esi *)
  0x8b; 0x54; 0x08; 0x04;                              (* 0x26df (+0x02c): mov    0x4(%rax,%rcx,1),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x26e3 (+0x030): mov    %rbx,%rdi *)
  0x31; 0xc9;                                          (* 0x26e6 (+0x033): xor    %ecx,%ecx *)
  0xe8; 0xdc; 0xe7; 0xff; 0xff;                        (* 0x26e8 (+0x035): call   0x0ec9 (.Lho_same_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x26ed (+0x03a): test   %rax,%rax *)
  0x78; 0x51;                                          (* 0x26f0 (+0x03d): js     0x2743 (+0x090) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x26f2 (+0x03f): cmp    $0x1,%rax *)
  0x74; 0x44;                                          (* 0x26f6 (+0x043): je     0x273c (+0x089) *)
  0x49; 0xff; 0xc4;                                    (* 0x26f8 (+0x045): inc    %r12 *)
  0xeb; 0xc8;                                          (* 0x26fb (+0x048): jmp    0x26c5 (+0x012) *)
  0x45; 0x31; 0xe4;                                    (* 0x26fd (+0x04a): xor    %r12d,%r12d *)
  0x4c; 0x8b; 0xab; 0x88; 0x00; 0x00; 0x00;            (* 0x2700 (+0x04d): mov    0x88(%rbx),%r13 *)
  0x4d; 0x39; 0xec;                                    (* 0x2707 (+0x054): cmp    %r13,%r12 *)
  0x73; 0x27;                                          (* 0x270a (+0x057): jae    0x2733 (+0x080) *)
  0x48; 0x8b; 0x43; 0x38;                              (* 0x270c (+0x059): mov    0x38(%rbx),%rax *)
  0x42; 0x8b; 0x34; 0xe0;                              (* 0x2710 (+0x05d): mov    (%rax,%r12,8),%esi *)
  0x42; 0x8b; 0x54; 0xe0; 0x04;                        (* 0x2714 (+0x061): mov    0x4(%rax,%r12,8),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x2719 (+0x066): mov    %rbx,%rdi *)
  0x31; 0xc9;                                          (* 0x271c (+0x069): xor    %ecx,%ecx *)
  0xe8; 0xa6; 0xe7; 0xff; 0xff;                        (* 0x271e (+0x06b): call   0x0ec9 (.Lho_same_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x2723 (+0x070): test   %rax,%rax *)
  0x78; 0x1b;                                          (* 0x2726 (+0x073): js     0x2743 (+0x090) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2728 (+0x075): cmp    $0x1,%rax *)
  0x74; 0x0e;                                          (* 0x272c (+0x079): je     0x273c (+0x089) *)
  0x49; 0xff; 0xc4;                                    (* 0x272e (+0x07b): inc    %r12 *)
  0xeb; 0xd4;                                          (* 0x2731 (+0x07e): jmp    0x2707 (+0x054) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;            (* 0x2733 (+0x080): mov    $0x1,%rax *)
  0xeb; 0x07;                                          (* 0x273a (+0x087): jmp    0x2743 (+0x090) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00;            (* 0x273c (+0x089): mov    $0x0,%rax *)
  0x41; 0x5d;                                          (* 0x2743 (+0x090): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x2745 (+0x092): pop    %r12 *)
  0x5b;                                                (* 0x2747 (+0x094): pop    %rbx *)
  0xc3                                                 (* 0x2748 (+0x095): ret *)
];;

let TCALC_X86_HO_SEPARATED_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_separated_mc;;
let BYTES_LOADED_HO_SEPARATED = prove_ho_slice_loaded 0x26b3 tcalc_x86_ho_separated_mc;;
let HO_SEPARATED_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x26b3 tcalc_x86_ho_separated_mc;;

(* ========================================================================= *)
(* Slice 22: tcalc_x86_ho_possible [0x2749 .. 0x279f) (86 bytes)             *)
(* ========================================================================= *)

let tcalc_x86_ho_possible_mc =
  assert_elf_slice "tcalc_x86_ho_possible_mc" tcalc_x86_core_object 0x2749
[
  0x53;                                                (* 0x2749 (+0x000): push   %rbx *)
  0x41; 0x54;                                          (* 0x274a (+0x001): push   %r12 *)
  0x41; 0x55;                                          (* 0x274c (+0x003): push   %r13 *)
  0x41; 0x56;                                          (* 0x274e (+0x005): push   %r14 *)
  0x41; 0x57;                                          (* 0x2750 (+0x007): push   %r15 *)
  0x48; 0x89; 0xfb;                                    (* 0x2752 (+0x009): mov    %rdi,%rbx *)
  0x4c; 0x8b; 0x63; 0x70;                              (* 0x2755 (+0x00c): mov    0x70(%rbx),%r12 *)
  0x44; 0x8b; 0xab; 0x5c; 0x01; 0x00; 0x00;            (* 0x2759 (+0x010): mov    0x15c(%rbx),%r13d *)
  0x4c; 0x8b; 0xb3; 0x90; 0x01; 0x00; 0x00;            (* 0x2760 (+0x017): mov    0x190(%rbx),%r14 *)
  0xe8; 0xf1; 0xf4; 0xff; 0xff;                        (* 0x2767 (+0x01e): call   0x1c5d (tcalc_x86_ho_unify) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x276c (+0x023): cmp    $0x1,%rax *)
  0x75; 0x08;                                          (* 0x2770 (+0x027): jne    0x277a (+0x031) *)
  0x48; 0x89; 0xdf;                                    (* 0x2772 (+0x029): mov    %rbx,%rdi *)
  0xe8; 0x39; 0xff; 0xff; 0xff;                        (* 0x2775 (+0x02c): call   0x26b3 (tcalc_x86_ho_separated) *)
  0x49; 0x89; 0xc7;                                    (* 0x277a (+0x031): mov    %rax,%r15 *)
  0x4c; 0x89; 0xb3; 0x90; 0x01; 0x00; 0x00;            (* 0x277d (+0x034): mov    %r14,0x190(%rbx) *)
  0x48; 0x89; 0xdf;                                    (* 0x2784 (+0x03b): mov    %rbx,%rdi *)
  0x4c; 0x89; 0xe6;                                    (* 0x2787 (+0x03e): mov    %r12,%rsi *)
  0x44; 0x89; 0xea;                                    (* 0x278a (+0x041): mov    %r13d,%edx *)
  0xe8; 0x6e; 0xd8; 0xff; 0xff;                        (* 0x278d (+0x044): call   0x0000 (.Lho_undo) *)
  0x4c; 0x89; 0xf8;                                    (* 0x2792 (+0x049): mov    %r15,%rax *)
  0x41; 0x5f;                                          (* 0x2795 (+0x04c): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x2797 (+0x04e): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x2799 (+0x050): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x279b (+0x052): pop    %r12 *)
  0x5b;                                                (* 0x279d (+0x054): pop    %rbx *)
  0xc3                                                 (* 0x279e (+0x055): ret *)
];;

let TCALC_X86_HO_POSSIBLE_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_possible_mc;;
let BYTES_LOADED_HO_POSSIBLE = prove_ho_slice_loaded 0x2749 tcalc_x86_ho_possible_mc;;
let HO_POSSIBLE_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x2749 tcalc_x86_ho_possible_mc;;

(* ========================================================================= *)
(* Compositional callee contracts for .Lho_undo, .Lho_unify_rec,             *)
(* tcalc_x86_ho_unify, tcalc_x86_ho_separated, and tcalc_x86_ho_possible     *)
(* ========================================================================= *)

let ho_undo_contract = new_definition
 `ho_undo_contract (pc:num) (ho:int64) (undo_f:A->int64->int32->A)
                   (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A mark:int64 saved_top:int32 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word pc /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read RSI s = mark /\ read EDX s = saved_top /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (undo_f st mark saved_top) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_unify_rec_contract = new_definition
 `ho_unify_rec_contract (pc:num) (ho:int64) (st_sz:num)
     (unify_rec_f:A->int32->int32->int32->int32->int64#A)
     (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 lam_depth:int32 depth:int32
     stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x1cb8) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\
             read ECX s = lam_depth /\ read R8D s = depth /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (unify_rec_f st a b lam_depth depth) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (unify_rec_f st a b lam_depth depth)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_unify_contract = new_definition
 `ho_unify_contract (pc:num) (ho:int64) (st_sz:num)
     (unify_f:A->int32->int32->int64#A)
     (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x1c5d) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (unify_f st a b) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (unify_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_separated_contract = new_definition
 `ho_separated_contract (pc:num) (ho:int64) (st_sz:num)
     (sep_f:A->int64#A)
     (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x26b3) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (sep_f st) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (sep_f st)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_possible_contract = new_definition
 `ho_possible_contract (pc:num) (ho:int64) (st_sz:num)
     (poss_f:A->int32->int32->int64#A)
     (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x2749) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (poss_f st a b) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (poss_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

(* ========================================================================= *)
(* Slice 20: Transactional unify wrapper + recursive depth/app-loop proofs   *)
(* ========================================================================= *)

let HO_WS_FRAME_LIFT = prove
 (`!(P1:x86state->x86state->bool) (P2:x86state->x86state->bool) (P3:x86state->x86state->bool)
    (R:x86state->x86state->bool) (W:x86state->x86state->bool) (E:x86state->x86state->bool) s0 s1.
     (!x y. R x y ==> W x y) /\ (P1 ,, P2 ,, P3 ,, R ,, E) s0 s1
     ==> (P1 ,, P2 ,, P3 ,, W ,, E) s0 s1`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let ho_unify_wrapper_spec = new_definition
 `ho_unify_wrapper_spec
    (mark_of:A->int64) (top_of:A->int32) (sp_of:A->int64) (sp_set:A->int64->A)
    (undo_f:A->int64->int32->A)
    (unify_rec_f:A->int32->int32->int32->int32->int64#A)
    (st:A) (a:int32) (b:int32) : int64#A =
    let mark = mark_of st in
    let saved_top = top_of st in
    let saved_sp = sp_of st in
    let ur = unify_rec_f st a b (word 0) (word 0) in
    if FST ur = word 1 then ur
    else (FST ur, undo_f (sp_set (SND ur) saved_sp) mark saved_top)`;;

let TCALC_X86_HO_UNIFY_WRAPPER_CORRECT = prove
 (`!(pc:num) (ho:int64) (st_sz:num) (a:int32) (b:int32)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (mark_of:A->int64) (top_of:A->int32) (sp_of:A->int64) (sp_set:A->int64->A)
    (undo_f:A->int64->int32->A)
    (unify_rec_f:A->int32->int32->int32->int32->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     is_mem_ws_frame ws_frame /\
     ho_unify_rec_contract pc ho st_sz unify_rec_f ho_mem ws_frame /\
     ho_undo_contract pc ho undo_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), st_sz)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 48) \/
                 a = word_sub stackpointer (word 32) \/ a = word_sub stackpointer (word 24) \/
                 a = word_sub stackpointer (word 16) \/ a = word_sub stackpointer (word 8) \/ a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!st0 s. ho_mem st0 s ==>
        read (memory :> bytes64 (word_add ho (word 112))) s = mark_of st0 /\
        read (memory :> bytes32 (word_add ho (word 348))) s = top_of st0 /\
        read (memory :> bytes64 (word_add ho (word 400))) s = sp_of st0) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13; R14] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 64), 64)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     (!st0 v s0 s1. ho_mem st0 s0 /\
        read (memory :> bytes64 (word_add ho (word 400))) s1 = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13; R14] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 64), 64)] ,,
         MAYCHANGE [memory :> bytes64 (word_add ho (word 400))] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem (sp_set st0 v) s1) /\
     (!s0 s1. MAYCHANGE [memory :> bytes64 (word_add ho (word 400))] s0 s1 ==> ws_frame s0 s1) /\
     nonoverlapping (word (pc + 0x1c5d), 2646) (word_sub stackpointer (word 64), 72) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 64), 72) /\
     nonoverlapping (word (pc + 0x1c5d), 2646) (ho, 456) /\
     nonoverlapping (word pc, 11816) (ho, 456) /\
     nonoverlapping (ho, 456) (word_sub stackpointer (word 64), 72)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x1c5d) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem st s)
           (\s. let res = ho_unify_wrapper_spec mark_of top_of sp_of sp_set undo_f unify_rec_f st a b in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (64 + st_sz)), 64 + st_sz)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ho_unify_wrapper_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `R12`; `R13`; `R14`] THEN
  ABBREV_TAC `mark:int64 = (mark_of:A->int64) st` THEN
  ABBREV_TAC `saved_top:int32 = (top_of:A->int32) st` THEN
  ABBREV_TAC `saved_sp:int64 = (sp_of:A->int64) st` THEN
  ABBREV_TAC `ur:int64#A = (unify_rec_f:A->int32->int32->int32->int32->int64#A) st a b (word 0) (word 0)` THEN
  ABBREV_TUPLE_TAC "ur" ["urc"; "st1"] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x1c87`
   `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
        read RSP s = word_sub stackpointer (word 40) /\
        read RAX s = urc /\
        read RBX s = ho /\ read RBP s = rbp0 /\
        read R12 s = mark /\ read R13 s = word_zx saved_top /\ read R14 s = saved_sp /\ read R15 s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        ho_mem st1 s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x1cb8`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 48) /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x1c87) /\
          read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\ read ECX s = word 0 /\ read R8D s = word 0 /\
          read RBX s = ho /\ read RBP s = rbp0 /\
          read R12 s = mark /\ read R13 s = word_zx saved_top /\ read R14 s = saved_sp /\ read R15 s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ho_mem st s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_UNIFY) THEN
      SUBGOAL_THEN `read (memory :> bytes64 (word_add ho (word 112))) s0 = mark /\
                    read (memory :> bytes32 (word_add ho (word 348))) s0 = saved_top /\
                    read (memory :> bytes64 (word_add ho (word 400))) s0 = saved_sp` STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["mark"; "saved_top"; "saved_sp"] THEN
       FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `mark_of:A->int64`)) (concl th) then
         MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC else fail()); ALL_TAC] THEN
      ABBREV_TAC `pc_un = pc + 0x1c5d` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_UNIFY_EXEC (1--12) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_un" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `word 64:int64`)) (concl pth) &&
                not (can (find_term ((=) `sp_set:A->int64->A`)) (concl pth)) &&
                can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
               ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `64`
             else fail()) THEN NO_TAC) THEN
      (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN
       SUBGOAL_THEN `word_sub (stackpointer:int64) (word 64) = word_add (word_sub stackpointer (word (64 + st_sz))) (word st_sz)`
         (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
       [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
       SAFE_MONOTONE_MAYCHANGE_TAC);
      FIRST_ASSUM (fun cth ->
        if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_unify_rec_contract")) (concl cth) then
          let uc = SPECL [`st:A`; `a:int32`; `b:int32`; `word 0:int32`; `word 0:int32`;
                          `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x1c87):int64`;
                          `ho:int64`; `rbp0:int64`; `mark:int64`; `word_zx (saved_top:int32):int64`;
                          `saved_sp:int64`; `r15_0:int64`]
                         (REWRITE_RULE[ho_unify_rec_contract] cth) in
          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE uc))
        else fail()) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS; WORD_SUB_SUB_NORM] THEN
        SUBGOAL_THEN `word_sub (stackpointer:int64) (word (48 + st_sz)) = word_add (word_sub stackpointer (word (64 + st_sz))) (word 16)`
          (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
        [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
        SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS; WORD_SUB_SUB_NORM]) THEN
        NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["urc"; "st1"; "ur"] THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `tcalc_x86_ho_mc`)) (concl h) then
                 MP_TAC (SPECL [`s0:x86state`; `s1:x86state`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
               else fail()) THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `word 32:int64`)) (concl h) && can (find_term ((=) `word 48:int64`)) (concl h) then
                 W (fun (_, w) ->
                   let a_tm = rand (rand (lhand (lhs w))) in
                   MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
               else fail()) THEN NO_TAC)
      ]
    ];
    ASM_CASES_TAC `urc:int64 = word 1` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_UNIFY) THEN
      ABBREV_TAC `pc_un = pc + 0x1c5d` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_un + 0x02a)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_un" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_UNIFY_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_UNIFY_EXEC (3--8) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `word 64:int64`)) (concl pth) &&
                not (can (find_term ((=) `sp_set:A->int64->A`)) (concl pth)) &&
                can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
               ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x1ca7`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 56) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = urc /\
            read RBP s = rbp0 /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ho_mem (undo_f (sp_set st1 saved_sp) mark saved_top) s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc:num`
         `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
              read RSP s = word_sub stackpointer (word 64) /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x1ca7) /\
              read RDI s = ho /\ read RSI s = mark /\ read EDX s = saved_top /\
              read RBX s = ho /\ read RBP s = rbp0 /\
              read R12 s = mark /\ read R13 s = word_zx saved_top /\ read R14 s = saved_sp /\ read R15 s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = urc /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              ho_mem (sp_set st1 saved_sp) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_UNIFY) THEN
          ABBREV_TAC `pc_un = pc + 0x1c5d` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_un + 0x02a)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_un" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_UNIFY_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_UNIFY_EXEC (3--9) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_un" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `sp_set:A->int64->A`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN
                   REPEAT CONJ_TAC THEN
                   TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                   STACK_MAYCHANGE_TAC `64`
                 else fail()) THEN NO_TAC) THEN
          (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN
           SUBGOAL_THEN `word_sub (stackpointer:int64) (word 64) = word_add (word_sub stackpointer (word (64 + st_sz))) (word st_sz)`
             (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
           [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
           MATCH_MP_TAC HO_WS_FRAME_LIFT THEN
           EXISTS_TAC `MAYCHANGE [memory :> bytes64 (word_add ho (word 400))]` THEN
           CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC]);
          FIRST_ASSUM (fun cth ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_undo_contract")) (concl cth) then
              let uc = SPECL [`(sp_set:A->int64->A) st1 saved_sp`; `mark:int64`; `saved_top:int32`;
                              `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x1ca7):int64`;
                              `ho:int64`; `rbp0:int64`; `mark:int64`; `word_zx (saved_top:int32):int64`;
                              `saved_sp:int64`; `r15_0:int64`]
                             (REWRITE_RULE[ho_undo_contract] cth) in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE uc))
            else fail()) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
            SUBGOAL_THEN `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                           MAYCHANGE SOME_FLAGS ,,
                           MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), st_sz)] ,,
                           ws_frame ,, MAYCHANGE [events]) s0 s1` (ASSUME_TAC o REWRITE_RULE[SOME_FLAGS]) THENL
            [REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
            TRY (FIRST_ASSUM (fun h ->
                   if is_forall (concl h) && can (find_term ((=) `tcalc_x86_ho_mc`)) (concl h) then
                     MP_TAC (SPECL [`s0:x86state`; `s1:x86state`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
                   else fail()) THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun h ->
                   if is_forall (concl h) && can (find_term ((=) `word 32:int64`)) (concl h) && can (find_term ((=) `word 48:int64`)) (concl h) then
                     W (fun (_, w) ->
                       let a_tm = rand (rand (lhand (lhs w))) in
                       MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
                   else fail()) THEN NO_TAC)
          ]
        ];
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_UNIFY) THEN
        ABBREV_TAC `pc_un = pc + 0x1c5d` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_un + 0x04a)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_un" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_UNIFY_EXEC (1--8) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 64:int64`)) (concl pth) &&
                  not (can (find_term ((=) `sp_set:A->int64->A`)) (concl pth)) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ]
  ]);;

let HO_UNIFY_SOUND_ROLLBACK = prove
 (`!(mark_of:A->int64) (top_of:A->int32) (sp_of:A->int64) (sp_set:A->int64->A)
    (undo_f:A->int64->int32->A)
    (unify_rec_f:A->int32->int32->int32->int32->int64#A)
    (st:A) (a:int32) (b:int32).
     ~(FST (unify_rec_f st a b (word 0) (word 0)) = word 1)
     ==> SND (ho_unify_wrapper_spec mark_of top_of sp_of sp_set undo_f unify_rec_f st a b) =
         undo_f (sp_set (SND (unify_rec_f st a b (word 0) (word 0))) (sp_of st)) (mark_of st) (top_of st)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ho_unify_wrapper_spec; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[SND]);;

let TCALC_X86_HO_UNIFY_REC_DEPTH = prove
 (`!pc ho a b lam_depth depth depth_lim stackpointer returnaddress.
     val depth_lim < val depth
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x1c5d)) tcalc_x86_ho_unify_mc /\
                read RIP s = word (pc + 0x1cb8) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\
                read ECX s = lam_depth /\ read R8D s = depth /\
                read (memory :> bytes32 (word_add ho (word 440))) s = depth_lim)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 0xfffffffffffffff9)
           (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_un = pc + 0x1c5d` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_un + 0x05b)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_un" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_UNIFY_EXEC (1--2) THEN
  RESOLVE_RIP_TAC[CMP32_CF_EQ; JA_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_UNIFY_EXEC (3--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_UNIFY_REC_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x1c5d)) tcalc_x86_ho_unify_mc /\
            read RIP s = word (pc + 0x2699) /\
            read RSP s = word_sub stackpointer (word 632) /\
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
  ABBREV_TAC `pc_un = pc + 0x1c5d` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_un + 0xa3c)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_un" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_UNIFY_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Slice 21: Complete entry-to-ret proof of tcalc_x86_ho_separated (150B)    *)
(* ========================================================================= *)

let ho_sep_apart_loop_spec = new_recursive_definition num_RECURSION
 `(ho_sep_apart_loop_spec 0 (same_f:A->int32->int32->int32->int64#A)
     (al_v:num->int32) (ar:num->int32) (i:num) (st:A) = (word 1:int64, st)) /\
  (ho_sep_apart_loop_spec (SUC rem_n) same_f al_v ar i st =
     let r = same_f st (al_v i) (ar i) (word 0) in
     if ival (FST r) < &0 then r
     else if FST r = word 1 then (word 0:int64, SND r)
     else ho_sep_apart_loop_spec rem_n same_f al_v ar (SUC i) (SND r))`;;

let ho_sep_ds_loop_spec = new_recursive_definition num_RECURSION
 `(ho_sep_ds_loop_spec 0 (same_f:A->int32->int32->int32->int64#A)
     (dl_v:num->int32) (dr:num->int32) (dlive:num->int32)
     (napart:num) (al_v:num->int32) (ar:num->int32) (i:num) (st:A) =
     ho_sep_apart_loop_spec napart same_f al_v ar 0 st) /\
  (ho_sep_ds_loop_spec (SUC rem_n) same_f dl_v dr dlive napart al_v ar i st =
     if dlive i = word 0 then
       ho_sep_ds_loop_spec rem_n same_f dl_v dr dlive napart al_v ar (SUC i) st
     else
       let r = same_f st (dl_v i) (dr i) (word 0) in
       if ival (FST r) < &0 then r
       else if FST r = word 1 then (word 0:int64, SND r)
       else ho_sep_ds_loop_spec rem_n same_f dl_v dr dlive napart al_v ar (SUC i) (SND r))`;;

let ho_separated_spec = new_definition
 `ho_separated_spec (same_f:A->int32->int32->int32->int64#A)
     (nds:num) (dl_v:num->int32) (dr:num->int32) (dlive:num->int32)
     (napart:num) (al_v:num->int32) (ar:num->int32) (st:A) =
     ho_sep_ds_loop_spec nds same_f dl_v dr dlive napart al_v ar 0 st`;;

let TCALC_X86_HO_SEP_APART_LOOP = prove
 (`!(rem_n:num) (pc:num) (ho:int64) (st_sz:num) (napart:int64) (i:num)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (al_v:num->int32) (ar:num->int32)
    (same_f:A->int32->int32->int32->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     i + rem_n = val napart /\
     is_mem_ws_frame ws_frame /\
     ho_same_contract pc ho st_sz same_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word (32 + st_sz)), st_sz)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 24) \/ a = word_sub stackpointer (word 16) \/
                 a = word_sub stackpointer (word 8) \/ a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (32 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!st0 j s. ho_mem st0 s /\ j < val napart ==>
        let ap = read (memory :> bytes64 (word_add ho (word 56))) s in
        read (memory :> bytes32 (word_add ap (word (8 * j)))) s = al_v j /\
        read (memory :> bytes32 (word_add ap (word (8 * j + 4)))) s = ar j) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 32), 8)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     nonoverlapping (word (pc + 0x26b3), 150) (word_sub stackpointer (word 32), 40) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 32), 40)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x2707) /\
                read RSP s = word_sub stackpointer (word 24) /\
                read RBX s = ho /\ read R12 s = word i /\ read R13 s = napart /\
                read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_mem st s)
           (\s. let res = ho_sep_apart_loop_spec rem_n same_f al_v ar i st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (32 + st_sz)), 8 + st_sz)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ho_sep_apart_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    SUBGOAL_THEN `word i:int64 = napart` SUBST_ALL_TAC THENL
    [REWRITE_TAC[REWRITE_RULE[ADD_CLAUSES] (ASSUME `i + 0 = val (napart:int64)`); WORD_VAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
    ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x054)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
              can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
             ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
           else fail()) THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC;
    SUBGOAL_THEN `i < val (napart:int64) /\ val (word i:int64) = i` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `napart:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
     CONJ_TAC THENL [SAFE_ARITH_TAC; REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ABBREV_TAC `sr:int64#A = (same_f:A->int32->int32->int32->int64#A) st ((al_v:num->int32) (i:num)) ((ar:num->int32) (i:num)) (word 0)` THEN
    ABBREV_TUPLE_TAC "sr" ["src"; "st1"] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x2723`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 24) /\
          read RAX s = src /\
          read RBX s = ho /\ read R12 s = word i /\ read R13 s = napart /\
          read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ho_mem st1 s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x0ec9`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 32) /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0x2723) /\
            read RDI s = ho /\ read ESI s = al_v i /\ read EDX s = ar i /\ read ECX s = word 0 /\
            read RBX s = ho /\ read R12 s = word i /\ read R13 s = napart /\
            read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ho_mem st s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
        ABBREV_TAC `ap_p = read (memory :> bytes64 (word_add ho (word 56))) s0` THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) &&
             can (find_term ((=) `al_v:num->int32`)) (concl th) then
            STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; ASSUME `read (memory :> bytes64 (word_add ho (word 56))) s0 = ap_p`]
              (MP (SPECL [`st:A`; `i:num`; `s0:x86state`] th) (CONJ (ASSUME `(ho_mem:A->x86state->bool) st s0`) (ASSUME `i < val (napart:int64)`))))
          else fail()) THEN
        ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x054)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        SUBGOAL_THEN `word_add (word_add ap_p (word (8 * i))) (word 4) =
                      word_add ap_p (word (8 * i + 4))` ASSUME_TAC THENL
        [REWRITE_TAC[HO_WORD_ADD_4_MUL_8]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--8) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL; HO_WORD_ADD_4_MUL_8] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `32`)) THEN REWRITE_TAC (stack_frame_rews `32`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        (SUBGOAL_THEN `word_sub (stackpointer:int64) (word 32) = word_add (word_sub stackpointer (word (32 + st_sz))) (word st_sz)`
           (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
         [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
         SAFE_MONOTONE_MAYCHANGE_TAC);
        FIRST_ASSUM (fun cth ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_same_contract")) (concl cth) then
            let sc = SPECL [`st:A`; `(al_v:num->int32) i`; `(ar:num->int32) i`; `word 0:int32`;
                            `word_sub (stackpointer:int64) (word 32)`; `word (pc + 0x2723):int64`;
                            `ho:int64`; `rbp0:int64`; `word i:int64`; `napart:int64`; `r14_0:int64`; `r15_0:int64`]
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
                    can (find_term ((=) `word 24:int64`)) (concl h) then
                   W (fun (_, w) ->
                     let a_tm = rand (rand (lhand (lhs w))) in
                     MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
                 else fail()) THEN NO_TAC)
        ]
      ];
      ASM_CASES_TAC `ival (src:int64) < &0` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
        ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x070)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--6) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        ASM_CASES_TAC `src:int64 = word 1` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
          ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x070)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (5--9) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                    can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 else fail()) THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x2707`
           `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RSP s = word_sub stackpointer (word 24) /\
                read RBX s = ho /\ read R12 s = word (SUC i) /\ read R13 s = napart /\
                read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_mem st1 s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
            ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x070)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (5--6) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
            REPEAT CONJ_TAC THEN
            TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun pth ->
                   if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                      can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                     MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                     ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                   else fail()) THEN NO_TAC) THEN
            SAFE_MONOTONE_MAYCHANGE_TAC;
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `ho:int64`; `st_sz:num`; `napart:int64`; `SUC i`;
               `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
               `al_v:num->int32`; `ar:num->int32`; `same_f:A->int32->int32->int32->int64#A`;
               `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st1:A`]) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC]
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_HO_SEP_DS_LOOP = prove
 (`!(rem_n:num) (pc:num) (ho:int64) (st_sz:num) (nds:int64) (napart:int64) (i:num)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (dl_v:num->int32) (dr:num->int32) (dlive:num->int32) (al_v:num->int32) (ar:num->int32)
    (same_f:A->int32->int32->int32->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     i + rem_n = val nds /\
     is_mem_ws_frame ws_frame /\
     ho_same_contract pc ho st_sz same_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word (32 + st_sz)), st_sz)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 24) \/ a = word_sub stackpointer (word 16) \/
                 a = word_sub stackpointer (word 8) \/ a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (32 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!st0 s. ho_mem st0 s ==>
        read (memory :> bytes64 (word_add ho (word 136))) s = napart) /\
     (!st0 j s. ho_mem st0 s /\ j < val nds ==>
        let ds = read (memory :> bytes64 (word_add ho (word 64))) s in
        let off = word_shl (word j:int64) 4 in
        read (memory :> bytes32 (word_add ds off)) s = dl_v j /\
        read (memory :> bytes32 (word_add (word_add ds off) (word 4))) s = dr j /\
        read (memory :> bytes32 (word_add (word_add ds off) (word 8))) s = dlive j) /\
     (!st0 j s. ho_mem st0 s /\ j < val napart ==>
        let ap = read (memory :> bytes64 (word_add ho (word 56))) s in
        read (memory :> bytes32 (word_add ap (word (8 * j)))) s = al_v j /\
        read (memory :> bytes32 (word_add ap (word (8 * j + 4)))) s = ar j) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 32), 8)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     nonoverlapping (word (pc + 0x26b3), 150) (word_sub stackpointer (word 32), 40) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 32), 40)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x26c5) /\
                read RSP s = word_sub stackpointer (word 24) /\
                read RBX s = ho /\ read R12 s = word i /\ read R13 s = nds /\
                read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_mem st s)
           (\s. let res = ho_sep_ds_loop_spec rem_n same_f dl_v dr dlive (val napart) al_v ar i st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (32 + st_sz)), 8 + st_sz)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ho_sep_ds_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    (* Base case: i = val nds -> transition to apart loop at pc + 0x2707 *)
    SUBGOAL_THEN `word i:int64 = nds` SUBST_ALL_TAC THENL
    [REWRITE_TAC[REWRITE_RULE[ADD_CLAUSES] (ASSUME `i + 0 = val (nds:int64)`); WORD_VAL]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x2707`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 24) /\
          read RBX s = ho /\ read R12 s = word 0 /\ read R13 s = napart /\
          read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ho_mem st s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
      SUBGOAL_THEN `read (memory :> bytes64 (word_add ho (word 136))) s0 = napart` ASSUME_TAC THENL
      [FIRST_ASSUM (fun th -> if is_forall (concl th) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) &&
          can (find_term ((=) `word 136:int64`)) (concl th) then
         ACCEPT_TAC (MP (SPECL [`st:A`; `s0:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st s0`)) else fail()); ALL_TAC] THEN
      ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x012)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
      REPEAT CONJ_TAC THEN
      TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
               ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      MP_TAC (SPECL [`val (napart:int64)`; `pc:num`; `ho:int64`; `st_sz:num`; `napart:int64`; `0`;
                     `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                     `al_v:num->int32`; `ar:num->int32`; `same_f:A->int32->int32->int32->int64#A`;
                     `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st:A`]
                    TCALC_X86_HO_SEP_APART_LOOP) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_ACCEPT_TAC SUBSUMED_REFL;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
        REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
      ]
    ];
    (* Inductive step: i < val nds *)
    SUBGOAL_THEN `i < val (nds:int64) /\ val (word i:int64) = i` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `nds:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
     CONJ_TAC THENL [SAFE_ARITH_TAC; REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ASM_CASES_TAC `(dlive:num->int32) i = word 0` THENL [
      (* Dead diseq: skip *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x26c5`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 24) /\
            read RBX s = ho /\ read R12 s = word (SUC i) /\ read R13 s = nds /\
            read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ho_mem st s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
        ABBREV_TAC `ds_p = read (memory :> bytes64 (word_add ho (word 64))) s0` THEN
        SUBGOAL_THEN
          `word_add ds_p (word (1 * val (word_shl (word i:int64) 4) + 8)) =
           word_add (word_add ds_p (word_shl (word i) 4)) (word 8) /\
           word_add ds_p (word (1 * val (word_shl (word i:int64) 4) + 4)) =
           word_add (word_add ds_p (word_shl (word i) 4)) (word 4) /\
           word_add ds_p (word (1 * val (word_shl (word i:int64) 4))) =
           word_add ds_p (word_shl (word i) 4)` STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[MULT_CLAUSES; WORD_ADD; WORD_VAL; WORD_ADD_ASSOC]; ALL_TAC] THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) &&
             can (find_term ((=) `dlive:num->int32`)) (concl th) then
            STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; ASSUME `read (memory :> bytes64 (word_add ho (word 64))) s0 = ds_p`]
              (MP (SPECL [`st:A`; `i:num`; `s0:x86state`] th) (CONJ (ASSUME `(ho_mem:A->x86state->bool) st s0`) (ASSUME `i < val (nds:int64)`))))
          else fail()) THEN
        ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x012)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--7) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (8--9) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `ho:int64`; `st_sz:num`; `nds:int64`; `napart:int64`; `SUC i`;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
           `dl_v:num->int32`; `dr:num->int32`; `dlive:num->int32`; `al_v:num->int32`; `ar:num->int32`;
           `same_f:A->int32->int32->int32->int64#A`;
           `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st:A`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC]
      ];
      (* Live diseq: call .Lho_same_rec *)
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `sr:int64#A = (same_f:A->int32->int32->int32->int64#A) st ((dl_v:num->int32) (i:num)) ((dr:num->int32) (i:num)) (word 0)` THEN
      ABBREV_TUPLE_TAC "sr" ["src"; "st1"] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x26ed`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 24) /\
            read RAX s = src /\
            read RBX s = ho /\ read R12 s = word i /\ read R13 s = nds /\
            read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ho_mem st1 s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0ec9`
         `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
              read RSP s = word_sub stackpointer (word 32) /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0x26ed) /\
              read RDI s = ho /\ read ESI s = dl_v i /\ read EDX s = dr i /\ read ECX s = word 0 /\
              read RBX s = ho /\ read R12 s = word i /\ read R13 s = nds /\
              read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              ho_mem st s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
          ABBREV_TAC `ds_p = read (memory :> bytes64 (word_add ho (word 64))) s0` THEN
          SUBGOAL_THEN
            `word_add ds_p (word (1 * val (word_shl (word i:int64) 4) + 8)) =
             word_add (word_add ds_p (word_shl (word i) 4)) (word 8) /\
             word_add ds_p (word (1 * val (word_shl (word i:int64) 4) + 4)) =
             word_add (word_add ds_p (word_shl (word i) 4)) (word 4) /\
             word_add ds_p (word (1 * val (word_shl (word i:int64) 4))) =
             word_add ds_p (word_shl (word i) 4)` STRIP_ASSUME_TAC THENL
          [REWRITE_TAC[MULT_CLAUSES; WORD_ADD; WORD_VAL; WORD_ADD_ASSOC]; ALL_TAC] THEN
          FIRST_ASSUM (fun th ->
            if is_forall (concl th) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) &&
               can (find_term ((=) `dlive:num->int32`)) (concl th) then
              STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; ASSUME `read (memory :> bytes64 (word_add ho (word 64))) s0 = ds_p`]
                (MP (SPECL [`st:A`; `i:num`; `s0:x86state`] th) (CONJ (ASSUME `(ho_mem:A->x86state->bool) st s0`) (ASSUME `i < val (nds:int64)`))))
            else fail()) THEN
          ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x012)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--7) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (8--12) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `32`)) THEN REWRITE_TAC (stack_frame_rews `32`) THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                    can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 else fail()) THEN NO_TAC) THEN
          (SUBGOAL_THEN `word_sub (stackpointer:int64) (word 32) = word_add (word_sub stackpointer (word (32 + st_sz))) (word st_sz)`
             (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
           [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
           SAFE_MONOTONE_MAYCHANGE_TAC);
          FIRST_ASSUM (fun cth ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_same_contract")) (concl cth) then
              let sc = SPECL [`st:A`; `(dl_v:num->int32) i`; `(dr:num->int32) i`; `word 0:int32`;
                              `word_sub (stackpointer:int64) (word 32)`; `word (pc + 0x26ed):int64`;
                              `ho:int64`; `rbp0:int64`; `word i:int64`; `nds:int64`; `r14_0:int64`; `r15_0:int64`]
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
                      can (find_term ((=) `word 24:int64`)) (concl h) then
                     W (fun (_, w) ->
                       let a_tm = rand (rand (lhand (lhs w))) in
                       MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
                   else fail()) THEN NO_TAC)
          ]
        ];
        ASM_CASES_TAC `ival (src:int64) < &0` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
          ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x03a)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--6) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                    can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 else fail()) THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          ASM_CASES_TAC `src:int64 = word 1` THENL [
            ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
            ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x03a)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (5--9) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (FIRST_ASSUM (fun pth ->
                   if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                      can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                     MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                     ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                   else fail()) THEN NO_TAC) THEN
            SAFE_MONOTONE_MAYCHANGE_TAC;
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x26c5`
             `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                  read RSP s = word_sub stackpointer (word 24) /\
                  read RBX s = ho /\ read R12 s = word (SUC i) /\ read R13 s = nds /\
                  read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  ho_mem st1 s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
              ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_sp + 0x03a)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sp" THEN WORD_PC_TAC; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (3--4) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (5--6) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
              REPEAT CONJ_TAC THEN
              TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (fun pth ->
                     if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
                        can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                       MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                       ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                     else fail()) THEN NO_TAC) THEN
              SAFE_MONOTONE_MAYCHANGE_TAC;
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`pc:num`; `ho:int64`; `st_sz:num`; `nds:int64`; `napart:int64`; `SUC i`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                 `dl_v:num->int32`; `dr:num->int32`; `dlive:num->int32`; `al_v:num->int32`; `ar:num->int32`;
                 `same_f:A->int32->int32->int32->int64#A`;
                 `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st1:A`]) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC]
            ]
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_HO_SEPARATED_CORRECT = prove
 (`!(pc:num) (ho:int64) (st_sz:num) (nds:int64) (napart:int64)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (dl_v:num->int32) (dr:num->int32) (dlive:num->int32) (al_v:num->int32) (ar:num->int32)
    (same_f:A->int32->int32->int32->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     is_mem_ws_frame ws_frame /\
     ho_same_contract pc ho st_sz same_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word (32 + st_sz)), st_sz)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 24) \/ a = word_sub stackpointer (word 16) \/
                 a = word_sub stackpointer (word 8) \/ a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (32 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!st0 s. ho_mem st0 s ==>
        read (memory :> bytes64 (word_add ho (word 416))) s = nds /\
        read (memory :> bytes64 (word_add ho (word 136))) s = napart) /\
     (!st0 j s. ho_mem st0 s /\ j < val nds ==>
        let ds = read (memory :> bytes64 (word_add ho (word 64))) s in
        let off = word_shl (word j:int64) 4 in
        read (memory :> bytes32 (word_add ds off)) s = dl_v j /\
        read (memory :> bytes32 (word_add (word_add ds off) (word 4))) s = dr j /\
        read (memory :> bytes32 (word_add (word_add ds off) (word 8))) s = dlive j) /\
     (!st0 j s. ho_mem st0 s /\ j < val napart ==>
        let ap = read (memory :> bytes64 (word_add ho (word 56))) s in
        read (memory :> bytes32 (word_add ap (word (8 * j)))) s = al_v j /\
        read (memory :> bytes32 (word_add ap (word (8 * j + 4)))) s = ar j) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 32), 32)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     nonoverlapping (word (pc + 0x26b3), 150) (word_sub stackpointer (word 32), 40) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 32), 40) /\
     nonoverlapping (ho, 456) (word_sub stackpointer (word 32), 40)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x26b3) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem st s)
           (\s. let res = ho_separated_spec same_f (val nds) dl_v dr dlive (val napart) al_v ar st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (32 + st_sz)), 32 + st_sz)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ho_separated_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `R12`; `R13`] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x26c5`
   `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
        read RSP s = word_sub stackpointer (word 24) /\
        read RBX s = ho /\ read R12 s = word 0 /\ read R13 s = nds /\
        read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        ho_mem st s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_SEPARATED) THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add ho (word 416))) s0 = nds` ASSUME_TAC THENL
    [FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `word 416:int64`)) (concl th) then
       ACCEPT_TAC (CONJUNCT1 (MP (SPECL [`st:A`; `s0:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st s0`))) else fail()); ALL_TAC] THEN
    ABBREV_TAC `pc_sp = pc + 0x26b3` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_SEPARATED_EXEC (1--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_sp" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `32`)) THEN REWRITE_TAC (stack_frame_rews `32`) THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
              can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
             ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `32`
           else fail()) THEN NO_TAC) THEN
    (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `32`)) THEN REWRITE_TAC (stack_frame_rews `32`) THEN
     SUBGOAL_THEN `word_sub (stackpointer:int64) (word 32) = word_add (word_sub stackpointer (word (32 + st_sz))) (word st_sz)`
       (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
     SAFE_MONOTONE_MAYCHANGE_TAC);
    MP_TAC (SPECL [`val (nds:int64)`; `pc:num`; `ho:int64`; `st_sz:num`; `nds:int64`; `napart:int64`; `0`;
                   `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                   `dl_v:num->int32`; `dr:num->int32`; `dlive:num->int32`; `al_v:num->int32`; `ar:num->int32`;
                   `same_f:A->int32->int32->int32->int64#A`;
                   `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st:A`]
                  TCALC_X86_HO_SEP_DS_LOOP) THEN
    ANTS_TAC THENL [
      ASM_REWRITE_TAC[ADD_CLAUSES; SOME_FLAGS] THEN CONJ_TAC THENL [
        REPEAT STRIP_TAC THEN
        FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `word 416:int64`)) (concl th) then
          ACCEPT_TAC (CONJUNCT2 (MP (SPECL [`st0:A`; `s:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st0 s`))) else fail());
        REPEAT STRIP_TAC THEN FIRST_ASSUM (fun pth ->
          if is_forall (concl pth) && can (find_term ((=) `word 32:int64`)) (concl pth) &&
             can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
            MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
            ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `32`
          else fail())
      ];
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
        REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 22: Complete entry-to-ret proof of tcalc_x86_ho_possible (86B)      *)
(* ========================================================================= *)

let ho_possible_spec = new_definition
 `ho_possible_spec
    (mark_of:A->int64) (top_of:A->int32) (sp_of:A->int64) (sp_set:A->int64->A)
    (undo_f:A->int64->int32->A)
    (unify_f:A->int32->int32->int64#A)
    (sep_f:A->int64#A)
    (st:A) (a:int32) (b:int32) : int64#A =
    let mark = mark_of st in
    let saved_top = top_of st in
    let saved_sp = sp_of st in
    let ur = unify_f st a b in
    let res = if FST ur = word 1 then sep_f (SND ur) else ur in
    (FST res, undo_f (sp_set (SND res) saved_sp) mark saved_top)`;;

let TCALC_X86_HO_POSSIBLE_CORRECT = prove
 (`!(pc:num) (ho:int64) (st_sz:num) (a:int32) (b:int32)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (mark_of:A->int64) (top_of:A->int32) (sp_of:A->int64) (sp_set:A->int64->A)
    (undo_f:A->int64->int32->A)
    (unify_f:A->int32->int32->int64#A)
    (sep_f:A->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     is_mem_ws_frame ws_frame /\
     ho_unify_contract pc ho st_sz unify_f ho_mem ws_frame /\
     ho_separated_contract pc ho st_sz sep_f ho_mem ws_frame /\
     ho_undo_contract pc ho undo_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), st_sz)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 40) \/ a = word_sub stackpointer (word 32) \/
                 a = word_sub stackpointer (word 24) \/ a = word_sub stackpointer (word 16) \/
                 a = word_sub stackpointer (word 8) \/ a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!st0 s. ho_mem st0 s ==>
        read (memory :> bytes64 (word_add ho (word 112))) s = mark_of st0 /\
        read (memory :> bytes32 (word_add ho (word 348))) s = top_of st0 /\
        read (memory :> bytes64 (word_add ho (word 400))) s = sp_of st0) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13; R14; R15] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     (!st0 v s0 s1. ho_mem st0 s0 /\
        read (memory :> bytes64 (word_add ho (word 400))) s1 = v /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13; R14; R15] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48)] ,,
         MAYCHANGE [memory :> bytes64 (word_add ho (word 400))] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem (sp_set st0 v) s1) /\
     (!s0 s1. MAYCHANGE [memory :> bytes64 (word_add ho (word 400))] s0 s1 ==> ws_frame s0 s1) /\
     nonoverlapping (word (pc + 0x2749), 86) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (word (pc + 0x2749), 86) (ho, 456) /\
     nonoverlapping (word pc, 11816) (ho, 456) /\
     nonoverlapping (ho, 456) (word_sub stackpointer (word 48), 56)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x2749) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem st s)
           (\s. let res = ho_possible_spec mark_of top_of sp_of sp_set undo_f unify_f sep_f st a b in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), 48 + st_sz)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ho_possible_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `R12`; `R13`; `R14`; `R15`] THEN
  ABBREV_TAC `mark:int64 = (mark_of:A->int64) st` THEN
  ABBREV_TAC `saved_top:int32 = (top_of:A->int32) st` THEN
  ABBREV_TAC `saved_sp:int64 = (sp_of:A->int64) st` THEN
  ABBREV_TAC `ur:int64#A = (unify_f:A->int32->int32->int64#A) st a b` THEN
  ABBREV_TUPLE_TAC "ur" ["urc"; "st1"] THEN
  ABBREV_TAC `res:int64#A = if urc = word 1 then (sep_f:A->int64#A) st1 else ur` THEN
  ABBREV_TUPLE_TAC "res" ["rc"; "st2"] THEN
  (* Phase 1: prologue + call unify -> pc + 0x276c *)
  ENSURES_SEQUENCE_TAC `pc + 0x277a`
   `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
        read RSP s = word_sub stackpointer (word 40) /\
        read RAX s = rc /\
        read RBX s = ho /\ read RBP s = rbp0 /\
        read R12 s = mark /\ read R13 s = word_zx saved_top /\ read R14 s = saved_sp /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        ho_mem st2 s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x276c`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RAX s = urc /\
          read RBX s = ho /\ read RBP s = rbp0 /\
          read R12 s = mark /\ read R13 s = word_zx saved_top /\ read R14 s = saved_sp /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ho_mem st1 s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x1c5d`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 48) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x276c) /\
            read RDI s = ho /\ read ESI s = a /\ read EDX s = b /\
            read RBX s = ho /\ read RBP s = rbp0 /\
            read R12 s = mark /\ read R13 s = word_zx saved_top /\ read R14 s = saved_sp /\ read R15 s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ho_mem st s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_POSSIBLE) THEN
        SUBGOAL_THEN `read (memory :> bytes64 (word_add ho (word 112))) s0 = mark /\
                      read (memory :> bytes32 (word_add ho (word 348))) s0 = saved_top /\
                      read (memory :> bytes64 (word_add ho (word 400))) s0 = saved_sp` STRIP_ASSUME_TAC THENL
        [MAP_EVERY EXPAND_TAC ["mark"; "saved_top"; "saved_sp"] THEN
         FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `mark_of:A->int64`)) (concl th) then
           MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC else fail()); ALL_TAC] THEN
        ABBREV_TAC `pc_po = pc + 0x2749` THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_POSSIBLE_EXEC (1--10) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_po" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
                  not (can (find_term ((=) `sp_set:A->int64->A`)) (concl pth)) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `48`
               else fail()) THEN NO_TAC) THEN
        (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN
         SUBGOAL_THEN `word_sub (stackpointer:int64) (word 48) = word_add (word_sub stackpointer (word (48 + st_sz))) (word st_sz)`
           (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
         [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
         SAFE_MONOTONE_MAYCHANGE_TAC);
        FIRST_ASSUM (fun cth ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_unify_contract")) (concl cth) then
            let uc = SPECL [`st:A`; `a:int32`; `b:int32`;
                            `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x276c):int64`;
                            `ho:int64`; `rbp0:int64`; `mark:int64`; `word_zx (saved_top:int32):int64`;
                            `saved_sp:int64`; `r15_0:int64`]
                           (REWRITE_RULE[ho_unify_contract] cth) in
            MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE uc))
          else fail()) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS; WORD_SUB_SUB_NORM] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS; WORD_SUB_SUB_NORM]) THEN
          NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["urc"; "st1"; "ur"] THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && can (find_term ((=) `tcalc_x86_ho_mc`)) (concl h) then
                   MP_TAC (SPECL [`s0:x86state`; `s1:x86state`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
                 else fail()) THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && can (find_term ((=) `word 40:int64`)) (concl h) then
                   W (fun (_, w) ->
                     let a_tm = rand (rand (lhand (lhs w))) in
                     MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
                 else fail()) THEN NO_TAC)
        ]
      ];
      (* Branch on urc = 1 -> call separated or skip *)
      ASM_CASES_TAC `urc:int64 = word 1` THENL [
        SUBGOAL_THEN `rc:int64 = FST ((sep_f:A->int64#A) st1) /\ st2:A = SND (sep_f st1)` STRIP_ASSUME_TAC THENL
        [MAP_EVERY UNABBREV_TAC ["rc"; "st2"; "res"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x26b3`
         `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
              read RSP s = word_sub stackpointer (word 48) /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x277a) /\
              read RDI s = ho /\
              read RBX s = ho /\ read RBP s = rbp0 /\
              read R12 s = mark /\ read R13 s = word_zx saved_top /\ read R14 s = saved_sp /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              ho_mem st1 s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_POSSIBLE) THEN
          ABBREV_TAC `pc_po = pc + 0x2749` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_po + 0x023)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_po" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_POSSIBLE_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_POSSIBLE_EXEC (3--4) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_po" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
                    not (can (find_term ((=) `sp_set:A->int64->A`)) (concl pth)) &&
                    can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `48`
                 else fail()) THEN NO_TAC) THEN
          (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN
           SUBGOAL_THEN `word_sub (stackpointer:int64) (word 48) = word_add (word_sub stackpointer (word (48 + st_sz))) (word st_sz)`
             (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
           [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
           SAFE_MONOTONE_MAYCHANGE_TAC);
          GHOST_INTRO_TAC `r15_c:int64` `read R15` THEN
          FIRST_ASSUM (fun cth ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_separated_contract")) (concl cth) then
              let sc = SPECL [`st1:A`;
                              `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x277a):int64`;
                              `ho:int64`; `rbp0:int64`; `mark:int64`; `word_zx (saved_top:int32):int64`;
                              `saved_sp:int64`; `r15_c:int64`]
                             (REWRITE_RULE[ho_separated_contract] cth) in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE sc))
            else fail()) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[SOME_FLAGS; WORD_SUB_SUB_NORM] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS; WORD_SUB_SUB_NORM]) THEN
            NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (FIRST_ASSUM (fun h ->
                   if is_forall (concl h) && can (find_term ((=) `tcalc_x86_ho_mc`)) (concl h) then
                     MP_TAC (SPECL [`s0:x86state`; `s1:x86state`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
                   else fail()) THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun h ->
                   if is_forall (concl h) && can (find_term ((=) `word 40:int64`)) (concl h) then
                     W (fun (_, w) ->
                       let a_tm = rand (rand (lhand (lhs w))) in
                       MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
                   else fail()) THEN NO_TAC)
          ]
        ];
        SUBGOAL_THEN `rc:int64 = urc /\ st2:A = st1` STRIP_ASSUME_TAC THENL
        [MAP_EVERY UNABBREV_TAC ["rc"; "st2"; "res"] THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_POSSIBLE) THEN
        ABBREV_TAC `pc_po = pc + 0x2749` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_po + 0x023)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_po" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_POSSIBLE_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_po" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
                  not (can (find_term ((=) `sp_set:A->int64->A`)) (concl pth)) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ];
    (* Phase 2: unconditionally restore ho_sp, call .Lho_undo, return rc *)
    ENSURES_SEQUENCE_TAC `pc + 0x2792`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RBP s = rbp0 /\ read R15 s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ho_mem (undo_f (sp_set st2 saved_sp) mark saved_top) s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc:num`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 48) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x2792) /\
            read RDI s = ho /\ read RSI s = mark /\ read EDX s = saved_top /\
            read RBX s = ho /\ read RBP s = rbp0 /\
            read R12 s = mark /\ read R13 s = word_zx saved_top /\ read R14 s = saved_sp /\ read R15 s = rc /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ho_mem (sp_set st2 saved_sp) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_POSSIBLE) THEN
        ABBREV_TAC `pc_po = pc + 0x2749` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_po + 0x031)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_po" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_POSSIBLE_EXEC (1--6) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_po" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `sp_set:A->int64->A`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 REPEAT CONJ_TAC THEN
                 TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                 STACK_MAYCHANGE_TAC `48`
               else fail()) THEN NO_TAC) THEN
        (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN
         SUBGOAL_THEN `word_sub (stackpointer:int64) (word 48) = word_add (word_sub stackpointer (word (48 + st_sz))) (word st_sz)`
           (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
         [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
         MATCH_MP_TAC HO_WS_FRAME_LIFT THEN
         EXISTS_TAC `MAYCHANGE [memory :> bytes64 (word_add ho (word 400))]` THEN
         CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC]);
        FIRST_ASSUM (fun cth ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_undo_contract")) (concl cth) then
            let uc = SPECL [`(sp_set:A->int64->A) st2 saved_sp`; `mark:int64`; `saved_top:int32`;
                            `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x2792):int64`;
                            `ho:int64`; `rbp0:int64`; `mark:int64`; `word_zx (saved_top:int32):int64`;
                            `saved_sp:int64`; `rc:int64`]
                           (REWRITE_RULE[ho_undo_contract] cth) in
            MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE uc))
          else fail()) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
          SUBGOAL_THEN `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                         MAYCHANGE SOME_FLAGS ,,
                         MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), st_sz)] ,,
                         ws_frame ,, MAYCHANGE [events]) s0 s1` (ASSUME_TAC o REWRITE_RULE[SOME_FLAGS]) THENL
          [REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && can (find_term ((=) `tcalc_x86_ho_mc`)) (concl h) then
                   MP_TAC (SPECL [`s0:x86state`; `s1:x86state`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
                 else fail()) THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && can (find_term ((=) `word 40:int64`)) (concl h) then
                   W (fun (_, w) ->
                     let a_tm = rand (rand (lhand (lhs w))) in
                     MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
                 else fail()) THEN NO_TAC)
        ]
      ];
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_POSSIBLE) THEN
      ABBREV_TAC `pc_po = pc + 0x2749` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_po + 0x049)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_po" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_POSSIBLE_EXEC (1--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
                not (can (find_term ((=) `sp_set:A->int64->A`)) (concl pth)) &&
                can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
               ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

let HO_POSSIBLE_RESTORES_BINDINGS = prove
 (`!(mark_of:A->int64) (top_of:A->int32) (sp_of:A->int64) (sp_set:A->int64->A)
    (undo_f:A->int64->int32->A)
    (unify_f:A->int32->int32->int64#A) (sep_f:A->int64#A)
    (st:A) (a:int32) (b:int32).
     let res = if FST (unify_f st a b) = word 1 then sep_f (SND (unify_f st a b)) else unify_f st a b in
     SND (ho_possible_spec mark_of top_of sp_of sp_set undo_f unify_f sep_f st a b) =
     undo_f (sp_set (SND res) (sp_of st)) (mark_of st) (top_of st)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ho_possible_spec; LET_DEF; LET_END_DEF; SND]);;

let () = Printf.printf "[PROVED] ho_unify (Slices 20..22 [0x1c5d..0x279f), 2,882B)\n%!";;
