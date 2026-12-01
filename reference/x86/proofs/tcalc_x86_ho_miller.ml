(* ========================================================================= *)
(* HOL Light / s2n-bignum machine-code verification of Miller pattern        *)
(* helpers, pair-projected occurs check, lambda wrapping, projection term    *)
(* synthesis, and scope-level / spine pruning-renaming:                      *)
(*   Slice 15: [0x122b .. 0x136e) ( 323B, .Lho_as_miller_flex)               *)
(*   Slice 16: [0x136e .. 0x14ca) ( 348B, .Lho_occurs_pair_mode)             *)
(*   Slice 17: [0x14ca .. 0x1517) (  77B, .Lho_wrap_lams)                    *)
(*   Slice 18: [0x1517 .. 0x1647) ( 304B, .Lho_build_proj)                   *)
(*   Slice 19: [0x1647 .. 0x1c5d) (1558B, .Lho_prune_rename)                 *)
(*                                                                           *)
(* Target: build/tcalc_x86_ho.o, 2,610 bytes total.                          *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Slice 15: .Lho_as_miller_flex [0x122b .. 0x136e) (323 bytes)              *)
(* ========================================================================= *)

let tcalc_x86_ho_as_miller_flex_mc =
  assert_elf_slice "tcalc_x86_ho_as_miller_flex_mc" tcalc_x86_core_object 0x122b
[
  0x53;                                                (* 0x122b (+0x000): push   %rbx *)
  0x55;                                                (* 0x122c (+0x001): push   %rbp *)
  0x41; 0x54;                                          (* 0x122d (+0x002): push   %r12 *)
  0x41; 0x55;                                          (* 0x122f (+0x004): push   %r13 *)
  0x41; 0x56;                                          (* 0x1231 (+0x006): push   %r14 *)
  0x41; 0x57;                                          (* 0x1233 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                              (* 0x1235 (+0x00a): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x1239 (+0x00e): mov    %rdi,%rbx *)
  0x89; 0x34; 0x24;                                    (* 0x123c (+0x011): mov    %esi,(%rsp) *)
  0x41; 0x89; 0xd4;                                    (* 0x123f (+0x014): mov    %edx,%r12d *)
  0x48; 0x89; 0x4c; 0x24; 0x08;                        (* 0x1242 (+0x017): mov    %rcx,0x8(%rsp) *)
  0x44; 0x89; 0xe0;                                    (* 0x1247 (+0x01c): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x2c; 0x80;                              (* 0x124a (+0x01f): lea    (%rax,%rax,4),%r13 *)
  0x49; 0xc1; 0xe5; 0x03;                              (* 0x124e (+0x023): shl    $0x3,%r13 *)
  0x4c; 0x03; 0x2b;                                    (* 0x1252 (+0x027): add    (%rbx),%r13 *)
  0x41; 0x0f; 0xb6; 0x45; 0x00;                        (* 0x1255 (+0x02a): movzbl 0x0(%r13),%eax *)
  0x83; 0xf8; 0x03;                                    (* 0x125a (+0x02f): cmp    $0x3,%eax *)
  0x0f; 0x84; 0xe7; 0x00; 0x00; 0x00;                  (* 0x125d (+0x032): je     0x134a (+0x11f) *)
  0x83; 0xf8; 0x04;                                    (* 0x1263 (+0x038): cmp    $0x4,%eax *)
  0x0f; 0x84; 0xde; 0x00; 0x00; 0x00;                  (* 0x1266 (+0x03b): je     0x134a (+0x11f) *)
  0x83; 0xf8; 0x00;                                    (* 0x126c (+0x041): cmp    $0x0,%eax *)
  0x0f; 0x85; 0xde; 0x00; 0x00; 0x00;                  (* 0x126f (+0x044): jne    0x1353 (+0x128) *)
  0x45; 0x8b; 0x75; 0x04;                              (* 0x1275 (+0x04a): mov    0x4(%r13),%r14d *)
  0x41; 0x83; 0xfe; 0x01;                              (* 0x1279 (+0x04e): cmp    $0x1,%r14d *)
  0x0f; 0x82; 0xd0; 0x00; 0x00; 0x00;                  (* 0x127d (+0x052): jb     0x1353 (+0x128) *)
  0x41; 0xff; 0xce;                                    (* 0x1283 (+0x058): dec    %r14d *)
  0x41; 0x83; 0xfe; 0x20;                              (* 0x1286 (+0x05b): cmp    $0x20,%r14d *)
  0x0f; 0x87; 0xc3; 0x00; 0x00; 0x00;                  (* 0x128a (+0x05f): ja     0x1353 (+0x128) *)
  0x49; 0x8b; 0x75; 0x18;                              (* 0x1290 (+0x065): mov    0x18(%r13),%rsi *)
  0x48; 0x89; 0xdf;                                    (* 0x1294 (+0x069): mov    %rbx,%rdi *)
  0xe8; 0x65; 0xee; 0xff; 0xff;                        (* 0x1297 (+0x06c): call   0x0101 (.Lho_is_apply) *)
  0x85; 0xc0;                                          (* 0x129c (+0x071): test   %eax,%eax *)
  0x0f; 0x84; 0xaf; 0x00; 0x00; 0x00;                  (* 0x129e (+0x073): je     0x1353 (+0x128) *)
  0x41; 0x8b; 0x45; 0x08;                              (* 0x12a4 (+0x079): mov    0x8(%r13),%eax *)
  0x89; 0x44; 0x24; 0x10;                              (* 0x12a8 (+0x07d): mov    %eax,0x10(%rsp) *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x12ac (+0x081): mov    0x8(%rbx),%rcx *)
  0x8b; 0x34; 0x81;                                    (* 0x12b0 (+0x085): mov    (%rcx,%rax,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x12b3 (+0x088): mov    %rbx,%rdi *)
  0x31; 0xd2;                                          (* 0x12b6 (+0x08b): xor    %edx,%edx *)
  0xe8; 0x06; 0xf9; 0xff; 0xff;                        (* 0x12b8 (+0x08d): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x12bd (+0x092): test   %rax,%rax *)
  0x0f; 0x88; 0x95; 0x00; 0x00; 0x00;                  (* 0x12c0 (+0x095): js     0x135b (+0x130) *)
  0x41; 0x89; 0xc7;                                    (* 0x12c6 (+0x09b): mov    %eax,%r15d *)
  0x48; 0x8d; 0x0c; 0x80;                              (* 0x12c9 (+0x09e): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x12cd (+0x0a2): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x12d1 (+0x0a6): add    (%rbx),%rcx *)
  0x0f; 0xb6; 0x01;                                    (* 0x12d4 (+0x0a9): movzbl (%rcx),%eax *)
  0x83; 0xf8; 0x03;                                    (* 0x12d7 (+0x0ac): cmp    $0x3,%eax *)
  0x74; 0x05;                                          (* 0x12da (+0x0af): je     0x12e1 (+0x0b6) *)
  0x83; 0xf8; 0x04;                                    (* 0x12dc (+0x0b1): cmp    $0x4,%eax *)
  0x75; 0x72;                                          (* 0x12df (+0x0b4): jne    0x1353 (+0x128) *)
  0x31; 0xed;                                          (* 0x12e1 (+0x0b6): xor    %ebp,%ebp *)
  0x44; 0x39; 0xf5;                                    (* 0x12e3 (+0x0b8): cmp    %r14d,%ebp *)
  0x73; 0x55;                                          (* 0x12e6 (+0x0bb): jae    0x133d (+0x112) *)
  0x8b; 0x44; 0x24; 0x10;                              (* 0x12e8 (+0x0bd): mov    0x10(%rsp),%eax *)
  0x8d; 0x44; 0x28; 0x01;                              (* 0x12ec (+0x0c1): lea    0x1(%rax,%rbp,1),%eax *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x12f0 (+0x0c5): mov    0x8(%rbx),%rcx *)
  0x8b; 0x34; 0x81;                                    (* 0x12f4 (+0x0c9): mov    (%rcx,%rax,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x12f7 (+0x0cc): mov    %rbx,%rdi *)
  0x31; 0xd2;                                          (* 0x12fa (+0x0cf): xor    %edx,%edx *)
  0xe8; 0xc2; 0xf8; 0xff; 0xff;                        (* 0x12fc (+0x0d1): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x1301 (+0x0d6): test   %rax,%rax *)
  0x78; 0x55;                                          (* 0x1304 (+0x0d9): js     0x135b (+0x130) *)
  0x48; 0x8d; 0x0c; 0x80;                              (* 0x1306 (+0x0db): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x130a (+0x0df): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x130e (+0x0e3): add    (%rbx),%rcx *)
  0x80; 0x39; 0x07;                                    (* 0x1311 (+0x0e6): cmpb   $0x7,(%rcx) *)
  0x75; 0x3d;                                          (* 0x1314 (+0x0e9): jne    0x1353 (+0x128) *)
  0x48; 0x8b; 0x41; 0x18;                              (* 0x1316 (+0x0eb): mov    0x18(%rcx),%rax *)
  0x8b; 0x14; 0x24;                                    (* 0x131a (+0x0ef): mov    (%rsp),%edx *)
  0x48; 0x39; 0xd0;                                    (* 0x131d (+0x0f2): cmp    %rdx,%rax *)
  0x73; 0x31;                                          (* 0x1320 (+0x0f5): jae    0x1353 (+0x128) *)
  0x48; 0x8b; 0x4c; 0x24; 0x08;                        (* 0x1322 (+0x0f7): mov    0x8(%rsp),%rcx *)
  0x31; 0xd2;                                          (* 0x1327 (+0x0fc): xor    %edx,%edx *)
  0x39; 0xea;                                          (* 0x1329 (+0x0fe): cmp    %ebp,%edx *)
  0x73; 0x09;                                          (* 0x132b (+0x100): jae    0x1336 (+0x10b) *)
  0x3b; 0x04; 0x91;                                    (* 0x132d (+0x102): cmp    (%rcx,%rdx,4),%eax *)
  0x74; 0x21;                                          (* 0x1330 (+0x105): je     0x1353 (+0x128) *)
  0xff; 0xc2;                                          (* 0x1332 (+0x107): inc    %edx *)
  0xeb; 0xf3;                                          (* 0x1334 (+0x109): jmp    0x1329 (+0x0fe) *)
  0x89; 0x04; 0xa9;                                    (* 0x1336 (+0x10b): mov    %eax,(%rcx,%rbp,4) *)
  0xff; 0xc5;                                          (* 0x1339 (+0x10e): inc    %ebp *)
  0xeb; 0xa6;                                          (* 0x133b (+0x110): jmp    0x12e3 (+0x0b8) *)
  0x44; 0x89; 0xf8;                                    (* 0x133d (+0x112): mov    %r15d,%eax *)
  0x44; 0x89; 0xf2;                                    (* 0x1340 (+0x115): mov    %r14d,%edx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x1343 (+0x118): mov    $0x1,%ecx *)
  0xeb; 0x15;                                          (* 0x1348 (+0x11d): jmp    0x135f (+0x134) *)
  0x44; 0x89; 0xe0;                                    (* 0x134a (+0x11f): mov    %r12d,%eax *)
  0x31; 0xd2;                                          (* 0x134d (+0x122): xor    %edx,%edx *)
  0x31; 0xc9;                                          (* 0x134f (+0x124): xor    %ecx,%ecx *)
  0xeb; 0x0c;                                          (* 0x1351 (+0x126): jmp    0x135f (+0x134) *)
  0x31; 0xc0;                                          (* 0x1353 (+0x128): xor    %eax,%eax *)
  0x31; 0xd2;                                          (* 0x1355 (+0x12a): xor    %edx,%edx *)
  0x31; 0xc9;                                          (* 0x1357 (+0x12c): xor    %ecx,%ecx *)
  0xeb; 0x04;                                          (* 0x1359 (+0x12e): jmp    0x135f (+0x134) *)
  0x31; 0xd2;                                          (* 0x135b (+0x130): xor    %edx,%edx *)
  0x31; 0xc9;                                          (* 0x135d (+0x132): xor    %ecx,%ecx *)
  0x48; 0x83; 0xc4; 0x18;                              (* 0x135f (+0x134): add    $0x18,%rsp *)
  0x41; 0x5f;                                          (* 0x1363 (+0x138): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x1365 (+0x13a): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x1367 (+0x13c): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x1369 (+0x13e): pop    %r12 *)
  0x5d;                                                (* 0x136b (+0x140): pop    %rbp *)
  0x5b;                                                (* 0x136c (+0x141): pop    %rbx *)
  0xc3                                                 (* 0x136d (+0x142): ret *)
];;

let TCALC_X86_HO_AS_MILLER_FLEX_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_as_miller_flex_mc;;
let BYTES_LOADED_HO_AS_MILLER_FLEX = prove_ho_slice_loaded 0x122b tcalc_x86_ho_as_miller_flex_mc;;
let HO_AS_MILLER_FLEX_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x122b tcalc_x86_ho_as_miller_flex_mc;;

(* ========================================================================= *)
(* Slice 16: .Lho_occurs_pair_mode [0x136e .. 0x14ca) (348 bytes)            *)
(* ========================================================================= *)

let tcalc_x86_ho_occurs_pair_mode_mc =
  assert_elf_slice "tcalc_x86_ho_occurs_pair_mode_mc" tcalc_x86_core_object 0x136e
[
  0x3b; 0x8f; 0xb8; 0x01; 0x00; 0x00;                  (* 0x136e (+0x000): cmp    0x1b8(%rdi),%ecx *)
  0x0f; 0x87; 0x48; 0x01; 0x00; 0x00;                  (* 0x1374 (+0x006): ja     0x14c2 (+0x154) *)
  0x53;                                                (* 0x137a (+0x00c): push   %rbx *)
  0x55;                                                (* 0x137b (+0x00d): push   %rbp *)
  0x41; 0x54;                                          (* 0x137c (+0x00e): push   %r12 *)
  0x41; 0x55;                                          (* 0x137e (+0x010): push   %r13 *)
  0x41; 0x56;                                          (* 0x1380 (+0x012): push   %r14 *)
  0x41; 0x57;                                          (* 0x1382 (+0x014): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                              (* 0x1384 (+0x016): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x1388 (+0x01a): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x138b (+0x01d): mov    %esi,%r12d *)
  0x89; 0x0c; 0x24;                                    (* 0x138e (+0x020): mov    %ecx,(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x1391 (+0x023): mov    %rbx,%rdi *)
  0x89; 0xd6;                                          (* 0x1394 (+0x026): mov    %edx,%esi *)
  0x31; 0xd2;                                          (* 0x1396 (+0x028): xor    %edx,%edx *)
  0xe8; 0x26; 0xf8; 0xff; 0xff;                        (* 0x1398 (+0x02a): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x139d (+0x02f): test   %rax,%rax *)
  0x0f; 0x88; 0x0d; 0x01; 0x00; 0x00;                  (* 0x13a0 (+0x032): js     0x14b3 (+0x145) *)
  0x41; 0x89; 0xc5;                                    (* 0x13a6 (+0x038): mov    %eax,%r13d *)
  0x45; 0x39; 0xe5;                                    (* 0x13a9 (+0x03b): cmp    %r12d,%r13d *)
  0x0f; 0x84; 0xfa; 0x00; 0x00; 0x00;                  (* 0x13ac (+0x03e): je     0x14ac (+0x13e) *)
  0x4f; 0x8d; 0x74; 0xad; 0x00;                        (* 0x13b2 (+0x044): lea    0x0(%r13,%r13,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                              (* 0x13b7 (+0x049): shl    $0x3,%r14 *)
  0x4c; 0x03; 0x33;                                    (* 0x13bb (+0x04d): add    (%rbx),%r14 *)
  0x41; 0x0f; 0xb6; 0x06;                              (* 0x13be (+0x050): movzbl (%r14),%eax *)
  0x83; 0xf8; 0x08;                                    (* 0x13c2 (+0x054): cmp    $0x8,%eax *)
  0x0f; 0x84; 0xb7; 0x00; 0x00; 0x00;                  (* 0x13c5 (+0x057): je     0x1482 (+0x114) *)
  0x83; 0xf8; 0x00;                                    (* 0x13cb (+0x05d): cmp    $0x0,%eax *)
  0x0f; 0x85; 0xcb; 0x00; 0x00; 0x00;                  (* 0x13ce (+0x060): jne    0x149f (+0x131) *)
  0x41; 0x8b; 0x4e; 0x04;                              (* 0x13d4 (+0x066): mov    0x4(%r14),%ecx *)
  0x83; 0xf9; 0x01;                                    (* 0x13d8 (+0x06a): cmp    $0x1,%ecx *)
  0x75; 0x56;                                          (* 0x13db (+0x06d): jne    0x1433 (+0x0c5) *)
  0x49; 0x8b; 0x56; 0x18;                              (* 0x13dd (+0x06f): mov    0x18(%r14),%rdx *)
  0x8b; 0x83; 0x6c; 0x01; 0x00; 0x00;                  (* 0x13e1 (+0x073): mov    0x16c(%rbx),%eax *)
  0x39; 0xc2;                                          (* 0x13e7 (+0x079): cmp    %eax,%edx *)
  0x74; 0x0a;                                          (* 0x13e9 (+0x07b): je     0x13f5 (+0x087) *)
  0x8b; 0x83; 0x70; 0x01; 0x00; 0x00;                  (* 0x13eb (+0x07d): mov    0x170(%rbx),%eax *)
  0x39; 0xc2;                                          (* 0x13f1 (+0x083): cmp    %eax,%edx *)
  0x75; 0x3e;                                          (* 0x13f3 (+0x085): jne    0x1433 (+0x0c5) *)
  0x41; 0x8b; 0x46; 0x08;                              (* 0x13f5 (+0x087): mov    0x8(%r14),%eax *)
  0x48; 0x8b; 0x53; 0x08;                              (* 0x13f9 (+0x08b): mov    0x8(%rbx),%rdx *)
  0x8b; 0x34; 0x82;                                    (* 0x13fd (+0x08f): mov    (%rdx,%rax,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x1400 (+0x092): mov    %rbx,%rdi *)
  0x31; 0xd2;                                          (* 0x1403 (+0x095): xor    %edx,%edx *)
  0xe8; 0xb9; 0xf7; 0xff; 0xff;                        (* 0x1405 (+0x097): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x140a (+0x09c): test   %rax,%rax *)
  0x0f; 0x88; 0xa0; 0x00; 0x00; 0x00;                  (* 0x140d (+0x09f): js     0x14b3 (+0x145) *)
  0x44; 0x39; 0xe0;                                    (* 0x1413 (+0x0a5): cmp    %r12d,%eax *)
  0x0f; 0x84; 0x87; 0x00; 0x00; 0x00;                  (* 0x1416 (+0x0a8): je     0x14a3 (+0x135) *)
  0x48; 0x89; 0xdf;                                    (* 0x141c (+0x0ae): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                                    (* 0x141f (+0x0b1): mov    %r12d,%esi *)
  0x89; 0xc2;                                          (* 0x1422 (+0x0b4): mov    %eax,%edx *)
  0x8b; 0x0c; 0x24;                                    (* 0x1424 (+0x0b6): mov    (%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x1427 (+0x0b9): inc    %ecx *)
  0xe8; 0x40; 0xff; 0xff; 0xff;                        (* 0x1429 (+0x0bb): call   0x136e (.Lho_occurs_pair_mode) *)
  0xe9; 0x80; 0x00; 0x00; 0x00;                        (* 0x142e (+0x0c0): jmp    0x14b3 (+0x145) *)
  0x89; 0x4c; 0x24; 0x04;                              (* 0x1433 (+0x0c5): mov    %ecx,0x4(%rsp) *)
  0x41; 0x8b; 0x46; 0x08;                              (* 0x1437 (+0x0c9): mov    0x8(%r14),%eax *)
  0x89; 0x44; 0x24; 0x08;                              (* 0x143b (+0x0cd): mov    %eax,0x8(%rsp) *)
  0x45; 0x31; 0xff;                                    (* 0x143f (+0x0d1): xor    %r15d,%r15d *)
  0x31; 0xed;                                          (* 0x1442 (+0x0d4): xor    %ebp,%ebp *)
  0x3b; 0x6c; 0x24; 0x04;                              (* 0x1444 (+0x0d6): cmp    0x4(%rsp),%ebp *)
  0x73; 0x33;                                          (* 0x1448 (+0x0da): jae    0x147d (+0x10f) *)
  0x8b; 0x44; 0x24; 0x08;                              (* 0x144a (+0x0dc): mov    0x8(%rsp),%eax *)
  0x01; 0xe8;                                          (* 0x144e (+0x0e0): add    %ebp,%eax *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x1450 (+0x0e2): mov    0x8(%rbx),%rcx *)
  0x8b; 0x14; 0x81;                                    (* 0x1454 (+0x0e6): mov    (%rcx,%rax,4),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x1457 (+0x0e9): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                                    (* 0x145a (+0x0ec): mov    %r12d,%esi *)
  0x8b; 0x0c; 0x24;                                    (* 0x145d (+0x0ef): mov    (%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x1460 (+0x0f2): inc    %ecx *)
  0xe8; 0x07; 0xff; 0xff; 0xff;                        (* 0x1462 (+0x0f4): call   0x136e (.Lho_occurs_pair_mode) *)
  0x48; 0x85; 0xc0;                                    (* 0x1467 (+0x0f9): test   %rax,%rax *)
  0x78; 0x47;                                          (* 0x146a (+0x0fc): js     0x14b3 (+0x145) *)
  0x83; 0xf8; 0x02;                                    (* 0x146c (+0x0fe): cmp    $0x2,%eax *)
  0x74; 0x42;                                          (* 0x146f (+0x101): je     0x14b3 (+0x145) *)
  0x44; 0x39; 0xf8;                                    (* 0x1471 (+0x103): cmp    %r15d,%eax *)
  0x76; 0x03;                                          (* 0x1474 (+0x106): jbe    0x1479 (+0x10b) *)
  0x41; 0x89; 0xc7;                                    (* 0x1476 (+0x108): mov    %eax,%r15d *)
  0xff; 0xc5;                                          (* 0x1479 (+0x10b): inc    %ebp *)
  0xeb; 0xc7;                                          (* 0x147b (+0x10d): jmp    0x1444 (+0x0d6) *)
  0x44; 0x89; 0xf8;                                    (* 0x147d (+0x10f): mov    %r15d,%eax *)
  0xeb; 0x31;                                          (* 0x1480 (+0x112): jmp    0x14b3 (+0x145) *)
  0x41; 0x8b; 0x46; 0x08;                              (* 0x1482 (+0x114): mov    0x8(%r14),%eax *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x1486 (+0x118): mov    0x8(%rbx),%rcx *)
  0x8b; 0x14; 0x81;                                    (* 0x148a (+0x11c): mov    (%rcx,%rax,4),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x148d (+0x11f): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                                    (* 0x1490 (+0x122): mov    %r12d,%esi *)
  0x8b; 0x0c; 0x24;                                    (* 0x1493 (+0x125): mov    (%rsp),%ecx *)
  0xff; 0xc1;                                          (* 0x1496 (+0x128): inc    %ecx *)
  0xe8; 0xd1; 0xfe; 0xff; 0xff;                        (* 0x1498 (+0x12a): call   0x136e (.Lho_occurs_pair_mode) *)
  0xeb; 0x14;                                          (* 0x149d (+0x12f): jmp    0x14b3 (+0x145) *)
  0x31; 0xc0;                                          (* 0x149f (+0x131): xor    %eax,%eax *)
  0xeb; 0x10;                                          (* 0x14a1 (+0x133): jmp    0x14b3 (+0x145) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;            (* 0x14a3 (+0x135): mov    $0x1,%rax *)
  0xeb; 0x07;                                          (* 0x14aa (+0x13c): jmp    0x14b3 (+0x145) *)
  0x48; 0xc7; 0xc0; 0x02; 0x00; 0x00; 0x00;            (* 0x14ac (+0x13e): mov    $0x2,%rax *)
  0x48; 0x83; 0xc4; 0x18;                              (* 0x14b3 (+0x145): add    $0x18,%rsp *)
  0x41; 0x5f;                                          (* 0x14b7 (+0x149): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x14b9 (+0x14b): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x14bb (+0x14d): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x14bd (+0x14f): pop    %r12 *)
  0x5d;                                                (* 0x14bf (+0x151): pop    %rbp *)
  0x5b;                                                (* 0x14c0 (+0x152): pop    %rbx *)
  0xc3;                                                (* 0x14c1 (+0x153): ret *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x14c2 (+0x154): mov    $-7,%rax *)
  0xc3                                                 (* 0x14c9 (+0x15b): ret *)
];;

let TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_occurs_pair_mode_mc;;
let BYTES_LOADED_HO_OCCURS_PAIR_MODE = prove_ho_slice_loaded 0x136e tcalc_x86_ho_occurs_pair_mode_mc;;
let HO_OCCURS_PAIR_MODE_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x136e tcalc_x86_ho_occurs_pair_mode_mc;;

(* ========================================================================= *)
(* Slice 17: .Lho_wrap_lams [0x14ca .. 0x1517) (77 bytes)                    *)
(* ========================================================================= *)

let tcalc_x86_ho_wrap_lams_mc =
  assert_elf_slice "tcalc_x86_ho_wrap_lams_mc" tcalc_x86_core_object 0x14ca
[
  0x53;                                                (* 0x14ca (+0x000): push   %rbx *)
  0x41; 0x54;                                          (* 0x14cb (+0x001): push   %r12 *)
  0x41; 0x55;                                          (* 0x14cd (+0x003): push   %r13 *)
  0x48; 0x83; 0xec; 0x10;                              (* 0x14cf (+0x005): sub    $0x10,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x14d3 (+0x009): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x14d6 (+0x00c): mov    %esi,%r12d *)
  0x41; 0x89; 0xd5;                                    (* 0x14d9 (+0x00f): mov    %edx,%r13d *)
  0x45; 0x85; 0xe4;                                    (* 0x14dc (+0x012): test   %r12d,%r12d *)
  0x74; 0x29;                                          (* 0x14df (+0x015): je     0x150a (+0x040) *)
  0x44; 0x89; 0x2c; 0x24;                              (* 0x14e1 (+0x017): mov    %r13d,(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x14e5 (+0x01b): mov    %rbx,%rdi *)
  0xbe; 0x08; 0x00; 0x00; 0x00;                        (* 0x14e8 (+0x01e): mov    $0x8,%esi *)
  0x31; 0xd2;                                          (* 0x14ed (+0x023): xor    %edx,%edx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x14ef (+0x025): mov    $0x1,%ecx *)
  0x4c; 0x8d; 0x04; 0x24;                              (* 0x14f4 (+0x02a): lea    (%rsp),%r8 *)
  0xe8; 0x5a; 0xed; 0xff; 0xff;                        (* 0x14f8 (+0x02e): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x85; 0xc0;                                    (* 0x14fd (+0x033): test   %rax,%rax *)
  0x78; 0x0b;                                          (* 0x1500 (+0x036): js     0x150d (+0x043) *)
  0x41; 0x89; 0xc5;                                    (* 0x1502 (+0x038): mov    %eax,%r13d *)
  0x41; 0xff; 0xcc;                                    (* 0x1505 (+0x03b): dec    %r12d *)
  0xeb; 0xd2;                                          (* 0x1508 (+0x03e): jmp    0x14dc (+0x012) *)
  0x44; 0x89; 0xe8;                                    (* 0x150a (+0x040): mov    %r13d,%eax *)
  0x48; 0x83; 0xc4; 0x10;                              (* 0x150d (+0x043): add    $0x10,%rsp *)
  0x41; 0x5d;                                          (* 0x1511 (+0x047): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x1513 (+0x049): pop    %r12 *)
  0x5b;                                                (* 0x1515 (+0x04b): pop    %rbx *)
  0xc3                                                 (* 0x1516 (+0x04c): ret *)
];;

let TCALC_X86_HO_WRAP_LAMS_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_wrap_lams_mc;;
let BYTES_LOADED_HO_WRAP_LAMS = prove_ho_slice_loaded 0x14ca tcalc_x86_ho_wrap_lams_mc;;
let HO_WRAP_LAMS_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x14ca tcalc_x86_ho_wrap_lams_mc;;

(* ========================================================================= *)
(* Slice 18: .Lho_build_proj [0x1517 .. 0x1647) (304 bytes)                  *)
(* ========================================================================= *)

let tcalc_x86_ho_build_proj_mc =
  assert_elf_slice "tcalc_x86_ho_build_proj_mc" tcalc_x86_core_object 0x1517
[
  0x53;                                                (* 0x1517 (+0x000): push   %rbx *)
  0x55;                                                (* 0x1518 (+0x001): push   %rbp *)
  0x41; 0x54;                                          (* 0x1519 (+0x002): push   %r12 *)
  0x41; 0x55;                                          (* 0x151b (+0x004): push   %r13 *)
  0x41; 0x56;                                          (* 0x151d (+0x006): push   %r14 *)
  0x41; 0x57;                                          (* 0x151f (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                              (* 0x1521 (+0x00a): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x1525 (+0x00e): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x1528 (+0x011): mov    %esi,%r12d *)
  0x41; 0x89; 0xd5;                                    (* 0x152b (+0x014): mov    %edx,%r13d *)
  0x49; 0x89; 0xce;                                    (* 0x152e (+0x017): mov    %rcx,%r14 *)
  0x45; 0x89; 0xc7;                                    (* 0x1531 (+0x01a): mov    %r8d,%r15d *)
  0x45; 0x85; 0xff;                                    (* 0x1534 (+0x01d): test   %r15d,%r15d *)
  0x0f; 0x84; 0xc3; 0x00; 0x00; 0x00;                  (* 0x1537 (+0x020): je     0x1600 (+0x0e9) *)
  0x41; 0x83; 0xff; 0x20;                              (* 0x153d (+0x026): cmp    $0x20,%r15d *)
  0x0f; 0x87; 0xd4; 0x00; 0x00; 0x00;                  (* 0x1541 (+0x02a): ja     0x161b (+0x104) *)
  0x41; 0x8d; 0x57; 0x01;                              (* 0x1547 (+0x030): lea    0x1(%r15),%edx *)
  0x48; 0x8b; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x154b (+0x034): mov    0x190(%rbx),%rax *)
  0x48; 0x89; 0x04; 0x24;                              (* 0x1552 (+0x03b): mov    %rax,(%rsp) *)
  0x48; 0x8d; 0x0c; 0x10;                              (* 0x1556 (+0x03f): lea    (%rax,%rdx,1),%rcx *)
  0x48; 0x3b; 0x8b; 0x98; 0x01; 0x00; 0x00;            (* 0x155a (+0x043): cmp    0x198(%rbx),%rcx *)
  0x0f; 0x87; 0xca; 0x00; 0x00; 0x00;                  (* 0x1561 (+0x04a): ja     0x1631 (+0x11a) *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x1567 (+0x050): mov    %rcx,0x190(%rbx) *)
  0x48; 0x8b; 0x8b; 0x88; 0x01; 0x00; 0x00;            (* 0x156e (+0x057): mov    0x188(%rbx),%rcx *)
  0x48; 0x8d; 0x0c; 0x81;                              (* 0x1575 (+0x05e): lea    (%rcx,%rax,4),%rcx *)
  0x44; 0x89; 0x21;                                    (* 0x1579 (+0x062): mov    %r12d,(%rcx) *)
  0x31; 0xed;                                          (* 0x157c (+0x065): xor    %ebp,%ebp *)
  0x44; 0x39; 0xfd;                                    (* 0x157e (+0x067): cmp    %r15d,%ebp *)
  0x73; 0x36;                                          (* 0x1581 (+0x06a): jae    0x15b9 (+0x0a2) *)
  0x48; 0x89; 0xdf;                                    (* 0x1583 (+0x06c): mov    %rbx,%rdi *)
  0xbe; 0x07; 0x00; 0x00; 0x00;                        (* 0x1586 (+0x06f): mov    $0x7,%esi *)
  0x41; 0x8b; 0x14; 0xae;                              (* 0x158b (+0x074): mov    (%r14,%rbp,4),%edx *)
  0x31; 0xc9;                                          (* 0x158f (+0x078): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x1591 (+0x07a): xor    %r8d,%r8d *)
  0xe8; 0xbe; 0xec; 0xff; 0xff;                        (* 0x1594 (+0x07d): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x85; 0xc0;                                    (* 0x1599 (+0x082): test   %rax,%rax *)
  0x0f; 0x88; 0x82; 0x00; 0x00; 0x00;                  (* 0x159c (+0x085): js     0x1624 (+0x10d) *)
  0x48; 0x8b; 0x0c; 0x24;                              (* 0x15a2 (+0x08b): mov    (%rsp),%rcx *)
  0x48; 0x8b; 0x93; 0x88; 0x01; 0x00; 0x00;            (* 0x15a6 (+0x08f): mov    0x188(%rbx),%rdx *)
  0x48; 0x8d; 0x14; 0x8a;                              (* 0x15ad (+0x096): lea    (%rdx,%rcx,4),%rdx *)
  0x89; 0x44; 0xaa; 0x04;                              (* 0x15b1 (+0x09a): mov    %eax,0x4(%rdx,%rbp,4) *)
  0xff; 0xc5;                                          (* 0x15b5 (+0x09e): inc    %ebp *)
  0xeb; 0xc5;                                          (* 0x15b7 (+0x0a0): jmp    0x157e (+0x067) *)
  0x41; 0x8d; 0x4f; 0x01;                              (* 0x15b9 (+0x0a2): lea    0x1(%r15),%ecx *)
  0x48; 0x8b; 0x83; 0x40; 0x01; 0x00; 0x00;            (* 0x15bd (+0x0a6): mov    0x140(%rbx),%rax *)
  0x48; 0x85; 0xc0;                                    (* 0x15c4 (+0x0ad): test   %rax,%rax *)
  0x74; 0x47;                                          (* 0x15c7 (+0x0b0): je     0x1610 (+0x0f9) *)
  0x8b; 0x14; 0x88;                                    (* 0x15c9 (+0x0b2): mov    (%rax,%rcx,4),%edx *)
  0x83; 0xfa; 0xff;                                    (* 0x15cc (+0x0b5): cmp    $0xffffffff,%edx *)
  0x74; 0x3f;                                          (* 0x15cf (+0x0b8): je     0x1610 (+0x0f9) *)
  0x48; 0x8b; 0x04; 0x24;                              (* 0x15d1 (+0x0ba): mov    (%rsp),%rax *)
  0x4c; 0x8b; 0x83; 0x88; 0x01; 0x00; 0x00;            (* 0x15d5 (+0x0be): mov    0x188(%rbx),%r8 *)
  0x4d; 0x8d; 0x04; 0x80;                              (* 0x15dc (+0x0c5): lea    (%r8,%rax,4),%r8 *)
  0x48; 0x89; 0xdf;                                    (* 0x15e0 (+0x0c9): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x15e3 (+0x0cc): mov    $0x0,%esi *)
  0xe8; 0x6a; 0xec; 0xff; 0xff;                        (* 0x15e8 (+0x0d1): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x8b; 0x0c; 0x24;                              (* 0x15ed (+0x0d6): mov    (%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x15f1 (+0x0da): mov    %rcx,0x190(%rbx) *)
  0x48; 0x85; 0xc0;                                    (* 0x15f8 (+0x0e1): test   %rax,%rax *)
  0x78; 0x3b;                                          (* 0x15fb (+0x0e4): js     0x1638 (+0x121) *)
  0x41; 0x89; 0xc4;                                    (* 0x15fd (+0x0e6): mov    %eax,%r12d *)
  0x48; 0x89; 0xdf;                                    (* 0x1600 (+0x0e9): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x1603 (+0x0ec): mov    %r13d,%esi *)
  0x44; 0x89; 0xe2;                                    (* 0x1606 (+0x0ef): mov    %r12d,%edx *)
  0xe8; 0xbc; 0xfe; 0xff; 0xff;                        (* 0x1609 (+0x0f2): call   0x14ca (.Lho_wrap_lams) *)
  0xeb; 0x28;                                          (* 0x160e (+0x0f7): jmp    0x1638 (+0x121) *)
  0x48; 0x8b; 0x0c; 0x24;                              (* 0x1610 (+0x0f9): mov    (%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x1614 (+0x0fd): mov    %rcx,0x190(%rbx) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x161b (+0x104): mov    $-7,%rax *)
  0xeb; 0x14;                                          (* 0x1622 (+0x10b): jmp    0x1638 (+0x121) *)
  0x48; 0x8b; 0x0c; 0x24;                              (* 0x1624 (+0x10d): mov    (%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x1628 (+0x111): mov    %rcx,0x190(%rbx) *)
  0xeb; 0x07;                                          (* 0x162f (+0x118): jmp    0x1638 (+0x121) *)
  0x48; 0xc7; 0xc0; 0xf0; 0xff; 0xff; 0xff;            (* 0x1631 (+0x11a): mov    $-16,%rax *)
  0x48; 0x83; 0xc4; 0x18;                              (* 0x1638 (+0x121): add    $0x18,%rsp *)
  0x41; 0x5f;                                          (* 0x163c (+0x125): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x163e (+0x127): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x1640 (+0x129): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x1642 (+0x12b): pop    %r12 *)
  0x5d;                                                (* 0x1644 (+0x12d): pop    %rbp *)
  0x5b;                                                (* 0x1645 (+0x12e): pop    %rbx *)
  0xc3                                                 (* 0x1646 (+0x12f): ret *)
];;

let TCALC_X86_HO_BUILD_PROJ_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_build_proj_mc;;
let BYTES_LOADED_HO_BUILD_PROJ = prove_ho_slice_loaded 0x1517 tcalc_x86_ho_build_proj_mc;;
let HO_BUILD_PROJ_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x1517 tcalc_x86_ho_build_proj_mc;;

(* ========================================================================= *)
(* Slice 19: .Lho_prune_rename [0x1647 .. 0x1c5d) (1,558 bytes)              *)
(* ========================================================================= *)

let tcalc_x86_ho_prune_rename_mc =
  assert_elf_slice "tcalc_x86_ho_prune_rename_mc" tcalc_x86_core_object 0x1647
[
  0x44; 0x3b; 0x87; 0xb8; 0x01; 0x00; 0x00;            (* 0x1647 (+0x000): cmp    0x1b8(%rdi),%r8d *)
  0x0f; 0x87; 0x01; 0x06; 0x00; 0x00;                  (* 0x164e (+0x007): ja     0x1c55 (+0x60e) *)
  0x53;                                                (* 0x1654 (+0x00d): push   %rbx *)
  0x55;                                                (* 0x1655 (+0x00e): push   %rbp *)
  0x41; 0x54;                                          (* 0x1656 (+0x00f): push   %r12 *)
  0x41; 0x55;                                          (* 0x1658 (+0x011): push   %r13 *)
  0x41; 0x56;                                          (* 0x165a (+0x013): push   %r14 *)
  0x41; 0x57;                                          (* 0x165c (+0x015): push   %r15 *)
  0x48; 0x81; 0xec; 0x38; 0x01; 0x00; 0x00;            (* 0x165e (+0x017): sub    $0x138,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x1665 (+0x01e): mov    %rdi,%rbx *)
  0x49; 0x89; 0xf4;                                    (* 0x1668 (+0x021): mov    %rsi,%r12 *)
  0x89; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;            (* 0x166b (+0x024): mov    %edx,0x100(%rsp) *)
  0x44; 0x89; 0x84; 0x24; 0x04; 0x01; 0x00; 0x00;      (* 0x1672 (+0x02b): mov    %r8d,0x104(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x167a (+0x033): mov    %rbx,%rdi *)
  0x89; 0xce;                                          (* 0x167d (+0x036): mov    %ecx,%esi *)
  0x31; 0xd2;                                          (* 0x167f (+0x038): xor    %edx,%edx *)
  0xe8; 0x3d; 0xf5; 0xff; 0xff;                        (* 0x1681 (+0x03a): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x1686 (+0x03f): test   %rax,%rax *)
  0x0f; 0x88; 0xb4; 0x05; 0x00; 0x00;                  (* 0x1689 (+0x042): js     0x1c43 (+0x5fc) *)
  0x41; 0x89; 0xc5;                                    (* 0x168f (+0x048): mov    %eax,%r13d *)
  0x45; 0x3b; 0x6c; 0x24; 0x08;                        (* 0x1692 (+0x04b): cmp    0x8(%r12),%r13d *)
  0x0f; 0x84; 0xa4; 0x05; 0x00; 0x00;                  (* 0x1697 (+0x050): je     0x1c41 (+0x5fa) *)
  0x4f; 0x8d; 0x74; 0xad; 0x00;                        (* 0x169d (+0x056): lea    0x0(%r13,%r13,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                              (* 0x16a2 (+0x05b): shl    $0x3,%r14 *)
  0x4c; 0x03; 0x33;                                    (* 0x16a6 (+0x05f): add    (%rbx),%r14 *)
  0x41; 0x0f; 0xb6; 0x06;                              (* 0x16a9 (+0x062): movzbl (%r14),%eax *)
  0x83; 0xbb; 0x74; 0x01; 0x00; 0x00; 0x00;            (* 0x16ad (+0x066): cmpl   $0x0,0x174(%rbx) *)
  0x75; 0x30;                                          (* 0x16b4 (+0x06d): jne    0x16e6 (+0x09f) *)
  0x41; 0xf6; 0x46; 0x01; 0x13;                        (* 0x16b6 (+0x06f): testb  $0x13,0x1(%r14) *)
  0x75; 0x29;                                          (* 0x16bb (+0x074): jne    0x16e6 (+0x09f) *)
  0x41; 0x8b; 0x0c; 0x24;                              (* 0x16bd (+0x076): mov    (%r12),%ecx *)
  0x41; 0x0b; 0x4c; 0x24; 0x04;                        (* 0x16c1 (+0x07a): or     0x4(%r12),%ecx *)
  0x0f; 0x84; 0x70; 0x05; 0x00; 0x00;                  (* 0x16c6 (+0x07f): je     0x1c3c (+0x5f5) *)
  0x41; 0x0f; 0xb7; 0x4e; 0x02;                        (* 0x16cc (+0x085): movzwl 0x2(%r14),%ecx *)
  0x81; 0xf9; 0xff; 0xff; 0x00; 0x00;                  (* 0x16d1 (+0x08a): cmp    $0xffff,%ecx *)
  0x74; 0x0d;                                          (* 0x16d7 (+0x090): je     0x16e6 (+0x09f) *)
  0x3b; 0x8c; 0x24; 0x00; 0x01; 0x00; 0x00;            (* 0x16d9 (+0x092): cmp    0x100(%rsp),%ecx *)
  0x0f; 0x86; 0x56; 0x05; 0x00; 0x00;                  (* 0x16e0 (+0x099): jbe    0x1c3c (+0x5f5) *)
  0x83; 0xf8; 0x02;                                    (* 0x16e6 (+0x09f): cmp    $0x2,%eax *)
  0x74; 0x31;                                          (* 0x16e9 (+0x0a2): je     0x171c (+0x0d5) *)
  0x83; 0xf8; 0x07;                                    (* 0x16eb (+0x0a4): cmp    $0x7,%eax *)
  0x74; 0x4b;                                          (* 0x16ee (+0x0a7): je     0x173b (+0x0f4) *)
  0x83; 0xf8; 0x03;                                    (* 0x16f0 (+0x0a9): cmp    $0x3,%eax *)
  0x0f; 0x84; 0xc2; 0x00; 0x00; 0x00;                  (* 0x16f3 (+0x0ac): je     0x17bb (+0x174) *)
  0x83; 0xf8; 0x04;                                    (* 0x16f9 (+0x0b2): cmp    $0x4,%eax *)
  0x0f; 0x84; 0xb9; 0x00; 0x00; 0x00;                  (* 0x16fc (+0x0b5): je     0x17bb (+0x174) *)
  0x83; 0xf8; 0x08;                                    (* 0x1702 (+0x0bb): cmp    $0x8,%eax *)
  0x0f; 0x84; 0xfb; 0x00; 0x00; 0x00;                  (* 0x1705 (+0x0be): je     0x1806 (+0x1bf) *)
  0x83; 0xf8; 0x00;                                    (* 0x170b (+0x0c4): cmp    $0x0,%eax *)
  0x0f; 0x84; 0x4d; 0x01; 0x00; 0x00;                  (* 0x170e (+0x0c7): je     0x1861 (+0x21a) *)
  0x44; 0x89; 0xe8;                                    (* 0x1714 (+0x0cd): mov    %r13d,%eax *)
  0xe9; 0x27; 0x05; 0x00; 0x00;                        (* 0x1717 (+0x0d0): jmp    0x1c43 (+0x5fc) *)
  0x49; 0x8b; 0x76; 0x18;                              (* 0x171c (+0x0d5): mov    0x18(%r14),%rsi *)
  0x48; 0x89; 0xdf;                                    (* 0x1720 (+0x0d9): mov    %rbx,%rdi *)
  0xe8; 0xba; 0xe9; 0xff; 0xff;                        (* 0x1723 (+0x0dc): call   0x00e2 (.Lho_name_level) *)
  0x41; 0x3b; 0x44; 0x24; 0x0c;                        (* 0x1728 (+0x0e1): cmp    0xc(%r12),%eax *)
  0x0f; 0x87; 0x0e; 0x05; 0x00; 0x00;                  (* 0x172d (+0x0e6): ja     0x1c41 (+0x5fa) *)
  0x44; 0x89; 0xe8;                                    (* 0x1733 (+0x0ec): mov    %r13d,%eax *)
  0xe9; 0x08; 0x05; 0x00; 0x00;                        (* 0x1736 (+0x0ef): jmp    0x1c43 (+0x5fc) *)
  0x41; 0x8b; 0x46; 0x18;                              (* 0x173b (+0x0f4): mov    0x18(%r14),%eax *)
  0x8b; 0x8c; 0x24; 0x00; 0x01; 0x00; 0x00;            (* 0x173f (+0x0f8): mov    0x100(%rsp),%ecx *)
  0x39; 0xc8;                                          (* 0x1746 (+0x0ff): cmp    %ecx,%eax *)
  0x0f; 0x82; 0xee; 0x04; 0x00; 0x00;                  (* 0x1748 (+0x101): jb     0x1c3c (+0x5f5) *)
  0x29; 0xc8;                                          (* 0x174e (+0x107): sub    %ecx,%eax *)
  0x41; 0x8b; 0x14; 0x24;                              (* 0x1750 (+0x109): mov    (%r12),%edx *)
  0x39; 0xd0;                                          (* 0x1754 (+0x10d): cmp    %edx,%eax *)
  0x73; 0x41;                                          (* 0x1756 (+0x10f): jae    0x1799 (+0x152) *)
  0x45; 0x8b; 0x44; 0x24; 0x04;                        (* 0x1758 (+0x111): mov    0x4(%r12),%r8d *)
  0x4d; 0x8b; 0x4c; 0x24; 0x10;                        (* 0x175d (+0x116): mov    0x10(%r12),%r9 *)
  0x31; 0xf6;                                          (* 0x1762 (+0x11b): xor    %esi,%esi *)
  0x44; 0x39; 0xc6;                                    (* 0x1764 (+0x11d): cmp    %r8d,%esi *)
  0x0f; 0x83; 0xd4; 0x04; 0x00; 0x00;                  (* 0x1767 (+0x120): jae    0x1c41 (+0x5fa) *)
  0x41; 0x3b; 0x04; 0xb1;                              (* 0x176d (+0x126): cmp    (%r9,%rsi,4),%eax *)
  0x74; 0x04;                                          (* 0x1771 (+0x12a): je     0x1777 (+0x130) *)
  0xff; 0xc6;                                          (* 0x1773 (+0x12c): inc    %esi *)
  0xeb; 0xed;                                          (* 0x1775 (+0x12e): jmp    0x1764 (+0x11d) *)
  0x44; 0x89; 0xc2;                                    (* 0x1777 (+0x130): mov    %r8d,%edx *)
  0xff; 0xca;                                          (* 0x177a (+0x133): dec    %edx *)
  0x29; 0xf2;                                          (* 0x177c (+0x135): sub    %esi,%edx *)
  0x01; 0xca;                                          (* 0x177e (+0x137): add    %ecx,%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x1780 (+0x139): mov    %rbx,%rdi *)
  0xbe; 0x07; 0x00; 0x00; 0x00;                        (* 0x1783 (+0x13c): mov    $0x7,%esi *)
  0x89; 0xd2;                                          (* 0x1788 (+0x141): mov    %edx,%edx *)
  0x31; 0xc9;                                          (* 0x178a (+0x143): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x178c (+0x145): xor    %r8d,%r8d *)
  0xe8; 0xc3; 0xea; 0xff; 0xff;                        (* 0x178f (+0x148): call   0x0257 (tcalc_x86_ho_intern) *)
  0xe9; 0xaa; 0x04; 0x00; 0x00;                        (* 0x1794 (+0x14d): jmp    0x1c43 (+0x5fc) *)
  0x29; 0xd0;                                          (* 0x1799 (+0x152): sub    %edx,%eax *)
  0x01; 0xc8;                                          (* 0x179b (+0x154): add    %ecx,%eax *)
  0x41; 0x03; 0x44; 0x24; 0x04;                        (* 0x179d (+0x156): add    0x4(%r12),%eax *)
  0x48; 0x89; 0xdf;                                    (* 0x17a2 (+0x15b): mov    %rbx,%rdi *)
  0xbe; 0x07; 0x00; 0x00; 0x00;                        (* 0x17a5 (+0x15e): mov    $0x7,%esi *)
  0x89; 0xc2;                                          (* 0x17aa (+0x163): mov    %eax,%edx *)
  0x31; 0xc9;                                          (* 0x17ac (+0x165): xor    %ecx,%ecx *)
  0x45; 0x31; 0xc0;                                    (* 0x17ae (+0x167): xor    %r8d,%r8d *)
  0xe8; 0xa1; 0xea; 0xff; 0xff;                        (* 0x17b1 (+0x16a): call   0x0257 (tcalc_x86_ho_intern) *)
  0xe9; 0x88; 0x04; 0x00; 0x00;                        (* 0x17b6 (+0x16f): jmp    0x1c43 (+0x5fc) *)
  0x48; 0x89; 0xdf;                                    (* 0x17bb (+0x174): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x17be (+0x177): mov    %r13d,%esi *)
  0xe8; 0xbe; 0xe8; 0xff; 0xff;                        (* 0x17c1 (+0x17a): call   0x0084 (.Lho_var_level) *)
  0x41; 0x3b; 0x44; 0x24; 0x0c;                        (* 0x17c6 (+0x17f): cmp    0xc(%r12),%eax *)
  0x0f; 0x86; 0x6b; 0x04; 0x00; 0x00;                  (* 0x17cb (+0x184): jbe    0x1c3c (+0x5f5) *)
  0x48; 0x89; 0xdf;                                    (* 0x17d1 (+0x18a): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x74; 0x24; 0x0c;                        (* 0x17d4 (+0x18d): mov    0xc(%r12),%esi *)
  0xe8; 0x00; 0xea; 0xff; 0xff;                        (* 0x17d9 (+0x192): call   0x01de (.Lho_fresh_local) *)
  0x48; 0x85; 0xc0;                                    (* 0x17de (+0x197): test   %rax,%rax *)
  0x0f; 0x88; 0x5c; 0x04; 0x00; 0x00;                  (* 0x17e1 (+0x19a): js     0x1c43 (+0x5fc) *)
  0x89; 0xc5;                                          (* 0x17e7 (+0x1a0): mov    %eax,%ebp *)
  0x48; 0x89; 0xdf;                                    (* 0x17e9 (+0x1a2): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                                    (* 0x17ec (+0x1a5): mov    %r13d,%esi *)
  0x89; 0xea;                                          (* 0x17ef (+0x1a8): mov    %ebp,%edx *)
  0xe8; 0x28; 0xe9; 0xff; 0xff;                        (* 0x17f1 (+0x1aa): call   0x011e (.Lho_bind_node) *)
  0x48; 0x85; 0xc0;                                    (* 0x17f6 (+0x1af): test   %rax,%rax *)
  0x0f; 0x88; 0x44; 0x04; 0x00; 0x00;                  (* 0x17f9 (+0x1b2): js     0x1c43 (+0x5fc) *)
  0x89; 0xe8;                                          (* 0x17ff (+0x1b8): mov    %ebp,%eax *)
  0xe9; 0x3d; 0x04; 0x00; 0x00;                        (* 0x1801 (+0x1ba): jmp    0x1c43 (+0x5fc) *)
  0x41; 0x8b; 0x46; 0x08;                              (* 0x1806 (+0x1bf): mov    0x8(%r14),%eax *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x180a (+0x1c3): mov    0x8(%rbx),%rcx *)
  0x8b; 0x0c; 0x81;                                    (* 0x180e (+0x1c7): mov    (%rcx,%rax,4),%ecx *)
  0x48; 0x89; 0xdf;                                    (* 0x1811 (+0x1ca): mov    %rbx,%rdi *)
  0x4c; 0x89; 0xe6;                                    (* 0x1814 (+0x1cd): mov    %r12,%rsi *)
  0x8b; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;            (* 0x1817 (+0x1d0): mov    0x100(%rsp),%edx *)
  0xff; 0xc2;                                          (* 0x181e (+0x1d7): inc    %edx *)
  0x44; 0x8b; 0x84; 0x24; 0x04; 0x01; 0x00; 0x00;      (* 0x1820 (+0x1d9): mov    0x104(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x1828 (+0x1e1): inc    %r8d *)
  0xe8; 0x17; 0xfe; 0xff; 0xff;                        (* 0x182b (+0x1e4): call   0x1647 (.Lho_prune_rename) *)
  0x48; 0x85; 0xc0;                                    (* 0x1830 (+0x1e9): test   %rax,%rax *)
  0x0f; 0x8e; 0x0a; 0x04; 0x00; 0x00;                  (* 0x1833 (+0x1ec): jle    0x1c43 (+0x5fc) *)
  0x89; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;            (* 0x1839 (+0x1f2): mov    %eax,0x128(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x1840 (+0x1f9): mov    %rbx,%rdi *)
  0xbe; 0x08; 0x00; 0x00; 0x00;                        (* 0x1843 (+0x1fc): mov    $0x8,%esi *)
  0x31; 0xd2;                                          (* 0x1848 (+0x201): xor    %edx,%edx *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                        (* 0x184a (+0x203): mov    $0x1,%ecx *)
  0x4c; 0x8d; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00;      (* 0x184f (+0x208): lea    0x128(%rsp),%r8 *)
  0xe8; 0xfb; 0xe9; 0xff; 0xff;                        (* 0x1857 (+0x210): call   0x0257 (tcalc_x86_ho_intern) *)
  0xe9; 0xe2; 0x03; 0x00; 0x00;                        (* 0x185c (+0x215): jmp    0x1c43 (+0x5fc) *)
  0x41; 0x8b; 0x46; 0x04;                              (* 0x1861 (+0x21a): mov    0x4(%r14),%eax *)
  0x89; 0x84; 0x24; 0x10; 0x01; 0x00; 0x00;            (* 0x1865 (+0x21e): mov    %eax,0x110(%rsp) *)
  0x41; 0x8b; 0x4e; 0x08;                              (* 0x186c (+0x225): mov    0x8(%r14),%ecx *)
  0x89; 0x8c; 0x24; 0x14; 0x01; 0x00; 0x00;            (* 0x1870 (+0x229): mov    %ecx,0x114(%rsp) *)
  0x49; 0x8b; 0x56; 0x18;                              (* 0x1877 (+0x230): mov    0x18(%r14),%rdx *)
  0x48; 0x89; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;      (* 0x187b (+0x234): mov    %rdx,0x118(%rsp) *)
  0x85; 0xc0;                                          (* 0x1883 (+0x23c): test   %eax,%eax *)
  0x0f; 0x84; 0xb1; 0x03; 0x00; 0x00;                  (* 0x1885 (+0x23e): je     0x1c3c (+0x5f5) *)
  0x83; 0xf8; 0x02;                                    (* 0x188b (+0x244): cmp    $0x2,%eax *)
  0x0f; 0x82; 0x3e; 0x02; 0x00; 0x00;                  (* 0x188e (+0x247): jb     0x1ad2 (+0x48b) *)
  0x44; 0x8d; 0x78; 0xff;                              (* 0x1894 (+0x24d): lea    -0x1(%rax),%r15d *)
  0x41; 0x83; 0xff; 0x20;                              (* 0x1898 (+0x251): cmp    $0x20,%r15d *)
  0x0f; 0x87; 0x30; 0x02; 0x00; 0x00;                  (* 0x189c (+0x255): ja     0x1ad2 (+0x48b) *)
  0x48; 0x89; 0xdf;                                    (* 0x18a2 (+0x25b): mov    %rbx,%rdi *)
  0x48; 0x89; 0xd6;                                    (* 0x18a5 (+0x25e): mov    %rdx,%rsi *)
  0xe8; 0x54; 0xe8; 0xff; 0xff;                        (* 0x18a8 (+0x261): call   0x0101 (.Lho_is_apply) *)
  0x85; 0xc0;                                          (* 0x18ad (+0x266): test   %eax,%eax *)
  0x0f; 0x84; 0x1d; 0x02; 0x00; 0x00;                  (* 0x18af (+0x268): je     0x1ad2 (+0x48b) *)
  0x8b; 0x84; 0x24; 0x14; 0x01; 0x00; 0x00;            (* 0x18b5 (+0x26e): mov    0x114(%rsp),%eax *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x18bc (+0x275): mov    0x8(%rbx),%rcx *)
  0x8b; 0x34; 0x81;                                    (* 0x18c0 (+0x279): mov    (%rcx,%rax,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x18c3 (+0x27c): mov    %rbx,%rdi *)
  0x31; 0xd2;                                          (* 0x18c6 (+0x27f): xor    %edx,%edx *)
  0xe8; 0xf6; 0xf2; 0xff; 0xff;                        (* 0x18c8 (+0x281): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x18cd (+0x286): test   %rax,%rax *)
  0x0f; 0x88; 0x6d; 0x03; 0x00; 0x00;                  (* 0x18d0 (+0x289): js     0x1c43 (+0x5fc) *)
  0x41; 0x3b; 0x44; 0x24; 0x08;                        (* 0x18d6 (+0x28f): cmp    0x8(%r12),%eax *)
  0x0f; 0x84; 0x60; 0x03; 0x00; 0x00;                  (* 0x18db (+0x294): je     0x1c41 (+0x5fa) *)
  0x89; 0x84; 0x24; 0x20; 0x01; 0x00; 0x00;            (* 0x18e1 (+0x29a): mov    %eax,0x120(%rsp) *)
  0x48; 0x8d; 0x0c; 0x80;                              (* 0x18e8 (+0x2a1): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x18ec (+0x2a5): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x18f0 (+0x2a9): add    (%rbx),%rcx *)
  0x0f; 0xb6; 0x01;                                    (* 0x18f3 (+0x2ac): movzbl (%rcx),%eax *)
  0x83; 0xf8; 0x03;                                    (* 0x18f6 (+0x2af): cmp    $0x3,%eax *)
  0x74; 0x09;                                          (* 0x18f9 (+0x2b2): je     0x1904 (+0x2bd) *)
  0x83; 0xf8; 0x04;                                    (* 0x18fb (+0x2b4): cmp    $0x4,%eax *)
  0x0f; 0x85; 0xce; 0x01; 0x00; 0x00;                  (* 0x18fe (+0x2b7): jne    0x1ad2 (+0x48b) *)
  0x31; 0xed;                                          (* 0x1904 (+0x2bd): xor    %ebp,%ebp *)
  0x44; 0x8b; 0xb4; 0x24; 0x00; 0x01; 0x00; 0x00;      (* 0x1906 (+0x2bf): mov    0x100(%rsp),%r14d *)
  0x45; 0x03; 0x34; 0x24;                              (* 0x190e (+0x2c7): add    (%r12),%r14d *)
  0x44; 0x39; 0xfd;                                    (* 0x1912 (+0x2cb): cmp    %r15d,%ebp *)
  0x73; 0x60;                                          (* 0x1915 (+0x2ce): jae    0x1977 (+0x330) *)
  0x8b; 0x84; 0x24; 0x14; 0x01; 0x00; 0x00;            (* 0x1917 (+0x2d0): mov    0x114(%rsp),%eax *)
  0x8d; 0x44; 0x28; 0x01;                              (* 0x191e (+0x2d7): lea    0x1(%rax,%rbp,1),%eax *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x1922 (+0x2db): mov    0x8(%rbx),%rcx *)
  0x8b; 0x34; 0x81;                                    (* 0x1926 (+0x2df): mov    (%rcx,%rax,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x1929 (+0x2e2): mov    %rbx,%rdi *)
  0x31; 0xd2;                                          (* 0x192c (+0x2e5): xor    %edx,%edx *)
  0xe8; 0x90; 0xf2; 0xff; 0xff;                        (* 0x192e (+0x2e7): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x1933 (+0x2ec): test   %rax,%rax *)
  0x0f; 0x88; 0x07; 0x03; 0x00; 0x00;                  (* 0x1936 (+0x2ef): js     0x1c43 (+0x5fc) *)
  0x48; 0x8d; 0x0c; 0x80;                              (* 0x193c (+0x2f5): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x1940 (+0x2f9): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x1944 (+0x2fd): add    (%rbx),%rcx *)
  0x80; 0x39; 0x07;                                    (* 0x1947 (+0x300): cmpb   $0x7,(%rcx) *)
  0x0f; 0x85; 0x82; 0x01; 0x00; 0x00;                  (* 0x194a (+0x303): jne    0x1ad2 (+0x48b) *)
  0x48; 0x8b; 0x41; 0x18;                              (* 0x1950 (+0x309): mov    0x18(%rcx),%rax *)
  0x4c; 0x39; 0xf0;                                    (* 0x1954 (+0x30d): cmp    %r14,%rax *)
  0x0f; 0x83; 0x75; 0x01; 0x00; 0x00;                  (* 0x1957 (+0x310): jae    0x1ad2 (+0x48b) *)
  0x31; 0xd2;                                          (* 0x195d (+0x316): xor    %edx,%edx *)
  0x39; 0xea;                                          (* 0x195f (+0x318): cmp    %ebp,%edx *)
  0x73; 0x0d;                                          (* 0x1961 (+0x31a): jae    0x1970 (+0x329) *)
  0x3b; 0x04; 0x94;                                    (* 0x1963 (+0x31c): cmp    (%rsp,%rdx,4),%eax *)
  0x0f; 0x84; 0x66; 0x01; 0x00; 0x00;                  (* 0x1966 (+0x31f): je     0x1ad2 (+0x48b) *)
  0xff; 0xc2;                                          (* 0x196c (+0x325): inc    %edx *)
  0xeb; 0xef;                                          (* 0x196e (+0x327): jmp    0x195f (+0x318) *)
  0x89; 0x04; 0xac;                                    (* 0x1970 (+0x329): mov    %eax,(%rsp,%rbp,4) *)
  0xff; 0xc5;                                          (* 0x1973 (+0x32c): inc    %ebp *)
  0xeb; 0x9b;                                          (* 0x1975 (+0x32e): jmp    0x1912 (+0x2cb) *)
  0x31; 0xed;                                          (* 0x1977 (+0x330): xor    %ebp,%ebp *)
  0x45; 0x31; 0xf6;                                    (* 0x1979 (+0x332): xor    %r14d,%r14d *)
  0xc7; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; (* 0x197c (+0x335): movl $0x0,0x128(%rsp) *)
  0x44; 0x39; 0xfd;                                    (* 0x1987 (+0x340): cmp    %r15d,%ebp *)
  0x73; 0x4e;                                          (* 0x198a (+0x343): jae    0x19da (+0x393) *)
  0x8b; 0x04; 0xac;                                    (* 0x198c (+0x345): mov    (%rsp,%rbp,4),%eax *)
  0x8b; 0x8c; 0x24; 0x00; 0x01; 0x00; 0x00;            (* 0x198f (+0x348): mov    0x100(%rsp),%ecx *)
  0x39; 0xc8;                                          (* 0x1996 (+0x34f): cmp    %ecx,%eax *)
  0x72; 0x2a;                                          (* 0x1998 (+0x351): jb     0x19c4 (+0x37d) *)
  0x29; 0xc8;                                          (* 0x199a (+0x353): sub    %ecx,%eax *)
  0x45; 0x8b; 0x44; 0x24; 0x04;                        (* 0x199c (+0x355): mov    0x4(%r12),%r8d *)
  0x4d; 0x8b; 0x4c; 0x24; 0x10;                        (* 0x19a1 (+0x35a): mov    0x10(%r12),%r9 *)
  0x31; 0xd2;                                          (* 0x19a6 (+0x35f): xor    %edx,%edx *)
  0x44; 0x39; 0xc2;                                    (* 0x19a8 (+0x361): cmp    %r8d,%edx *)
  0x73; 0x0a;                                          (* 0x19ab (+0x364): jae    0x19b7 (+0x370) *)
  0x41; 0x3b; 0x04; 0x91;                              (* 0x19ad (+0x366): cmp    (%r9,%rdx,4),%eax *)
  0x74; 0x11;                                          (* 0x19b1 (+0x36a): je     0x19c4 (+0x37d) *)
  0xff; 0xc2;                                          (* 0x19b3 (+0x36c): inc    %edx *)
  0xeb; 0xf1;                                          (* 0x19b5 (+0x36e): jmp    0x19a8 (+0x361) *)
  0xc7; 0x84; 0x24; 0x28; 0x01; 0x00; 0x00; 0x01; 0x00; 0x00; 0x00; (* 0x19b7 (+0x370): movl $0x1,0x128(%rsp) *)
  0xeb; 0x12;                                          (* 0x19c2 (+0x37b): jmp    0x19d6 (+0x38f) *)
  0x44; 0x89; 0xf8;                                    (* 0x19c4 (+0x37d): mov    %r15d,%eax *)
  0xff; 0xc8;                                          (* 0x19c7 (+0x380): dec    %eax *)
  0x29; 0xe8;                                          (* 0x19c9 (+0x382): sub    %ebp,%eax *)
  0x42; 0x89; 0x84; 0xb4; 0x80; 0x00; 0x00; 0x00;      (* 0x19cb (+0x384): mov    %eax,0x80(%rsp,%r14,4) *)
  0x41; 0xff; 0xc6;                                    (* 0x19d3 (+0x38c): inc    %r14d *)
  0xff; 0xc5;                                          (* 0x19d6 (+0x38f): inc    %ebp *)
  0xeb; 0xad;                                          (* 0x19d8 (+0x391): jmp    0x1987 (+0x340) *)
  0x48; 0x89; 0xdf;                                    (* 0x19da (+0x393): mov    %rbx,%rdi *)
  0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;            (* 0x19dd (+0x396): mov    0x120(%rsp),%esi *)
  0xe8; 0x9b; 0xe6; 0xff; 0xff;                        (* 0x19e4 (+0x39d): call   0x0084 (.Lho_var_level) *)
  0x89; 0xc5;                                          (* 0x19e9 (+0x3a2): mov    %eax,%ebp *)
  0x83; 0xbc; 0x24; 0x28; 0x01; 0x00; 0x00; 0x00;      (* 0x19eb (+0x3a4): cmpl   $0x0,0x128(%rsp) *)
  0x75; 0x0b;                                          (* 0x19f3 (+0x3ac): jne    0x1a00 (+0x3b9) *)
  0x41; 0x3b; 0x6c; 0x24; 0x0c;                        (* 0x19f5 (+0x3ae): cmp    0xc(%r12),%ebp *)
  0x0f; 0x86; 0xd2; 0x00; 0x00; 0x00;                  (* 0x19fa (+0x3b3): jbe    0x1ad2 (+0x48b) *)
  0x41; 0x3b; 0x6c; 0x24; 0x0c;                        (* 0x1a00 (+0x3b9): cmp    0xc(%r12),%ebp *)
  0x76; 0x05;                                          (* 0x1a05 (+0x3be): jbe    0x1a0c (+0x3c5) *)
  0x41; 0x8b; 0x6c; 0x24; 0x0c;                        (* 0x1a07 (+0x3c0): mov    0xc(%r12),%ebp *)
  0x44; 0x89; 0xb4; 0x24; 0x24; 0x01; 0x00; 0x00;      (* 0x1a0c (+0x3c5): mov    %r14d,0x124(%rsp) *)
  0x48; 0x89; 0xdf;                                    (* 0x1a14 (+0x3cd): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x1a17 (+0x3d0): mov    %ebp,%esi *)
  0xe8; 0xc0; 0xe7; 0xff; 0xff;                        (* 0x1a19 (+0x3d2): call   0x01de (.Lho_fresh_local) *)
  0x48; 0x85; 0xc0;                                    (* 0x1a1e (+0x3d7): test   %rax,%rax *)
  0x0f; 0x88; 0x1c; 0x02; 0x00; 0x00;                  (* 0x1a21 (+0x3da): js     0x1c43 (+0x5fc) *)
  0x89; 0xc5;                                          (* 0x1a27 (+0x3e0): mov    %eax,%ebp *)
  0x48; 0x89; 0xdf;                                    (* 0x1a29 (+0x3e2): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x1a2c (+0x3e5): mov    %ebp,%esi *)
  0x44; 0x89; 0xfa;                                    (* 0x1a2e (+0x3e7): mov    %r15d,%edx *)
  0x48; 0x8d; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;      (* 0x1a31 (+0x3ea): lea    0x80(%rsp),%rcx *)
  0x44; 0x8b; 0x84; 0x24; 0x24; 0x01; 0x00; 0x00;      (* 0x1a39 (+0x3f2): mov    0x124(%rsp),%r8d *)
  0xe8; 0xd1; 0xfa; 0xff; 0xff;                        (* 0x1a41 (+0x3fa): call   0x1517 (.Lho_build_proj) *)
  0x48; 0x85; 0xc0;                                    (* 0x1a46 (+0x3ff): test   %rax,%rax *)
  0x0f; 0x88; 0xf4; 0x01; 0x00; 0x00;                  (* 0x1a49 (+0x402): js     0x1c43 (+0x5fc) *)
  0x48; 0x89; 0xdf;                                    (* 0x1a4f (+0x408): mov    %rbx,%rdi *)
  0x8b; 0xb4; 0x24; 0x20; 0x01; 0x00; 0x00;            (* 0x1a52 (+0x40b): mov    0x120(%rsp),%esi *)
  0x89; 0xc2;                                          (* 0x1a59 (+0x412): mov    %eax,%edx *)
  0xe8; 0xbe; 0xe6; 0xff; 0xff;                        (* 0x1a5b (+0x414): call   0x011e (.Lho_bind_node) *)
  0x48; 0x85; 0xc0;                                    (* 0x1a60 (+0x419): test   %rax,%rax *)
  0x0f; 0x88; 0xda; 0x01; 0x00; 0x00;                  (* 0x1a63 (+0x41c): js     0x1c43 (+0x5fc) *)
  0x31; 0xd2;                                          (* 0x1a69 (+0x422): xor    %edx,%edx *)
  0x45; 0x31; 0xf6;                                    (* 0x1a6b (+0x424): xor    %r14d,%r14d *)
  0x44; 0x39; 0xfa;                                    (* 0x1a6e (+0x427): cmp    %r15d,%edx *)
  0x73; 0x43;                                          (* 0x1a71 (+0x42a): jae    0x1ab6 (+0x46f) *)
  0x8b; 0x04; 0x94;                                    (* 0x1a73 (+0x42c): mov    (%rsp,%rdx,4),%eax *)
  0x8b; 0x8c; 0x24; 0x00; 0x01; 0x00; 0x00;            (* 0x1a76 (+0x42f): mov    0x100(%rsp),%ecx *)
  0x39; 0xc8;                                          (* 0x1a7d (+0x436): cmp    %ecx,%eax *)
  0x72; 0x26;                                          (* 0x1a7f (+0x438): jb     0x1aa7 (+0x460) *)
  0x29; 0xc8;                                          (* 0x1a81 (+0x43a): sub    %ecx,%eax *)
  0x45; 0x8b; 0x44; 0x24; 0x04;                        (* 0x1a83 (+0x43c): mov    0x4(%r12),%r8d *)
  0x4d; 0x8b; 0x4c; 0x24; 0x10;                        (* 0x1a88 (+0x441): mov    0x10(%r12),%r9 *)
  0x31; 0xf6;                                          (* 0x1a8d (+0x446): xor    %esi,%esi *)
  0x44; 0x39; 0xc6;                                    (* 0x1a8f (+0x448): cmp    %r8d,%esi *)
  0x73; 0x1e;                                          (* 0x1a92 (+0x44b): jae    0x1ab2 (+0x46b) *)
  0x41; 0x3b; 0x04; 0xb1;                              (* 0x1a94 (+0x44d): cmp    (%r9,%rsi,4),%eax *)
  0x74; 0x04;                                          (* 0x1a98 (+0x451): je     0x1a9e (+0x457) *)
  0xff; 0xc6;                                          (* 0x1a9a (+0x453): inc    %esi *)
  0xeb; 0xf1;                                          (* 0x1a9c (+0x455): jmp    0x1a8f (+0x448) *)
  0x44; 0x89; 0xc0;                                    (* 0x1a9e (+0x457): mov    %r8d,%eax *)
  0xff; 0xc8;                                          (* 0x1aa1 (+0x45a): dec    %eax *)
  0x29; 0xf0;                                          (* 0x1aa3 (+0x45c): sub    %esi,%eax *)
  0x01; 0xc8;                                          (* 0x1aa5 (+0x45e): add    %ecx,%eax *)
  0x42; 0x89; 0x84; 0xb4; 0x80; 0x00; 0x00; 0x00;      (* 0x1aa7 (+0x460): mov    %eax,0x80(%rsp,%r14,4) *)
  0x41; 0xff; 0xc6;                                    (* 0x1aaf (+0x468): inc    %r14d *)
  0xff; 0xc2;                                          (* 0x1ab2 (+0x46b): inc    %edx *)
  0xeb; 0xb8;                                          (* 0x1ab4 (+0x46d): jmp    0x1a6e (+0x427) *)
  0x48; 0x89; 0xdf;                                    (* 0x1ab6 (+0x46f): mov    %rbx,%rdi *)
  0x89; 0xee;                                          (* 0x1ab9 (+0x472): mov    %ebp,%esi *)
  0x31; 0xd2;                                          (* 0x1abb (+0x474): xor    %edx,%edx *)
  0x48; 0x8d; 0x8c; 0x24; 0x80; 0x00; 0x00; 0x00;      (* 0x1abd (+0x476): lea    0x80(%rsp),%rcx *)
  0x45; 0x89; 0xf0;                                    (* 0x1ac5 (+0x47e): mov    %r14d,%r8d *)
  0xe8; 0x4a; 0xfa; 0xff; 0xff;                        (* 0x1ac8 (+0x481): call   0x1517 (.Lho_build_proj) *)
  0xe9; 0x71; 0x01; 0x00; 0x00;                        (* 0x1acd (+0x486): jmp    0x1c43 (+0x5fc) *)
  0x44; 0x8b; 0xbc; 0x24; 0x10; 0x01; 0x00; 0x00;      (* 0x1ad2 (+0x48b): mov    0x110(%rsp),%r15d *)
  0x4c; 0x8b; 0xb3; 0x90; 0x01; 0x00; 0x00;            (* 0x1ada (+0x493): mov    0x190(%rbx),%r14 *)
  0x4c; 0x89; 0xb4; 0x24; 0x08; 0x01; 0x00; 0x00;      (* 0x1ae1 (+0x49a): mov    %r14,0x108(%rsp) *)
  0x4b; 0x8d; 0x04; 0x3e;                              (* 0x1ae9 (+0x4a2): lea    (%r14,%r15,1),%rax *)
  0x48; 0x3b; 0x83; 0x98; 0x01; 0x00; 0x00;            (* 0x1aed (+0x4a6): cmp    0x198(%rbx),%rax *)
  0x0f; 0x87; 0x39; 0x01; 0x00; 0x00;                  (* 0x1af4 (+0x4ad): ja     0x1c33 (+0x5ec) *)
  0x48; 0x89; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x1afa (+0x4b3): mov    %rax,0x190(%rbx) *)
  0x31; 0xed;                                          (* 0x1b01 (+0x4ba): xor    %ebp,%ebp *)
  0x44; 0x39; 0xfd;                                    (* 0x1b03 (+0x4bc): cmp    %r15d,%ebp *)
  0x73; 0x48;                                          (* 0x1b06 (+0x4bf): jae    0x1b50 (+0x509) *)
  0x8b; 0x84; 0x24; 0x14; 0x01; 0x00; 0x00;            (* 0x1b08 (+0x4c1): mov    0x114(%rsp),%eax *)
  0x01; 0xe8;                                          (* 0x1b0f (+0x4c8): add    %ebp,%eax *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x1b11 (+0x4ca): mov    0x8(%rbx),%rcx *)
  0x8b; 0x0c; 0x81;                                    (* 0x1b15 (+0x4ce): mov    (%rcx,%rax,4),%ecx *)
  0x48; 0x89; 0xdf;                                    (* 0x1b18 (+0x4d1): mov    %rbx,%rdi *)
  0x4c; 0x89; 0xe6;                                    (* 0x1b1b (+0x4d4): mov    %r12,%rsi *)
  0x8b; 0x94; 0x24; 0x00; 0x01; 0x00; 0x00;            (* 0x1b1e (+0x4d7): mov    0x100(%rsp),%edx *)
  0x44; 0x8b; 0x84; 0x24; 0x04; 0x01; 0x00; 0x00;      (* 0x1b25 (+0x4de): mov    0x104(%rsp),%r8d *)
  0x41; 0xff; 0xc0;                                    (* 0x1b2d (+0x4e6): inc    %r8d *)
  0xe8; 0x12; 0xfb; 0xff; 0xff;                        (* 0x1b30 (+0x4e9): call   0x1647 (.Lho_prune_rename) *)
  0x48; 0x85; 0xc0;                                    (* 0x1b35 (+0x4ee): test   %rax,%rax *)
  0x0f; 0x8e; 0xe4; 0x00; 0x00; 0x00;                  (* 0x1b38 (+0x4f1): jle    0x1c22 (+0x5db) *)
  0x48; 0x8b; 0x8b; 0x88; 0x01; 0x00; 0x00;            (* 0x1b3e (+0x4f7): mov    0x188(%rbx),%rcx *)
  0x49; 0x8d; 0x14; 0x2e;                              (* 0x1b45 (+0x4fe): lea    (%r14,%rbp,1),%rdx *)
  0x89; 0x04; 0x91;                                    (* 0x1b49 (+0x502): mov    %eax,(%rcx,%rdx,4) *)
  0xff; 0xc5;                                          (* 0x1b4c (+0x505): inc    %ebp *)
  0xeb; 0xb3;                                          (* 0x1b4e (+0x507): jmp    0x1b03 (+0x4bc) *)
  0x48; 0x89; 0xdf;                                    (* 0x1b50 (+0x509): mov    %rbx,%rdi *)
  0x48; 0x8b; 0xb4; 0x24; 0x18; 0x01; 0x00; 0x00;      (* 0x1b53 (+0x50c): mov    0x118(%rsp),%rsi *)
  0xe8; 0xa1; 0xe5; 0xff; 0xff;                        (* 0x1b5b (+0x514): call   0x0101 (.Lho_is_apply) *)
  0x85; 0xc0;                                          (* 0x1b60 (+0x519): test   %eax,%eax *)
  0x0f; 0x84; 0x86; 0x00; 0x00; 0x00;                  (* 0x1b62 (+0x51b): je     0x1bee (+0x5a7) *)
  0x4c; 0x8b; 0x83; 0x88; 0x01; 0x00; 0x00;            (* 0x1b68 (+0x521): mov    0x188(%rbx),%r8 *)
  0x4f; 0x8d; 0x04; 0xb0;                              (* 0x1b6f (+0x528): lea    (%r8,%r14,4),%r8 *)
  0x41; 0x8b; 0x30;                                    (* 0x1b73 (+0x52c): mov    (%r8),%esi *)
  0x48; 0x8d; 0x0c; 0xb6;                              (* 0x1b76 (+0x52f): lea    (%rsi,%rsi,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x1b7a (+0x533): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x1b7e (+0x537): add    (%rbx),%rcx *)
  0x41; 0x83; 0xff; 0x01;                              (* 0x1b81 (+0x53a): cmp    $0x1,%r15d *)
  0x75; 0x20;                                          (* 0x1b85 (+0x53e): jne    0x1ba7 (+0x560) *)
  0x80; 0x39; 0x03;                                    (* 0x1b87 (+0x540): cmpb   $0x3,(%rcx) *)
  0x74; 0x62;                                          (* 0x1b8a (+0x543): je     0x1bee (+0x5a7) *)
  0x80; 0x39; 0x04;                                    (* 0x1b8c (+0x545): cmpb   $0x4,(%rcx) *)
  0x74; 0x5d;                                          (* 0x1b8f (+0x548): je     0x1bee (+0x5a7) *)
  0x89; 0xf0;                                          (* 0x1b91 (+0x54a): mov    %esi,%eax *)
  0x48; 0x8b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;      (* 0x1b93 (+0x54c): mov    0x108(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x1b9b (+0x554): mov    %rcx,0x190(%rbx) *)
  0xe9; 0x9c; 0x00; 0x00; 0x00;                        (* 0x1ba2 (+0x55b): jmp    0x1c43 (+0x5fc) *)
  0x41; 0x83; 0xff; 0x02;                              (* 0x1ba7 (+0x560): cmp    $0x2,%r15d *)
  0x72; 0x41;                                          (* 0x1bab (+0x564): jb     0x1bee (+0x5a7) *)
  0x80; 0x39; 0x08;                                    (* 0x1bad (+0x566): cmpb   $0x8,(%rcx) *)
  0x74; 0x1b;                                          (* 0x1bb0 (+0x569): je     0x1bcd (+0x586) *)
  0x80; 0x39; 0x00;                                    (* 0x1bb2 (+0x56b): cmpb   $0x0,(%rcx) *)
  0x75; 0x37;                                          (* 0x1bb5 (+0x56e): jne    0x1bee (+0x5a7) *)
  0x56;                                                (* 0x1bb7 (+0x570): push   %rsi *)
  0x41; 0x50;                                          (* 0x1bb8 (+0x571): push   %r8 *)
  0x48; 0x89; 0xdf;                                    (* 0x1bba (+0x573): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x71; 0x18;                              (* 0x1bbd (+0x576): mov    0x18(%rcx),%rsi *)
  0xe8; 0x3b; 0xe5; 0xff; 0xff;                        (* 0x1bc1 (+0x57a): call   0x0101 (.Lho_is_apply) *)
  0x41; 0x58;                                          (* 0x1bc6 (+0x57f): pop    %r8 *)
  0x5e;                                                (* 0x1bc8 (+0x581): pop    %rsi *)
  0x85; 0xc0;                                          (* 0x1bc9 (+0x582): test   %eax,%eax *)
  0x74; 0x21;                                          (* 0x1bcb (+0x584): je     0x1bee (+0x5a7) *)
  0x48; 0x89; 0xdf;                                    (* 0x1bcd (+0x586): mov    %rbx,%rdi *)
  0x49; 0x8d; 0x50; 0x04;                              (* 0x1bd0 (+0x589): lea    0x4(%r8),%rdx *)
  0x41; 0x8d; 0x4f; 0xff;                              (* 0x1bd4 (+0x58d): lea    -0x1(%r15),%ecx *)
  0xe8; 0xd4; 0xed; 0xff; 0xff;                        (* 0x1bd8 (+0x591): call   0x09b1 (tcalc_x86_ho_beta_reduce) *)
  0x48; 0x8b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;      (* 0x1bdd (+0x596): mov    0x108(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x1be5 (+0x59e): mov    %rcx,0x190(%rbx) *)
  0xeb; 0x55;                                          (* 0x1bec (+0x5a5): jmp    0x1c43 (+0x5fc) *)
  0x4c; 0x8b; 0x83; 0x88; 0x01; 0x00; 0x00;            (* 0x1bee (+0x5a7): mov    0x188(%rbx),%r8 *)
  0x4f; 0x8d; 0x04; 0xb0;                              (* 0x1bf5 (+0x5ae): lea    (%r8,%r14,4),%r8 *)
  0x48; 0x89; 0xdf;                                    (* 0x1bf9 (+0x5b2): mov    %rbx,%rdi *)
  0xbe; 0x00; 0x00; 0x00; 0x00;                        (* 0x1bfc (+0x5b5): mov    $0x0,%esi *)
  0x48; 0x8b; 0x94; 0x24; 0x18; 0x01; 0x00; 0x00;      (* 0x1c01 (+0x5ba): mov    0x118(%rsp),%rdx *)
  0x44; 0x89; 0xf9;                                    (* 0x1c09 (+0x5c2): mov    %r15d,%ecx *)
  0xe8; 0x46; 0xe6; 0xff; 0xff;                        (* 0x1c0c (+0x5c5): call   0x0257 (tcalc_x86_ho_intern) *)
  0x48; 0x8b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;      (* 0x1c11 (+0x5ca): mov    0x108(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x1c19 (+0x5d2): mov    %rcx,0x190(%rbx) *)
  0xeb; 0x21;                                          (* 0x1c20 (+0x5d9): jmp    0x1c43 (+0x5fc) *)
  0x48; 0x8b; 0x8c; 0x24; 0x08; 0x01; 0x00; 0x00;      (* 0x1c22 (+0x5db): mov    0x108(%rsp),%rcx *)
  0x48; 0x89; 0x8b; 0x90; 0x01; 0x00; 0x00;            (* 0x1c2a (+0x5e3): mov    %rcx,0x190(%rbx) *)
  0xeb; 0x10;                                          (* 0x1c31 (+0x5ea): jmp    0x1c43 (+0x5fc) *)
  0x48; 0xc7; 0xc0; 0xf0; 0xff; 0xff; 0xff;            (* 0x1c33 (+0x5ec): mov    $-16,%rax *)
  0xeb; 0x07;                                          (* 0x1c3a (+0x5f3): jmp    0x1c43 (+0x5fc) *)
  0x44; 0x89; 0xe8;                                    (* 0x1c3c (+0x5f5): mov    %r13d,%eax *)
  0xeb; 0x02;                                          (* 0x1c3f (+0x5f8): jmp    0x1c43 (+0x5fc) *)
  0x31; 0xc0;                                          (* 0x1c41 (+0x5fa): xor    %eax,%eax *)
  0x48; 0x81; 0xc4; 0x38; 0x01; 0x00; 0x00;            (* 0x1c43 (+0x5fc): add    $0x138,%rsp *)
  0x41; 0x5f;                                          (* 0x1c4a (+0x603): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x1c4c (+0x605): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x1c4e (+0x607): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x1c50 (+0x609): pop    %r12 *)
  0x5d;                                                (* 0x1c52 (+0x60b): pop    %rbp *)
  0x5b;                                                (* 0x1c53 (+0x60c): pop    %rbx *)
  0xc3;                                                (* 0x1c54 (+0x60d): ret *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x1c55 (+0x60e): mov    $-7,%rax *)
  0xc3                                                 (* 0x1c5c (+0x615): ret *)
];;

let TCALC_X86_HO_PRUNE_RENAME_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_prune_rename_mc;;
let BYTES_LOADED_HO_PRUNE_RENAME = prove_ho_slice_loaded 0x1647 tcalc_x86_ho_prune_rename_mc;;
let HO_PRUNE_RENAME_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x1647 tcalc_x86_ho_prune_rename_mc;;

(* ========================================================================= *)
(* Compositional callee contracts for Slices 15..19                          *)
(* ========================================================================= *)

let ho_as_miller_flex_contract = new_definition
 `ho_as_miller_flex_contract (pc:num) (ho:int64) (st_sz:num)
     (flex_f:A->int32->int32->(int64#int32#int32#(num->int32)#A))
     (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A lam_depth:int32 t:int32 out_p:int64
     stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      nonoverlapping (word_sub stk_p (word st_sz), st_sz + 8) (out_p, 128)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                 read RIP s = word (pc + 0x122b) /\
                 read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
                 read RDI s = ho /\ read ESI s = lam_depth /\ read EDX s = t /\ read RCX s = out_p /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 ho_mem st s)
            (\s. let res = flex_f st lam_depth t in
                 read RIP s = ret /\
                 read RSP s = word_add stk_p (word 8) /\
                 read RAX s = FST res /\
                 read RDX s = word_zx (FST (SND res)) /\
                 read RCX s = word_zx (FST (SND (SND res))) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (!j:num. j < val (FST (SND res))
                    ==> read (memory :> bytes32 (word_add out_p (word (4 * j)))) s =
                        FST (SND (SND (SND res))) j) /\
                 ho_mem (SND (SND (SND (SND res)))) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz);
                        memory :> bytes (out_p, 128)] ,,
             ws_frame ,,
             MAYCHANGE [events])`;;

let ho_occurs_pair_mode_contract = new_definition
 `ho_occurs_pair_mode_contract (pc:num) (ho:int64) (st_sz:num)
     (occ_f:A->int32->int32->int32->int64#A)
     (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A target:int32 t:int32 depth:int32
     stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x136e) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read ESI s = target /\ read EDX s = t /\ read ECX s = depth /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (occ_f st target t depth) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (occ_f st target t depth)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_wrap_lams_spec = new_recursive_definition num_RECURSION
 `(ho_wrap_lams_spec 0 (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
                     (body:int32) (st:A) = (word_zx body:int64, st)) /\
  (ho_wrap_lams_spec (SUC n) intern_f body st =
     let r = intern_f st (word 8) (word 0) (word 1) (\j. body) in
     if ival (FST r) < &0 then r
     else ho_wrap_lams_spec n intern_f (word_zx (FST r)) (SND r))`;;

let ho_wrap_lams_contract = new_definition
 `ho_wrap_lams_contract (pc:num) (ho:int64)
     (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
     (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A n:int32 body:int32 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x14ca) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read ESI s = n /\ read EDX s = body /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. let res = ho_wrap_lams_spec (val n) intern_f body st in
             read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST res /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND res) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word 152), 152)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_build_proj_bvar_loop_spec = new_recursive_definition num_RECURSION
 `(ho_build_proj_bvar_loop_spec 0
     (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
     (scr_set:A->num->int32->A) (keep_fn:num->int32) (scr_base:num) (i:num) (st:A) =
     (word 1:int64, st)) /\
  (ho_build_proj_bvar_loop_spec (SUC rem_n) intern_f scr_set keep_fn scr_base i st =
     let r = intern_f st (word 7) (word_zx (keep_fn i)) (word 0) (\j. word 0) in
     if ival (FST r) < &0 then r
     else
       let st1 = scr_set (SND r) (scr_base + 1 + i) (word_zx (FST r)) in
       ho_build_proj_bvar_loop_spec rem_n intern_f scr_set keep_fn scr_base (SUC i) st1)`;;

let ho_build_proj_spec = new_definition
 `ho_build_proj_spec
    (capscratch:int64) (apply_syms_p:int64) (asym_fn:num->int32)
    (sp_of:A->int64) (sp_set:A->int64->A)
    (scr_set:A->num->int32->A) (scr_slice:A->num->num->int32)
    (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
    (st:A) (head:int32) (n_lams:int32) (keep_fn:num->int32) (k:int32) : int64#A =
    if k = word 0 then ho_wrap_lams_spec (val n_lams) intern_f head st
    else if 32 < val k then (word 0xfffffffffffffff9, st)
    else
      let saved = sp_of st in
      let total = val k + 1 in
      if val capscratch < val saved + total then (word 0xfffffffffffffff0, st)
      else
        let st0 = scr_set (sp_set st (word_add saved (word total))) (val saved) head in
        let lr = ho_build_proj_bvar_loop_spec (val k) intern_f scr_set keep_fn (val saved) 0 st0 in
        if ival (FST lr) < &0 then (FST lr, sp_set (SND lr) saved)
        else if apply_syms_p = word 0 \/ asym_fn total = word 0xffffffff then
          (word 0xfffffffffffffff9, sp_set (SND lr) saved)
        else
          let ir = intern_f (SND lr) (word 0) (word_zx (asym_fn total)) (word total) (scr_slice (SND lr) (val saved)) in
          let st2 = sp_set (SND ir) saved in
          if ival (FST ir) < &0 then (FST ir, st2)
          else ho_wrap_lams_spec (val n_lams) intern_f (word_zx (FST ir)) st2`;;

let ho_prune_rename_contract = new_definition
 `ho_prune_rename_contract (pc:num) (ho:int64) (st_sz:num)
     (pr_f:A->int64->int32->int32->int32->int64#A)
     (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A ctx:int64 depth:int32 t:int32 rec_d:int32
     stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x1647) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read RSI s = ctx /\ read EDX s = depth /\
             read ECX s = t /\ read R8D s = rec_d /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST (pr_f st ctx depth t rec_d) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             ho_mem (SND (pr_f st ctx depth t rec_d)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

(* ========================================================================= *)
(* Machine-code proofs for Slice 15 (.Lho_as_miller_flex)                    *)
(* ========================================================================= *)

let TCALC_X86_HO_AS_MILLER_FLEX_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv rdx0 rcx0.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x122b)) tcalc_x86_ho_as_miller_flex_mc /\
            read RIP s = word (pc + 0x135f) /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RAX s = rv /\ read RDX s = rdx0 /\ read RCX s = rcx0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = rv /\ read RDX s = rdx0 /\ read RCX s = rcx0 /\
            read RBX s = rbx0 /\ read RBP s = rbp0 /\
            read R12 s = r12_0 /\ read R13 s = r13_0 /\
            read R14 s = r14_0 /\ read R15 s = r15_0)
       (MAYCHANGE [RIP; RSP; RBX; RBP; R12; R13; R14; R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_mf = pc + 0x122b` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_mf + 0x134)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_mf" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Bare VAR / LOCAL and non-APP leaf fast paths of .Lho_as_miller_flex *)
let TCALC_X86_HO_AS_MILLER_FLEX_LEAF = prove
 (`!pc ho nodes lam_depth t out_p nk stackpointer returnaddress
    rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     ~(nk = word 0) /\
     nonoverlapping (word (pc + 0x122b), 323) (word_sub stackpointer (word 72), 80) /\
     nonoverlapping (ho, 456) (word_sub stackpointer (word 72), 80) /\
     nonoverlapping (word_add nodes (word (40 * val t)), 40) (word_sub stackpointer (word 72), 80)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x122b)) tcalc_x86_ho_as_miller_flex_mc /\
                read RIP s = word (pc + 0x122b) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = lam_depth /\ read EDX s = t /\ read RCX s = out_p /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 ho) s = nodes /\
                read (memory :> bytes8 (word_add nodes (word (40 * val t)))) s = nk)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if nk = word 3 \/ nk = word 4 then word_zx t else word 0) /\
                read RDX s = word 0 /\
                read RCX s = word 0 /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 72), 72)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ASM_CASES_TAC `nk:byte = word 3` THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_mf = pc + 0x122b` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (1--15) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (16--18) THEN
    RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (19--30) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL] THEN
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `72`)) THEN REWRITE_TAC (stack_frame_rews `72`) THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `72`;
    ASM_CASES_TAC `nk:byte = word 4` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_mf = pc + 0x122b` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (1--15) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (16--18) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (19--20) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (21--32) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `72`)) THEN REWRITE_TAC (stack_frame_rews `72`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `72`;
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_mf = pc + 0x122b` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (1--15) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (16--18) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (19--20) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `4 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (21--22) THEN
      RESOLVE_RIP_TAC[WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_AS_MILLER_FLEX_EXEC (23--34) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `72`)) THEN REWRITE_TAC (stack_frame_rews `72`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `72`
    ]
  ]);;

(* ========================================================================= *)
(* Machine-code proofs for Slice 16 (.Lho_occurs_pair_mode)                  *)
(* ========================================================================= *)

let TCALC_X86_HO_OCCURS_PAIR_MODE_DEPTH = prove
 (`!pc ho target t depth depth_lim stackpointer returnaddress.
     val depth_lim < val depth
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x136e)) tcalc_x86_ho_occurs_pair_mode_mc /\
                read RIP s = word (pc + 0x136e) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = target /\ read EDX s = t /\ read ECX s = depth /\
                read (memory :> bytes32 (word_add ho (word 440))) s = depth_lim)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 0xfffffffffffffff9)
           (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_op = pc + 0x136e` THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (1--2) THEN
  RESOLVE_RIP_TAC[CMP32_CF_EQ; JA_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (3--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_OCCURS_PAIR_MODE_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x136e)) tcalc_x86_ho_occurs_pair_mode_mc /\
            read RIP s = word (pc + 0x14b3) /\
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
  ABBREV_TAC `pc_op = pc + 0x136e` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_op + 0x145)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_op" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ho_occurs_app_loop_spec = new_recursive_definition num_RECURSION
 `(ho_occurs_app_loop_spec 0 (occ_f:A->int32->int32->int32->int64#A)
     (argv_of:A->num->int32) (target:int32) (aoff:int32) (i:num) (depth:int32) (best:int32) (st:A) =
     (word_zx best:int64, st)) /\
  (ho_occurs_app_loop_spec (SUC rem_n) occ_f argv_of target aoff i depth best st =
     let r = occ_f st target (argv_of st (val (word_add aoff (word i)))) (word_add depth (word 1)) in
     if ival (FST r) < &0 \/ word_zx (FST r):int32 = word 2 then r
     else
       let best' = if val best < val (word_zx (FST r):int32) then word_zx (FST r) else best in
       ho_occurs_app_loop_spec rem_n occ_f argv_of target aoff (SUC i) depth best' (SND r))`;;

let TCALC_X86_HO_OCCURS_APP_LOOP = prove
 (`!(rem_n:num) (pc:num) (ho:int64) (st_sz:num) (target:int32) (nargs:int32) (aoff:int32)
    (i:num) (depth:int32) (best:int32) (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (argv_of:A->num->int32) (occ_f:A->int32->int32->int32->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     i + rem_n = val nargs /\
     is_mem_ws_frame ws_frame /\
     ho_occurs_pair_mode_contract pc ho st_sz occ_f ho_mem ws_frame /\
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
     nonoverlapping (word (pc + 0x136e), 348) (word_sub stackpointer (word 80), 88) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 80), 88)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x1444) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = ho /\ read R12 s = word_zx target /\
                read R13 s = r13_0 /\ read R14 s = r14_0 /\
                read RBP s = word i /\ read R15 s = word_zx best /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s = depth /\
                read (memory :> bytes32 (word_sub stackpointer (word 68))) s = nargs /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = aoff /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_mem st s)
           (\s. let res = ho_occurs_app_loop_spec rem_n occ_f argv_of target aoff i depth best st in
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
  REWRITE_TAC[ho_occurs_app_loop_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    SUBGOAL_THEN `val (word i:int32) = val (nargs:int32)` ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
     SUBGOAL_THEN `i MOD 2 EXP 32 = i` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC;
      SAFE_ARITH_TAC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_OCCURS_PAIR_MODE) THEN
    ABBREV_TAC `pc_op = pc + 0x136e` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_op + 0x0d6)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_op" THEN WORD_PC_TAC; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; LE_REFL] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (3--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
    REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
              can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
             ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
           else fail()) THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC;
    SUBGOAL_THEN `i < val (nargs:int32) /\ i < 2 EXP 32 /\ SUC i < 2 EXP 32 /\ val (word i:int32) = i` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
     REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `ch_v:int32 = (argv_of:A->num->int32) st (val (word_add (aoff:int32) (word i)))` THEN
    ABBREV_TAC `or1:int64#A = (occ_f:A->int32->int32->int32->int64#A) st target ch_v (word_add depth (word 1))` THEN
    ABBREV_TUPLE_TAC "or1" ["orc"; "st1"] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x1467`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 72) /\
          read RAX s = orc /\
          read RBX s = ho /\ read R12 s = word_zx target /\
          read R13 s = r13_0 /\ read R14 s = r14_0 /\
          read RBP s = word i /\ read R15 s = word_zx best /\
          read (memory :> bytes32 (word_sub stackpointer (word 72))) s = depth /\
          read (memory :> bytes32 (word_sub stackpointer (word 68))) s = nargs /\
          read (memory :> bytes32 (word_sub stackpointer (word 64))) s = aoff /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ho_mem st1 s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x136e`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 80) /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x1467) /\
            read RDI s = ho /\ read ESI s = target /\ read EDX s = ch_v /\ read ECX s = word_add depth (word 1) /\
            read RBX s = ho /\ read R12 s = word_zx target /\
            read R13 s = r13_0 /\ read R14 s = r14_0 /\
            read RBP s = word i /\ read R15 s = word_zx best /\
            read (memory :> bytes32 (word_sub stackpointer (word 72))) s = depth /\
            read (memory :> bytes32 (word_sub stackpointer (word 68))) s = nargs /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = aoff /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ho_mem st s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_OCCURS_PAIR_MODE) THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) &&
             can (find_term ((=) `argv_of:A->num->int32`)) (concl th) then
            ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
              (MP (SPECL [`st:A`; `val (word_add (aoff:int32) (word i))`; `s0:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st s0`)))
          else fail()) THEN
        ABBREV_TAC `argv:int64 = read (memory :> bytes64 (word_add ho (word 8))) s0` THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (word_zx (word_add (aoff:int32) (word i)):int64))))) s0 = ch_v` ASSUME_TAC THENL
        [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
        ABBREV_TAC `pc_op = pc + 0x136e` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_op + 0x0d6)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_op" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (3--11) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; VAL_WORD_ZX_32_64] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_op" THEN WORD_PC_TAC THEN NO_TAC) THEN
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
        FIRST_ASSUM (fun cth ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_occurs_pair_mode_contract")) (concl cth) then
            let oc = SPECL [`st:A`; `target:int32`; `ch_v:int32`; `word_add (depth:int32) (word 1)`;
                            `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x1467):int64`;
                            `ho:int64`; `word i:int64`; `word_zx (target:int32):int64`; `r13_0:int64`;
                            `r14_0:int64`; `word_zx (best:int32):int64`]
                           (REWRITE_RULE[ho_occurs_pair_mode_contract] cth) in
            MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE oc))
          else fail()) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS; WORD_SUB_SUB_NORM] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS; WORD_SUB_SUB_NORM]) THEN
          NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["orc"; "st1"; "or1"] THEN ASM_REWRITE_TAC[] THEN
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
      ASM_CASES_TAC `ival (orc:int64) < &0` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_OCCURS_PAIR_MODE) THEN
        ABBREV_TAC `pc_op = pc + 0x136e` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_op + 0x0f9)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_op" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (3--10) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        ASM_CASES_TAC `word_zx (orc:int64):int32 = word 2` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_OCCURS_PAIR_MODE) THEN
          ABBREV_TAC `pc_op = pc + 0x136e` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_op + 0x0f9)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_op" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (5--12) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `word 80:int64`)) (concl pth) &&
                    can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 else fail()) THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          ASM_REWRITE_TAC[] THEN
          ABBREV_TAC `best1:int32 = if val (best:int32) < val (word_zx (orc:int64):int32) then word_zx orc else best` THEN
          ENSURES_SEQUENCE_TAC `pc + 0x1444`
           `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = ho /\ read R12 s = word_zx target /\
                read R13 s = r13_0 /\ read R14 s = r14_0 /\
                read RBP s = word (SUC i) /\ read R15 s = word_zx best1 /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s = depth /\
                read (memory :> bytes32 (word_sub stackpointer (word 68))) s = nargs /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = aoff /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_mem st1 s` THEN
          CONJ_TAC THENL [
            ASM_CASES_TAC `val (best:int32) < val (word_zx (orc:int64):int32)` THENL [
              SUBGOAL_THEN `best1:int32 = word_zx (orc:int64)` ASSUME_TAC THENL [UNABBREV_TAC "best1" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_OCCURS_PAIR_MODE) THEN
              ABBREV_TAC `pc_op = pc + 0x136e` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_op + 0x0f9)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_op" THEN WORD_PC_TAC; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (3--4) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (5--6) THEN
              RESOLVE_RIP_TAC[CMP32_CF_EQ; JBE_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; GSYM NOT_LT] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (7--9) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32] THEN
              REPEAT CONJ_TAC THEN
              TRY (EXPAND_TAC "pc_op" THEN WORD_PC_TAC THEN NO_TAC) THEN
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
              SUBGOAL_THEN `best1:int32 = best /\ val (word_zx (orc:int64):int32) <= val (best:int32)` STRIP_ASSUME_TAC THENL
              [CONJ_TAC THENL [UNABBREV_TAC "best1" THEN ASM_REWRITE_TAC[]; SAFE_ARITH_TAC]; ALL_TAC] THEN
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_OCCURS_PAIR_MODE) THEN
              ABBREV_TAC `pc_op = pc + 0x136e` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_op + 0x0f9)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_op" THEN WORD_PC_TAC; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (3--4) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (5--6) THEN
              RESOLVE_RIP_TAC[CMP32_CF_EQ; JBE_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_OCCURS_PAIR_MODE_EXEC (7--8) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32] THEN
              REPEAT CONJ_TAC THEN
              TRY (EXPAND_TAC "pc_op" THEN WORD_PC_TAC THEN NO_TAC) THEN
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
              SAFE_MONOTONE_MAYCHANGE_TAC
            ];
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `ho:int64`; `st_sz:num`; `target:int32`; `nargs:int32`; `aoff:int32`;
               `SUC i`; `depth:int32`; `best1:int32`; `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
               `argv_of:A->num->int32`; `occ_f:A->int32->int32->int32->int64#A`;
               `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st1:A`]) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC]
          ]
        ]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Complete entry-to-ret proof for Slice 17 (.Lho_wrap_lams, 77B)            *)
(* ========================================================================= *)

let TCALC_X86_HO_WRAP_LAMS_LOOP = prove
 (`!(rem_n:num) (pc:num) (ho:int64) (body:int32)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     rem_n < 2 EXP 32 /\
     is_mem_ws_frame ws_frame /\
     ho_intern_contract pc ho intern_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word 152), 104)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 24) \/ a = word_sub stackpointer (word 16) \/
                 a = word_sub stackpointer (word 8) \/ a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word 152), 104)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 24)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     nonoverlapping (word (pc + 0x14ca), 77) (word_sub stackpointer (word 152), 160) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 152), 160)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x14dc) /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RBX s = ho /\ read R12 s = word rem_n /\ read R13 s = word_zx body /\
                read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_mem st s)
           (\s. let res = ho_wrap_lams_spec rem_n intern_f body st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 152), 128)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ho_wrap_lams_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_WRAP_LAMS) THEN
    ABBREV_TAC `pc_wl = pc + 0x14ca` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_wl + 0x012)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_wl" THEN WORD_PC_TAC; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_WRAP_LAMS_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_WRAP_LAMS_EXEC (3--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
    REPEAT CONJ_TAC THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
              can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
             ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
           else fail()) THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC;
    ABBREV_TAC `ir:int64#A = (intern_f:A->int32->int64->int32->(num->int32)->int64#A) st (word 8) (word 0) (word 1) (\j. body)` THEN
    ABBREV_TUPLE_TAC "ir" ["irc"; "st1"] THEN
    SUBGOAL_THEN `val (word (SUC rem_n):int32) = SUC rem_n /\ ~(word (SUC rem_n):int32 = word 0)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [
       REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
       REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `SUC rem_n MOD 2 EXP 32 = SUC rem_n` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ARITH_TAC]
     ]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x14fd`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RAX s = irc /\
          read RBX s = ho /\ read R12 s = word (SUC rem_n) /\ read R13 s = word_zx body /\
          read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ho_mem st1 s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x0257`
       `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
            read RSP s = word_sub stackpointer (word 48) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x14fd) /\
            read RDI s = ho /\ read ESI s = word 8 /\ read RDX s = word 0 /\
            read ECX s = word 1 /\ read R8 s = word_sub stackpointer (word 40) /\
            read RBX s = ho /\ read R12 s = word (SUC rem_n) /\ read R13 s = word_zx body /\
            read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
            (!i:num. i < val (word 1:int32)
               ==> read (memory :> bytes32 (word_add (word_sub stackpointer (word 40)) (word (4 * i)))) s = body) /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            ho_mem st s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_WRAP_LAMS) THEN
        ABBREV_TAC `pc_wl = pc + 0x14ca` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_wl + 0x012)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_wl" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_WRAP_LAMS_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_WRAP_LAMS_EXEC (3--9) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_wl" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (X_GEN_TAC `i:num` THEN REWRITE_TAC[VAL_WORD_1; ARITH_RULE `i < 1 <=> i = 0`] THEN
             DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; ARITH_RULE `0 <= 40 /\ 40 - 0 = 40`] THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `152`)) THEN REWRITE_TAC (stack_frame_rews `152`) THEN
             ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `152`)) THEN REWRITE_TAC (stack_frame_rews `152`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `48`
               else fail()) THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `152`;
        FIRST_ASSUM (fun cth ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_intern_contract")) (concl cth) then
            let ic = MP (SPECL [`st:A`; `word 8:int32`; `word 0:int64`; `word 1:int32`;
                                `word_sub (stackpointer:int64) (word 40)`; `(\j:num. body:int32)`;
                                `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x14fd):int64`;
                                `ho:int64`; `rbp0:int64`; `word (SUC rem_n):int64`; `word_zx (body:int32):int64`;
                                `r14_0:int64`; `r15_0:int64`]
                               (REWRITE_RULE[ho_intern_contract] cth))
                        (prove (`nonoverlapping (word_sub (word_sub (stackpointer:int64) (word 48)) (word 104), 112)
                                                (word_sub stackpointer (word 40), 4 * val (word 1:int32))`,
                                REWRITE_TAC[VAL_WORD_1; MULT_CLAUSES] THEN
                                REWRITE_TAC (stack_frame_rews `152`) THEN NONOVERLAPPING_TAC)) in
            MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE ic))
          else fail()) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `i:num` THEN REWRITE_TAC[VAL_WORD_1; ARITH_RULE `i < 1 <=> i = 0`] THEN
          DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_CLAUSES; ARITH_RULE `0 <= 40 /\ 40 - 0 = 40`] THEN
          FIRST_X_ASSUM (MP_TAC o SPEC `0`) THEN
          REWRITE_TAC[VAL_WORD_1; MULT_CLAUSES; WORD_ADD_0; ARITH_RULE `0 < 1`];
          NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
          REWRITE_TAC (stack_frame_rews `152`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
          NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["irc"; "st1"; "ir"] THEN ASM_REWRITE_TAC[] THEN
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
      ASM_CASES_TAC `ival (irc:int64) < &0` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_WRAP_LAMS) THEN
        ABBREV_TAC `pc_wl = pc + 0x14ca` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_wl + 0x033)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_wl" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_WRAP_LAMS_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_WRAP_LAMS_EXEC (3--7) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x14dc`
         `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
              read RSP s = word_sub stackpointer (word 40) /\
              read RBX s = ho /\ read R12 s = word rem_n /\ read R13 s = word_zx (word_zx irc:int32) /\
              read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              ho_mem st1 s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_WRAP_LAMS) THEN
          ABBREV_TAC `pc_wl = pc + 0x14ca` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_wl + 0x033)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_wl" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_WRAP_LAMS_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_WRAP_LAMS_EXEC (3--5) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32] THEN
          REPEAT CONJ_TAC THEN
          TRY (EXPAND_TAC "pc_wl" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                 if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
                    can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                   MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                   ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
                 else fail()) THEN NO_TAC) THEN
          TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_SUB; VAL_WORD; VAL_WORD_1; DIMINDEX_32; DIMINDEX_64] THEN
               SUBGOAL_THEN `SUC rem_n MOD 2 EXP 32 = SUC rem_n /\ 1 MOD 2 EXP 32 = 1 /\ rem_n MOD 2 EXP 64 = rem_n /\
                             (SUC rem_n + 2 EXP 32 - 1) MOD 2 EXP 32 = rem_n`
                 (fun th -> REWRITE_TAC[th]) THEN
               REPEAT CONJ_TAC THENL [
                 MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
                 ARITH_TAC;
                 MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
                 SUBGOAL_THEN `SUC rem_n + 2 EXP 32 - 1 = rem_n + 2 EXP 32` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
                 ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL] THEN
                 MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
               ] THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `ho:int64`; `word_zx (irc:int64):int32`;
             `stackpointer:int64`; `returnaddress:int64`;
             `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
             `intern_f:A->int32->int64->int32->(num->int32)->int64#A`;
             `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st1:A`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC]
        ]
      ]
    ]
  ]);;

let TCALC_X86_HO_WRAP_LAMS_CORRECT = prove
 (`!(pc:num) (ho:int64) (n:int32) (body:int32)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (intern_f:A->int32->int64->int32->(num->int32)->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     is_mem_ws_frame ws_frame /\
     ho_intern_contract pc ho intern_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word 152), 104)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 24) \/ a = word_sub stackpointer (word 16) \/
                 a = word_sub stackpointer (word 8) \/ a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word 152), 104)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; R12; R13] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     nonoverlapping (word (pc + 0x14ca), 77) (word_sub stackpointer (word 152), 160) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 152), 160)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x14ca) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = n /\ read EDX s = body /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem st s)
           (\s. let res = ho_wrap_lams_spec (val n) intern_f body st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 152), 152)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `R12`; `R13`] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x14dc`
   `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
        read RSP s = word_sub stackpointer (word 40) /\
        read RBX s = ho /\ read R12 s = word (val (n:int32)) /\ read R13 s = word_zx body /\
        read RBP s = rbp0 /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        ho_mem st s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_WRAP_LAMS) THEN
    ABBREV_TAC `pc_wl = pc + 0x14ca` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_WRAP_LAMS_EXEC (1--7) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; GSYM WORD_ZX_WORD_32] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_wl" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_64] THEN
         CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
         MP_TAC (ISPEC `n:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC) THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `152`)) THEN REWRITE_TAC (stack_frame_rews `152`) THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
              can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
             ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `48`
           else fail()) THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `152`;
    MP_TAC (SPECL [`val (n:int32)`; `pc:num`; `ho:int64`; `body:int32`;
                   `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                   `intern_f:A->int32->int64->int32->(num->int32)->int64#A`;
                   `ho_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`; `st:A`]
                  TCALC_X86_HO_WRAP_LAMS_LOOP) THEN
    ANTS_TAC THENL [
      ASM_REWRITE_TAC[SOME_FLAGS] THEN CONJ_TAC THENL [
        MP_TAC (ISPEC `n:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC;
        REPEAT STRIP_TAC THEN FIRST_ASSUM (fun pth ->
          if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
             can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
            MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
            ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `48`
          else fail())
      ];
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN REWRITE_TAC (stack_frame_rews `152`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
        REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Machine-code proofs for Slice 18 (.Lho_build_proj) & Slice 19 (.Lho_prune)*)
(* ========================================================================= *)

let TCALC_X86_HO_BUILD_PROJ_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x1517)) tcalc_x86_ho_build_proj_mc /\
            read RIP s = word (pc + 0x1638) /\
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
  ABBREV_TAC `pc_bp = pc + 0x1517` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_bp + 0x121)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bp" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_BUILD_PROJ_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_BUILD_PROJ_GUARDS = prove
 (`!pc ho head n_lams keep_p k saved capscratch stackpointer returnaddress
    rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     ~(k = word 0) /\
     (32 < val k \/ (val k <= 32 /\ val capscratch < val saved + (val k + 1) /\ val saved + (val k + 1) < 2 EXP 64)) /\
     nonoverlapping (word (pc + 0x1517), 304) (word_sub stackpointer (word 72), 80) /\
     nonoverlapping (ho, 456) (word_sub stackpointer (word 72), 80)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x1517)) tcalc_x86_ho_build_proj_mc /\
                read RIP s = word (pc + 0x1517) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = head /\ read EDX s = n_lams /\
                read RCX s = keep_p /\ read R8D s = k /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add ho (word 400))) s = saved /\
                read (memory :> bytes64 (word_add ho (word 408))) s = capscratch)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if 32 < val k then word 0xfffffffffffffff9 else word 0xfffffffffffffff0) /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 72), 72)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_bp = pc + 0x1517` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BUILD_PROJ_EXEC (1--14) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BUILD_PROJ_EXEC (15--16) THEN
    SUBGOAL_THEN `(k:int32 = word 32) <=> val k = 32` ASSUME_TAC THENL
    [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
    RESOLVE_RIP_TAC[CMP32_CF_EQ; JA_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `32 MOD 2 EXP 32 = 32`; ARITH_RULE `~(~(32 <= x) \/ x = 32) <=> 32 < x`] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BUILD_PROJ_EXEC (17--26) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `72`)) THEN REWRITE_TAC (stack_frame_rews `72`) THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `72`;
    SUBGOAL_THEN `~(32 < val (k:int32)) /\ val (word_add (saved:int64) (word (val k + 1)):int64) = val saved + (val k + 1)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [SAFE_ARITH_TAC;
       REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `(val (k:int32) + 1) MOD 2 EXP 64 = val k + 1` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
       MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_bp = pc + 0x1517` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BUILD_PROJ_EXEC (1--14) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BUILD_PROJ_EXEC (15--16) THEN
    SUBGOAL_THEN `(k:int32 = word 32) <=> val k = 32` ASSUME_TAC THENL
    [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
    RESOLVE_RIP_TAC[CMP32_CF_EQ; JA_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD; DIMINDEX_32; ARITH_RULE `32 MOD 2 EXP 32 = 32`; ARITH_RULE `~(~(32 <= x) \/ x = 32) <=> 32 < x`] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BUILD_PROJ_EXEC (17--22) THEN
    SUBGOAL_THEN `word_add (saved:int64) (word_zx (word_zx (word_add (word_zx (k:int32):int64) (word 1)):int32):int64) = word_add saved (word (val k + 1))` ASSUME_TAC THENL
    [AP_TERM_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD; VAL_WORD_1; DIMINDEX_32; DIMINDEX_64; ARITH_RULE `MIN 64 32 = 32`] THEN
     SUBGOAL_THEN `val (k:int32) MOD 2 EXP 64 = val k /\ 1 MOD 2 EXP 64 = 1 /\ (val k + 1) MOD 2 EXP 64 = val k + 1 /\ (val k + 1) MOD 2 EXP 32 = val k + 1`
       (fun th -> REWRITE_TAC[th]) THEN
     REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC) THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(word_add (saved:int64) (word (val (k:int32) + 1)):int64 = capscratch) <=> val saved + (val k + 1) = val capscratch` ASSUME_TAC THENL
    [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; ASSUME `word_add (saved:int64) (word_zx (word_zx (word_add (word_zx (k:int32):int64) (word 1)):int32):int64) = word_add saved (word (val k + 1))`]) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; JA_SIMP; VAL_WORD_SUB_EQ_0; VAL_EQ; ARITH_RULE `~(~(a <= b) \/ b = a) <=> a < b`; ARITH_RULE `~(~(a <= b) \/ a = b) <=> a < b`] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BUILD_PROJ_EXEC (23--31) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `72`)) THEN REWRITE_TAC (stack_frame_rews `72`) THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `72`
  ]);;

let TCALC_X86_HO_PRUNE_RENAME_DEPTH = prove
 (`!pc ho ctx depth t rec_d depth_lim stackpointer returnaddress.
     val depth_lim < val rec_d
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x1647)) tcalc_x86_ho_prune_rename_mc /\
                read RIP s = word (pc + 0x1647) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read RSI s = ctx /\ read EDX s = depth /\
                read ECX s = t /\ read R8D s = rec_d /\
                read (memory :> bytes32 (word_add ho (word 440))) s = depth_lim)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 0xfffffffffffffff9)
           (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_pr = pc + 0x1647` THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_PRUNE_RENAME_EXEC (1--2) THEN
  RESOLVE_RIP_TAC[CMP32_CF_EQ; JA_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_PRUNE_RENAME_EXEC (3--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_PRUNE_RENAME_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x1647)) tcalc_x86_ho_prune_rename_mc /\
            read RIP s = word (pc + 0x1c43) /\
            read RSP s = word_sub stackpointer (word 360) /\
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
  ABBREV_TAC `pc_pr = pc + 0x1647` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_pr + 0x5fc)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pr" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_PRUNE_RENAME_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let () = Printf.printf "[PROVED] ho_miller (Slices 15..19 [0x122b..0x1c5d), 2,610B)\n%!";;
