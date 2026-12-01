(* ========================================================================= *)
(* HOL Light / s2n-bignum machine-code verification of tcalc_x86_ho_intern   *)
(* Target: build/tcalc_x86_ho.o, Slice 9 [0x0257 .. 0x059e) (839 bytes).     *)
(*                                                                           *)
(* Proves exact hash-consing parity with C11 intern():                       *)
(*   - Exact 64-bit hash mixing over (kind, val, nargs, args[0..nargs-1])    *)
(*   - Load-factor guard 2*(nnodes+1) >= nslots => TC_NEED_SLOTS (-14)       *)
(*   - Open-addressing probe loop with exact field + child-array comparison  *)
(*   - Capacity guards: nnodes >= capnodes => -12, nargv+nargs > capargv=>-13*)
(*   - Exact metadata computation: flags, maxvar, maxname, maxlocal,         *)
(*     loose_bvar (including BVAR saturation at 65535 & LAM decrement)       *)
(*   - Exact append-only node/argv/slot insertion + ho_intern_contract       *)
(* ========================================================================= *)

let tcalc_x86_ho_intern_mc =
  assert_elf_slice "tcalc_x86_ho_intern_mc" tcalc_x86_core_object 0x0257
[
  0x53;                                          (* 0x0257 (+0x000): push   %rbx *)
  0x55;                                          (* 0x0258 (+0x001): push   %rbp *)
  0x41; 0x54;                                    (* 0x0259 (+0x002): push   %r12 *)
  0x41; 0x55;                                    (* 0x025b (+0x004): push   %r13 *)
  0x41; 0x56;                                    (* 0x025d (+0x006): push   %r14 *)
  0x41; 0x57;                                    (* 0x025f (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                        (* 0x0261 (+0x00a): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                              (* 0x0265 (+0x00e): mov    %rdi,%rbx *)
  0x89; 0x34; 0x24;                              (* 0x0268 (+0x011): mov    %esi,(%rsp) *)
  0x48; 0x89; 0x54; 0x24; 0x08;                  (* 0x026b (+0x014): mov    %rdx,0x8(%rsp) *)
  0x89; 0x4c; 0x24; 0x10;                        (* 0x0270 (+0x019): mov    %ecx,0x10(%rsp) *)
  0x4d; 0x89; 0xc7;                              (* 0x0274 (+0x01d): mov    %r8,%r15 *)
  0x49; 0xbc; 0x15; 0x7c; 0x4a; 0x7f; 0xb9;      (* 0x0277 (+0x020): movabs $0x9e3779b97f4a7c15,%r12 *)
  0x79; 0x37; 0x9e;
  0x49; 0xbd; 0xcd; 0x8c; 0x55; 0xed; 0xd7;      (* 0x0281 (+0x02a): movabs $0xff51afd7ed558ccd,%r13 *)
  0xaf; 0x51; 0xff;
  0x89; 0xf0;                                    (* 0x028b (+0x034): mov    %esi,%eax *)
  0x49; 0x89; 0xc1;                              (* 0x028d (+0x036): mov    %rax,%r9 *)
  0x49; 0xc1; 0xe1; 0x06;                        (* 0x0290 (+0x039): shl    $0x6,%r9 *)
  0x49; 0x89; 0xc2;                              (* 0x0294 (+0x03d): mov    %rax,%r10 *)
  0x49; 0xc1; 0xea; 0x02;                        (* 0x0297 (+0x040): shr    $0x2,%r10 *)
  0x4e; 0x8d; 0x1c; 0x22;                        (* 0x029b (+0x044): lea    (%rdx,%r12,1),%r11 *)
  0x4d; 0x01; 0xcb;                              (* 0x029f (+0x048): add    %r9,%r11 *)
  0x4d; 0x01; 0xd3;                              (* 0x02a2 (+0x04b): add    %r10,%r11 *)
  0x4c; 0x31; 0xd8;                              (* 0x02a5 (+0x04e): xor    %r11,%rax *)
  0x49; 0x0f; 0xaf; 0xc5;                        (* 0x02a8 (+0x051): imul   %r13,%rax *)
  0x89; 0xca;                                    (* 0x02ac (+0x055): mov    %ecx,%edx *)
  0x49; 0x89; 0xc1;                              (* 0x02ae (+0x057): mov    %rax,%r9 *)
  0x49; 0xc1; 0xe1; 0x06;                        (* 0x02b1 (+0x05a): shl    $0x6,%r9 *)
  0x49; 0x89; 0xc2;                              (* 0x02b5 (+0x05e): mov    %rax,%r10 *)
  0x49; 0xc1; 0xea; 0x02;                        (* 0x02b8 (+0x061): shr    $0x2,%r10 *)
  0x4e; 0x8d; 0x1c; 0x22;                        (* 0x02bc (+0x065): lea    (%rdx,%r12,1),%r11 *)
  0x4d; 0x01; 0xcb;                              (* 0x02c0 (+0x069): add    %r9,%r11 *)
  0x4d; 0x01; 0xd3;                              (* 0x02c3 (+0x06c): add    %r10,%r11 *)
  0x4c; 0x31; 0xd8;                              (* 0x02c6 (+0x06f): xor    %r11,%rax *)
  0x49; 0x0f; 0xaf; 0xc5;                        (* 0x02c9 (+0x072): imul   %r13,%rax *)
  0x31; 0xed;                                    (* 0x02cd (+0x076): xor    %ebp,%ebp *)
  0x3b; 0x6c; 0x24; 0x10;                        (* 0x02cf (+0x078): cmp    0x10(%rsp),%ebp *)
  0x73; 0x27;                                    (* 0x02d3 (+0x07c): jae    0x02fc (+0x0a5) *)
  0x41; 0x8b; 0x14; 0xaf;                        (* 0x02d5 (+0x07e): mov    (%r15,%rbp,4),%edx *)
  0x49; 0x89; 0xc1;                              (* 0x02d9 (+0x082): mov    %rax,%r9 *)
  0x49; 0xc1; 0xe1; 0x06;                        (* 0x02dc (+0x085): shl    $0x6,%r9 *)
  0x49; 0x89; 0xc2;                              (* 0x02e0 (+0x089): mov    %rax,%r10 *)
  0x49; 0xc1; 0xea; 0x02;                        (* 0x02e3 (+0x08c): shr    $0x2,%r10 *)
  0x4e; 0x8d; 0x1c; 0x22;                        (* 0x02e7 (+0x090): lea    (%rdx,%r12,1),%r11 *)
  0x4d; 0x01; 0xcb;                              (* 0x02eb (+0x094): add    %r9,%r11 *)
  0x4d; 0x01; 0xd3;                              (* 0x02ee (+0x097): add    %r10,%r11 *)
  0x4c; 0x31; 0xd8;                              (* 0x02f1 (+0x09a): xor    %r11,%rax *)
  0x49; 0x0f; 0xaf; 0xc5;                        (* 0x02f4 (+0x09d): imul   %r13,%rax *)
  0xff; 0xc5;                                    (* 0x02f8 (+0x0a1): inc    %ebp *)
  0xeb; 0xd3;                                    (* 0x02fa (+0x0a3): jmp    0x02cf (+0x078) *)
  0x49; 0x89; 0xc6;                              (* 0x02fc (+0x0a5): mov    %rax,%r14 *)
  0x48; 0x8b; 0x83; 0x00; 0x01; 0x00; 0x00;      (* 0x02ff (+0x0a8): mov    0x100(%rbx),%rax *)
  0x48; 0xff; 0xc0;                              (* 0x0306 (+0x0af): inc    %rax *)
  0x48; 0xd1; 0xe0;                              (* 0x0309 (+0x0b2): shl    $1,%rax *)
  0x4c; 0x8b; 0xa3; 0x20; 0x01; 0x00; 0x00;      (* 0x030c (+0x0b5): mov    0x120(%rbx),%r12 *)
  0x4c; 0x39; 0xe0;                              (* 0x0313 (+0x0bc): cmp    %r12,%rax *)
  0x0f; 0x83; 0x5a; 0x02; 0x00; 0x00;            (* 0x0316 (+0x0bf): jae    0x0576 (+0x31f) *)
  0x49; 0xff; 0xcc;                              (* 0x031c (+0x0c5): dec    %r12 *)
  0x4c; 0x8b; 0xab; 0xf8; 0x00; 0x00; 0x00;      (* 0x031f (+0x0c8): mov    0xf8(%rbx),%r13 *)
  0x4c; 0x89; 0xf5;                              (* 0x0326 (+0x0cf): mov    %r14,%rbp *)
  0x4c; 0x21; 0xe5;                              (* 0x0329 (+0x0d2): and    %r12,%rbp *)
  0x4c; 0x8b; 0x83; 0xe8; 0x00; 0x00; 0x00;      (* 0x032c (+0x0d5): mov    0xe8(%rbx),%r8 *)
  0x4c; 0x8b; 0x8b; 0xf0; 0x00; 0x00; 0x00;      (* 0x0333 (+0x0dc): mov    0xf0(%rbx),%r9 *)
  0x41; 0x8b; 0x44; 0xad; 0x00;                  (* 0x033a (+0x0e3): mov    0x0(%r13,%rbp,4),%eax *)
  0x85; 0xc0;                                    (* 0x033f (+0x0e8): test   %eax,%eax *)
  0x74; 0x5f;                                    (* 0x0341 (+0x0ea): je     0x03a2 (+0x14b) *)
  0x48; 0x8d; 0x0c; 0x80;                        (* 0x0343 (+0x0ec): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                        (* 0x0347 (+0x0f0): shl    $0x3,%rcx *)
  0x4c; 0x01; 0xc1;                              (* 0x034b (+0x0f4): add    %r8,%rcx *)
  0x4c; 0x39; 0x71; 0x20;                        (* 0x034e (+0x0f7): cmp    %r14,0x20(%rcx) *)
  0x75; 0x46;                                    (* 0x0352 (+0x0fb): jne    0x039a (+0x143) *)
  0x0f; 0xb6; 0x11;                              (* 0x0354 (+0x0fd): movzbl (%rcx),%edx *)
  0x3b; 0x14; 0x24;                              (* 0x0357 (+0x100): cmp    (%rsp),%edx *)
  0x75; 0x3e;                                    (* 0x035a (+0x103): jne    0x039a (+0x143) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;                  (* 0x035c (+0x105): mov    0x8(%rsp),%rdx *)
  0x48; 0x39; 0x51; 0x18;                        (* 0x0361 (+0x10a): cmp    %rdx,0x18(%rcx) *)
  0x75; 0x33;                                    (* 0x0365 (+0x10e): jne    0x039a (+0x143) *)
  0x8b; 0x54; 0x24; 0x10;                        (* 0x0367 (+0x110): mov    0x10(%rsp),%edx *)
  0x39; 0x51; 0x04;                              (* 0x036b (+0x114): cmp    %edx,0x4(%rcx) *)
  0x75; 0x2a;                                    (* 0x036e (+0x117): jne    0x039a (+0x143) *)
  0x85; 0xd2;                                    (* 0x0370 (+0x119): test   %edx,%edx *)
  0x0f; 0x84; 0x17; 0x02; 0x00; 0x00;            (* 0x0372 (+0x11b): je     0x058f (+0x338) *)
  0x44; 0x8b; 0x51; 0x08;                        (* 0x0378 (+0x121): mov    0x8(%rcx),%r10d *)
  0x45; 0x31; 0xdb;                              (* 0x037c (+0x125): xor    %r11d,%r11d *)
  0x43; 0x8d; 0x0c; 0x1a;                        (* 0x037f (+0x128): lea    (%r10,%r11,1),%ecx *)
  0x41; 0x8b; 0x0c; 0x89;                        (* 0x0383 (+0x12c): mov    (%r9,%rcx,4),%ecx *)
  0x43; 0x3b; 0x0c; 0x9f;                        (* 0x0387 (+0x130): cmp    (%r15,%r11,4),%ecx *)
  0x75; 0x0d;                                    (* 0x038b (+0x134): jne    0x039a (+0x143) *)
  0x41; 0xff; 0xc3;                              (* 0x038d (+0x136): inc    %r11d *)
  0x41; 0x39; 0xd3;                              (* 0x0390 (+0x139): cmp    %edx,%r11d *)
  0x72; 0xea;                                    (* 0x0393 (+0x13c): jb     0x037f (+0x128) *)
  0xe9; 0xf5; 0x01; 0x00; 0x00;                  (* 0x0395 (+0x13e): jmp    0x058f (+0x338) *)
  0x48; 0xff; 0xc5;                              (* 0x039a (+0x143): inc    %rbp *)
  0x4c; 0x21; 0xe5;                              (* 0x039d (+0x146): and    %r12,%rbp *)
  0xeb; 0x98;                                    (* 0x03a0 (+0x149): jmp    0x033a (+0x0e3) *)
  0x4c; 0x8b; 0x93; 0x00; 0x01; 0x00; 0x00;      (* 0x03a2 (+0x14b): mov    0x100(%rbx),%r10 *)
  0x4c; 0x3b; 0x93; 0x08; 0x01; 0x00; 0x00;      (* 0x03a9 (+0x152): cmp    0x108(%rbx),%r10 *)
  0x0f; 0x83; 0xc9; 0x01; 0x00; 0x00;            (* 0x03b0 (+0x159): jae    0x057f (+0x328) *)
  0x8b; 0x54; 0x24; 0x10;                        (* 0x03b6 (+0x15f): mov    0x10(%rsp),%edx *)
  0x4c; 0x8b; 0x9b; 0x10; 0x01; 0x00; 0x00;      (* 0x03ba (+0x163): mov    0x110(%rbx),%r11 *)
  0x49; 0x8d; 0x04; 0x13;                        (* 0x03c1 (+0x16a): lea    (%r11,%rdx,1),%rax *)
  0x48; 0x3b; 0x83; 0x18; 0x01; 0x00; 0x00;      (* 0x03c5 (+0x16e): cmp    0x118(%rbx),%rax *)
  0x0f; 0x87; 0xb6; 0x01; 0x00; 0x00;            (* 0x03cc (+0x175): ja     0x0588 (+0x331) *)
  0x31; 0xc9;                                    (* 0x03d2 (+0x17b): xor    %ecx,%ecx *)
  0x31; 0xf6;                                    (* 0x03d4 (+0x17d): xor    %esi,%esi *)
  0x31; 0xff;                                    (* 0x03d6 (+0x17f): xor    %edi,%edi *)
  0x45; 0x31; 0xe4;                              (* 0x03d8 (+0x181): xor    %r12d,%r12d *)
  0x8b; 0x04; 0x24;                              (* 0x03db (+0x184): mov    (%rsp),%eax *)
  0x48; 0x8b; 0x54; 0x24; 0x08;                  (* 0x03de (+0x187): mov    0x8(%rsp),%rdx *)
  0x83; 0xf8; 0x03;                              (* 0x03e3 (+0x18c): cmp    $0x3,%eax *)
  0x75; 0x0a;                                    (* 0x03e6 (+0x18f): jne    0x03f2 (+0x19b) *)
  0xb9; 0x01; 0x00; 0x00; 0x00;                  (* 0x03e8 (+0x191): mov    $0x1,%ecx *)
  0x8d; 0x72; 0x01;                              (* 0x03ed (+0x196): lea    0x1(%rdx),%esi *)
  0xeb; 0x55;                                    (* 0x03f0 (+0x199): jmp    0x0447 (+0x1f0) *)
  0x83; 0xf8; 0x04;                              (* 0x03f2 (+0x19b): cmp    $0x4,%eax *)
  0x75; 0x0b;                                    (* 0x03f5 (+0x19e): jne    0x0402 (+0x1ab) *)
  0xb9; 0x02; 0x00; 0x00; 0x00;                  (* 0x03f7 (+0x1a0): mov    $0x2,%ecx *)
  0x44; 0x8d; 0x62; 0x01;                        (* 0x03fc (+0x1a5): lea    0x1(%rdx),%r12d *)
  0xeb; 0x45;                                    (* 0x0400 (+0x1a9): jmp    0x0447 (+0x1f0) *)
  0x83; 0xf8; 0x05;                              (* 0x0402 (+0x1ab): cmp    $0x5,%eax *)
  0x75; 0x07;                                    (* 0x0405 (+0x1ae): jne    0x040e (+0x1b7) *)
  0xb9; 0x04; 0x00; 0x00; 0x00;                  (* 0x0407 (+0x1b0): mov    $0x4,%ecx *)
  0xeb; 0x39;                                    (* 0x040c (+0x1b5): jmp    0x0447 (+0x1f0) *)
  0x83; 0xf8; 0x02;                              (* 0x040e (+0x1b7): cmp    $0x2,%eax *)
  0x75; 0x05;                                    (* 0x0411 (+0x1ba): jne    0x0418 (+0x1c1) *)
  0x8d; 0x7a; 0x01;                              (* 0x0413 (+0x1bc): lea    0x1(%rdx),%edi *)
  0xeb; 0x2f;                                    (* 0x0416 (+0x1bf): jmp    0x0447 (+0x1f0) *)
  0x83; 0xf8; 0x08;                              (* 0x0418 (+0x1c1): cmp    $0x8,%eax *)
  0x75; 0x07;                                    (* 0x041b (+0x1c4): jne    0x0424 (+0x1cd) *)
  0xb9; 0x08; 0x00; 0x00; 0x00;                  (* 0x041d (+0x1c6): mov    $0x8,%ecx *)
  0xeb; 0x23;                                    (* 0x0422 (+0x1cb): jmp    0x0447 (+0x1f0) *)
  0x83; 0xf8; 0x00;                              (* 0x0424 (+0x1cd): cmp    $0x0,%eax *)
  0x75; 0x1e;                                    (* 0x0427 (+0x1d0): jne    0x0447 (+0x1f0) *)
  0x48; 0x3b; 0x93; 0x50; 0x01; 0x00; 0x00;      (* 0x0429 (+0x1d2): cmp    0x150(%rbx),%rdx *)
  0x73; 0x15;                                    (* 0x0430 (+0x1d9): jae    0x0447 (+0x1f0) *)
  0x48; 0x8b; 0x83; 0x48; 0x01; 0x00; 0x00;      (* 0x0432 (+0x1db): mov    0x148(%rbx),%rax *)
  0x48; 0x85; 0xc0;                              (* 0x0439 (+0x1e2): test   %rax,%rax *)
  0x74; 0x09;                                    (* 0x043c (+0x1e5): je     0x0447 (+0x1f0) *)
  0x80; 0x3c; 0x10; 0x00;                        (* 0x043e (+0x1e7): cmpb   $0x0,(%rax,%rdx,1) *)
  0x74; 0x03;                                    (* 0x0442 (+0x1eb): je     0x0447 (+0x1f0) *)
  0x83; 0xc9; 0x10;                              (* 0x0444 (+0x1ed): or     $0x10,%ecx *)
  0x48; 0x83; 0xec; 0x20;                        (* 0x0447 (+0x1f0): sub    $0x20,%rsp *)
  0x89; 0x0c; 0x24;                              (* 0x044b (+0x1f4): mov    %ecx,(%rsp) *)
  0x89; 0x74; 0x24; 0x04;                        (* 0x044e (+0x1f7): mov    %esi,0x4(%rsp) *)
  0x89; 0x7c; 0x24; 0x08;                        (* 0x0452 (+0x1fb): mov    %edi,0x8(%rsp) *)
  0x44; 0x89; 0x64; 0x24; 0x0c;                  (* 0x0456 (+0x1ff): mov    %r12d,0xc(%rsp) *)
  0xc7; 0x44; 0x24; 0x10; 0x00; 0x00; 0x00; 0x00;(* 0x045b (+0x204): movl   $0x0,0x10(%rsp) *)
  0x83; 0x7c; 0x24; 0x20; 0x07;                  (* 0x0463 (+0x20c): cmpl   $0x7,0x20(%rsp) *)
  0x75; 0x1d;                                    (* 0x0468 (+0x211): jne    0x0487 (+0x230) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;                  (* 0x046a (+0x213): mov    0x28(%rsp),%rax *)
  0x48; 0x3d; 0xfe; 0xff; 0x00; 0x00;            (* 0x046f (+0x218): cmp    $0xfffe,%rax *)
  0x73; 0x08;                                    (* 0x0475 (+0x21e): jae    0x047f (+0x228) *)
  0xff; 0xc0;                                    (* 0x0477 (+0x220): inc    %eax *)
  0x89; 0x44; 0x24; 0x10;                        (* 0x0479 (+0x222): mov    %eax,0x10(%rsp) *)
  0xeb; 0x08;                                    (* 0x047d (+0x226): jmp    0x0487 (+0x230) *)
  0xc7; 0x44; 0x24; 0x10; 0xff; 0xff; 0x00; 0x00;(* 0x047f (+0x228): movl   $0xffff,0x10(%rsp) *)
  0x31; 0xd2;                                    (* 0x0487 (+0x230): xor    %edx,%edx *)
  0x8b; 0x4c; 0x24; 0x30;                        (* 0x0489 (+0x232): mov    0x30(%rsp),%ecx *)
  0x39; 0xca;                                    (* 0x048d (+0x236): cmp    %ecx,%edx *)
  0x73; 0x57;                                    (* 0x048f (+0x238): jae    0x04e8 (+0x291) *)
  0x41; 0x8b; 0x04; 0x97;                        (* 0x0491 (+0x23a): mov    (%r15,%rdx,4),%eax *)
  0x49; 0x8d; 0x34; 0x13;                        (* 0x0495 (+0x23e): lea    (%r11,%rdx,1),%rsi *)
  0x41; 0x89; 0x04; 0xb1;                        (* 0x0499 (+0x242): mov    %eax,(%r9,%rsi,4) *)
  0x48; 0x8d; 0x34; 0x80;                        (* 0x049d (+0x246): lea    (%rax,%rax,4),%rsi *)
  0x48; 0xc1; 0xe6; 0x03;                        (* 0x04a1 (+0x24a): shl    $0x3,%rsi *)
  0x4c; 0x01; 0xc6;                              (* 0x04a5 (+0x24e): add    %r8,%rsi *)
  0x0f; 0xb6; 0x7e; 0x01;                        (* 0x04a8 (+0x251): movzbl 0x1(%rsi),%edi *)
  0x09; 0x3c; 0x24;                              (* 0x04ac (+0x255): or     %edi,(%rsp) *)
  0x8b; 0x7e; 0x0c;                              (* 0x04af (+0x258): mov    0xc(%rsi),%edi *)
  0x3b; 0x7c; 0x24; 0x04;                        (* 0x04b2 (+0x25b): cmp    0x4(%rsp),%edi *)
  0x76; 0x04;                                    (* 0x04b6 (+0x25f): jbe    0x04bc (+0x265) *)
  0x89; 0x7c; 0x24; 0x04;                        (* 0x04b8 (+0x261): mov    %edi,0x4(%rsp) *)
  0x8b; 0x7e; 0x10;                              (* 0x04bc (+0x265): mov    0x10(%rsi),%edi *)
  0x3b; 0x7c; 0x24; 0x08;                        (* 0x04bf (+0x268): cmp    0x8(%rsp),%edi *)
  0x76; 0x04;                                    (* 0x04c3 (+0x26c): jbe    0x04c9 (+0x272) *)
  0x89; 0x7c; 0x24; 0x08;                        (* 0x04c5 (+0x26e): mov    %edi,0x8(%rsp) *)
  0x8b; 0x7e; 0x14;                              (* 0x04c9 (+0x272): mov    0x14(%rsi),%edi *)
  0x3b; 0x7c; 0x24; 0x0c;                        (* 0x04cc (+0x275): cmp    0xc(%rsp),%edi *)
  0x76; 0x04;                                    (* 0x04d0 (+0x279): jbe    0x04d6 (+0x27f) *)
  0x89; 0x7c; 0x24; 0x0c;                        (* 0x04d2 (+0x27b): mov    %edi,0xc(%rsp) *)
  0x0f; 0xb7; 0x7e; 0x02;                        (* 0x04d6 (+0x27f): movzwl 0x2(%rsi),%edi *)
  0x3b; 0x7c; 0x24; 0x10;                        (* 0x04da (+0x283): cmp    0x10(%rsp),%edi *)
  0x76; 0x04;                                    (* 0x04de (+0x287): jbe    0x04e4 (+0x28d) *)
  0x89; 0x7c; 0x24; 0x10;                        (* 0x04e0 (+0x289): mov    %edi,0x10(%rsp) *)
  0xff; 0xc2;                                    (* 0x04e4 (+0x28d): inc    %edx *)
  0xeb; 0xa5;                                    (* 0x04e6 (+0x28f): jmp    0x048d (+0x236) *)
  0x83; 0x7c; 0x24; 0x20; 0x08;                  (* 0x04e8 (+0x291): cmpl   $0x8,0x20(%rsp) *)
  0x75; 0x15;                                    (* 0x04ed (+0x296): jne    0x0504 (+0x2ad) *)
  0x8b; 0x44; 0x24; 0x10;                        (* 0x04ef (+0x298): mov    0x10(%rsp),%eax *)
  0x85; 0xc0;                                    (* 0x04f3 (+0x29c): test   %eax,%eax *)
  0x74; 0x0d;                                    (* 0x04f5 (+0x29e): je     0x0504 (+0x2ad) *)
  0x3d; 0xff; 0xff; 0x00; 0x00;                  (* 0x04f7 (+0x2a0): cmp    $0xffff,%eax *)
  0x74; 0x06;                                    (* 0x04fc (+0x2a5): je     0x0504 (+0x2ad) *)
  0xff; 0xc8;                                    (* 0x04fe (+0x2a7): dec    %eax *)
  0x89; 0x44; 0x24; 0x10;                        (* 0x0500 (+0x2a9): mov    %eax,0x10(%rsp) *)
  0x49; 0x8d; 0x04; 0x0b;                        (* 0x0504 (+0x2ad): lea    (%r11,%rcx,1),%rax *)
  0x48; 0x89; 0x83; 0x10; 0x01; 0x00; 0x00;      (* 0x0508 (+0x2b1): mov    %rax,0x110(%rbx) *)
  0x4b; 0x8d; 0x34; 0x92;                        (* 0x050f (+0x2b8): lea    (%r10,%r10,4),%rsi *)
  0x48; 0xc1; 0xe6; 0x03;                        (* 0x0513 (+0x2bc): shl    $0x3,%rsi *)
  0x4c; 0x01; 0xc6;                              (* 0x0517 (+0x2c0): add    %r8,%rsi *)
  0x8b; 0x44; 0x24; 0x20;                        (* 0x051a (+0x2c3): mov    0x20(%rsp),%eax *)
  0x88; 0x06;                                    (* 0x051e (+0x2c7): mov    %al,(%rsi) *)
  0x8b; 0x04; 0x24;                              (* 0x0520 (+0x2c9): mov    (%rsp),%eax *)
  0x88; 0x46; 0x01;                              (* 0x0523 (+0x2cc): mov    %al,0x1(%rsi) *)
  0x8b; 0x44; 0x24; 0x10;                        (* 0x0526 (+0x2cf): mov    0x10(%rsp),%eax *)
  0x66; 0x89; 0x46; 0x02;                        (* 0x052a (+0x2d3): mov    %ax,0x2(%rsi) *)
  0x89; 0x4e; 0x04;                              (* 0x052e (+0x2d7): mov    %ecx,0x4(%rsi) *)
  0x44; 0x89; 0x5e; 0x08;                        (* 0x0531 (+0x2da): mov    %r11d,0x8(%rsi) *)
  0x8b; 0x44; 0x24; 0x04;                        (* 0x0535 (+0x2de): mov    0x4(%rsp),%eax *)
  0x89; 0x46; 0x0c;                              (* 0x0539 (+0x2e2): mov    %eax,0xc(%rsi) *)
  0x8b; 0x44; 0x24; 0x08;                        (* 0x053c (+0x2e5): mov    0x8(%rsp),%eax *)
  0x89; 0x46; 0x10;                              (* 0x0540 (+0x2e9): mov    %eax,0x10(%rsi) *)
  0x8b; 0x44; 0x24; 0x0c;                        (* 0x0543 (+0x2ec): mov    0xc(%rsp),%eax *)
  0x89; 0x46; 0x14;                              (* 0x0547 (+0x2f0): mov    %eax,0x14(%rsi) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;                  (* 0x054a (+0x2f3): mov    0x28(%rsp),%rax *)
  0x48; 0x89; 0x46; 0x18;                        (* 0x054f (+0x2f8): mov    %rax,0x18(%rsi) *)
  0x4c; 0x89; 0x76; 0x20;                        (* 0x0553 (+0x2fc): mov    %r14,0x20(%rsi) *)
  0x48; 0x83; 0xc4; 0x20;                        (* 0x0557 (+0x300): add    $0x20,%rsp *)
  0x45; 0x89; 0x54; 0xad; 0x00;                  (* 0x055b (+0x304): mov    %r10d,0x0(%r13,%rbp,4) *)
  0x4c; 0x89; 0xd0;                              (* 0x0560 (+0x309): mov    %r10,%rax *)
  0x49; 0xff; 0xc2;                              (* 0x0563 (+0x30c): inc    %r10 *)
  0x4c; 0x89; 0x93; 0x00; 0x01; 0x00; 0x00;      (* 0x0566 (+0x30f): mov    %r10,0x100(%rbx) *)
  0x44; 0x89; 0x93; 0xd8; 0x00; 0x00; 0x00;      (* 0x056d (+0x316): mov    %r10d,0xd8(%rbx) *)
  0xeb; 0x19;                                    (* 0x0574 (+0x31d): jmp    0x058f (+0x338) *)
  0x48; 0xc7; 0xc0; 0xf2; 0xff; 0xff; 0xff;      (* 0x0576 (+0x31f): mov    $-14,%rax *)
  0xeb; 0x10;                                    (* 0x057d (+0x326): jmp    0x058f (+0x338) *)
  0x48; 0xc7; 0xc0; 0xf4; 0xff; 0xff; 0xff;      (* 0x057f (+0x328): mov    $-12,%rax *)
  0xeb; 0x07;                                    (* 0x0586 (+0x32f): jmp    0x058f (+0x338) *)
  0x48; 0xc7; 0xc0; 0xf3; 0xff; 0xff; 0xff;      (* 0x0588 (+0x331): mov    $-13,%rax *)
  0x48; 0x83; 0xc4; 0x18;                        (* 0x058f (+0x338): add    $0x18,%rsp *)
  0x41; 0x5f;                                    (* 0x0593 (+0x33c): pop    %r15 *)
  0x41; 0x5e;                                    (* 0x0595 (+0x33e): pop    %r14 *)
  0x41; 0x5d;                                    (* 0x0597 (+0x340): pop    %r13 *)
  0x41; 0x5c;                                    (* 0x0599 (+0x342): pop    %r12 *)
  0x5d;                                          (* 0x059b (+0x344): pop    %rbp *)
  0x5b;                                          (* 0x059c (+0x345): pop    %rbx *)
  0xc3                                           (* 0x059d (+0x346): ret *)
];;

let TCALC_X86_HO_INTERN_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_intern_mc;;
let BYTES_LOADED_HO_INTERN = prove_ho_slice_loaded 0x0257 tcalc_x86_ho_intern_mc;;
let HO_INTERN_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x0257 tcalc_x86_ho_intern_mc;;

(* ========================================================================= *)
(* Pure hash-consing specification & DAG memory predicates                   *)
(* ========================================================================= *)

let ho_hash_mix = new_definition
 `ho_hash_mix (h:int64) (x:int64) : int64 =
    word_mul
      (word_xor h
        (word_add (word_add (word_add x (word 0x9e3779b97f4a7c15)) (word_shl h 6))
                  (word_ushr h 2)))
      (word 0xff51afd7ed558ccd)`;;

let HO_HASH_MIX_NORM = prove
 (`(!(h:int64) (x:int64).
     word_mul
       (word_xor h
         (word_add (word_add (word_add x (word (1 * val (word 0x9e3779b97f4a7c15:int64))))
                             (word_shl h 6))
                   (word_ushr h 2)))
       (word 0xff51afd7ed558ccd) = ho_hash_mix h x) /\
   (!(h:int64) (x:int64).
     word_mul
       (word_xor h
         (word_add (word_add (word_add x (word 0x9e3779b97f4a7c15))
                             (word_shl h 6))
                   (word_ushr h 2)))
       (word 0xff51afd7ed558ccd) = ho_hash_mix h x) /\
   (!(h:int64) (x:int64).
     word_mul (word 0xff51afd7ed558ccd)
       (word_xor h
         (word_add (word_add (word_add x (word 0x9e3779b97f4a7c15))
                             (word_shl h 6))
                   (word_ushr h 2))) = ho_hash_mix h x)`,
  REWRITE_TAC[ho_hash_mix; MULT_CLAUSES; WORD_VAL; WORD_MUL_SYM]);;

let ho_hash_args_rec = new_recursive_definition num_RECURSION
 `(ho_hash_args_rec 0 (i:num) (args_fn:num->int32) (h:int64) = h) /\
  (ho_hash_args_rec (SUC rem_n) i args_fn h =
     ho_hash_args_rec rem_n (SUC i) args_fn (ho_hash_mix h (word_zx (args_fn i))))`;;

let ho_term_hash = new_definition
 `ho_term_hash (kind:int32) (vl:int64) (nargs:int32) (args_fn:num->int32) : int64 =
    let h0 = ho_hash_mix (word_zx kind) vl in
    let h1 = ho_hash_mix h0 (word_zx nargs) in
    ho_hash_args_rec (val nargs) 0 args_fn h1`;;

(* 40-byte tr_node memory predicate over [0..nnodes) *)
let ho_nodes_mem = new_definition
 `ho_nodes_mem (mut_nodes:int64) (nnodes:num)
               (nk:int32->byte) (nf:int32->byte) (nlbv:int32->int16)
               (nna:int32->int32) (naoff:int32->int32)
               (nmv:int32->int32) (nmn:int32->int32) (nml:int32->int32)
               (nv:int32->int64) (nh:int32->int64) (s:x86state) <=>
    !t:int32. val t < nnodes ==>
      let p = word_add mut_nodes (word (40 * val t)) in
      read (memory :> bytes8 p) s = nk t /\
      read (memory :> bytes8 (word_add p (word 1))) s = nf t /\
      read (memory :> bytes16 (word_add p (word 2))) s = nlbv t /\
      read (memory :> bytes32 (word_add p (word 4))) s = nna t /\
      read (memory :> bytes32 (word_add p (word 8))) s = naoff t /\
      read (memory :> bytes32 (word_add p (word 12))) s = nmv t /\
      read (memory :> bytes32 (word_add p (word 16))) s = nmn t /\
      read (memory :> bytes32 (word_add p (word 20))) s = nml t /\
      read (memory :> bytes64 (word_add p (word 24))) s = nv t /\
      read (memory :> bytes64 (word_add p (word 32))) s = nh t`;;

let ho_argv_mem = new_definition
 `ho_argv_mem (mut_argv:int64) (nargv:num) (argv_fn:num->int32) (s:x86state) <=>
    !j:num. j < nargv ==>
      read (memory :> bytes32 (word_add mut_argv (word (4 * j)))) s = argv_fn j`;;

let ho_slots_mem = new_definition
 `ho_slots_mem (slots:int64) (nslots:num) (slots_fn:int64->int32) (s:x86state) <=>
    !sl:int64. val sl < nslots ==>
      read (memory :> bytes32 (word_add slots (word (4 * val sl)))) s = slots_fn sl`;;
let () = ro_mem_defs := ho_nodes_mem :: ho_argv_mem :: ho_slots_mem :: !ro_mem_defs;;

let ho_args_eq_rec = new_recursive_definition num_RECURSION
 `(ho_args_eq_rec 0 (off:num) (k:num) (argv_fn:num->int32) (args_fn:num->int32) <=> T) /\
  (ho_args_eq_rec (SUC rem_n) off k argv_fn args_fn <=>
     argv_fn (off + k) = args_fn k /\ ho_args_eq_rec rem_n off (SUC k) argv_fn args_fn)`;;

let ho_node_matches = new_definition
 `ho_node_matches (h:int64) (kind:int32) (vl:int64) (nargs:int32) (args_fn:num->int32)
                  (nk:int32->byte) (nna:int32->int32) (naoff:int32->int32)
                  (nv:int32->int64) (nh:int32->int64) (argv_fn:num->int32) (t:int32) <=>
    nh t = h /\ word_zx (nk t) = kind /\ nv t = vl /\ nna t = nargs /\
    ho_args_eq_rec (val nargs) (val (naoff t)) 0 argv_fn args_fn`;;

(* Probe specification: returns (T, word_zx t) on hit, (F, empty_slot) on miss. *)
let ho_probe_spec = new_recursive_definition num_RECURSION
 `(ho_probe_spec 0 (mask:int64) (slots_fn:int64->int32)
                 (h:int64) (kind:int32) (vl:int64) (nargs:int32) (args_fn:num->int32)
                 (nk:int32->byte) (nna:int32->int32) (naoff:int32->int32)
                 (nv:int32->int64) (nh:int32->int64) (argv_fn:num->int32) (slot:int64) =
     (F, slot)) /\
  (ho_probe_spec (SUC rem_n) mask slots_fn h kind vl nargs args_fn nk nna naoff nv nh argv_fn slot =
     let t = slots_fn slot in
     if t = word 0 then (F, slot)
     else if ho_node_matches h kind vl nargs args_fn nk nna naoff nv nh argv_fn t then (T, word_zx t)
     else ho_probe_spec rem_n mask slots_fn h kind vl nargs args_fn nk nna naoff nv nh argv_fn
                        (word_and (word_add slot (word 1)) mask))`;;

let ho_probe_terminates = new_recursive_definition num_RECURSION
 `(ho_probe_terminates 0 (mask:int64) (slots_fn:int64->int32)
                       (h:int64) (kind:int32) (vl:int64) (nargs:int32) (args_fn:num->int32)
                       (nk:int32->byte) (nna:int32->int32) (naoff:int32->int32)
                       (nv:int32->int64) (nh:int32->int64) (argv_fn:num->int32) (slot:int64) <=> F) /\
  (ho_probe_terminates (SUC rem_n) mask slots_fn h kind vl nargs args_fn nk nna naoff nv nh argv_fn slot <=>
     let t = slots_fn slot in
     t = word 0 \/
     ho_node_matches h kind vl nargs args_fn nk nna naoff nv nh argv_fn t \/
     ho_probe_terminates rem_n mask slots_fn h kind vl nargs args_fn nk nna naoff nv nh argv_fn
                         (word_and (word_add slot (word 1)) mask))`;;

(* Initial metadata tuple (flags, maxvar, maxname, maxlocal) before child fold *)
let ho_init_meta = new_definition
 `ho_init_meta (kind:int32) (vl:int64) (nsyms:int64) (is_app_p:int64) (ia_fn:int64->byte)
               : int32#int32#int32#int32 =
    if kind = word 3 then (word 1, word_add (word_zx vl) (word 1), word 0, word 0)
    else if kind = word 4 then (word 2, word 0, word 0, word_add (word_zx vl) (word 1))
    else if kind = word 5 then (word 4, word 0, word 0, word 0)
    else if kind = word 2 then (word 0, word 0, word_add (word_zx vl) (word 1), word 0)
    else if kind = word 8 then (word 8, word 0, word 0, word 0)
    else if kind = word 0 /\ val vl < val nsyms /\ ~(is_app_p = word 0) /\ ~(ia_fn vl = word 0)
    then (word 16, word 0, word 0, word 0)
    else (word 0, word 0, word 0, word 0)`;;

let ho_init_lbv = new_definition
 `ho_init_lbv (kind:int32) (vl:int64) : int32 =
    if kind = word 7 then
      if 65534 <= val vl then word 65535 else word_add (word_zx vl) (word 1)
    else word 0`;;

let ho_u32_max = new_definition
 `ho_u32_max (a:int32) (b:int32) : int32 = if val b <= val a then a else b`;;

(* Metadata fold + argv append over args[k .. nargs-1] *)
let ho_copy_meta_rec = new_recursive_definition num_RECURSION
 `(ho_copy_meta_rec 0 (k:num) (args_fn:num->int32)
                    (nf:int32->byte) (nlbv:int32->int16)
                    (nmv:int32->int32) (nmn:int32->int32) (nml:int32->int32)
                    (fl:int32) (mv:int32) (mn:int32) (ml:int32) (lbv:int32) =
     (fl, mv, mn, ml, lbv)) /\
  (ho_copy_meta_rec (SUC rem_n) k args_fn nf nlbv nmv nmn nml fl mv mn ml lbv =
     let ch_v = args_fn k in
     let fl1 = word_or fl (word_zx (nf ch_v)) in
     let mv1 = ho_u32_max mv (nmv ch_v) in
     let mn1 = ho_u32_max mn (nmn ch_v) in
     let ml1 = ho_u32_max ml (nml ch_v) in
     let lbv1 = ho_u32_max lbv (word_zx (nlbv ch_v)) in
     ho_copy_meta_rec rem_n (SUC k) args_fn nf nlbv nmv nmn nml fl1 mv1 mn1 ml1 lbv1)`;;

let ho_final_lbv = new_definition
 `ho_final_lbv (kind:int32) (lbv:int32) : int32 =
    if kind = word 8 /\ ~(lbv = word 0) /\ ~(lbv = word 65535)
    then word_sub lbv (word 1) else lbv`;;

let HO_WORD_40_MUL_64 = prove
 (`!(x:int64) (base:int64).
     word_add base (word_shl (word_add x (word (4 * val x))) 3) = word_add base (word (40 * val x)) /\
     word_add (word_shl (word_add x (word (4 * val x))) 3) base = word_add base (word (40 * val x))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `word_shl (word_add (x:int64) (word (4 * val x))) 3 = word (40 * val x)`
    (fun th -> REWRITE_TAC[th] THEN CONV_TAC WORD_RULE) THEN
  SUBGOAL_THEN `word (4 * val (x:int64)):int64 = word_mul (word 4) x` SUBST1_TAC THENL
  [REWRITE_TAC[WORD_MUL; WORD_VAL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `word_mul (word 40) (x:int64)` THEN CONJ_TAC THENL
  [CONV_TAC WORD_BLAST; REWRITE_TAC[WORD_MUL; WORD_VAL]]);;

let HO_WORD_SHL_1_EQ_2 = prove
 (`!x:int64. word_shl x 1 = word (2 * val x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let HO_VAL_AND_MASK_LT = prove
 (`!(x:int64) (nslots:int64).
     0 < val nslots ==> val (word_and x (word_sub nslots (word 1))) < val nslots`,
  REPEAT STRIP_TAC THEN
  MP_TAC (ISPECL [`x:int64`; `word_sub (nslots:int64) (word 1)`] (CONJUNCT2 VAL_WORD_AND_LE)) THEN
  SUBGOAL_THEN `val (word_sub (nslots:int64) (word 1)) = val nslots - 1` SUBST1_TAC THENL
  [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_1] THEN
   SUBGOAL_THEN `1 <= val (nslots:int64)` (fun th -> REWRITE_TAC[th]) THEN SAFE_ARITH_TAC;
   SAFE_ARITH_TAC]);;

(* ========================================================================= *)
(* Sublemma 1: Hash accumulation loop (+0x078 -> +0x0a5)                     *)
(* ========================================================================= *)

let TCALC_X86_HO_INTERN_HASH_LOOP = prove
 (`!(rem_n:num) (pc:num) (i:num) (nargs:int32) (args_p:int64) (args_fn:num->int32)
    (h:int64) (stackpointer:int64).
     i + rem_n = val nargs
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                read RIP s = word (pc + 0x02cf) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RAX s = h /\
                read RBP s = word i /\
                read R12 s = word 0x9e3779b97f4a7c15 /\
                read R13 s = word 0xff51afd7ed558ccd /\
                read R15 s = args_p /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
                (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j))
           (\s. read RIP s = word (pc + 0x02fc) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RAX s = ho_hash_args_rec rem_n i args_fn h /\
                read R15 s = args_p)
           (MAYCHANGE [RIP; RAX; RDX; RBP; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ho_hash_args_rec; SOME_FLAGS] THEN STRIP_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_in = pc + 0x0257` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x078)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--2) THEN
    SUBGOAL_THEN `val (word i:int32) = val (nargs:int32)` ASSUME_TAC THENL
    [SUBGOAL_THEN `i = val (nargs:int32)` SUBST1_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
     MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; LE_REFL] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "pc_in" THEN WORD_PC_TAC;
    SUBGOAL_THEN `i < val (nargs:int32) /\ i < 2 EXP 32 /\ SUC i < 2 EXP 32` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x02cf`
     `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
          read RSP s = word_sub stackpointer (word 72) /\
          read RAX s = ho_hash_mix h (word_zx (args_fn i)) /\
          read RBP s = word (SUC i) /\
          read R12 s = word 0x9e3779b97f4a7c15 /\
          read R13 s = word 0xff51afd7ed558ccd /\
          read R15 s = args_p /\
          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
          (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `val (word i:int64) = i /\ val (word i:int32) = i` STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [
         REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
         REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add args_p (word (4 * i)))) s0 = args_fn i` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `pc_in = pc + 0x0257` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x078)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; GSYM NOT_LT] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (3--14) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[HO_HASH_MIX_NORM; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32] THEN
      REPEAT CONJ_TAC THENL [
        EXPAND_TAC "pc_in" THEN WORD_PC_TAC;
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD_1; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
        SUBGOAL_THEN `i MOD 2 EXP 32 = i /\ 1 MOD 2 EXP 32 = 1 /\ (i + 1) MOD 2 EXP 32 = SUC i /\ SUC i MOD 2 EXP 64 = SUC i`
          (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THENL [
          MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
          ARITH_TAC;
          REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
          MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
        ]
      ];
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `SUC i`; `nargs:int32`; `args_p:int64`; `args_fn:num->int32`;
         `ho_hash_mix (h:int64) (word_zx ((args_fn:num->int32) (i:num)))`; `stackpointer:int64`]) THEN
      ANTS_TAC THENL [SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC]
    ]
  ]);;

(* ========================================================================= *)
(* Sublemma 2: Child array equality loop (+0x128 -> +0x338 hit | +0x143 miss)*)
(* ========================================================================= *)

let HO_ZX32_ADD_64 = prove
 (`!(a:int32) (k:num). val a + k < 2 EXP 32 ==>
     word_zx (word_zx (word_add (word_zx a:int64) (word k:int64)):int32):int64 = word (val a + k) /\
     word_zx (word_subword (word_add (word_zx a:int64) (word k:int64)) (0, 32):int32):int64 = word (val a + k) /\
     val (word (val a + k):int64) = val a + k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_zx (word_zx (word_add (word_zx (a:int32):int64) (word k:int64)):int32):int64 = word (val a + k) /\
                val (word (val a + k):int64) = val a + k` STRIP_ASSUME_TAC THENL [
    CONJ_TAC THENL [
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
      SUBGOAL_THEN `val (a:int32) MOD 2 EXP 64 = val a /\ k MOD 2 EXP 64 = k /\
                    (val a + k) MOD 2 EXP 64 = val a + k /\ (val a + k) MOD 2 EXP 32 = val a + k`
        (fun th -> REWRITE_TAC[th]) THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC (ISPEC `a:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC;
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC
    ];
    ASM_REWRITE_TAC[GSYM WORD_ZX_64_32_SUBWORD]
  ]);;

let TCALC_X86_HO_INTERN_CMP_LOOP = prove
 (`!(rem_n:num) (pc:num) (k:num) (nargs:int32) (off:int32) (mut_argv:int64) (args_p:int64)
    (nargv:num) (argv_fn:num->int32) (args_fn:num->int32).
     k + rem_n = val nargs /\ 0 < rem_n /\ val off + val nargs <= nargv /\ nargv < 2 EXP 32
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                read RIP s = word (pc + 0x037f) /\
                read RDX s = word_zx nargs /\
                read R9 s = mut_argv /\
                read R10 s = word_zx off /\
                read R11 s = word k /\
                read R15 s = args_p /\
                ho_argv_mem mut_argv nargv argv_fn s /\
                (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j))
           (\s. read RIP s = (if ho_args_eq_rec rem_n (val off) k argv_fn args_fn
                              then word (pc + 0x058f) else word (pc + 0x039a)))
           (MAYCHANGE [RIP; RCX; R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ho_args_eq_rec; SOME_FLAGS] THENL [
    ARITH_TAC;
    STRIP_TAC THEN
    SUBGOAL_THEN `k < val (nargs:int32) /\ val (off:int32) + k < nargv /\
                  k < 2 EXP 32 /\ SUC k < 2 EXP 32 /\ val off + k < 2 EXP 32` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val (word_add (off:int32) (word k)) = val off + k` ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
     SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
     MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `argv_fn (val (off:int32) + k) = (args_fn:num->int32) k` THENL [
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `rem_n = 0` THENL [
        ASM_REWRITE_TAC[ho_args_eq_rec] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ho_argv_mem`)) (concl th) then
            ASSUME_TAC (MP (SPEC `val (off:int32) + k` (REWRITE_RULE[ho_argv_mem] th)) (ASSUME `val (off:int32) + k < nargv`))
          else fail()) THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add args_p (word (4 * k)))) s0 = args_fn k /\
                      val (word k:int64) = k /\ val (word k:int32) = k` STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THENL [ASM_SIMP_TAC[];
           REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
           REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
        ABBREV_TAC `pc_in = pc + 0x0257` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x128)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC [1] THEN
        (let h_add = MP (SPECL [`off:int32`; `k:num`] HO_ZX32_ADD_64) (ASSUME `val (off:int32) + k < 2 EXP 32`) in
         SUBGOAL_THEN `read RCX s1 = (word (val (off:int32) + k):int64)`
           (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s1` then h else th)) THENL
         [ASM_REWRITE_TAC[MULT_CLAUSES; h_add]; ASSUME_TAC (CONJUNCT2 (CONJUNCT2 h_add))]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (2--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32;
                                     VAL_WORD_ZX_32_64; MULT_CLAUSES; WORD_VAL]) THEN
        SUBGOAL_THEN `word_add (off:int32) (word (val (word k:int32))) = word_add off (word k)` ASSUME_TAC THENL
        [REWRITE_TAC[WORD_VAL]; ALL_TAC] THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_VAL] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (5--7) THEN
        SUBGOAL_THEN `val (word_add (word k:int32) (word 1)) = val (nargs:int32)` ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; VAL_WORD_1; DIMINDEX_32] THEN
         SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1` (fun th -> REWRITE_TAC[th]) THENL
         [CONJ_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ARITH_TAC]; ALL_TAC] THEN
         SUBGOAL_THEN `k + 1 = val (nargs:int32)` SUBST1_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; LE_REFL] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC [8] THEN
        ENSURES_FINAL_STATE_TAC THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC;
        (* rem > 0: step to next k and apply IH *)
        ENSURES_SEQUENCE_TAC `pc + 0x037f`
         `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
              read RDX s = word_zx nargs /\
              read R9 s = mut_argv /\
              read R10 s = word_zx off /\
              read R11 s = word (SUC k) /\
              read R15 s = args_p /\
              ho_argv_mem mut_argv nargv argv_fn s /\
              (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ho_argv_mem`)) (concl th) then
              ASSUME_TAC (MP (SPEC `val (off:int32) + k` (REWRITE_RULE[ho_argv_mem] th)) (ASSUME `val (off:int32) + k < nargv`))
            else fail()) THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add args_p (word (4 * k)))) s0 = args_fn k /\
                        val (word k:int64) = k /\ val (word k:int32) = k` STRIP_ASSUME_TAC THENL
          [REPEAT CONJ_TAC THENL [ASM_SIMP_TAC[];
             REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
             REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
          ABBREV_TAC `pc_in = pc + 0x0257` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x128)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC [1] THEN
          (let h_add = MP (SPECL [`off:int32`; `k:num`] HO_ZX32_ADD_64) (ASSUME `val (off:int32) + k < 2 EXP 32`) in
           SUBGOAL_THEN `read RCX s1 = (word (val (off:int32) + k):int64)`
             (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s1` then h else th)) THENL
           [ASM_REWRITE_TAC[MULT_CLAUSES; h_add]; ASSUME_TAC (CONJUNCT2 (CONJUNCT2 h_add))]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (2--4) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32;
                                       VAL_WORD_ZX_32_64; MULT_CLAUSES; WORD_VAL]) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_VAL] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (5--7) THEN
          SUBGOAL_THEN `val (word_add (word k:int32) (word 1)) = SUC k` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; VAL_WORD_1; DIMINDEX_32] THEN
           SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1` (fun th -> REWRITE_TAC[th]) THENL
           [CONJ_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ARITH_TAC]; ALL_TAC] THEN
           REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; GSYM NOT_LT] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [
            EXPAND_TAC "pc_in" THEN WORD_PC_TAC;
            REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; WORD_ZX_WORD_32; VAL_WORD; DIMINDEX_64] THEN
            ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
          ];
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `SUC k`; `nargs:int32`; `off:int32`; `mut_argv:int64`; `args_p:int64`;
             `nargv:num`; `argv_fn:num->int32`; `args_fn:num->int32`]) THEN
          ANTS_TAC THENL [SAFE_ARITH_TAC; REWRITE_TAC[SOME_FLAGS] THEN IH_ENSURES_TAC]
        ]
      ];
      (* Mismatch at k: jump to +0x143 *)
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `ho_argv_mem`)) (concl th) then
          ASSUME_TAC (MP (SPEC `val (off:int32) + k` (REWRITE_RULE[ho_argv_mem] th)) (ASSUME `val (off:int32) + k < nargv`))
        else fail()) THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add args_p (word (4 * k)))) s0 = args_fn k /\
                    val (word k:int64) = k /\ val (word k:int32) = k` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [ASM_SIMP_TAC[];
         REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
         REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
      ABBREV_TAC `pc_in = pc + 0x0257` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x128)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC [1] THEN
      (let h_add = MP (SPECL [`off:int32`; `k:num`] HO_ZX32_ADD_64) (ASSUME `val (off:int32) + k < 2 EXP 32`) in
       SUBGOAL_THEN `read RCX s1 = (word (val (off:int32) + k):int64)`
         (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s1` then h else th)) THENL
       [ASM_REWRITE_TAC[MULT_CLAUSES; h_add]; ASSUME_TAC (CONJUNCT2 (CONJUNCT2 h_add))]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (2--4) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32;
                                   VAL_WORD_ZX_32_64; MULT_CLAUSES; WORD_VAL]) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_VAL] THEN
      ENSURES_FINAL_STATE_TAC THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC
    ]
  ]);;

(* ========================================================================= *)
(* Sublemma 3: Open-addressing probe loop (+0x0e3 -> +0x338 hit | +0x14b ins)*)
(* ========================================================================= *)

let TCALC_X86_HO_INTERN_PROBE_LOOP = prove
 (`!(rem_n:num) (pc:num) (stackpointer:int64) (mut_nodes:int64) (mut_argv:int64) (slots:int64)
    (args_p:int64) (nnodes:num) (nargv:num) (nslots:int64)
    (h:int64) (kind:int32) (vl:int64) (nargs:int32) (args_fn:num->int32)
    (nk:int32->byte) (nf:int32->byte) (nlbv:int32->int16)
    (nna:int32->int32) (naoff:int32->int32)
    (nmv:int32->int32) (nmn:int32->int32) (nml:int32->int32)
    (nv:int32->int64) (nh:int32->int64) (argv_fn:num->int32) (slots_fn:int64->int32)
    (slot:int64).
     0 < val nslots /\ val slot < val nslots /\ nargv < 2 EXP 32 /\
     (!sl:int64. val sl < val nslots /\ ~(slots_fn sl = word 0) ==> val (slots_fn sl) < nnodes) /\
     (!t:int32. val t < nnodes ==> val (naoff t) + val (nna t) <= nargv) /\
     ho_probe_terminates rem_n (word_sub nslots (word 1)) slots_fn h kind vl nargs args_fn
                         nk nna naoff nv nh argv_fn slot
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                read RIP s = word (pc + 0x033a) /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBP s = slot /\
                read R8 s = mut_nodes /\
                read R9 s = mut_argv /\
                read R12 s = word_sub nslots (word 1) /\
                read R13 s = slots /\
                read R14 s = h /\
                read R15 s = args_p /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
                ho_nodes_mem mut_nodes nnodes nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                ho_argv_mem mut_argv nargv argv_fn s /\
                ho_slots_mem slots (val nslots) slots_fn s /\
                (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j))
           (\s. let res = ho_probe_spec rem_n (word_sub nslots (word 1)) slots_fn h kind vl nargs args_fn
                                        nk nna naoff nv nh argv_fn slot in
                read RSP s = word_sub stackpointer (word 72) /\
                read R8 s = mut_nodes /\ read R9 s = mut_argv /\
                read R13 s = slots /\ read R14 s = h /\ read R15 s = args_p /\
                if FST res then
                  read RIP s = word (pc + 0x058f) /\ read RAX s = SND res
                else
                  read RIP s = word (pc + 0x03a2) /\ read RBP s = SND res /\
                  val (SND res) < val nslots /\ slots_fn (SND res) = word 0)
           (MAYCHANGE [RIP; RAX; RCX; RDX; RBP; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[ho_probe_terminates; ho_probe_spec; SOME_FLAGS; LET_DEF; LET_END_DEF];
    REPEAT GEN_TAC THEN REWRITE_TAC[ho_probe_terminates; ho_probe_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ABBREV_TAC `t:int32 = (slots_fn:int64->int32) slot` THEN
    ABBREV_TAC `mask:int64 = word_sub (nslots:int64) (word 1)` THEN
    ASM_CASES_TAC `t:int32 = word 0` THENL [
      (* Empty slot: jump to +0x14b (.Lhi_insert) *)
      ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `ho_slots_mem`)) (concl th) then
          ASSUME_TAC (MP (SPEC `slot:int64` (REWRITE_RULE[ho_slots_mem] th)) (ASSUME `val (slot:int64) < val (nslots:int64)`))
        else fail()) THEN
      ABBREV_TAC `pc_in = pc + 0x0257` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x0e3)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "pc_in" THEN WORD_PC_TAC;
      (* Occupied slot: compare node fields & args *)
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `val (t:int32) < nnodes` ASSUME_TAC THENL
      [FIRST_ASSUM (MP_TAC o SPEC `slot:int64` o check (fun th -> is_forall (concl th) && fst (dest_var (fst (dest_forall (concl th)))) = "sl")) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ASSUME `(slots_fn:int64->int32) slot = t`] THEN SIMP_TAC[]]; ALL_TAC] THEN
      SUBGOAL_THEN `val ((naoff:int32->int32) t) + val ((nna:int32->int32) t) <= nargv` ASSUME_TAC THENL
      [FIRST_ASSUM (MP_TAC o SPEC `t:int32` o check (fun th -> is_forall (concl th) && fst (dest_var (fst (dest_forall (concl th)))) = "t")) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]; ALL_TAC] THEN
      ABBREV_TAC `slot1:int64 = word_and (word_add slot (word 1)) mask` THEN
      SUBGOAL_THEN `val (slot1:int64) < val (nslots:int64)` ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["slot1"; "mask"] THEN MATCH_MP_TAC HO_VAL_AND_MASK_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      let PROBE_UNPACK_S0 =
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ho_slots_mem`)) (concl th) then
            ASSUME_TAC (MP (SPEC `slot:int64` (REWRITE_RULE[ho_slots_mem] th)) (ASSUME `val (slot:int64) < val (nslots:int64)`))
          else fail()) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ho_nodes_mem`)) (concl th) then
            STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
              (MP (SPEC `t:int32` (REWRITE_RULE[ho_nodes_mem] th)) (ASSUME `val (t:int32) < nnodes`)))
          else fail()) THEN
        ABBREV_TAC `pc_in = pc + 0x0257` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x0e3)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] in
      let PROBE_NEXT_CONT =
        ENSURES_SEQUENCE_TAC `pc + 0x033a`
         `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
              read RSP s = word_sub stackpointer (word 72) /\
              read RBP s = slot1 /\
              read R8 s = mut_nodes /\ read R9 s = mut_argv /\
              read R12 s = mask /\ read R13 s = slots /\
              read R14 s = h /\ read R15 s = args_p /\
              read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
              ho_nodes_mem mut_nodes nnodes nk nf nlbv nna naoff nmv nmn nml nv nh s /\
              ho_argv_mem mut_argv nargv argv_fn s /\
              ho_slots_mem slots (val nslots) slots_fn s /\
              (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` in
      let PROBE_IH_TAC =
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `stackpointer:int64`; `mut_nodes:int64`; `mut_argv:int64`; `slots:int64`;
           `args_p:int64`; `nnodes:num`; `nargv:num`; `nslots:int64`;
           `h:int64`; `kind:int32`; `vl:int64`; `nargs:int32`; `args_fn:num->int32`;
           `nk:int32->byte`; `nf:int32->byte`; `nlbv:int32->int16`;
           `nna:int32->int32`; `naoff:int32->int32`;
           `nmv:int32->int32`; `nmn:int32->int32`; `nml:int32->int32`;
           `nv:int32->int64`; `nh:int32->int64`; `argv_fn:num->int32`; `slots_fn:int64->int32`;
           `slot1:int64`]) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        ANTS_TAC THENL [
          FIRST_X_ASSUM (MP_TAC o check (fun th -> is_disj (concl th) && can (find_term ((=) `ho_probe_terminates`)) (concl th))) THEN
          ASM_REWRITE_TAC[ho_node_matches; LET_DEF; LET_END_DEF] THEN SIMP_TAC[];
          IH_ENSURES_TAC
        ] in
      let PROBE_MISS_FINISH =
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_in" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "slot1" THEN REFL_TAC THEN NO_TAC) in
      ASM_CASES_TAC `(nh:int32->int64) t = h` THENL [
        ASM_CASES_TAC `word_zx ((nk:int32->byte) t):int32 = kind` THENL [
          ASM_CASES_TAC `(nv:int32->int64) t = vl` THENL [
            ASM_CASES_TAC `(nna:int32->int32) t = nargs` THENL [
              ASM_CASES_TAC `nargs:int32 = word 0` THENL [
                (* Zero-arg exact hit *)
                ASM_REWRITE_TAC[ho_node_matches; VAL_WORD_0; ho_args_eq_rec; FST; SND] THEN
                PROBE_UNPACK_S0 THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (4--6) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[HO_NODE_ADDR_SIB]) THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (7--8) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--11) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (12--14) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--17) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (18--19) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC;
                (* nargs > 0: enter .Lhi_cmp via TCALC_X86_HO_INTERN_CMP_LOOP *)
                SUBGOAL_THEN `0 < val (nargs:int32)` ASSUME_TAC THENL
                [UNDISCH_TAC `~(nargs:int32 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x037f`
                 `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                      read RSP s = word_sub stackpointer (word 72) /\
                      read RAX s = word_zx t /\ read RDX s = word_zx nargs /\
                      read RBP s = slot /\ read R8 s = mut_nodes /\ read R9 s = mut_argv /\
                      read R10 s = word_zx (naoff t) /\ read R11 s = word 0 /\
                      read R12 s = mask /\ read R13 s = slots /\
                      read R14 s = h /\ read R15 s = args_p /\
                      read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
                      read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
                      ho_nodes_mem mut_nodes nnodes nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                      ho_argv_mem mut_argv nargv argv_fn s /\
                      ho_slots_mem slots (val nslots) slots_fn s /\
                      (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
                CONJ_TAC THENL [
                  PROBE_UNPACK_S0 THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (4--6) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[HO_NODE_ADDR_SIB]) THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (7--8) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--11) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (12--14) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--17) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (18--19) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (20--21) THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
                  EXPAND_TAC "pc_in" THEN WORD_PC_TAC;
                  ASM_CASES_TAC `ho_args_eq_rec (val (nargs:int32)) (val ((naoff:int32->int32) t)) 0 argv_fn args_fn` THENL [
                    ASM_REWRITE_TAC[ho_node_matches; FST; SND] THEN
                    MP_TAC (SPECL [`val (nargs:int32)`; `pc:num`; `0`; `nargs:int32`; `(naoff:int32->int32) t`;
                                   `mut_argv:int64`; `args_p:int64`; `nargv:num`; `argv_fn:num->int32`; `args_fn:num->int32`]
                                  TCALC_X86_HO_INTERN_CMP_LOOP) THEN
                    ANTS_TAC THENL [REWRITE_TAC[GSYM (ASSUME `(nna:int32->int32) t = nargs`)] THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN SAFE_ARITH_TAC;
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
                    ];
                    ASM_REWRITE_TAC[ho_node_matches] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x039a`
                     `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                          read RSP s = word_sub stackpointer (word 72) /\
                          read RBP s = slot /\ read R8 s = mut_nodes /\ read R9 s = mut_argv /\
                          read R12 s = mask /\ read R13 s = slots /\
                          read R14 s = h /\ read R15 s = args_p /\
                          read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
                          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
                          ho_nodes_mem mut_nodes nnodes nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                          ho_argv_mem mut_argv nargv argv_fn s /\
                          ho_slots_mem slots (val nslots) slots_fn s /\
                          (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
                    CONJ_TAC THENL [
                      MP_TAC (SPECL [`val (nargs:int32)`; `pc:num`; `0`; `nargs:int32`; `(naoff:int32->int32) t`;
                                     `mut_argv:int64`; `args_p:int64`; `nargv:num`; `argv_fn:num->int32`; `args_fn:num->int32`]
                                    TCALC_X86_HO_INTERN_CMP_LOOP) THEN
                      ANTS_TAC THENL [REWRITE_TAC[GSYM (ASSUME `(nna:int32->int32) t = nargs`)] THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN SAFE_ARITH_TAC;
                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN ASM_REWRITE_TAC[] THEN
                        SUBGOAL_THEN `read memory s1 = read memory s0`
                          (fun h -> ASSUME_TAC h THEN
                            RULE_ASSUM_TAC (PURE_REWRITE_RULE[ho_argv_mem]) THEN
                            PURE_REWRITE_TAC[ho_nodes_mem; ho_argv_mem; ho_slots_mem; READ_COMPONENT_COMPOSE] THEN
                            PURE_REWRITE_TAC[h] THEN
                            PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM ho_nodes_mem; GSYM ho_slots_mem]) THENL
                        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                         REPEAT CONJ_TAC THEN
                         TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                         ASM_REWRITE_TAC[] THEN
                         MATCH_MP_TAC BYTES_LOADED_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]]
                      ];
                      PROBE_NEXT_CONT THEN CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_in = pc + 0x0257` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x143)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN PROBE_MISS_FINISH;
                        PROBE_IH_TAC
                      ]
                    ]
                  ]
                ]
              ];
              (* nargs mismatch *)
              ASM_REWRITE_TAC[ho_node_matches] THEN PROBE_NEXT_CONT THEN CONJ_TAC THENL [
                PROBE_UNPACK_S0 THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (4--6) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[HO_NODE_ADDR_SIB]) THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (7--8) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--11) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (12--14) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--17) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (18--20) THEN PROBE_MISS_FINISH;
                PROBE_IH_TAC
              ]
            ];
            (* val mismatch *)
            ASM_REWRITE_TAC[ho_node_matches] THEN PROBE_NEXT_CONT THEN CONJ_TAC THENL [
              PROBE_UNPACK_S0 THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (4--6) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[HO_NODE_ADDR_SIB]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (7--8) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--11) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (12--14) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--17) THEN PROBE_MISS_FINISH;
              PROBE_IH_TAC
            ]
          ];
          (* kind mismatch *)
          ASM_REWRITE_TAC[ho_node_matches] THEN PROBE_NEXT_CONT THEN CONJ_TAC THENL [
            PROBE_UNPACK_S0 THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (4--6) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[HO_NODE_ADDR_SIB]) THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (7--8) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--11) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (12--14) THEN PROBE_MISS_FINISH;
            PROBE_IH_TAC
          ]
        ];
        (* hash mismatch *)
        ASM_REWRITE_TAC[ho_node_matches] THEN PROBE_NEXT_CONT THEN CONJ_TAC THENL [
          PROBE_UNPACK_S0 THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (4--6) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[HO_NODE_ADDR_SIB]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (7--8) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--11) THEN PROBE_MISS_FINISH;
          PROBE_IH_TAC
        ]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Sublemma 4: Kind metadata initialization (+0x17b -> +0x1f0)               *)
(* ========================================================================= *)

let HO_SUBWORD_EQ_ZX = prove
 (`(!(x:int64). word_subword x (0, 32):int32 = word_zx x) /\
   (!(x:int64). word_subword x (0, 16):int16 = word_zx x) /\
   (!(x:int64). word_subword x (0, 8):byte = word_zx x) /\
   (!(x:int32). word_subword x (0, 16):int16 = word_zx x) /\
   (!(x:int32). word_subword x (0, 8):byte = word_zx x) /\
   (!(x:int32). word_subword (word_zx x:int64) (0, 8):byte = word_zx x) /\
   (!(x:int32). word_subword (word_zx x:int64) (0, 16):int16 = word_zx x) /\
   (!(x:int16). word_subword (word_zx x:int64) (0, 32):int32 = word_zx x) /\
   (!(x:int16). word_zx (word_zx x:int64):int32 = word_zx x) /\
   (!(x:byte). word_subword (word_zx x:int64) (0, 32):int32 = word_zx x) /\
   (!(x:byte). word_zx (word_zx x:int64):int32 = word_zx x) /\
   (!(x:int32). word (val (word_zx x:int64) MOD 256):byte = word_zx x) /\
   (!(x:int32). word (val (word_zx x:int64) MOD 65536):int16 = word_zx x) /\
   (!(x:int64). word (val x MOD 256):byte = word_zx x) /\
   (!(x:int64). word (val x MOD 65536):int16 = word_zx x) /\
   (!(x:int64). word (val x MOD 4294967296):int32 = word_zx x) /\
   (!(x:int64). word_zx (word_add x (word 1)):int32 =
                word_add (word_zx x:int32) (word 1):int32) /\
   (!(x:int64). word_zx (word_subword (word_add x (word 1)) (0, 32):int32):int64 =
                word_zx (word_add (word_zx x:int32) (word 1):int32):int64) /\
   (!(x:int64). word_subword (word_add x (word 1)) (0, 32):int32 =
                word_add (word_zx x:int32) (word 1):int32)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_SUBWORD; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_1;
              DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; EXP; DIV_1;
              ARITH_RULE `256 = 2 EXP 8 /\ 65536 = 2 EXP 16 /\ 4294967296 = 2 EXP 32`;
              ARITH_RULE `1 MOD 2 EXP 64 = 1 /\ 1 MOD 2 EXP 32 = 1`;
              ARITH_RULE `MIN 32 32 = 32 /\ MIN 16 16 = 16 /\ MIN 8 8 = 8 /\ MIN 64 32 = 32 /\ MIN 64 16 = 16 /\ MIN 64 8 = 8 /\ MIN 32 64 = 32`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN;
              ARITH_RULE `MIN 64 32 = 32 /\ MIN 64 16 = 16 /\ MIN 64 8 = 8 /\ MIN 32 64 = 32 /\ MIN 32 16 = 16 /\ MIN 32 8 = 8 /\ MIN 16 16 = 16 /\ MIN 8 8 = 8 /\ MIN 32 32 = 32`] THEN
  TRY (GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [GSYM (ARITH_RULE `1 MOD 2 EXP 32 = 1`)] THEN
       REWRITE_TAC[MOD_ADD_MOD]));;

let TCALC_X86_HO_INTERN_INIT_META = prove
 (`!(pc:num) (ho:int64) (stackpointer:int64) (kind:int32) (vl:int64)
    (nsyms:int64) (is_app_p:int64) (ia_fn:int64->byte).
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
            read RIP s = word (pc + 0x03d2) /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RBX s = ho /\
            read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
            read (memory :> bytes64 (word_add ho (word 328))) s = is_app_p /\
            read (memory :> bytes64 (word_add ho (word 336))) s = nsyms /\
            (val vl < val nsyms /\ ~(is_app_p = word 0)
             ==> read (memory :> bytes8 (word_add is_app_p vl)) s = ia_fn vl))
       (\s. let m = ho_init_meta kind vl nsyms is_app_p ia_fn in
            read RIP s = word (pc + 0x0447) /\
            read RCX s = word_zx (FST m) /\
            read RSI s = word_zx (FST (SND m)) /\
            read RDI s = word_zx (FST (SND (SND m))) /\
            read R12 s = word_zx (SND (SND (SND m))))
       (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R12] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ho_init_meta; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  let INIT_S0 =
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_in = pc + 0x0257` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x17b)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] in
  let INIT_FIN =
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[HO_SUBWORD_EQ_ZX; WORD_XOR_REFL; WORD_ZX_0; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; FST; SND] THEN
    REPEAT CONJ_TAC THEN
    TRY (EXPAND_TAC "pc_in" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (REFL_TAC THEN NO_TAC) THEN
    TRY (CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
    CONV_TAC WORD_RULE in
  ASM_CASES_TAC `kind:int32 = word 3` THENL [
    ASM_REWRITE_TAC[] THEN INIT_S0 THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--11) THEN INIT_FIN;
    ASM_CASES_TAC `kind:int32 = word 4` THENL [
      ASM_REWRITE_TAC[] THEN INIT_S0 THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (11--13) THEN INIT_FIN;
      ASM_CASES_TAC `kind:int32 = word 5` THENL [
        ASM_REWRITE_TAC[] THEN INIT_S0 THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (11--12) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (13--14) THEN INIT_FIN;
        ASM_CASES_TAC `kind:int32 = word 2` THENL [
          ASM_REWRITE_TAC[] THEN INIT_S0 THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (11--12) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (13--14) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--16) THEN INIT_FIN;
          ASM_CASES_TAC `kind:int32 = word 8` THENL [
            ASM_REWRITE_TAC[] THEN INIT_S0 THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (11--12) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (13--14) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--16) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (17--18) THEN INIT_FIN;
            ASM_CASES_TAC `kind:int32 = word 0` THENL [
              ASM_CASES_TAC `val (vl:int64) < val (nsyms:int64)` THENL [
                ASM_CASES_TAC `is_app_p:int64 = word 0` THENL [
                  ASM_REWRITE_TAC[] THEN INIT_S0 THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (11--12) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (13--14) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--16) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (17--18) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (19--20) THEN RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (21--23) THEN RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN INIT_FIN;
                  ASM_CASES_TAC `(ia_fn:int64->byte) vl = word 0` THENL [
                    ASM_REWRITE_TAC[] THEN INIT_S0 THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (11--12) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (13--14) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--16) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (17--18) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (19--20) THEN RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (21--23) THEN RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                    SUBGOAL_THEN `read (memory :> bytes8 (word_add is_app_p (word (1 * val (vl:int64))))) s23 = word 0` ASSUME_TAC THENL
                    [ASM_REWRITE_TAC[WORD_1_MUL_VAL]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (24--25) THEN RESOLVE_RIP_TAC[MULT_CLAUSES; WORD_VAL; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0] THEN INIT_FIN;
                    ASM_REWRITE_TAC[] THEN INIT_S0 THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (11--12) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (13--14) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--16) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (17--18) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (19--20) THEN RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (21--23) THEN RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                    SUBGOAL_THEN `read (memory :> bytes8 (word_add is_app_p (word (1 * val (vl:int64))))) s23 = ia_fn vl` ASSUME_TAC THENL
                    [ASM_REWRITE_TAC[WORD_1_MUL_VAL]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (24--25) THEN RESOLVE_RIP_TAC[MULT_CLAUSES; WORD_VAL; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC [26] THEN INIT_FIN
                  ]
                ];
                ASM_REWRITE_TAC[] THEN INIT_S0 THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (11--12) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (13--14) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--16) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (17--18) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (19--20) THEN RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `b <= a <=> ~(a < b)`] THEN INIT_FIN
              ];
              ASM_REWRITE_TAC[] THEN INIT_S0 THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (11--12) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (13--14) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--16) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (17--18) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN INIT_FIN
            ]
          ]
        ]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Sublemma 5: Child copy + metadata fold loop (+0x236 -> +0x291)            *)
(* ========================================================================= *)

let TCALC_X86_HO_INTERN_COPY_LOOP = prove
 (`!(rem_n:num) (pc:num) (stackpointer:int64) (mut_nodes:int64) (mut_argv:int64) (args_p:int64)
    (nnodes:num) (nargv:int64) (capargv:int64) (nargs:int32) (k:num)
    (args_fn:num->int32) (argv_fn:num->int32)
    (nk:int32->byte) (nf:int32->byte) (nlbv:int32->int16)
    (nna:int32->int32) (naoff:int32->int32)
    (nmv:int32->int32) (nmn:int32->int32) (nml:int32->int32)
    (nv:int32->int64) (nh:int32->int64)
    (fl:int32) (mv:int32) (mn:int32) (ml:int32) (lbv:int32)
    (capnodes:int64).
     k + rem_n = val nargs /\
     val nargv + val nargs <= val capargv /\
     nnodes <= val capnodes /\
     40 * val capnodes <= 2 EXP 64 /\ 4 * val capargv <= 2 EXP 64 /\
     (!j:num. j < val nargs ==> val (args_fn j) < nnodes) /\
     nonoverlapping (word (pc + 0x0257), 839) (word_sub stackpointer (word 104), 112) /\
     nonoverlapping (word (pc + 0x0257), 839) (mut_argv, 4 * val capargv) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (mut_argv, 4 * val capargv) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (args_p, 4 * val nargs) /\
     nonoverlapping (mut_argv, 4 * val capargv) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (mut_argv, 4 * val capargv) (args_p, 4 * val nargs)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                read RIP s = word (pc + 0x048d) /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RCX s = word_zx nargs /\
                read RDX s = word k /\
                read R8 s = mut_nodes /\
                read R9 s = mut_argv /\
                read R11 s = nargv /\
                read R15 s = args_p /\
                read (memory :> bytes32 (word_sub stackpointer (word 104))) s = fl /\
                read (memory :> bytes32 (word_sub stackpointer (word 100))) s = mv /\
                read (memory :> bytes32 (word_sub stackpointer (word 96))) s = mn /\
                read (memory :> bytes32 (word_sub stackpointer (word 92))) s = ml /\
                read (memory :> bytes32 (word_sub stackpointer (word 88))) s = lbv /\
                ho_nodes_mem mut_nodes nnodes nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                ho_argv_mem mut_argv (val nargv + k) argv_fn s /\
                (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j))
           (\s. let m = ho_copy_meta_rec rem_n k args_fn nf nlbv nmv nmn nml fl mv mn ml lbv in
                read RIP s = word (pc + 0x04e8) /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RCX s = word_zx nargs /\
                read R8 s = mut_nodes /\ read R9 s = mut_argv /\
                read R11 s = nargv /\ read R15 s = args_p /\
                read (memory :> bytes32 (word_sub stackpointer (word 104))) s = FST m /\
                read (memory :> bytes32 (word_sub stackpointer (word 100))) s = FST (SND m) /\
                read (memory :> bytes32 (word_sub stackpointer (word 96))) s = FST (SND (SND m)) /\
                read (memory :> bytes32 (word_sub stackpointer (word 92))) s = FST (SND (SND (SND m))) /\
                read (memory :> bytes32 (word_sub stackpointer (word 88))) s = SND (SND (SND (SND m))) /\
                ho_argv_mem mut_argv (val nargv + val nargs)
                  (\j. if val nargv + k <= j /\ j < val nargv + val nargs then args_fn (j - val nargv) else argv_fn j) s)
           (MAYCHANGE [RIP; RAX; RDX; RSI; RDI] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 104), 20);
                       memory :> bytes (mut_argv, 4 * val capargv)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ho_copy_meta_rec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    (* Base case: k = val nargs *)
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_in = pc + 0x0257` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x236)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val (word k:int32) = val (nargs:int32)` ASSUME_TAC THENL
    [SUBGOAL_THEN `k = val (nargs:int32)` SUBST1_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
     MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; LE_REFL] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[FST; SND] THEN
    REPEAT CONJ_TAC THENL [
      EXPAND_TAC "pc_in" THEN WORD_PC_TAC;
      REWRITE_TAC[ho_argv_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `~(val (nargv:int64) + k <= j /\ j < val nargv + val (nargs:int32))`
        (fun th -> REWRITE_TAC[th]) THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_argv_mem] o check (fun th -> can (find_term ((=) `ho_argv_mem`)) (concl th))) THEN
      DISCH_THEN (MP_TAC o SPEC `j:num`) THEN ANTS_TAC THENL [SAFE_ARITH_TAC; SIMP_TAC[]]
    ];
    (* Inductive step *)
    SUBGOAL_THEN `k < val (nargs:int32) /\ k < 2 EXP 32 /\ SUC k < 2 EXP 32 /\
                  val (nargv:int64) + k < val (capargv:int64) /\
                  4 * (val nargv + k) + 4 <= 4 * val capargv /\
                  val ((args_fn:num->int32) k) < nnodes` STRIP_ASSUME_TAC THENL
    [MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
     REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
     FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `ch_v:int32 = (args_fn:num->int32) k` THEN
    ABBREV_TAC `fl1:int32 = word_or fl (word_zx ((nf:int32->byte) ch_v))` THEN
    ABBREV_TAC `mv1:int32 = ho_u32_max mv ((nmv:int32->int32) ch_v)` THEN
    ABBREV_TAC `mn1:int32 = ho_u32_max mn ((nmn:int32->int32) ch_v)` THEN
    ABBREV_TAC `ml1:int32 = ho_u32_max ml ((nml:int32->int32) ch_v)` THEN
    ABBREV_TAC `lbv1:int32 = ho_u32_max lbv (word_zx ((nlbv:int32->int16) ch_v))` THEN
    ABBREV_TAC `argv1:num->int32 = (\j. if j = val (nargv:int64) + k then ch_v else argv_fn j)` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x048d`
     `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
          read RSP s = word_sub stackpointer (word 104) /\
          read RCX s = word_zx nargs /\
          read RDX s = word (SUC k) /\
          read R8 s = mut_nodes /\ read R9 s = mut_argv /\
          read R11 s = nargv /\ read R15 s = args_p /\
          read (memory :> bytes32 (word_sub stackpointer (word 104))) s = fl1 /\
          read (memory :> bytes32 (word_sub stackpointer (word 100))) s = mv1 /\
          read (memory :> bytes32 (word_sub stackpointer (word 96))) s = mn1 /\
          read (memory :> bytes32 (word_sub stackpointer (word 92))) s = ml1 /\
          read (memory :> bytes32 (word_sub stackpointer (word 88))) s = lbv1 /\
          ho_nodes_mem mut_nodes nnodes nk nf nlbv nna naoff nmv nmn nml nv nh s /\
          ho_argv_mem mut_argv (val nargv + SUC k) argv1 s /\
          (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
    CONJ_TAC THENL [
      (* Single iteration: 4 independent u32 max branches *)
      (let STEP_MAX_TAC cond_tm step_n =
        ASM_CASES_TAC cond_tm THENL [
          RESOLVE_RIP_TAC[CMP32_CF_EQ; JBE_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ALL_TAC;
          RESOLVE_RIP_TAC[CMP32_CF_EQ; JBE_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC [step_n]
        ] in
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `ho_nodes_mem`)) (concl th) then
          STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
            (MP (SPEC `ch_v:int32` (REWRITE_RULE[ho_nodes_mem] th)) (ASSUME `val (ch_v:int32) < nnodes`)))
        else fail()) THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add args_p (word (4 * k)))) s0 = ch_v /\
                    val (word k:int64) = k /\ val (word k:int32) = k /\
                    val (word_add nargv (word k):int64) = val (nargv:int64) + k` STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [EXPAND_DROP_TAC "ch_v" THEN ASM_SIMP_TAC[];
         REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
         REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
         REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
         SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
         MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capargv:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC];
       ALL_TAC] THEN
      ABBREV_TAC `idx_w:int64 = word_add nargv (word k)` THEN
      SUBGOAL_THEN `4 * val (idx_w:int64) + 4 <= 4 * val (capargv:int64)` ASSUME_TAC THENL
      [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `pc_in = pc + 0x0257` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x236)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP32_CF_EQ; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; GSYM NOT_LT] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (3--4) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[MULT_CLAUSES; ASSUME `word_add (nargv:int64) (word k) = idx_w`]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (5--8) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; HO_NODE_ADDR_SIB; MULT_CLAUSES; WORD_VAL]) THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--13) THEN
      (* 4 max updates: mv, mn, ml, lbv *)
      let FINISH_COPY_ITER =
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--2) THEN
        ENSURES_FINAL_STATE_TAC THEN
        MAP_EVERY EXPAND_TAC ["fl1"; "mv1"; "mn1"; "ml1"; "lbv1"; "argv1"] THEN
        ASM_REWRITE_TAC[ho_u32_max; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32;
                        MULT_CLAUSES; WORD_VAL] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_in" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (ONCE_REWRITE_TAC[WORD_OR_SYM] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; VAL_WORD_1; DIMINDEX_32; DIMINDEX_64] THEN
             SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = SUC k /\ SUC k MOD 2 EXP 64 = SUC k`
               (fun th -> REWRITE_TAC[th]) THEN
             REPEAT CONJ_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ARITH_TAC;
               REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
               MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC] THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN TRY (ONCE_REWRITE_TAC[WORD_OR_SYM] THEN ASM_REWRITE_TAC[]) THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ho_nodes_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_nodes_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `ho_nodes_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ho_argv_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
             ASM_CASES_TAC `j = val (nargv:int64) + k` THENL [
               ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN
               REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
               ASM_REWRITE_TAC[] THEN
               SUBGOAL_THEN `j < val (nargv:int64) + k` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
               SUBGOAL_THEN `nonoverlapping (word_add mut_argv (word (4 * j)), 4)
                                            (word_add mut_argv (word (4 * (val (nargv:int64) + k))), 4)` ASSUME_TAC THENL
               [MATCH_MP_TAC HO_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capargv:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
               RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_argv_mem] o check (fun th -> can (find_term ((=) `ho_argv_mem`)) (concl th))) THEN
               ASM_SIMP_TAC[]
             ] THEN NO_TAC) THEN
        TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC in
      (* Step helper: advance each max check via fresh state numbering with ENSURES_SEQUENCE_TAC is unnecessary:
         use ASM_CASES_TAC cleanly with step offsets from current state! *)
      let DO_MAX cond_tm n_next =
        ASM_CASES_TAC cond_tm THENL [
          RESOLVE_RIP_TAC[CMP32_CF_EQ; JBE_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (100--(100 + n_next - 1));
          RESOLVE_RIP_TAC[CMP32_CF_EQ; JBE_SIMP; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (200--(200 + n_next))
        ] in
      let STEP_ONE_MAX (base:int) (cond_tm:term) =
        ASM_CASES_TAC cond_tm THENL [
          RESOLVE_RIP_TAC[CMP32_CF_EQ; JBE_SIMP; HO_SUBWORD_EQ_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ];
          RESOLVE_RIP_TAC[CMP32_CF_EQ; JBE_SIMP; HO_SUBWORD_EQ_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC [base]
        ] in
      let _ = (STEP_MAX_TAC, FINISH_COPY_ITER, DO_MAX) in
      STEP_ONE_MAX 14 `val ((nmv:int32->int32) ch_v) <= val (mv:int32)` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--17) THEN
      STEP_ONE_MAX 18 `val ((nmn:int32->int32) ch_v) <= val (mn:int32)` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (19--21) THEN
      STEP_ONE_MAX 22 `val ((nml:int32->int32) ch_v) <= val (ml:int32)` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (23--25) THEN
      STEP_ONE_MAX 26 `val (word_zx ((nlbv:int32->int16) ch_v):int32) <= val (lbv:int32)` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (27--28) THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `val (idx_w:int64) = val (nargv:int64) + k`]) THEN
      MAP_EVERY EXPAND_DROP_TAC ["fl1"; "mv1"; "mn1"; "ml1"; "lbv1"; "argv1"] THEN
      ASM_REWRITE_TAC[ho_u32_max; HO_SUBWORD_EQ_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32;
                      MULT_CLAUSES; WORD_VAL] THEN
      REPEAT CONJ_TAC THEN
      TRY (EXPAND_TAC "pc_in" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (ONCE_REWRITE_TAC[WORD_OR_SYM] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; VAL_WORD_1; DIMINDEX_32; DIMINDEX_64] THEN
           SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = SUC k /\ SUC k MOD 2 EXP 64 = SUC k`
             (fun th -> REWRITE_TAC[th]) THEN
           REPEAT CONJ_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ARITH_TAC;
             REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
             MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC] THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN TRY (ONCE_REWRITE_TAC[WORD_OR_SYM] THEN ASM_REWRITE_TAC[]) THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_nodes_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_nodes_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `ho_nodes_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_argv_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
           ASM_CASES_TAC `j = val (nargv:int64) + k` THENL [
             ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN
             REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
             ASM_REWRITE_TAC[] THEN
             SUBGOAL_THEN `j < val (nargv:int64) + k` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             SUBGOAL_THEN `nonoverlapping (word_add mut_argv (word (4 * j)), 4)
                                          (word_add mut_argv (word (4 * (val (nargv:int64) + k))), 4)` ASSUME_TAC THENL
             [MATCH_MP_TAC HO_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capargv:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_argv_mem] o check (fun th -> can (find_term ((=) `ho_argv_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[]
           ] THEN NO_TAC) THEN
      TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC);
      (* IH on rem, SUC k *)
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `stackpointer:int64`; `mut_nodes:int64`; `mut_argv:int64`; `args_p:int64`;
         `nnodes:num`; `nargv:int64`; `capargv:int64`; `nargs:int32`; `SUC k`;
         `args_fn:num->int32`; `argv1:num->int32`;
         `nk:int32->byte`; `nf:int32->byte`; `nlbv:int32->int16`;
         `nna:int32->int32`; `naoff:int32->int32`;
         `nmv:int32->int32`; `nmn:int32->int32`; `nml:int32->int32`;
         `nv:int32->int64`; `nh:int32->int64`;
         `fl1:int32`; `mv1:int32`; `mn1:int32`; `ml1:int32`; `lbv1:int32`;
         `capnodes:int64`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN (fun ih ->
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE[SOME_FLAGS; LET_DEF; LET_END_DEF] ih))) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[ho_argv_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC `j:num` o REWRITE_RULE[ho_argv_mem] o
          check (fun th -> can (find_term ((=) `ho_argv_mem`)) (concl th) &&
                           can (find_term ((=) `s1:x86state`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN EXPAND_DROP_TAC "argv1" THEN BETA_TAC THEN
        ASM_CASES_TAC `j = val (nargv:int64) + k` THENL [
          ASM_REWRITE_TAC[ARITH_RULE `~(a + SUC k <= a + k)`] THEN
          SUBGOAL_THEN `val (nargv:int64) + k <= val nargv + k /\ val nargv + k < val nargv + val (nargs:int32) /\
                        (val nargv + k) - val nargv = k` (fun th -> REWRITE_TAC[th]) THENL
          [SAFE_ARITH_TAC; EXPAND_DROP_TAC "ch_v" THEN SIMP_TAC[]];
          SUBGOAL_THEN `val (nargv:int64) + SUC k <= j <=> val nargv + k <= j` (fun th -> ASM_REWRITE_TAC[th]) THEN
          SAFE_ARITH_TAC
        ]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Sublemma 6: Finalize node insertion + epilogue (+0x291 -> returnaddress)  *)
(* ========================================================================= *)

let TCALC_X86_HO_INTERN_FINALIZE = prove
 (`!(pc:num) (ho:int64) (stackpointer:int64) (returnaddress:int64) (rbx0:int64) (rbp0:int64)
    (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (mut_nodes:int64) (mut_argv:int64) (slots:int64)
    (nnodes:int64) (capnodes:int64) (nargv:int64) (capargv:int64) (nslots:int64)
    (slot:int64) (h:int64) (kind:int32) (vl:int64) (nargs:int32)
    (fl:int32) (mv:int32) (mn:int32) (ml:int32) (lbv:int32)
    (nk:int32->byte) (nf:int32->byte) (nlbv:int32->int16)
    (nna:int32->int32) (naoff:int32->int32)
    (nmv:int32->int32) (nmn:int32->int32) (nml:int32->int32)
    (nv:int32->int64) (nh:int32->int64) (slots_fn:int64->int32).
     val nnodes < val capnodes /\ val capnodes < 2 EXP 32 /\
     val slot < val nslots /\
     40 * val capnodes <= 2 EXP 64 /\ 4 * val nslots <= 2 EXP 64 /\
     nonoverlapping (word (pc + 0x0257), 839) (word_sub stackpointer (word 104), 112) /\
     nonoverlapping (word (pc + 0x0257), 839) (ho, 456) /\
     nonoverlapping (word (pc + 0x0257), 839) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (word (pc + 0x0257), 839) (slots, 4 * val nslots) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (ho, 456) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (slots, 4 * val nslots) /\
     nonoverlapping (ho, 456) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (ho, 456) (slots, 4 * val nslots) /\
     nonoverlapping (mut_nodes, 40 * val capnodes) (slots, 4 * val nslots)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                read RIP s = word (pc + 0x04e8) /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RBX s = ho /\ read RBP s = slot /\
                read RCX s = word_zx nargs /\
                read R8 s = mut_nodes /\ read R10 s = nnodes /\
                read R11 s = nargv /\ read R13 s = slots /\ read R14 s = h /\
                read (memory :> bytes32 (word_sub stackpointer (word 104))) s = fl /\
                read (memory :> bytes32 (word_sub stackpointer (word 100))) s = mv /\
                read (memory :> bytes32 (word_sub stackpointer (word 96))) s = mn /\
                read (memory :> bytes32 (word_sub stackpointer (word 92))) s = ml /\
                read (memory :> bytes32 (word_sub stackpointer (word 88))) s = lbv /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                ho_slots_mem slots (val nslots) slots_fn s)
           (\s. let t:int32 = word_zx nnodes in
                let flbv = ho_final_lbv kind lbv in
                let nnodes1 = word_add nnodes (word 1) in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = nnodes /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add ho (word 272))) s = word_add nargv (word_zx nargs) /\
                read (memory :> bytes64 (word_add ho (word 256))) s = nnodes1 /\
                read (memory :> bytes32 (word_add ho (word 216))) s = word_zx nnodes1 /\
                ho_nodes_mem mut_nodes (val nnodes + 1)
                  (\u. if u = t then word_zx kind else nk u)
                  (\u. if u = t then word_zx fl else nf u)
                  (\u. if u = t then word_zx flbv else nlbv u)
                  (\u. if u = t then nargs else nna u)
                  (\u. if u = t then word_zx nargv else naoff u)
                  (\u. if u = t then mv else nmv u)
                  (\u. if u = t then mn else nmn u)
                  (\u. if u = t then ml else nml u)
                  (\u. if u = t then vl else nv u)
                  (\u. if u = t then h else nh u) s /\
                ho_slots_mem slots (val nslots) (\sl. if sl = slot then t else slots_fn sl) s)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RSI; R10; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 104), 20);
                       memory :> bytes (mut_nodes, 40 * val capnodes);
                       memory :> bytes (slots, 4 * val nslots)] ,,
            MAYCHANGE [memory :> bytes64 (word_add ho (word 272));
                       memory :> bytes64 (word_add ho (word 256))] ,,
            MAYCHANGE [memory :> bytes32 (word_add ho (word 216))] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ho_final_lbv; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `40 * val (nnodes:int64) + 40 <= 40 * val (capnodes:int64) /\
                4 * val (slot:int64) + 4 <= 4 * val (nslots:int64) /\
                val (word_zx (nnodes:int64):int32) = val nnodes` STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL [
     REWRITE_TAC[ARITH_RULE `40 * a + 40 = 40 * (a + 1)`] THEN MATCH_MP_TAC LE_MULT_LCANCEL_IMP THEN SAFE_ARITH_TAC;
     REWRITE_TAC[ARITH_RULE `4 * a + 4 = 4 * (a + 1)`] THEN MATCH_MP_TAC LE_MULT_LCANCEL_IMP THEN SAFE_ARITH_TAC;
     REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
   ]; ALL_TAC] THEN
  let FIN_TAIL (lbv_tm:term) =
    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (10--14) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[HO_WORD_40_MUL_64; MULT_CLAUSES; WORD_VAL]) THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (15--46) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[HO_SUBWORD_EQ_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32;
                    MULT_CLAUSES; WORD_VAL] THEN
    REPEAT CONJ_TAC THEN
    TRY (ASM_REWRITE_TAC[] THEN
         (fun (_, w as gl) ->
            if is_eq w && not (ho_term_has_x86state w) then
              (REFL_TAC ORELSE CONV_TAC WORD_REDUCE_CONV ORELSE CONV_TAC WORD_RULE) gl
            else fail()) THEN NO_TAC) THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[HO_SUBWORD_EQ_ZX] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[ho_nodes_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN BETA_TAC THEN
         ASM_CASES_TAC `u:int32 = word_zx (nnodes:int64)` THENL [
           ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_ADD_NORM]) THEN REWRITE_TAC[WORD_ADD_ADD_NORM] THEN
           ASM_REWRITE_TAC[HO_SUBWORD_EQ_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
           TRY (REFL_TAC ORELSE CONV_TAC WORD_REDUCE_CONV ORELSE CONV_TAC WORD_RULE);
           ASM_REWRITE_TAC[] THEN
           SUBGOAL_THEN `val (u:int32) < val (nnodes:int64)` ASSUME_TAC THENL
           [UNDISCH_TAC `~(u:int32 = word_zx (nnodes:int64))` THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
           SUBGOAL_THEN `nonoverlapping (word_add mut_nodes (word (40 * val (u:int32))), 40)
                                        (word_add mut_nodes (word (40 * val (nnodes:int64))), 40)` ASSUME_TAC THENL
           [MATCH_MP_TAC HO_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capnodes:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
           REPEAT CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_ADD_NORM]) THEN REWRITE_TAC[WORD_ADD_ADD_NORM] THEN
           TRY PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_nodes_mem; LET_DEF; LET_END_DEF; WORD_ADD_ADD_NORM] o check (fun th -> can (find_term ((=) `ho_nodes_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[]
         ] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[ho_slots_mem] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN BETA_TAC THEN
         ASM_CASES_TAC `sl:int64 = slot` THENL [
           ASM_REWRITE_TAC[] THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_ADD_NORM]) THEN REWRITE_TAC[WORD_ADD_ADD_NORM] THEN
           ASM_REWRITE_TAC[HO_SUBWORD_EQ_ZX] THEN
           TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[HO_SUBWORD_EQ_ZX]);
           ASM_REWRITE_TAC[] THEN
           SUBGOAL_THEN `nonoverlapping (word_add slots (word (4 * val (sl:int64))), 4)
                                        (word_add slots (word (4 * val (slot:int64))), 4)` ASSUME_TAC THENL
           [MATCH_MP_TAC HO_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (nslots:int64)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_ADD_NORM]) THEN REWRITE_TAC[WORD_ADD_ADD_NORM] THEN
           TRY PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_slots_mem] o check (fun th -> can (find_term ((=) `ho_slots_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[]
         ] THEN NO_TAC) THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_ADD_NORM]) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC in
  let FIN_INIT =
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_in = pc + 0x0257` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x291)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] in
  ASM_CASES_TAC `kind:int32 = word 8` THENL [
    ASM_CASES_TAC `lbv:int32 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN FIN_INIT THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (3--5) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
      FIN_TAIL `lbv:int32`;
      ASM_CASES_TAC `lbv:int32 = word 65535` THENL [
        ASM_REWRITE_TAC[] THEN FIN_INIT THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (3--5) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (6--7) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        FIN_TAIL `lbv:int32`;
        ASM_REWRITE_TAC[] THEN FIN_INIT THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (3--5) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (6--7) THEN RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (8--9) THEN
        FIN_TAIL `word_sub (lbv:int32) (word 1)`
      ]
    ];
    ASM_REWRITE_TAC[] THEN FIN_INIT THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--2) THEN RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
    FIN_TAIL `lbv:int32`
  ]);;

(* ========================================================================= *)
(* Full specification & top-level theorem for tcalc_x86_ho_intern            *)
(* ========================================================================= *)

let ho_intern_full_spec = new_definition
 `ho_intern_full_spec
    (rem_n:num)
    (nnodes:int64) (capnodes:int64) (nargv:int64) (capargv:int64) (nslots:int64)
    (nsyms:int64) (is_app_p:int64) (ia_fn:int64->byte)
    (nk:int32->byte) (nf:int32->byte) (nlbv:int32->int16)
    (nna:int32->int32) (naoff:int32->int32)
    (nmv:int32->int32) (nmn:int32->int32) (nml:int32->int32)
    (nv:int32->int64) (nh:int32->int64)
    (argv_fn:num->int32) (slots_fn:int64->int32)
    (kind:int32) (vl:int64) (nargs:int32) (args_fn:num->int32) : int64 =
    if val nslots <= 2 * (val nnodes + 1) then word 0xfffffffffffffff2
    else
      let h = ho_term_hash kind vl nargs args_fn in
      let mask = word_sub nslots (word 1) in
      let pr = ho_probe_spec rem_n mask slots_fn h kind vl nargs args_fn nk nna naoff nv nh argv_fn (word_and h mask) in
      if FST pr then SND pr
      else if val capnodes <= val nnodes then word 0xfffffffffffffff4
      else if val capargv < val nargv + val nargs then word 0xfffffffffffffff3
      else nnodes`;;

let TCALC_X86_HO_INTERN_EPILOGUE = prove
 (`!(pc:num) (stackpointer:int64) (returnaddress:int64) (rbx0:int64) (rbp0:int64)
    (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64) (rv:int64).
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
            read RIP s = word (pc + 0x058f) /\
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
  ABBREV_TAC `pc_in = pc + 0x0257` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x338)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_INTERN_CORRECT = prove
 (`!(rem_n:num) (pc:num) (ho:int64) (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (mut_nodes:int64) (mut_argv:int64) (slots:int64) (args_p:int64)
    (nnodes:int64) (capnodes:int64) (nargv:int64) (capargv:int64) (nslots:int64)
    (nsyms:int64) (is_app_p:int64) (ia_fn:int64->byte)
    (nk:int32->byte) (nf:int32->byte) (nlbv:int32->int16)
    (nna:int32->int32) (naoff:int32->int32)
    (nmv:int32->int32) (nmn:int32->int32) (nml:int32->int32)
    (nv:int32->int64) (nh:int32->int64)
    (argv_fn:num->int32) (slots_fn:int64->int32)
    (kind:int32) (vl:int64) (nargs:int32) (args_fn:num->int32).
     val nnodes <= val capnodes /\ val capnodes < 2 EXP 32 /\
     val nargv <= val capargv /\ val capargv < 2 EXP 32 /\
     2 * (val nnodes + 1) < 2 EXP 64 /\
     40 * val capnodes <= 2 EXP 64 /\ 4 * val capargv <= 2 EXP 64 /\ 4 * val nslots <= 2 EXP 64 /\
     (!sl:int64. val sl < val nslots /\ ~(slots_fn sl = word 0) ==> val (slots_fn sl) < val nnodes) /\
     (!t:int32. val t < val nnodes ==> val (naoff t) + val (nna t) <= val nargv) /\
     (!j:num. j < val nargs ==> val (args_fn j) < val nnodes) /\
     (2 * (val nnodes + 1) < val nslots ==>
       ho_probe_terminates rem_n (word_sub nslots (word 1)) slots_fn
         (ho_term_hash kind vl nargs args_fn) kind vl nargs args_fn nk nna naoff nv nh argv_fn
         (word_and (ho_term_hash kind vl nargs args_fn) (word_sub nslots (word 1)))) /\
     nonoverlapping (word (pc + 0x0257), 839) (word_sub stackpointer (word 104), 112) /\
     nonoverlapping (word (pc + 0x0257), 839) (ho, 456) /\
     nonoverlapping (word (pc + 0x0257), 839) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (word (pc + 0x0257), 839) (mut_argv, 4 * val capargv) /\
     nonoverlapping (word (pc + 0x0257), 839) (slots, 4 * val nslots) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (ho, 456) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (mut_argv, 4 * val capargv) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (slots, 4 * val nslots) /\
     nonoverlapping (word_sub stackpointer (word 104), 112) (args_p, 4 * val nargs) /\
     (val vl < val nsyms /\ ~(is_app_p = word 0)
      ==> nonoverlapping (word_sub stackpointer (word 104), 112) (word_add is_app_p vl, 1)) /\
     nonoverlapping (ho, 456) (mut_nodes, 40 * val capnodes) /\
     nonoverlapping (ho, 456) (mut_argv, 4 * val capargv) /\
     nonoverlapping (ho, 456) (slots, 4 * val nslots) /\
     nonoverlapping (mut_nodes, 40 * val capnodes) (mut_argv, 4 * val capargv) /\
     nonoverlapping (mut_nodes, 40 * val capnodes) (slots, 4 * val nslots) /\
     nonoverlapping (mut_argv, 4 * val capargv) (slots, 4 * val nslots) /\
     nonoverlapping (mut_argv, 4 * val capargv) (args_p, 4 * val nargs)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                read RIP s = word (pc + 0x0257) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read ESI s = kind /\ read RDX s = vl /\
                read ECX s = nargs /\ read R8 s = args_p /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add ho (word 232))) s = mut_nodes /\
                read (memory :> bytes64 (word_add ho (word 240))) s = mut_argv /\
                read (memory :> bytes64 (word_add ho (word 248))) s = slots /\
                read (memory :> bytes64 (word_add ho (word 256))) s = nnodes /\
                read (memory :> bytes64 (word_add ho (word 264))) s = capnodes /\
                read (memory :> bytes64 (word_add ho (word 272))) s = nargv /\
                read (memory :> bytes64 (word_add ho (word 280))) s = capargv /\
                read (memory :> bytes64 (word_add ho (word 288))) s = nslots /\
                read (memory :> bytes64 (word_add ho (word 328))) s = is_app_p /\
                read (memory :> bytes64 (word_add ho (word 336))) s = nsyms /\
                (val vl < val nsyms /\ ~(is_app_p = word 0)
                 ==> read (memory :> bytes8 (word_add is_app_p vl)) s = ia_fn vl) /\
                ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                ho_argv_mem mut_argv (val nargv) argv_fn s /\
                ho_slots_mem slots (val nslots) slots_fn s /\
                (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j))
           (\s. let rv = ho_intern_full_spec rem_n nnodes capnodes nargv capargv nslots
                           nsyms is_app_p ia_fn nk nf nlbv nna naoff nmv nmn nml nv nh
                           argv_fn slots_fn kind vl nargs args_fn in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = rv /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 104), 104);
                       memory :> bytes (mut_nodes, 40 * val capnodes);
                       memory :> bytes (mut_argv, 4 * val capargv);
                       memory :> bytes (slots, 4 * val nslots)] ,,
            MAYCHANGE [memory :> bytes64 (word_add ho (word 256));
                       memory :> bytes64 (word_add ho (word 272))] ,,
            MAYCHANGE [memory :> bytes32 (word_add ho (word 216))] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ho_intern_full_spec; ho_term_hash; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ABBREV_TAC `h0:int64 = ho_hash_mix (word_zx (kind:int32)) vl` THEN
  ABBREV_TAC `h1:int64 = ho_hash_mix h0 (word_zx (nargs:int32))` THEN
  ABBREV_TAC `h:int64 = ho_hash_args_rec (val (nargs:int32)) 0 args_fn h1` THEN
  (* Phase 1: Prologue (+0x000 -> +0x078) + hash loop (+0x078 -> +0x0a5) *)
  ENSURES_SEQUENCE_TAC `pc + 0x02fc`
   `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
        read RSP s = word_sub stackpointer (word 72) /\
        read RAX s = h /\ read RBX s = ho /\ read R15 s = args_p /\
        read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_add ho (word 232))) s = mut_nodes /\
        read (memory :> bytes64 (word_add ho (word 240))) s = mut_argv /\
        read (memory :> bytes64 (word_add ho (word 248))) s = slots /\
        read (memory :> bytes64 (word_add ho (word 256))) s = nnodes /\
        read (memory :> bytes64 (word_add ho (word 264))) s = capnodes /\
        read (memory :> bytes64 (word_add ho (word 272))) s = nargv /\
        read (memory :> bytes64 (word_add ho (word 280))) s = capargv /\
        read (memory :> bytes64 (word_add ho (word 288))) s = nslots /\
        read (memory :> bytes64 (word_add ho (word 328))) s = is_app_p /\
        read (memory :> bytes64 (word_add ho (word 336))) s = nsyms /\
        (val vl < val nsyms /\ ~(is_app_p = word 0)
         ==> read (memory :> bytes8 (word_add is_app_p vl)) s = ia_fn vl) /\
        ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
        ho_argv_mem mut_argv (val nargv) argv_fn s /\
        ho_slots_mem slots (val nslots) slots_fn s /\
        (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x02cf`
     `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
          read RSP s = word_sub stackpointer (word 72) /\
          read RAX s = h1 /\ read RBX s = ho /\ read RBP s = word 0 /\
          read R12 s = word 0x9e3779b97f4a7c15 /\
          read R13 s = word 0xff51afd7ed558ccd /\
          read R15 s = args_p /\
          read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add ho (word 232))) s = mut_nodes /\
          read (memory :> bytes64 (word_add ho (word 240))) s = mut_argv /\
          read (memory :> bytes64 (word_add ho (word 248))) s = slots /\
          read (memory :> bytes64 (word_add ho (word 256))) s = nnodes /\
          read (memory :> bytes64 (word_add ho (word 264))) s = capnodes /\
          read (memory :> bytes64 (word_add ho (word 272))) s = nargv /\
          read (memory :> bytes64 (word_add ho (word 280))) s = capargv /\
          read (memory :> bytes64 (word_add ho (word 288))) s = nslots /\
          read (memory :> bytes64 (word_add ho (word 328))) s = is_app_p /\
          read (memory :> bytes64 (word_add ho (word 336))) s = nsyms /\
          (val vl < val nsyms /\ ~(is_app_p = word 0)
           ==> read (memory :> bytes8 (word_add is_app_p vl)) s = ia_fn vl) /\
          ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
          ho_argv_mem mut_argv (val nargv) argv_fn s /\
          ho_slots_mem slots (val nslots) slots_fn s /\
          (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_in = pc + 0x0257` THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--35) THEN
      ENSURES_FINAL_STATE_TAC THEN
      MAP_EVERY EXPAND_DROP_TAC ["h1"; "h0"] THEN
      ASM_REWRITE_TAC[HO_HASH_MIX_NORM; WORD_XOR_REFL; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      REPEAT CONJ_TAC THEN
      TRY (EXPAND_TAC "pc_in" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (DISCH_TAC THEN
           SUBGOAL_THEN `nonoverlapping (word_sub stackpointer (word 104), 112) (word_add is_app_p vl, 1)` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
           ABBREV_TAC `ia_p:int64 = word_add is_app_p vl` THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_nodes_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_nodes_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `ho_nodes_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_argv_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_argv_mem] o check (fun th -> can (find_term ((=) `ho_argv_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ho_slots_mem] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_slots_mem] o check (fun th -> can (find_term ((=) `ho_slots_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      MP_TAC (SPECL [`val (nargs:int32)`; `pc:num`; `0`; `nargs:int32`; `args_p:int64`;
                     `args_fn:num->int32`; `h1:int64`; `stackpointer:int64`] TCALC_X86_HO_INTERN_HASH_LOOP) THEN
      ANTS_TAC THENL [REWRITE_TAC[ADD_CLAUSES]; DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN EXPAND_TAC "h" THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s1 = read memory s0`
          (fun hm -> ASSUME_TAC hm THEN
            RULE_ASSUM_TAC (PURE_REWRITE_RULE[ho_argv_mem]) THEN
            PURE_REWRITE_TAC[ho_nodes_mem; ho_argv_mem; ho_slots_mem; READ_COMPONENT_COMPOSE] THEN
            PURE_REWRITE_TAC[hm] THEN
            PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM ho_nodes_mem; GSYM ho_slots_mem]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
         REPEAT CONJ_TAC THEN
         TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         ASM_REWRITE_TAC[] THEN
         MATCH_MP_TAC BYTES_LOADED_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]]
      ]
    ];
    (* Phase 2: Load factor check *)
    SUBGOAL_THEN `val (word_shl (word_add (nnodes:int64) (word 1)) 1) = 2 * (val nnodes + 1)` ASSUME_TAC THENL
    [REWRITE_TAC[HO_WORD_SHL_1_EQ_2; VAL_WORD_ADD; VAL_WORD_1; VAL_WORD; DIMINDEX_64] THEN
     SUBGOAL_THEN `(val (nnodes:int64) + 1) MOD 2 EXP 64 = val nnodes + 1` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ASM_CASES_TAC `val (nslots:int64) <= 2 * (val (nnodes:int64) + 1)` THENL [
      (* TC_NEED_SLOTS (-14) *)
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_in = pc + 0x0257` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x0a5)`
        (fun hm -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then hm else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--7) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (8--17) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
      (* Probe loop *)
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `2 * (val (nnodes:int64) + 1) < val (nslots:int64) /\ 0 < val nslots` STRIP_ASSUME_TAC THENL
      [SAFE_ARITH_TAC; ALL_TAC] THEN
      ABBREV_TAC `mask:int64 = word_sub nslots (word 1)` THEN
      ABBREV_TAC `slot0:int64 = word_and h mask` THEN
      SUBGOAL_THEN `val (slot0:int64) < val (nslots:int64)` ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["slot0"; "mask"] THEN MATCH_MP_TAC HO_VAL_AND_MASK_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `pr:bool#int64 = ho_probe_spec rem_n mask slots_fn h kind vl nargs args_fn nk nna naoff nv nh argv_fn slot0` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x033a`
       `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
            read RSP s = word_sub stackpointer (word 72) /\
            read RBX s = ho /\ read RBP s = slot0 /\
            read R8 s = mut_nodes /\ read R9 s = mut_argv /\
            read R12 s = mask /\ read R13 s = slots /\
            read R14 s = h /\ read R15 s = args_p /\
            read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add ho (word 256))) s = nnodes /\
            read (memory :> bytes64 (word_add ho (word 264))) s = capnodes /\
            read (memory :> bytes64 (word_add ho (word 272))) s = nargv /\
            read (memory :> bytes64 (word_add ho (word 280))) s = capargv /\
            read (memory :> bytes64 (word_add ho (word 328))) s = is_app_p /\
            read (memory :> bytes64 (word_add ho (word 336))) s = nsyms /\
            (val vl < val nsyms /\ ~(is_app_p = word 0)
             ==> read (memory :> bytes8 (word_add is_app_p vl)) s = ia_fn vl) /\
            ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
            ho_argv_mem mut_argv (val nargv) argv_fn s /\
            ho_slots_mem slots (val nslots) slots_fn s /\
            (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_in = pc + 0x0257` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x0a5)`
          (fun hm -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then hm else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--7) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (8--13) THEN
        ENSURES_FINAL_STATE_TAC THEN MAP_EVERY EXPAND_DROP_TAC ["slot0"; "mask"] THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_in" THEN WORD_PC_TAC THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        ASM_CASES_TAC `FST (pr:bool#int64)` THENL [
          (* Hit: probe jumps to +0x338 -> epilogue *)
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x058f`
           `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RAX s = SND pr /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress` THEN
          CONJ_TAC THENL [
            MP_TAC (SPECL [`rem_n:num`; `pc:num`; `stackpointer:int64`; `mut_nodes:int64`; `mut_argv:int64`; `slots:int64`;
                           `args_p:int64`; `val (nnodes:int64)`; `val (nargv:int64)`; `nslots:int64`;
                           `h:int64`; `kind:int32`; `vl:int64`; `nargs:int32`; `args_fn:num->int32`;
                           `nk:int32->byte`; `nf:int32->byte`; `nlbv:int32->int16`;
                           `nna:int32->int32`; `naoff:int32->int32`;
                           `nmv:int32->int32`; `nmn:int32->int32`; `nml:int32->int32`;
                           `nv:int32->int64`; `nh:int32->int64`; `argv_fn:num->int32`; `slots_fn:int64->int32`;
                           `slot0:int64`] TCALC_X86_HO_INTERN_PROBE_LOOP) THEN
            ANTS_TAC THENL [
              REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
              MAP_EVERY EXPAND_TAC ["slot0"; "mask"; "h"; "h1"; "h0"] THEN ASM_SIMP_TAC[];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
              REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
              SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
              REPEAT CONJ_TAC THEN
              TRY (MATCH_MP_TAC BYTES_LOADED_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `ho_probe_spec`)) (concl th))) THEN
              ASM_REWRITE_TAC[] THEN SIMP_TAC[]
            ];
            MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`;
                           `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; `SND (pr:bool#int64)`]
                          TCALC_X86_HO_INTERN_EPILOGUE) THEN
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE[SOME_FLAGS] th))) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC (stack_frame_rews `104`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
            ]
          ];
          (* Miss: probe reaches +0x14b (.Lhi_insert) with RBP = SND pr *)
          ASM_REWRITE_TAC[] THEN
          ABBREV_TAC `eslot:int64 = SND (pr:bool#int64)` THEN
          ENSURES_SEQUENCE_TAC `pc + 0x03a2`
           `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RBX s = ho /\ read RBP s = eslot /\
                read R8 s = mut_nodes /\ read R9 s = mut_argv /\
                read R13 s = slots /\ read R14 s = h /\ read R15 s = args_p /\
                val eslot < val nslots /\ slots_fn eslot = word 0 /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add ho (word 256))) s = nnodes /\
                read (memory :> bytes64 (word_add ho (word 264))) s = capnodes /\
                read (memory :> bytes64 (word_add ho (word 272))) s = nargv /\
                read (memory :> bytes64 (word_add ho (word 280))) s = capargv /\
                read (memory :> bytes64 (word_add ho (word 328))) s = is_app_p /\
                read (memory :> bytes64 (word_add ho (word 336))) s = nsyms /\
                (val vl < val nsyms /\ ~(is_app_p = word 0)
                 ==> read (memory :> bytes8 (word_add is_app_p vl)) s = ia_fn vl) /\
                ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                ho_argv_mem mut_argv (val nargv) argv_fn s /\
                ho_slots_mem slots (val nslots) slots_fn s /\
                (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
          CONJ_TAC THENL [
            MP_TAC (SPECL [`rem_n:num`; `pc:num`; `stackpointer:int64`; `mut_nodes:int64`; `mut_argv:int64`; `slots:int64`;
                           `args_p:int64`; `val (nnodes:int64)`; `val (nargv:int64)`; `nslots:int64`;
                           `h:int64`; `kind:int32`; `vl:int64`; `nargs:int32`; `args_fn:num->int32`;
                           `nk:int32->byte`; `nf:int32->byte`; `nlbv:int32->int16`;
                           `nna:int32->int32`; `naoff:int32->int32`;
                           `nmv:int32->int32`; `nmn:int32->int32`; `nml:int32->int32`;
                           `nv:int32->int64`; `nh:int32->int64`; `argv_fn:num->int32`; `slots_fn:int64->int32`;
                           `slot0:int64`] TCALC_X86_HO_INTERN_PROBE_LOOP) THEN
            ANTS_TAC THENL [
              REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
              MAP_EVERY EXPAND_TAC ["slot0"; "mask"; "h"; "h1"; "h0"] THEN ASM_SIMP_TAC[];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
              REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
              SUBGOAL_THEN `read memory s1 = read memory s0`
                (fun hm -> ASSUME_TAC hm THEN
                  RULE_ASSUM_TAC (PURE_REWRITE_RULE[ho_argv_mem]) THEN
                  PURE_REWRITE_TAC[ho_nodes_mem; ho_argv_mem; ho_slots_mem; READ_COMPONENT_COMPOSE] THEN
                  PURE_REWRITE_TAC[hm] THEN
                  PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM ho_nodes_mem; GSYM ho_slots_mem]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
               REPEAT CONJ_TAC THEN
               TRY (MATCH_MP_TAC BYTES_LOADED_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
               TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
               TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
               FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `ho_probe_spec`)) (concl th))) THEN
               ASM_REWRITE_TAC[] THEN SIMP_TAC[]]
            ];
            (* Capacity checks: nnodes >= capnodes => -12; nargv + nargs > capargv => -13 *)
            ASM_CASES_TAC `val (capnodes:int64) <= val (nnodes:int64)` THENL [
              ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN ABBREV_TAC `pc_in = pc + 0x0257` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x14b)`
                (fun hm -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then hm else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
              RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (4--13) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
              ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `val (nnodes:int64) < val (capnodes:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
              SUBGOAL_THEN `val (word_add (nargv:int64) (word_zx (nargs:int32):int64)) = val nargv + val nargs` ASSUME_TAC THENL
              [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_ZX_32_64; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
               MP_TAC (ISPEC `nargs:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
              SUBGOAL_THEN `(word_add (nargv:int64) (word_zx (nargs:int32):int64) = capargv) <=> val nargv + val nargs = val capargv` ASSUME_TAC THENL
              [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              ASM_CASES_TAC `val (capargv:int64) < val (nargv:int64) + val (nargs:int32)` THENL [
                ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
                ABBREV_TAC `pc_in = pc + 0x0257` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x14b)`
                  (fun hm -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then hm else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
                RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (4--8) THEN
                RESOLVE_RIP_TAC[CMP64_CF_EQ; JA_SIMP; MULT_CLAUSES; WORD_VAL; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--17) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                (* Full insert path: capacity checks -> INIT_META -> stack setup -> COPY_LOOP -> FINALIZE *)
                ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `val (nargv:int64) + val (nargs:int32) <= val (capargv:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                ABBREV_TAC `m0 = ho_init_meta kind vl nsyms is_app_p ia_fn` THEN
                ABBREV_TAC `lbv0 = ho_init_lbv kind vl` THEN
                ABBREV_TAC `m1 = ho_copy_meta_rec (val (nargs:int32)) 0 args_fn nf nlbv nmv nmn nml
                                   (FST m0) (FST (SND m0)) (FST (SND (SND m0))) (SND (SND (SND m0))) lbv0` THEN
                (* Step A: capacity checks +0x14b -> +0x17b *)
                ENSURES_SEQUENCE_TAC `pc + 0x03d2`
                 `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                      read RSP s = word_sub stackpointer (word 72) /\
                      read RBX s = ho /\ read RBP s = eslot /\
                      read R8 s = mut_nodes /\ read R9 s = mut_argv /\
                      read R10 s = nnodes /\ read R11 s = nargv /\
                      read R13 s = slots /\ read R14 s = h /\ read R15 s = args_p /\
                      val eslot < val nslots /\
                      read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
                      read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      read (memory :> bytes64 (word_add ho (word 328))) s = is_app_p /\
                      read (memory :> bytes64 (word_add ho (word 336))) s = nsyms /\
                      (val vl < val nsyms /\ ~(is_app_p = word 0)
                       ==> read (memory :> bytes8 (word_add is_app_p vl)) s = ia_fn vl) /\
                      ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                      ho_argv_mem mut_argv (val nargv) argv_fn s /\
                      ho_slots_mem slots (val nslots) slots_fn s /\
                      (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  ABBREV_TAC `pc_in = pc + 0x0257` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x14b)`
                    (fun hm -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then hm else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--3) THEN
                  RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (4--8) THEN
                  RESOLVE_RIP_TAC[CMP64_CF_EQ; JA_SIMP; MULT_CLAUSES; WORD_VAL; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (EXPAND_TAC "pc_in" THEN WORD_PC_TAC THEN NO_TAC) THEN
                  SAFE_MONOTONE_MAYCHANGE_TAC;
                  (* Step B: INIT_META (+0x17b -> +0x1f0) *)
                  ENSURES_SEQUENCE_TAC `pc + 0x0447`
                   `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                        read RSP s = word_sub stackpointer (word 72) /\
                        read RBX s = ho /\ read RBP s = eslot /\
                        read RCX s = word_zx (FST m0) /\
                        read RSI s = word_zx (FST (SND m0)) /\
                        read RDI s = word_zx (FST (SND (SND m0))) /\
                        read R12 s = word_zx (SND (SND (SND m0))) /\
                        read R8 s = mut_nodes /\ read R9 s = mut_argv /\
                        read R10 s = nnodes /\ read R11 s = nargv /\
                        read R13 s = slots /\ read R14 s = h /\ read R15 s = args_p /\
                        val eslot < val nslots /\
                        read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = nargs /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                        ho_argv_mem mut_argv (val nargv) argv_fn s /\
                        ho_slots_mem slots (val nslots) slots_fn s /\
                        (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
                  CONJ_TAC THENL [
                    MP_TAC (SPECL [`pc:num`; `ho:int64`; `stackpointer:int64`; `kind:int32`; `vl:int64`;
                                   `nsyms:int64`; `is_app_p:int64`; `ia_fn:int64->byte`]
                                  TCALC_X86_HO_INTERN_INIT_META) THEN
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                      SUBGOAL_THEN `read memory s1 = read memory s0`
                        (fun hm -> ASSUME_TAC hm THEN
                          RULE_ASSUM_TAC (PURE_REWRITE_RULE[ho_argv_mem]) THEN
                          PURE_REWRITE_TAC[ho_nodes_mem; ho_argv_mem; ho_slots_mem; READ_COMPONENT_COMPOSE] THEN
                          PURE_REWRITE_TAC[hm] THEN
                          PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM ho_nodes_mem; GSYM ho_slots_mem]) THENL
                      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                       REPEAT CONJ_TAC THEN
                       TRY (MATCH_MP_TAC BYTES_LOADED_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                       TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                       ASM_REWRITE_TAC[]]
                    ];
                    (* Step C: stack sub $0x20 + lbv0 init (+0x1f0 -> +0x236) *)
                    ENSURES_SEQUENCE_TAC `pc + 0x048d`
                     `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                          read RSP s = word_sub stackpointer (word 104) /\
                          read RBX s = ho /\ read RBP s = eslot /\
                          read RCX s = word_zx nargs /\ read RDX s = word 0 /\
                          read R8 s = mut_nodes /\ read R9 s = mut_argv /\
                          read R10 s = nnodes /\ read R11 s = nargv /\
                          read R13 s = slots /\ read R14 s = h /\ read R15 s = args_p /\
                          val eslot < val nslots /\
                          read (memory :> bytes32 (word_sub stackpointer (word 104))) s = FST m0 /\
                          read (memory :> bytes32 (word_sub stackpointer (word 100))) s = FST (SND m0) /\
                          read (memory :> bytes32 (word_sub stackpointer (word 96))) s = FST (SND (SND m0)) /\
                          read (memory :> bytes32 (word_sub stackpointer (word 92))) s = SND (SND (SND m0)) /\
                          read (memory :> bytes32 (word_sub stackpointer (word 88))) s = lbv0 /\
                          read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                          ho_argv_mem mut_argv (val nargv) argv_fn s /\
                          ho_slots_mem slots (val nslots) slots_fn s /\
                          (!j:num. j < val nargs ==> read (memory :> bytes32 (word_add args_p (word (4 * j)))) s = args_fn j)` THEN
                    CONJ_TAC THENL [
                      (let LBV_INIT_FINISH =
                        ENSURES_FINAL_STATE_TAC THEN EXPAND_DROP_TAC "lbv0" THEN
                        ASM_REWRITE_TAC[ho_init_lbv; HO_SUBWORD_EQ_ZX; WORD_XOR_REFL; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (EXPAND_TAC "pc_in" THEN WORD_PC_TAC THEN NO_TAC) THEN
                        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                             TRY PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[HO_SUBWORD_EQ_ZX] THEN
                             (REFL_TAC ORELSE CONV_TAC WORD_REDUCE_CONV ORELSE CONV_TAC WORD_RULE) THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[ho_nodes_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
                             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_nodes_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `ho_nodes_mem`)) (concl th))) THEN
                             ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[ho_argv_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_argv_mem] o check (fun th -> can (find_term ((=) `ho_argv_mem`)) (concl th))) THEN
                             ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        TRY (REWRITE_TAC[ho_slots_mem] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
                             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_slots_mem] o check (fun th -> can (find_term ((=) `ho_slots_mem`)) (concl th))) THEN
                             ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                        SAFE_MONOTONE_MAYCHANGE_TAC in
                      let LBV_INIT_S0 =
                        ENSURES_INIT_TAC "s0" THEN
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 72)) (word 32) = word_sub stackpointer (word 104)` ASSUME_TAC THENL
                        [CONV_TAC WORD_RULE; ALL_TAC] THEN
                        ABBREV_TAC `pc_in = pc + 0x0257` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_in + 0x1f0)`
                          (fun hm -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then hm else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_in" THEN WORD_PC_TAC; ALL_TAC] in
                      ASM_CASES_TAC `kind:int32 = word 7` THENL [
                        ASM_CASES_TAC `65534 <= val (vl:int64)` THENL [
                          LBV_INIT_S0 THEN
                          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--11) THEN
                          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `65534 MOD 2 EXP 64 = 65534`] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (12--14) THEN LBV_INIT_FINISH;
                          LBV_INIT_S0 THEN
                          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--11) THEN
                          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `65534 MOD 2 EXP 64 = 65534`] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (12--16) THEN LBV_INIT_FINISH
                        ];
                        LBV_INIT_S0 THEN
                        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (1--8) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_HO_INTERN_EXEC (9--10) THEN LBV_INIT_FINISH
                      ]);
                      (* Step D: COPY_LOOP (+0x236 -> +0x291) then FINALIZE (+0x291 -> returnaddress) *)
                      ENSURES_SEQUENCE_TAC `pc + 0x04e8`
                       `\s. bytes_loaded s (word (pc + 0x0257)) tcalc_x86_ho_intern_mc /\
                            read RSP s = word_sub stackpointer (word 104) /\
                            read RBX s = ho /\ read RBP s = eslot /\
                            read RCX s = word_zx nargs /\
                            read R8 s = mut_nodes /\ read R10 s = nnodes /\
                            read R11 s = nargv /\ read R13 s = slots /\ read R14 s = h /\
                            val eslot < val nslots /\
                            read (memory :> bytes32 (word_sub stackpointer (word 104))) s = FST m1 /\
                            read (memory :> bytes32 (word_sub stackpointer (word 100))) s = FST (SND m1) /\
                            read (memory :> bytes32 (word_sub stackpointer (word 96))) s = FST (SND (SND m1)) /\
                            read (memory :> bytes32 (word_sub stackpointer (word 92))) s = FST (SND (SND (SND m1))) /\
                            read (memory :> bytes32 (word_sub stackpointer (word 88))) s = SND (SND (SND (SND m1))) /\
                            read (memory :> bytes32 (word_sub stackpointer (word 72))) s = kind /\
                            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = vl /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            ho_nodes_mem mut_nodes (val nnodes) nk nf nlbv nna naoff nmv nmn nml nv nh s /\
                            ho_slots_mem slots (val nslots) slots_fn s` THEN
                      CONJ_TAC THENL [
                        MP_TAC (SPECL [`val (nargs:int32)`; `pc:num`; `stackpointer:int64`; `mut_nodes:int64`; `mut_argv:int64`; `args_p:int64`;
                                       `val (nnodes:int64)`; `nargv:int64`; `capargv:int64`; `nargs:int32`; `0`;
                                       `args_fn:num->int32`; `argv_fn:num->int32`;
                                       `nk:int32->byte`; `nf:int32->byte`; `nlbv:int32->int16`;
                                       `nna:int32->int32`; `naoff:int32->int32`;
                                       `nmv:int32->int32`; `nmn:int32->int32`; `nml:int32->int32`;
                                       `nv:int32->int64`; `nh:int32->int64`;
                                       `FST (m0:int32#int32#int32#int32)`;
                                       `FST (SND (m0:int32#int32#int32#int32))`;
                                       `FST (SND (SND (m0:int32#int32#int32#int32)))`;
                                       `SND (SND (SND (m0:int32#int32#int32#int32)))`;
                                       `lbv0:int32`; `capnodes:int64`] TCALC_X86_HO_INTERN_COPY_LOOP) THEN
                        ANTS_TAC THENL [
                          ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
                          TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN NONOVERLAPPING_TAC;
                          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                        ] THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES];
                          REWRITE_TAC[SOME_FLAGS] THEN REWRITE_TAC (stack_frame_rews `104`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                          REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                          ASM_REWRITE_TAC[] THEN
                          (let lth = prove (`LENGTH tcalc_x86_ho_intern_mc = 839`,
                                            REWRITE_TAC[tcalc_x86_ho_intern_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
                           REPEAT CONJ_TAC THEN
                           TRY (W (fun (_, w) ->
                                  if can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) w
                                  then ALL_TAC else NO_TAC) THEN
                                REWRITE_TAC[bytes_loaded; lth] THEN
                                RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                                PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                                FIRST_ASSUM (MP_TAC o REWRITE_RULE[bytes_loaded; lth] o
                                  check (fun th -> can (find_term ((=) `tcalc_x86_ho_intern_mc`)) (concl th) &&
                                                   can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th))) THEN
                                SIMP_TAC[] THEN NO_TAC) THEN
                           TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                                PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                           TRY (REWRITE_TAC[ho_nodes_mem; LET_DEF; LET_END_DEF] THEN X_GEN_TAC `u:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
                                RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                                PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                                FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_nodes_mem; LET_DEF; LET_END_DEF] o check (fun th -> can (find_term ((=) `ho_nodes_mem`)) (concl th))) THEN
                                ASM_SIMP_TAC[] THEN NO_TAC) THEN
                           REWRITE_TAC[ho_slots_mem] THEN X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN
                           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN
                           PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ho_slots_mem] o check (fun th -> can (find_term ((=) `ho_slots_mem`)) (concl th))) THEN
                           ASM_SIMP_TAC[])
                        ];
                        (* FINALIZE *)
                        ASM_CASES_TAC `val (eslot:int64) < val (nslots:int64)` THENL [
                          ALL_TAC; ASM_REWRITE_TAC[ensures]
                        ] THEN
                        MP_TAC (SPECL [`pc:num`; `ho:int64`; `stackpointer:int64`; `returnaddress:int64`;
                                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                                       `mut_nodes:int64`; `mut_argv:int64`; `slots:int64`;
                                       `nnodes:int64`; `capnodes:int64`; `nargv:int64`; `capargv:int64`; `nslots:int64`;
                                       `eslot:int64`; `h:int64`; `kind:int32`; `vl:int64`; `nargs:int32`;
                                       `FST (m1:int32#int32#int32#int32#int32)`;
                                       `FST (SND (m1:int32#int32#int32#int32#int32))`;
                                       `FST (SND (SND (m1:int32#int32#int32#int32#int32)))`;
                                       `FST (SND (SND (SND (m1:int32#int32#int32#int32#int32))))`;
                                       `SND (SND (SND (SND (m1:int32#int32#int32#int32#int32))))`;
                                       `nk:int32->byte`; `nf:int32->byte`; `nlbv:int32->int16`;
                                       `nna:int32->int32`; `naoff:int32->int32`;
                                       `nmv:int32->int32`; `nmn:int32->int32`; `nml:int32->int32`;
                                       `nv:int32->int64`; `nh:int32->int64`; `slots_fn:int64->int32`]
                                      TCALC_X86_HO_INTERN_FINALIZE) THEN
                        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                          REWRITE_TAC[SOME_FLAGS] THEN REWRITE_TAC (stack_frame_rews `104`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                          REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                          ASM_REWRITE_TAC[]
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

let () = Printf.printf "[PROVED] ho_intern (Slice 9 [0x0257..0x059e), 839B)\n%!";;
