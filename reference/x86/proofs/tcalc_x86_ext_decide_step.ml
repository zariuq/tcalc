(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_decide_step_ext          *)
(* Target: build/tcalc_x86_ext.o, section .text slice [0x0a36 .. 0x0d3d)     *)
(* Verifies the full strict-vericore first-order step decision routine:      *)
(*   - AskAfterTells: activate_apart -> uses -> tells -> sep_ext -> guards   *)
(*   - AskBeforeTells: uses -> (ntold=0) sep_ext -> guards -> (restore) ->   *)
(*                     activate_apart -> tells -> sep_ext                    *)
(*   - Full rollback on retry/host codes (< -2, != -8) restoring trail,      *)
(*     fuel, and ntold; exact preservation of ntold on every exit path;      *)
(*     concrete linking theorems to Slices 5, 6, 8 + top-level soundness.    *)
(* ========================================================================= *)

let tcalc_x86_decide_step_ext_mc =
  assert_elf_slice "tcalc_x86_decide_step_ext_mc" tcalc_x86_core_object 0x0a36
[
  0x53;                                    (* a36 (+0x000): push   %rbx *)
  0x55;                                    (* a37 (+0x001): push   %rbp *)
  0x41; 0x54;                              (* a38 (+0x002): push   %r12 *)
  0x41; 0x55;                              (* a3a (+0x004): push   %r13 *)
  0x41; 0x56;                              (* a3c (+0x006): push   %r14 *)
  0x41; 0x57;                              (* a3e (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x38;                  (* a40 (+0x00a): sub    $0x38,%rsp *)
  0x48; 0x89; 0xfb;                        (* a44 (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0x74; 0x24; 0x10;            (* a47 (+0x011): mov    %rsi,0x10(%rsp) *)
  0x48; 0x89; 0xd5;                        (* a4c (+0x016): mov    %rdx,%rbp *)
  0x49; 0x89; 0xcc;                        (* a4f (+0x019): mov    %rcx,%r12 *)
  0x48; 0x8b; 0x43; 0x70;                  (* a52 (+0x01c): mov    0x70(%rbx),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x18;            (* a56 (+0x020): mov    %rax,0x18(%rsp) *)
  0x48; 0x8b; 0x83; 0x90; 0x00; 0x00; 0x00;(* a5b (+0x025): mov    0x90(%rbx),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x20;            (* a62 (+0x02c): mov    %rax,0x20(%rsp) *)
  0x48; 0x8b; 0x83; 0x88; 0x00; 0x00; 0x00;(* a67 (+0x031): mov    0x88(%rbx),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x28;            (* a6e (+0x038): mov    %rax,0x28(%rsp) *)
  0x83; 0x7d; 0x48; 0x00;                  (* a73 (+0x03d): cmpl   $0x0,0x48(%rbp) *)
  0x75; 0x24;                              (* a77 (+0x041): jne    a9d (+0x067) *)
  0x48; 0x8b; 0x4d; 0x40;                  (* a79 (+0x043): mov    0x40(%rbp),%rcx *)
  0x48; 0x85; 0xc9;                        (* a7d (+0x047): test   %rcx,%rcx *)
  0x74; 0x1b;                              (* a80 (+0x04a): je     a9d (+0x067) *)
  0x48; 0x89; 0xdf;                        (* a82 (+0x04c): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x74; 0x24; 0x10;            (* a85 (+0x04f): mov    0x10(%rsp),%rsi *)
  0x48; 0x8b; 0x55; 0x20;                  (* a8a (+0x054): mov    0x20(%rbp),%rdx *)
  0xe8; 0x25; 0xfa; 0xff; 0xff;            (* a8e (+0x058): call   4b8 (activate_apart) *)
  0x48; 0x83; 0xf8; 0x01;                  (* a93 (+0x05d): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xeb; 0x01; 0x00; 0x00;      (* a97 (+0x061): jne    c88 (+0x252) *)
  0x48; 0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00; (* a9d (+0x067): movq $0x0,(%rsp) *)
  0x48; 0x8b; 0x45; 0x28;                  (* aa5 (+0x06f): mov    0x28(%rbp),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x08;            (* aa9 (+0x073): mov    %rax,0x8(%rsp) *)
  0x48; 0x8b; 0x0c; 0x24;                  (* aae (+0x078): mov    (%rsp),%rcx *)
  0x48; 0x3b; 0x4c; 0x24; 0x08;            (* ab2 (+0x07c): cmp    0x8(%rsp),%rcx *)
  0x73; 0x2f;                              (* ab7 (+0x081): jae    ae8 (+0x0b2) *)
  0x48; 0x8b; 0x45; 0x00;                  (* ab9 (+0x083): mov    0x0(%rbp),%rax *)
  0x8b; 0x34; 0x88;                        (* abd (+0x087): mov    (%rax,%rcx,4),%esi *)
  0x48; 0x8b; 0x45; 0x08;                  (* ac0 (+0x08a): mov    0x8(%rbp),%rax *)
  0x8b; 0x14; 0x88;                        (* ac4 (+0x08e): mov    (%rax,%rcx,4),%edx *)
  0x48; 0x89; 0xdf;                        (* ac7 (+0x091): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x44; 0x24; 0x10;            (* aca (+0x094): mov    0x10(%rsp),%rax *)
  0x4c; 0x8b; 0x58; 0x10;                  (* acf (+0x099): mov    0x10(%rax),%r11 *)
  0xe8; 0x28; 0xf5; 0xff; 0xff;            (* ad3 (+0x09d): call   0 (.Lext_trampoline) *)
  0x48; 0x83; 0xf8; 0x01;                  (* ad8 (+0x0a2): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xa6; 0x01; 0x00; 0x00;      (* adc (+0x0a6): jne    c88 (+0x252) *)
  0x48; 0xff; 0x04; 0x24;                  (* ae2 (+0x0ac): incq   (%rsp) *)
  0xeb; 0xc6;                              (* ae6 (+0x0b0): jmp    aae (+0x078) *)
  0x83; 0x7d; 0x48; 0x00;                  (* ae8 (+0x0b2): cmpl   $0x0,0x48(%rbp) *)
  0x0f; 0x85; 0xac; 0x00; 0x00; 0x00;      (* aec (+0x0b6): jne    b9e (+0x168) *)
  0x48; 0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00; (* af2 (+0x0bc): movq $0x0,(%rsp) *)
  0x48; 0x8b; 0x45; 0x30;                  (* afa (+0x0c4): mov    0x30(%rbp),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x08;            (* afe (+0x0c8): mov    %rax,0x8(%rsp) *)
  0x48; 0x8b; 0x0c; 0x24;                  (* b03 (+0x0cd): mov    (%rsp),%rcx *)
  0x48; 0x3b; 0x4c; 0x24; 0x08;            (* b07 (+0x0d1): cmp    0x8(%rsp),%rcx *)
  0x73; 0x2c;                              (* b0c (+0x0d6): jae    b3a (+0x104) *)
  0x48; 0x8b; 0x45; 0x10;                  (* b0e (+0x0d8): mov    0x10(%rbp),%rax *)
  0x8b; 0x34; 0xc8;                        (* b12 (+0x0dc): mov    (%rax,%rcx,8),%esi *)
  0x8b; 0x54; 0xc8; 0x04;                  (* b15 (+0x0df): mov    0x4(%rax,%rcx,8),%edx *)
  0x48; 0x89; 0xdf;                        (* b19 (+0x0e3): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x44; 0x24; 0x10;            (* b1c (+0x0e6): mov    0x10(%rsp),%rax *)
  0x4c; 0x8b; 0x58; 0x10;                  (* b21 (+0x0eb): mov    0x10(%rax),%r11 *)
  0xe8; 0xd6; 0xf4; 0xff; 0xff;            (* b25 (+0x0ef): call   0 (.Lext_trampoline) *)
  0x48; 0x83; 0xf8; 0x01;                  (* b2a (+0x0f4): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x54; 0x01; 0x00; 0x00;      (* b2e (+0x0f8): jne    c88 (+0x252) *)
  0x48; 0xff; 0x04; 0x24;                  (* b34 (+0x0fe): incq   (%rsp) *)
  0xeb; 0xc9;                              (* b38 (+0x102): jmp    b03 (+0x0cd) *)
  0x48; 0x89; 0xdf;                        (* b3a (+0x104): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x74; 0x24; 0x10;            (* b3d (+0x107): mov    0x10(%rsp),%rsi *)
  0xe8; 0x60; 0xf8; 0xff; 0xff;            (* b42 (+0x10c): call   3a7 (separated_ext) *)
  0x48; 0x83; 0xf8; 0x01;                  (* b47 (+0x111): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x37; 0x01; 0x00; 0x00;      (* b4b (+0x115): jne    c88 (+0x252) *)
  0x48; 0x8b; 0x4d; 0x38;                  (* b51 (+0x11b): mov    0x38(%rbp),%rcx *)
  0x48; 0x85; 0xc9;                        (* b55 (+0x11f): test   %rcx,%rcx *)
  0x0f; 0x84; 0x37; 0x01; 0x00; 0x00;      (* b58 (+0x122): je     c95 (+0x25f) *)
  0x48; 0x89; 0xdf;                        (* b5e (+0x128): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x74; 0x24; 0x10;            (* b61 (+0x12b): mov    0x10(%rsp),%rsi *)
  0x48; 0x8b; 0x55; 0x18;                  (* b66 (+0x130): mov    0x18(%rbp),%rdx *)
  0x4d; 0x89; 0xe0;                        (* b6a (+0x134): mov    %r12,%r8 *)
  0xe8; 0x24; 0xfd; 0xff; 0xff;            (* b6d (+0x137): call   896 (decide_guards_ext) *)
  0x48; 0x83; 0xf8; 0x01;                  (* b72 (+0x13c): cmp    $0x1,%rax *)
  0x0f; 0x84; 0x19; 0x01; 0x00; 0x00;      (* b76 (+0x140): je     c95 (+0x25f) *)
  0x48; 0x85; 0xc0;                        (* b7c (+0x146): test   %rax,%rax *)
  0x0f; 0x84; 0x36; 0x01; 0x00; 0x00;      (* b7f (+0x149): je     cbb (+0x285) *)
  0x48; 0x83; 0xf8; 0xff;                  (* b85 (+0x14f): cmp    $-1,%rax *)
  0x0f; 0x84; 0x41; 0x01; 0x00; 0x00;      (* b89 (+0x153): je     cd0 (+0x29a) *)
  0x48; 0x83; 0xf8; 0xfe;                  (* b8f (+0x159): cmp    $-2,%rax *)
  0x0f; 0x84; 0x4c; 0x01; 0x00; 0x00;      (* b93 (+0x15d): je     ce5 (+0x2af) *)
  0xe9; 0x5c; 0x01; 0x00; 0x00;            (* b99 (+0x163): jmp    cfa (+0x2c4) *)
  0x48; 0xc7; 0x83; 0x88; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; (* b9e (+0x168): movq $0x0,0x88(%rbx) *)
  0x48; 0x89; 0xdf;                        (* ba9 (+0x173): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x74; 0x24; 0x10;            (* bac (+0x176): mov    0x10(%rsp),%rsi *)
  0xe8; 0xf1; 0xf7; 0xff; 0xff;            (* bb1 (+0x17b): call   3a7 (separated_ext) *)
  0x48; 0x83; 0xf8; 0x01;                  (* bb6 (+0x180): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xc8; 0x00; 0x00; 0x00;      (* bba (+0x184): jne    c88 (+0x252) *)
  0x48; 0x8b; 0x4d; 0x38;                  (* bc0 (+0x18a): mov    0x38(%rbp),%rcx *)
  0x48; 0x85; 0xc9;                        (* bc4 (+0x18e): test   %rcx,%rcx *)
  0x74; 0x3c;                              (* bc7 (+0x191): je     c05 (+0x1cf) *)
  0x48; 0x89; 0xdf;                        (* bc9 (+0x193): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x74; 0x24; 0x10;            (* bcc (+0x196): mov    0x10(%rsp),%rsi *)
  0x48; 0x8b; 0x55; 0x18;                  (* bd1 (+0x19b): mov    0x18(%rbp),%rdx *)
  0x4d; 0x89; 0xe0;                        (* bd5 (+0x19f): mov    %r12,%r8 *)
  0xe8; 0xb9; 0xfc; 0xff; 0xff;            (* bd8 (+0x1a2): call   896 (decide_guards_ext) *)
  0x48; 0x83; 0xf8; 0x01;                  (* bdd (+0x1a7): cmp    $0x1,%rax *)
  0x74; 0x22;                              (* be1 (+0x1ab): je     c05 (+0x1cf) *)
  0x48; 0x85; 0xc0;                        (* be3 (+0x1ad): test   %rax,%rax *)
  0x0f; 0x84; 0xcf; 0x00; 0x00; 0x00;      (* be6 (+0x1b0): je     cbb (+0x285) *)
  0x48; 0x83; 0xf8; 0xff;                  (* bec (+0x1b6): cmp    $-1,%rax *)
  0x0f; 0x84; 0xda; 0x00; 0x00; 0x00;      (* bf0 (+0x1ba): je     cd0 (+0x29a) *)
  0x48; 0x83; 0xf8; 0xfe;                  (* bf6 (+0x1c0): cmp    $-2,%rax *)
  0x0f; 0x84; 0xe5; 0x00; 0x00; 0x00;      (* bfa (+0x1c4): je     ce5 (+0x2af) *)
  0xe9; 0xf5; 0x00; 0x00; 0x00;            (* c00 (+0x1ca): jmp    cfa (+0x2c4) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;            (* c05 (+0x1cf): mov    0x28(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00;(* c0a (+0x1d4): mov    %rax,0x88(%rbx) *)
  0x48; 0x8b; 0x4d; 0x40;                  (* c11 (+0x1db): mov    0x40(%rbp),%rcx *)
  0x48; 0x85; 0xc9;                        (* c15 (+0x1df): test   %rcx,%rcx *)
  0x74; 0x17;                              (* c18 (+0x1e2): je     c31 (+0x1fb) *)
  0x48; 0x89; 0xdf;                        (* c1a (+0x1e4): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x74; 0x24; 0x10;            (* c1d (+0x1e7): mov    0x10(%rsp),%rsi *)
  0x48; 0x8b; 0x55; 0x20;                  (* c22 (+0x1ec): mov    0x20(%rbp),%rdx *)
  0xe8; 0x8d; 0xf8; 0xff; 0xff;            (* c26 (+0x1f0): call   4b8 (activate_apart) *)
  0x48; 0x83; 0xf8; 0x01;                  (* c2b (+0x1f5): cmp    $0x1,%rax *)
  0x75; 0x57;                              (* c2f (+0x1f9): jne    c88 (+0x252) *)
  0x48; 0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00; (* c31 (+0x1fb): movq $0x0,(%rsp) *)
  0x48; 0x8b; 0x45; 0x30;                  (* c39 (+0x203): mov    0x30(%rbp),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x08;            (* c3d (+0x207): mov    %rax,0x8(%rsp) *)
  0x48; 0x8b; 0x0c; 0x24;                  (* c42 (+0x20c): mov    (%rsp),%rcx *)
  0x48; 0x3b; 0x4c; 0x24; 0x08;            (* c46 (+0x210): cmp    0x8(%rsp),%rcx *)
  0x73; 0x28;                              (* c4b (+0x215): jae    c75 (+0x23f) *)
  0x48; 0x8b; 0x45; 0x10;                  (* c4d (+0x217): mov    0x10(%rbp),%rax *)
  0x8b; 0x34; 0xc8;                        (* c51 (+0x21b): mov    (%rax,%rcx,8),%esi *)
  0x8b; 0x54; 0xc8; 0x04;                  (* c54 (+0x21e): mov    0x4(%rax,%rcx,8),%edx *)
  0x48; 0x89; 0xdf;                        (* c58 (+0x222): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x44; 0x24; 0x10;            (* c5b (+0x225): mov    0x10(%rsp),%rax *)
  0x4c; 0x8b; 0x58; 0x10;                  (* c60 (+0x22a): mov    0x10(%rax),%r11 *)
  0xe8; 0x97; 0xf3; 0xff; 0xff;            (* c64 (+0x22e): call   0 (.Lext_trampoline) *)
  0x48; 0x83; 0xf8; 0x01;                  (* c69 (+0x233): cmp    $0x1,%rax *)
  0x75; 0x19;                              (* c6d (+0x237): jne    c88 (+0x252) *)
  0x48; 0xff; 0x04; 0x24;                  (* c6f (+0x239): incq   (%rsp) *)
  0xeb; 0xcd;                              (* c73 (+0x23d): jmp    c42 (+0x20c) *)
  0x48; 0x89; 0xdf;                        (* c75 (+0x23f): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x74; 0x24; 0x10;            (* c78 (+0x242): mov    0x10(%rsp),%rsi *)
  0xe8; 0x25; 0xf7; 0xff; 0xff;            (* c7d (+0x247): call   3a7 (separated_ext) *)
  0x48; 0x83; 0xf8; 0x01;                  (* c82 (+0x24c): cmp    $0x1,%rax *)
  0x74; 0x0d;                              (* c86 (+0x250): je     c95 (+0x25f) *)
  0x48; 0x85; 0xc0;                        (* c88 (+0x252): test   %rax,%rax *)
  0x74; 0x1e;                              (* c8b (+0x255): je     cab (+0x275) *)
  0x48; 0x83; 0xf8; 0xfe;                  (* c8d (+0x257): cmp    $-2,%rax *)
  0x74; 0x52;                              (* c91 (+0x25b): je     ce5 (+0x2af) *)
  0xeb; 0x65;                              (* c93 (+0x25d): jmp    cfa (+0x2c4) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;            (* c95 (+0x25f): mov    0x28(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00;(* c9a (+0x264): mov    %rax,0x88(%rbx) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;            (* ca1 (+0x26b): mov    $0x1,%eax *)
  0xe9; 0x83; 0x00; 0x00; 0x00;            (* ca6 (+0x270): jmp    d2e (+0x2f8) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;            (* cab (+0x275): mov    0x28(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00;(* cb0 (+0x27a): mov    %rax,0x88(%rbx) *)
  0x31; 0xc0;                              (* cb7 (+0x281): xor    %eax,%eax *)
  0xeb; 0x73;                              (* cb9 (+0x283): jmp    d2e (+0x2f8) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;            (* cbb (+0x285): mov    0x28(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00;(* cc0 (+0x28a): mov    %rax,0x88(%rbx) *)
  0x48; 0xc7; 0xc0; 0xf8; 0xff; 0xff; 0xff;(* cc7 (+0x291): mov    $-8,%rax *)
  0xeb; 0x5e;                              (* cce (+0x298): jmp    d2e (+0x2f8) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;            (* cd0 (+0x29a): mov    0x28(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00;(* cd5 (+0x29f): mov    %rax,0x88(%rbx) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;(* cdc (+0x2a6): mov    $-1,%rax *)
  0xeb; 0x49;                              (* ce3 (+0x2ad): jmp    d2e (+0x2f8) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;            (* ce5 (+0x2af): mov    0x28(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00;(* cea (+0x2b4): mov    %rax,0x88(%rbx) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff;(* cf1 (+0x2bb): mov    $-2,%rax *)
  0xeb; 0x34;                              (* cf8 (+0x2c2): jmp    d2e (+0x2f8) *)
  0x49; 0x89; 0xc6;                        (* cfa (+0x2c4): mov    %rax,%r14 *)
  0x48; 0x89; 0xdf;                        (* cfd (+0x2c7): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x74; 0x24; 0x18;            (* d00 (+0x2ca): mov    0x18(%rsp),%rsi *)
  0x48; 0x8b; 0x44; 0x24; 0x10;            (* d05 (+0x2cf): mov    0x10(%rsp),%rax *)
  0x4c; 0x8b; 0x58; 0x38;                  (* d0a (+0x2d4): mov    0x38(%rax),%r11 *)
  0xe8; 0xed; 0xf2; 0xff; 0xff;            (* d0e (+0x2d8): call   0 (.Lext_trampoline) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;            (* d13 (+0x2dd): mov    0x20(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x90; 0x00; 0x00; 0x00;(* d18 (+0x2e2): mov    %rax,0x90(%rbx) *)
  0x48; 0x8b; 0x44; 0x24; 0x28;            (* d1f (+0x2e9): mov    0x28(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00;(* d24 (+0x2ee): mov    %rax,0x88(%rbx) *)
  0x4c; 0x89; 0xf0;                        (* d2b (+0x2f5): mov    %r14,%rax *)
  0x48; 0x83; 0xc4; 0x38;                  (* d2e (+0x2f8): add    $0x38,%rsp *)
  0x41; 0x5f;                              (* d32 (+0x2fc): pop    %r15 *)
  0x41; 0x5e;                              (* d34 (+0x2fe): pop    %r14 *)
  0x41; 0x5d;                              (* d36 (+0x300): pop    %r13 *)
  0x41; 0x5c;                              (* d38 (+0x302): pop    %r12 *)
  0x5d;                                    (* d3a (+0x304): pop    %rbp *)
  0x5b;                                    (* d3b (+0x305): pop    %rbx *)
  0xc3                                     (* d3c (+0x306): ret *)
];;

let TCALC_X86_DECIDE_STEP_EXT_EXEC = X86_MK_EXEC_RULE tcalc_x86_decide_step_ext_mc;;
let BYTES_LOADED_EXT_DECIDE_STEP =
  prove_ext_slice_loaded 0x0a36 tcalc_x86_decide_step_ext_mc;;

(* ========================================================================= *)
(* Compositional frames and callee contracts for tcalc_x86_decide_step_ext   *)
(* ========================================================================= *)

let ext_ds_watch_frame = new_definition
 `ext_ds_watch_frame (ext:int64) (ds:int64) (ws:int64) (watched:int64) (watched_env:int64) (wtrail:int64)
                     (capds:int64) (capbind:num) (capenv:num) (capws:int64) (capwtrail:int64) =
    MAYCHANGE [memory :> bytes (word_add ext (word 104), 8);
               memory :> bytes (word_add ext (word 120), 16);
               memory :> bytes (word_add ext (word 144), 8);
               memory :> bytes (ds, 16 * val capds);
               memory :> bytes (ws, 8 * val capws);
               memory :> bytes (watched, 4 * capbind);
               memory :> bytes (watched_env, 4 * capenv);
               memory :> bytes (wtrail, 8 * val capwtrail)]`;;

let dse_write_frame = new_definition
 `dse_write_frame (stackpointer:int64) (out_fail:int64)
                  (vm:int64) (ext:int64)
                  (bind_p:int64) (env_p:int64) (trail:int64) (seen_buf:int64) (work:int64) (pairs:int64)
                  (ds:int64) (ws:int64) (watched:int64) (watched_env:int64) (wtrail:int64)
                  (capbind:num) (capenv:num) (captrail:int64) (nnodes:num) (capwork:int64) (mask:int64)
                  (capds:int64) (capws:int64) (capwtrail:int64) =
    MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
    MAYCHANGE SOME_FLAGS ,,
    MAYCHANGE [memory :> bytes (word_sub stackpointer (word 688), 688);
               memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
    ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                      capbind capenv captrail nnodes capwork mask ,,
    ext_ds_watch_frame ext ds ws watched watched_env wtrail capds capbind capenv capws capwtrail ,,
    MAYCHANGE [events]`;;

let ext_unify_contract = new_definition
 `ext_unify_contract (fn_unify:int64) (vm:int64) (unify_f:A->int32->int32->int64#A)
                     (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A a:int32 b:int32 sp:int64 ret:int64.
      ensures x86
        (\s. read RIP s = fn_unify /\
             read RSP s = sp /\
             read (memory :> bytes64 sp) s = ret /\
             read RDI s = vm /\ read ESI s = a /\ read EDX s = b /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add sp (word 8) /\
             read RAX s = FST (unify_f st a b) /\
             vm_mem (SND (unify_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp (word 256), 256)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ext_undo_contract = new_definition
 `ext_undo_contract (fn_undo:int64) (vm:int64) (undo_f:A->int64->A)
                    (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A mark:int64 sp:int64 ret:int64.
      ensures x86
        (\s. read RIP s = fn_undo /\
             read RSP s = sp /\
             read (memory :> bytes64 sp) s = ret /\
             read RDI s = vm /\ read RSI s = mark /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add sp (word 8) /\
             vm_mem (undo_f st mark) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp (word 64), 64)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ext_activate_apart_contract = new_definition
 `ext_activate_apart_contract (pc:num) (vm:int64) (ext:int64) (apart:int64) (napart:int64)
                              (apart_f:A->int64#A)
                              (vm_mem:A->x86state->bool) (mut_frame:x86state->x86state->bool) <=>
    !st:A sp:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ~(napart = word 0)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x4b8) /\
                 read RSP s = sp /\
                 read (memory :> bytes64 sp) s = ret /\
                 read RDI s = vm /\ read RSI s = ext /\ read RDX s = apart /\ read RCX s = napart /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem st s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add sp (word 8) /\
                 read RAX s = FST (apart_f st) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem (SND (apart_f st)) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub sp (word 184), 184)] ,,
             mut_frame ,,
             MAYCHANGE [events])`;;

let ext_separated_ext_contract = new_definition
 `ext_separated_ext_contract (pc:num) (vm:int64) (ext:int64)
                             (sep_f:A->int64#A)
                             (vm_mem:A->x86state->bool) (mut_frame:x86state->x86state->bool) <=>
    !st:A sp:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
             read RIP s = word (pc + 0x3a7) /\
             read RSP s = sp /\
             read (memory :> bytes64 sp) s = ret /\
             read RDI s = vm /\ read RSI s = ext /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem st s)
        (\s. read RIP s = ret /\
             read RSP s = word_add sp (word 8) /\
             read RAX s = FST (sep_f st) /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             vm_mem (SND (sep_f st)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp (word 216), 216)] ,,
         mut_frame ,,
         MAYCHANGE [events])`;;

let ext_decide_guards_ext_contract = new_definition
 `ext_decide_guards_ext_contract (pc:num) (vm:int64) (ext:int64) (guards:int64) (nguards:int64) (out_fail:int64)
                                 (guards_f:A->int64#bool#num#A)
                                 (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A out_fail0:int64 sp:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ~(nguards = word 0)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x896) /\
                 read RSP s = sp /\
                 read (memory :> bytes64 sp) s = ret /\
                 read RDI s = vm /\ read RSI s = ext /\ read RDX s = guards /\
                 read RCX s = nguards /\ read R8 s = out_fail /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                 vm_mem st s)
            (\s. let res = guards_f st in
                 read RIP s = ret /\
                 read RSP s = word_add sp (word 8) /\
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
             MAYCHANGE [memory :> bytes (word_sub sp (word 576), 576);
                        memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
             ws_frame ,,
             MAYCHANGE [events])`;;

(* Concrete linking theorem: TCALC_X86_DECIDE_GUARDS_EXT_CORRECT directly meets
   ext_decide_guards_ext_contract. *)
let TCALC_X86_DECIDE_GUARDS_EXT_MEETS_CONTRACT = prove
 (`!pc vm ext guards nguards nodes out_fail
    bind_p env_p trail seen_buf work pairs
    nnodes capbind capenv captrail capwork mask
    fn_same fn_poss fn_arith
    vm_mem same_f poss_f arith_f scan_f
    flags_fn g_kind g_a g_b sp_lo.
     ext_same_contract fn_same vm same_f vm_mem
       (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
     ext_possible_contract fn_poss vm poss_f vm_mem
       (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
     ext_eval_arith_contract fn_arith vm arith_f vm_mem /\
     ext_guard_scan_ext_contract pc vm ext guards nguards scan_f vm_mem
       (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
     (!st0:A s. vm_mem st0 s
        ==> ext_decide_guards_ro_mem vm ext guards nguards nodes nnodes fn_same fn_poss fn_arith flags_fn g_kind g_a g_b s) /\
     (!st0:A s s'.
        vm_mem st0 s /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp_lo (word 576), 576);
                    memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
         MAYCHANGE [events]) s s'
        ==> vm_mem st0 s') /\
     (!j:num. j < val nguards /\ g_kind j = word 0 ==> val (g_a j) < nnodes /\ val (g_b j) < nnodes) /\
     40 * nnodes <= 2 EXP 64 /\ 40 * val nguards <= 2 EXP 64 /\
     dgx_nonoverlap pc vm ext guards nguards nodes out_fail
                    bind_p env_p trail seen_buf work pairs
                    nnodes capbind capenv captrail capwork mask sp_lo
     ==> !st:A out_fail0:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
           ensures x86
             (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RIP s = word (pc + 0x896) /\
                  read RSP s = sp_lo /\
                  read (memory :> bytes64 sp_lo) s = ret /\
                  read RDI s = vm /\ read RSI s = ext /\ read RDX s = guards /\
                  read RCX s = nguards /\ read R8 s = out_fail /\
                  read RBX s = rbx0 /\ read RBP s = rbp0 /\
                  read R12 s = r12_0 /\ read R13 s = r13_0 /\
                  read R14 s = r14_0 /\ read R15 s = r15_0 /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  vm_mem st s)
             (\s. let res = decide_guards_ext_spec flags_fn same_f poss_f arith_f scan_f
                              g_kind g_a g_b nguards st in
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
              MAYCHANGE [memory :> bytes (word_sub sp_lo (word 576), 576);
                         memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
              ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                                capbind capenv captrail nnodes capwork mask ,,
              MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL
    [`pc:num`; `vm:int64`; `ext:int64`; `guards:int64`; `nguards:int64`; `nodes:int64`;
     `out_fail:int64`; `out_fail0:int64`;
     `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
     `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
     `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
     `vm_mem:A->x86state->bool`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
     `arith_f:A->int32->int64#int64`; `scan_f:A->num->int64#A`;
     `flags_fn:int32->byte`; `g_kind:num->int32`; `g_a:num->int32`; `g_b:num->int32`; `st:A`;
     `sp_lo:int64`; `ret:int64`;
     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
    TCALC_X86_DECIDE_GUARDS_EXT_CORRECT) THEN
  ASM_REWRITE_TAC[dgx_write_frame] THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
  REPEAT CONJ_TAC THENL [
    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MATCH_ACCEPT_TAC SUBSUMED_REFL;
    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
  ]);;

(* ========================================================================= *)
(* Read-only step descriptor memory & pure mathematical specification        *)
(* ========================================================================= *)

let ext_decide_step_ro_mem = new_definition
 `ext_decide_step_ro_mem (ext:int64) (step:int64)
                         (pat:int64) (lab:int64) (tells:int64) (guards:int64) (apart:int64)
                         (nuse:int64) (ntells:int64) (nguards:int64) (napart:int64) (ask_cut:int32)
                         (fn_unify:int64) (fn_undo:int64)
                         (pat_fn:num->int32) (lab_fn:num->int32)
                         (tell_l:num->int32) (tell_r:num->int32) (s:x86state) <=>
    read (memory :> bytes64 (word_add ext (word 16))) s = fn_unify /\
    read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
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

let dse_nonoverlap = new_definition
 `dse_nonoverlap (pc:num) (vm:int64) (ext:int64) (step:int64)
                 (pat:int64) (lab:int64) (tells:int64) (out_fail:int64)
                 (bind_p:int64) (env_p:int64) (trail:int64) (seen_buf:int64) (work:int64) (pairs:int64)
                 (ds:int64) (ws:int64) (watched:int64) (watched_env:int64) (wtrail:int64)
                 (nuse:int64) (ntells:int64)
                 (nnodes:num) (capbind:num) (capenv:num) (captrail:int64) (capwork:int64) (mask:int64)
                 (capds:int64) (capws:int64) (capwtrail:int64) (stackpointer:int64) <=>
    let code_r = (word pc:int64, 3389) in
    let sp_all = (word_sub stackpointer (word 688), 696) in
    let vm_r = (vm, 232) in
    let ext_r = (ext, 176) in
    let step_r = (step, 80) in
    let pat_r = (pat, 4 * val nuse) in
    let lab_r = (lab, 4 * val nuse) in
    let tells_r = (tells, 8 * val ntells) in
    let bind_r = (bind_p, 4 * capbind) in
    let env_r = (env_p, 4 * capenv) in
    let trail_r = (trail, 8 * val captrail) in
    let seen_r = (seen_buf, 4 * nnodes) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let ds_r = (ds, 16 * val capds) in
    let ws_r = (ws, 8 * val capws) in
    let watched_r = (watched, 4 * capbind) in
    let watched_env_r = (watched_env, 4 * capenv) in
    let wtrail_r = (wtrail, 8 * val capwtrail) in
    nonoverlapping code_r sp_all /\
    nonoverlapping code_r vm_r /\
    nonoverlapping code_r ext_r /\
    nonoverlapping code_r bind_r /\
    nonoverlapping code_r env_r /\
    nonoverlapping code_r trail_r /\
    nonoverlapping code_r seen_r /\
    nonoverlapping code_r work_r /\
    nonoverlapping code_r pairs_r /\
    nonoverlapping code_r ds_r /\
    nonoverlapping code_r ws_r /\
    nonoverlapping code_r watched_r /\
    nonoverlapping code_r watched_env_r /\
    nonoverlapping code_r wtrail_r /\
    nonoverlapping sp_all vm_r /\
    nonoverlapping sp_all ext_r /\
    nonoverlapping sp_all step_r /\
    nonoverlapping sp_all pat_r /\
    nonoverlapping sp_all lab_r /\
    nonoverlapping sp_all tells_r /\
    nonoverlapping sp_all bind_r /\
    nonoverlapping sp_all env_r /\
    nonoverlapping sp_all trail_r /\
    nonoverlapping sp_all seen_r /\
    nonoverlapping sp_all work_r /\
    nonoverlapping sp_all pairs_r /\
    nonoverlapping sp_all ds_r /\
    nonoverlapping sp_all ws_r /\
    nonoverlapping sp_all watched_r /\
    nonoverlapping sp_all watched_env_r /\
    nonoverlapping sp_all wtrail_r /\
    nonoverlapping vm_r ext_r /\
    nonoverlapping vm_r step_r /\
    nonoverlapping vm_r pat_r /\
    nonoverlapping vm_r lab_r /\
    nonoverlapping vm_r tells_r /\
    nonoverlapping ext_r step_r /\
    nonoverlapping ext_r pat_r /\
    nonoverlapping ext_r lab_r /\
    nonoverlapping ext_r tells_r /\
    nonoverlapping ext_r bind_r /\
    nonoverlapping ext_r env_r /\
    nonoverlapping ext_r trail_r /\
    nonoverlapping ext_r seen_r /\
    nonoverlapping ext_r work_r /\
    nonoverlapping ext_r pairs_r /\
    nonoverlapping ext_r ds_r /\
    nonoverlapping ext_r ws_r /\
    nonoverlapping ext_r watched_r /\
    nonoverlapping ext_r watched_env_r /\
    nonoverlapping ext_r wtrail_r /\
    nonoverlapping step_r bind_r /\
    nonoverlapping step_r env_r /\
    nonoverlapping step_r trail_r /\
    nonoverlapping step_r seen_r /\
    nonoverlapping step_r work_r /\
    nonoverlapping step_r pairs_r /\
    nonoverlapping step_r ds_r /\
    nonoverlapping step_r ws_r /\
    nonoverlapping step_r watched_r /\
    nonoverlapping step_r watched_env_r /\
    nonoverlapping step_r wtrail_r /\
    nonoverlapping pat_r bind_r /\
    nonoverlapping pat_r env_r /\
    nonoverlapping pat_r trail_r /\
    nonoverlapping pat_r seen_r /\
    nonoverlapping pat_r work_r /\
    nonoverlapping pat_r pairs_r /\
    nonoverlapping pat_r ds_r /\
    nonoverlapping pat_r ws_r /\
    nonoverlapping pat_r watched_r /\
    nonoverlapping pat_r watched_env_r /\
    nonoverlapping pat_r wtrail_r /\
    nonoverlapping lab_r bind_r /\
    nonoverlapping lab_r env_r /\
    nonoverlapping lab_r trail_r /\
    nonoverlapping lab_r seen_r /\
    nonoverlapping lab_r work_r /\
    nonoverlapping lab_r pairs_r /\
    nonoverlapping lab_r ds_r /\
    nonoverlapping lab_r ws_r /\
    nonoverlapping lab_r watched_r /\
    nonoverlapping lab_r watched_env_r /\
    nonoverlapping lab_r wtrail_r /\
    nonoverlapping tells_r bind_r /\
    nonoverlapping tells_r env_r /\
    nonoverlapping tells_r trail_r /\
    nonoverlapping tells_r seen_r /\
    nonoverlapping tells_r work_r /\
    nonoverlapping tells_r pairs_r /\
    nonoverlapping tells_r ds_r /\
    nonoverlapping tells_r ws_r /\
    nonoverlapping tells_r watched_r /\
    nonoverlapping tells_r watched_env_r /\
    nonoverlapping tells_r wtrail_r /\
    (~(out_fail = word 0)
     ==> nonoverlapping (out_fail, 8) code_r /\
         nonoverlapping (out_fail, 8) sp_all /\
         nonoverlapping (out_fail, 8) vm_r /\
         nonoverlapping (out_fail, 8) ext_r /\
         nonoverlapping (out_fail, 8) step_r /\
         nonoverlapping (out_fail, 8) pat_r /\
         nonoverlapping (out_fail, 8) lab_r /\
         nonoverlapping (out_fail, 8) tells_r /\
         nonoverlapping (out_fail, 8) bind_r /\
         nonoverlapping (out_fail, 8) env_r /\
         nonoverlapping (out_fail, 8) trail_r /\
         nonoverlapping (out_fail, 8) seen_r /\
         nonoverlapping (out_fail, 8) work_r /\
         nonoverlapping (out_fail, 8) pairs_r /\
         nonoverlapping (out_fail, 8) ds_r /\
         nonoverlapping (out_fail, 8) ws_r /\
         nonoverlapping (out_fail, 8) watched_r /\
         nonoverlapping (out_fail, 8) watched_env_r /\
         nonoverlapping (out_fail, 8) wtrail_r)`;;

let DSE_NONOVERLAP_SLICE =
  prove_ext_slice_nonoverlap 0x0a36 tcalc_x86_decide_step_ext_mc;;

let DSE_SP_SUB_NONOVERLAP = prove_sp_subframe_nonoverlap 688 104;;
let UNPACK_DSE_NONOVERLAP_TAC : tactic =
  UNPACK_EXT_NONOVERLAP_TAC dse_nonoverlap DSE_NONOVERLAP_SLICE DSE_SP_SUB_NONOVERLAP `pc + 0xa36`;;

let EXT_DSE_RO_PRESERVED = prove
 (`!pc vm ext step pat lab tells guards apart out_fail
    bind_p env_p trail seen_buf work pairs ds ws watched watched_env wtrail
    nuse ntells nguards napart ask_cut fn_unify fn_undo
    pat_fn lab_fn tell_l tell_r
    nnodes capbind capenv captrail capwork mask capds capws capwtrail stackpointer s s'.
     dse_nonoverlap pc vm ext step pat lab tells out_fail
                    bind_p env_p trail seen_buf work pairs ds ws watched watched_env wtrail
                    nuse ntells nnodes capbind capenv captrail capwork mask capds capws capwtrail stackpointer /\
     ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                            fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
     dse_write_frame stackpointer out_fail vm ext bind_p env_p trail seen_buf work pairs
                     ds ws watched watched_env wtrail
                     capbind capenv captrail nnodes capwork mask capds capws capwtrail s s'
     ==> ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                fn_unify fn_undo pat_fn lab_fn tell_l tell_r s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[dse_nonoverlap; ext_decide_step_ro_mem; dse_write_frame;
              ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; EXT_MAYCHANGE_PAIR_BYTES_0; EXT_MAYCHANGE_BYTES_0]) THEN
    REPEAT CONJ_TAC THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
         TRY (SUBGOAL_THEN `4 * i + 4 <= 4 * val (nuse:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) THEN
         TRY (SUBGOAL_THEN `8 * i + 8 <= 8 * val (ntells:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) THEN
         CONJ_TAC) THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `nonoverlapping (out_fail:int64, 8) (ext, 176) /\
                  nonoverlapping (out_fail, 8) (step, 80) /\
                  nonoverlapping (out_fail, 8) (pat, 4 * val (nuse:int64)) /\
                  nonoverlapping (out_fail, 8) (lab, 4 * val (nuse:int64)) /\
                  nonoverlapping (out_fail, 8) (tells, 8 * val (ntells:int64))`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(out_fail:int64 = word 0)`]) THEN
    REPEAT CONJ_TAC THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
         TRY (SUBGOAL_THEN `4 * i + 4 <= 4 * val (nuse:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) THEN
         TRY (SUBGOAL_THEN `8 * i + 8 <= 8 * val (ntells:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) THEN
         CONJ_TAC) THEN
    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
  ]);;

(* Pure recursive specification of sequential pair unification. *)
let dse_unify_seq = new_recursive_definition num_RECURSION
 `(dse_unify_seq 0 (unify_f:A->int32->int32->int64#A) (a_fn:num->int32) (b_fn:num->int32) (i:num) (st:A) =
     (word 1:int64, st)) /\
  (dse_unify_seq (SUC cnt) unify_f a_fn b_fn i st =
     let r = unify_f st (a_fn i) (b_fn i) in
     if FST r = word 1 then dse_unify_seq cnt unify_f a_fn b_fn (SUC i) (SND r)
     else r)`;;

(* Helper: exit finish for non-1 rc from unify / activate_apart / separated_ext (.Ldse_check_rc). *)
let dse_finish_rc = new_definition
 `dse_finish_rc (undo_f:A->int64->A) (set_fuel:A->int64->A) (set_ntold:A->int64->A)
                (entry_mark:int64) (entry_fuel:int64) (entry_ntold:int64)
                (rc:int64) (st:A) : int64#A =
    if rc = word 0 then (word 0, set_ntold st entry_ntold)
    else if rc = word 0xfffffffffffffffe then (word 0xfffffffffffffffe, set_ntold st entry_ntold)
    else (rc, set_ntold (set_fuel (undo_f st entry_mark) entry_fuel) entry_ntold)`;;

(* Helper: exit finish for non-1 rc from decide_guards_ext. *)
let dse_finish_guard_rc = new_definition
 `dse_finish_guard_rc (undo_f:A->int64->A) (set_fuel:A->int64->A) (set_ntold:A->int64->A)
                      (entry_mark:int64) (entry_fuel:int64) (entry_ntold:int64)
                      (rc:int64) (st:A) : int64#A =
    if rc = word 0 then (word 0xfffffffffffffff8, set_ntold st entry_ntold)
    else if rc = word 0xffffffffffffffff then (word 0xffffffffffffffff, set_ntold st entry_ntold)
    else if rc = word 0xfffffffffffffffe then (word 0xfffffffffffffffe, set_ntold st entry_ntold)
    else (rc, set_ntold (set_fuel (undo_f st entry_mark) entry_fuel) entry_ntold)`;;

(* Full pure specification of tcalc_x86_decide_step_ext.
   Returns (rc, wrote_fail, fail_idx, st'). *)
let decide_step_ext_spec = new_definition
 `decide_step_ext_spec
    (vm_ntrail:A->int64) (vm_fuel:A->int64) (vm_ntold:A->int64)
    (set_fuel:A->int64->A) (set_ntold:A->int64->A)
    (unify_f:A->int32->int32->int64#A) (undo_f:A->int64->A)
    (apart_f:A->int64#A) (sep_f:A->int64#A) (guards_f:A->int64#bool#num#A)
    (pat_fn:num->int32) (lab_fn:num->int32) (tell_l:num->int32) (tell_r:num->int32)
    (nuse:int64) (ntells:int64) (nguards:int64) (napart:int64) (ask_cut:int32) (st0:A) =
    let entry_mark = vm_ntrail st0 in
    let entry_fuel = vm_fuel st0 in
    let entry_ntold = vm_ntold st0 in
    let pre = if ask_cut = word 0 /\ ~(napart = word 0) then apart_f st0 else (word 1, st0) in
    if ~(FST pre = word 1) then
      let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold (FST pre) (SND pre) in
      (FST f, F, 0, SND f)
    else
      let ur = dse_unify_seq (val nuse) unify_f pat_fn lab_fn 0 (SND pre) in
      if ~(FST ur = word 1) then
        let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold (FST ur) (SND ur) in
        (FST f, F, 0, SND f)
      else if ask_cut = word 0 then
        let tr = dse_unify_seq (val ntells) unify_f tell_l tell_r 0 (SND ur) in
        if ~(FST tr = word 1) then
          let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold (FST tr) (SND tr) in
          (FST f, F, 0, SND f)
        else
          let sr = sep_f (SND tr) in
          if ~(FST sr = word 1) then
            let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold (FST sr) (SND sr) in
            (FST f, F, 0, SND f)
          else if nguards = word 0 then
            (word 1, F, 0, set_ntold (SND sr) entry_ntold)
          else
            let gr = guards_f (SND sr) in
            let grc = FST gr in
            let gw = FST (SND gr) in
            let gidx = FST (SND (SND gr)) in
            let stg = SND (SND (SND gr)) in
            if grc = word 1 then
              (word 1, gw, gidx, set_ntold stg entry_ntold)
            else
              let f = dse_finish_guard_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold grc stg in
              (FST f, gw, gidx, SND f)
      else
        let st_z = set_ntold (SND ur) (word 0) in
        let sr0 = sep_f st_z in
        if ~(FST sr0 = word 1) then
          let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold (FST sr0) (SND sr0) in
          (FST f, F, 0, SND f)
        else
          let gr = if nguards = word 0 then (word 1, F, 0, SND sr0) else guards_f (SND sr0) in
          let grc = FST gr in
          let gw = FST (SND gr) in
          let gidx = FST (SND (SND gr)) in
          let stg = SND (SND (SND gr)) in
          if ~(grc = word 1) then
            let f = dse_finish_guard_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold grc stg in
            (FST f, gw, gidx, SND f)
          else
            let st_r = set_ntold stg entry_ntold in
            let ar = if ~(napart = word 0) then apart_f st_r else (word 1, st_r) in
            if ~(FST ar = word 1) then
              let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold (FST ar) (SND ar) in
              (FST f, gw, gidx, SND f)
            else
              let tr = dse_unify_seq (val ntells) unify_f tell_l tell_r 0 (SND ar) in
              if ~(FST tr = word 1) then
                let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold (FST tr) (SND tr) in
                (FST f, gw, gidx, SND f)
              else
                let sr1 = sep_f (SND tr) in
                if FST sr1 = word 1 then
                  (word 1, gw, gidx, set_ntold (SND sr1) entry_ntold)
                else
                  let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold (FST sr1) (SND sr1) in
                  (FST f, gw, gidx, SND f)`;;

(* ========================================================================= *)
(* Shared Epilogue, Simple Exits, Rollback, and Check-RC Sublemmas           *)
(* ========================================================================= *)

let TCALC_X86_DSE_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_decide_step_ext_mc /\
            read RIP s = word (pc + 0x2f8) /\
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
  X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let prove_dse_simple_exit off rv_tm =
  prove
   (subst [mk_small_numeral off, `OFF:num`; rv_tm, `RV:int64`]
     `!pc vm stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 entry_ntold
        vm_mem set_ntold (st:A).
        nonoverlapping (word pc, 3389) (word_add vm (word 136), 8) /\
        nonoverlapping (word_sub stackpointer (word 104), 112) (word_add vm (word 136), 8) /\
        (!st0:A v s s'.
           vm_mem st0 s /\
           read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
            MAYCHANGE [events]) s s'
           ==> vm_mem (set_ntold st0 v) s')
        ==> ensures x86
              (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                   read RIP s = word (pc + (0xa36 + OFF)) /\
                   read RSP s = word_sub stackpointer (word 104) /\
                   read RBX s = vm /\
                   read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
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
                   read RAX s = RV /\
                   read RBX s = rbx0 /\ read RBP s = rbp0 /\
                   read R12 s = r12_0 /\ read R13 s = r13_0 /\
                   read R14 s = r14_0 /\ read R15 s = r15_0 /\
                   vm_mem (set_ntold st entry_ntold) s)
              (MAYCHANGE [RSP; RIP; RAX; RBX; RBP; R12; R13; R14; R15] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
               MAYCHANGE [events])`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
    EVERY_ASSUM (fun th -> if can (MATCH_MP DSE_NONOVERLAP_SLICE) th then ASSUME_TAC (MATCH_MP DSE_NONOVERLAP_SLICE th) else ALL_TAC) THEN
    ABBREV_TAC `pc_ds = pc + 0xa36` THEN
    SUBGOAL_THEN (subst [mk_small_numeral off, `OFF:num`] `read RIP s0 = word (pc_ds + OFF)`)
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun pth ->
           if is_forall (concl pth) && can (find_term ((=) `set_ntold:A->int64->A`)) (concl pth) then
             MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
             SAFE_MONOTONE_MAYCHANGE_TAC
           else fail()) THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC);;

let TCALC_X86_DSE_EXIT_ADMITTED = prove_dse_simple_exit 0x25f `word 1:int64`;;
let TCALC_X86_DSE_EXIT_UNSOLVABLE = prove_dse_simple_exit 0x275 `word 0:int64`;;
let TCALC_X86_DSE_EXIT_GUARD_FAIL = prove_dse_simple_exit 0x285 `word 0xfffffffffffffff8:int64`;;
let TCALC_X86_DSE_EXIT_UNDET = prove_dse_simple_exit 0x29a `word 0xffffffffffffffff:int64`;;
let TCALC_X86_DSE_EXIT_BUDGET = prove_dse_simple_exit 0x2af `word 0xfffffffffffffffe:int64`;;

(* Rollback-retry exit (.Ldse_rollback_retry, pc + 0xcfa = pc_ds + 0x2c4):
   calls fn_undo(vm, entry_mark), restores vm->fuel and vm->ntold, returns rc. *)
let TCALC_X86_DSE_ROLLBACK_RETRY = prove
 (`!pc vm ext bind_p env_p trail seen_buf work pairs
    capbind capenv captrail nnodes capwork mask
    fn_undo undo_f set_fuel set_ntold vm_mem
    entry_mark entry_fuel entry_ntold rc (st:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ext_undo_contract fn_undo vm undo_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      (!st0:A s s'.
         vm_mem st0 s /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_sub stackpointer (word 184), 184)] ,,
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
         read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
          MAYCHANGE [events]) s s'
         ==> vm_mem (set_ntold st0 v) s') /\
      nonoverlapping (word pc, 3389) (word_sub stackpointer (word 184), 192) /\
      nonoverlapping (word pc, 3389) (vm, 232) /\
      nonoverlapping (word pc, 3389) (bind_p, 4 * capbind) /\
      nonoverlapping (word pc, 3389) (env_p, 4 * capenv) /\
      nonoverlapping (word pc, 3389) (trail, 8 * val captrail) /\
      nonoverlapping (word pc, 3389) (seen_buf, 4 * nnodes) /\
      nonoverlapping (word pc, 3389) (work, 4 * val capwork) /\
      nonoverlapping (word pc, 3389) (pairs, 16 * (val mask + 1)) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (vm, 232) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (ext, 176) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (bind_p, 4 * capbind) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (env_p, 4 * capenv) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (trail, 8 * val captrail) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (seen_buf, 4 * nnodes) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (work, 4 * val capwork) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (pairs, 16 * (val mask + 1))
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0xcfa) /\
                 read RSP s = word_sub stackpointer (word 104) /\
                 read RAX s = rc /\ read RBX s = vm /\
                 read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                 read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                 read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                 read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                 vm_mem st s)
            (\s. read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = rc /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem (set_ntold (set_fuel (undo_f st entry_mark) entry_fuel) entry_ntold) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stackpointer (word 184), 184)] ,,
             ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                               capbind capenv captrail nnodes capwork mask ,,
             MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0xd13`
   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
        read RSP s = word_sub stackpointer (word 104) /\
        read RBX s = vm /\ read R14 s = rc /\
        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (vm_mem:A->x86state->bool) (undo_f (st:A) entry_mark) s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc:num`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 112) /\
          read (memory :> bytes64 (word_sub (stackpointer:int64) (word 112))) s = word (pc + 0xd13) /\
          read R11 s = fn_undo /\ read RDI s = vm /\ read RSI s = entry_mark /\
          read RBX s = vm /\ read R14 s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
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
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
      EVERY_ASSUM (fun th -> if can (MATCH_MP DSE_NONOVERLAP_SLICE) th then ASSUME_TAC (MATCH_MP DSE_NONOVERLAP_SLICE th) else ALL_TAC) THEN
      ABBREV_TAC `pc_ds = pc + 0xa36` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x2c4)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 708 = pc + 3322`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--6) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY_CONJS_TAC [
        PRESERVE_EXT_BYTES_TAC;
        EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
        EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 733 = pc + 3347`];
        ALL_TAC
      ] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                can (find_term ((=) `184`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               STACK_MAYCHANGE_TAC `184`
             else fail()) THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `184`;
      (* Trampoline -> fn_undo(vm, entry_mark) *)
      MP_TAC (SPECL [`pc:num`; `fn_undo:int64`; `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0xd13):int64`]
                    EXT_TRAMPOLINE_DISPATCH) THEN
      DISCH_THEN (fun dth ->
        FIRST_ASSUM (fun cth ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_undo_contract")) (concl cth) then
            let uc = SPECL [`st:A`; `entry_mark:int64`;
                            `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0xd13):int64`]
                           (REWRITE_RULE[ext_undo_contract] cth) in
            MP_TAC (ISPECL
              [`\s. read RDI s = vm /\ read RSI s = entry_mark /\ vm_mem (st:A) s`;
               `\s. read RIP s = word (pc + 0xd13) /\
                    read RSP s = word_sub (stackpointer:int64) (word 104) /\
                    (vm_mem:A->x86state->bool) ((undo_f:A->int64->A) (st:A) (entry_mark:int64)) s`;
               `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 112)) (word 64), 64)] ,,
                 ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                                   capbind capenv captrail nnodes capwork mask ,,
                 MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
            ANTS_TAC THENL [
              REPEAT CONJ_TAC THENL [
                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `184`) THEN NONOVERLAPPING_TAC;
                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `184`) THEN NONOVERLAPPING_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                FIRST_ASSUM (fun pth ->
                  if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                     can (find_term ((=) `184`)) (concl pth) then
                    MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                    NORM_STACK_ASSUMS_TAC THEN STACK_MAYCHANGE_TAC `184`
                  else fail());
                BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] THEN TRAMP_ACCEPT_TAC "dse_tramp" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] (NORM_STACK_RULE uc))
              ];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ]
          else fail())) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
        REWRITE_TAC (stack_frame_rews `184`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
        NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ];
    (* Restore vm->fuel (0x90), then restore vm->ntold (0x88), mov %r14,%rax, epilogue *)
    ENSURES_SEQUENCE_TAC `pc + 0xd1f`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub stackpointer (word 104) /\
          read RBX s = vm /\ read R14 s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (vm_mem:A->x86state->bool) (set_fuel (undo_f (st:A) entry_mark) entry_fuel) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
      EVERY_ASSUM (fun th -> if can (MATCH_MP DSE_NONOVERLAP_SLICE) th then ASSUME_TAC (MATCH_MP DSE_NONOVERLAP_SLICE th) else ALL_TAC) THEN
      ABBREV_TAC `pc_ds = pc + 0xa36` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x2dd)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 733 = pc + 3347`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 745 = pc + 3359`] THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `set_fuel:A->int64->A`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
      EVERY_ASSUM (fun th -> if can (MATCH_MP DSE_NONOVERLAP_SLICE) th then ASSUME_TAC (MATCH_MP DSE_NONOVERLAP_SLICE th) else ALL_TAC) THEN
      ABBREV_TAC `pc_ds = pc + 0xa36` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x2e9)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 745 = pc + 3359`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--11) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `set_ntold:A->int64->A`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC
    ]
  ]);;

(* Shared .Ldse_check_rc dispatch sublemma (pc + 0xc88 = pc_ds + 0x252) *)
let TCALC_X86_DSE_CHECK_RC = prove
 (`!pc vm ext bind_p env_p trail seen_buf work pairs
    capbind capenv captrail nnodes capwork mask
    fn_undo undo_f set_fuel set_ntold vm_mem
    entry_mark entry_fuel entry_ntold rc (st:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ext_undo_contract fn_undo vm undo_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      (!st0:A s s'.
         vm_mem st0 s /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_sub stackpointer (word 184), 184)] ,,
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
         read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
          MAYCHANGE [events]) s s'
         ==> vm_mem (set_ntold st0 v) s') /\
      nonoverlapping (word pc, 3389) (word_sub stackpointer (word 184), 192) /\
      nonoverlapping (word pc, 3389) (vm, 232) /\
      nonoverlapping (word pc, 3389) (bind_p, 4 * capbind) /\
      nonoverlapping (word pc, 3389) (env_p, 4 * capenv) /\
      nonoverlapping (word pc, 3389) (trail, 8 * val captrail) /\
      nonoverlapping (word pc, 3389) (seen_buf, 4 * nnodes) /\
      nonoverlapping (word pc, 3389) (work, 4 * val capwork) /\
      nonoverlapping (word pc, 3389) (pairs, 16 * (val mask + 1)) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (vm, 232) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (ext, 176) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (bind_p, 4 * capbind) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (env_p, 4 * capenv) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (trail, 8 * val captrail) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (seen_buf, 4 * nnodes) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (work, 4 * val capwork) /\
      nonoverlapping (word_sub stackpointer (word 184), 192) (pairs, 16 * (val mask + 1))
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0xc88) /\
                 read RSP s = word_sub stackpointer (word 104) /\
                 read RAX s = rc /\ read RBX s = vm /\
                 read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                 read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                 read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                 read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                 vm_mem st s)
            (\s. let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold rc st in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST f /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 vm_mem (SND f) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stackpointer (word 184), 184)] ,,
             ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                               capbind capenv captrail nnodes capwork mask ,,
             MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dse_finish_rc; ext_core_ws_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `rc:int64 = word 0` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_SEQUENCE_TAC `pc + 0xcab`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub stackpointer (word 104) /\
          read RBX s = vm /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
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
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
      EVERY_ASSUM (fun th -> if can (MATCH_MP DSE_NONOVERLAP_SLICE) th then ASSUME_TAC (MATCH_MP DSE_NONOVERLAP_SLICE th) else ALL_TAC) THEN
      ABBREV_TAC `pc_ds = pc + 0xa36` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x252)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 594 = pc + 3208`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 629 = pc + 3243`] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                can (find_term ((=) `184`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      MP_TAC (SPECL [`pc:num`; `vm:int64`; `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                     `entry_ntold:int64`; `vm_mem:A->x86state->bool`; `set_ntold:A->int64->A`; `st:A`]
                    TCALC_X86_DSE_EXIT_UNSOLVABLE) THEN
      ANTS_TAC THENL [
        ASM_REWRITE_TAC[] THEN REWRITE_TAC (stack_frame_rews `184`) THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
      ] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[ARITH_RULE `2614 + 629 = 3243`];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
      ]
    ];
    ASM_CASES_TAC `rc:int64 = word 0xfffffffffffffffe` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0xce5`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub stackpointer (word 104) /\
            read RBX s = vm /\
            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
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
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0xa36` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x252)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 594 = pc + 3208`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 687 = pc + 3301`] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                  can (find_term ((=) `184`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        MP_TAC (SPECL [`pc:num`; `vm:int64`; `stackpointer:int64`; `returnaddress:int64`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                       `entry_ntold:int64`; `vm_mem:A->x86state->bool`; `set_ntold:A->int64->A`; `st:A`]
                      TCALC_X86_DSE_EXIT_BUDGET) THEN
        ANTS_TAC THENL [
          ASM_REWRITE_TAC[] THEN REWRITE_TAC (stack_frame_rews `184`) THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
        ] THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
          ASM_REWRITE_TAC[ARITH_RULE `2614 + 687 = 3301`];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
        ]
      ];
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0xcfa`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub stackpointer (word 104) /\
            read RAX s = rc /\ read RBX s = vm /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0xa36` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x252)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 594 = pc + 3208`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC [5] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 708 = pc + 3322`] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                  can (find_term ((=) `184`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        MP_TAC (SPECL [`pc:num`; `vm:int64`; `ext:int64`;
                       `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                       `capbind:num`; `capenv:num`; `captrail:int64`; `nnodes:num`; `capwork:int64`; `mask:int64`;
                       `fn_undo:int64`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
                       `vm_mem:A->x86state->bool`;
                       `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `rc:int64`; `st:A`;
                       `stackpointer:int64`; `returnaddress:int64`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                      TCALC_X86_DSE_ROLLBACK_RETRY) THEN
        ASM_REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN IH_ENSURES_TAC
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Unify Loop Sublemmas: use_loop (0xaae), at_tells (0xb03), bt_tells (0xc42)*)
(* ========================================================================= *)

let DSE_UNIFY_WORD_SHL = prove
 (`(!i. word_shl (word i:int64) 2 = word (4 * i)) /\
   (!i. word_shl (word i:int64) 3 = word (8 * i)) /\
   (!a:int64 i. word_add (word_add a (word (8 * i))) (word 4) = word_add a (word (8 * i + 4)))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64;
                   ARITH_RULE `2 EXP 2 = 4 /\ 2 EXP 3 = 8`;
                   ARITH_RULE `a * 4 = 4 * a /\ a * 8 = 8 * a`] THEN
       CONV_TAC MOD_DOWN_CONV THEN REFL_TAC) THEN
  REWRITE_TAC[WORD_ADD; GSYM WORD_ADD_ASSOC]);;

let prove_dse_unify_loop ~name ~loop_off ~exit_off ~ret_off ~is_tells =
  let step_cnt_pre = if is_tells then 10 else 11 in
  let loop_abs = 0xa36 + loop_off in
  let exit_abs = 0xa36 + exit_off in
  let ret_abs = 0xa36 + ret_off in
  let a_var = if is_tells then `tell_l:num->int32` else `pat_fn:num->int32` in
  let b_var = if is_tells then `tell_r:num->int32` else `lab_fn:num->int32` in
  let n_var = if is_tells then `ntells:int64` else `nuse:int64` in
  let goal_tm =
    list_mk_forall
      ([`cnt:num`; `pc:num`; `vm:int64`; `ext:int64`; `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`; `out_fail:int64`; `out_fail0:int64`;
        `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
        `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`; `fn_unify:int64`; `fn_undo:int64`;
        `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
        `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`; `capds:int64`; `capws:int64`; `capwtrail:int64`;
        `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
        `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `i:num`; `st:A`;
        `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`],
       subst [mk_small_numeral loop_abs, `LOOP_ABS:num`;
              mk_small_numeral exit_abs, `EXIT_ABS:num`;
              a_var, `A_FN:num->int32`;
              b_var, `B_FN:num->int32`;
              n_var, `N_LIM:int64`]
    `    val N_LIM - i = cnt /\ i <= val N_LIM /\
         ext_unify_contract fn_unify vm unify_f vm_mem
           (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
         ext_undo_contract fn_undo vm undo_f vm_mem
           (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
         (!st0:A s s'.
            vm_mem st0 s /\
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stackpointer (word 688), 688);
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
            read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
             MAYCHANGE [events]) s s'
            ==> vm_mem (set_ntold st0 v) s') /\
         dse_nonoverlap pc vm ext step pat lab tells out_fail
                        bind_p env_p trail seen_buf work pairs ds ws watched watched_env wtrail
                        nuse ntells nnodes capbind capenv captrail capwork mask capds capws capwtrail stackpointer
         ==> ensures x86
               (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RIP s = word (pc + LOOP_ABS) /\
                    read RSP s = word_sub stackpointer (word 104) /\
                    read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                    read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word i /\
                    read (memory :> bytes64 (word_sub stackpointer (word 96))) s = N_LIM /\
                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                    ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                           fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                    vm_mem st s)
               (\s. let ur = dse_unify_seq cnt unify_f A_FN B_FN i st in
                    if FST ur = word 1 then
                      bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RIP s = word (pc + EXIT_ABS) /\
                      read RSP s = word_sub stackpointer (word 104) /\
                      read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                      read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                      ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                             fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                      vm_mem (SND ur) s
                    else
                      let f = dse_finish_rc undo_f set_fuel set_ntold entry_mark entry_fuel entry_ntold (FST ur) (SND ur) in
                      read RIP s = returnaddress /\
                      read RSP s = word_add stackpointer (word 8) /\
                      read RAX s = FST f /\
                      read RBX s = rbx0 /\ read RBP s = rbp0 /\
                      read R12 s = r12_0 /\ read R13 s = r13_0 /\
                      read R14 s = r14_0 /\ read R15 s = r15_0 /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                      vm_mem (SND f) s)
               (dse_write_frame stackpointer out_fail vm ext bind_p env_p trail seen_buf work pairs
                                ds ws watched watched_env wtrail
                                capbind capenv captrail nnodes capwork mask capds capws capwtrail)`) in
  let th = prove (goal_tm,
    let DSE_VM_PRES =
      FIRST_ASSUM (fun pth ->
        if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
           can (find_term ((=) `688`)) (concl pth) then
          MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN CONJ_TAC THENL [
            FIRST_X_ASSUM (fun h ->
              if is_comb (concl h) && is_comb (rator (concl h)) &&
                 rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
              then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
              else fail());
            ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `688`
          ]
        else fail()) in
    let DSE_RO_PRES =
      MATCH_MP_TAC EXT_DSE_RO_PRESERVED THEN
      MAP_EVERY EXISTS_TAC [`pc:num`; `vm:int64`; `out_fail:int64`;
                            `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                            `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                            `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                            `capds:int64`; `capws:int64`; `capwtrail:int64`; `stackpointer:int64`; `s0:x86state`] THEN
      REPEAT CONJ_TAC THENL [
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM (fun h ->
          if is_comb (concl h) && fst (strip_comb (concl h)) = `ext_decide_step_ro_mem` then
            MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
          else fail());
        REWRITE_TAC[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `688`
      ] in
    let DSE_OUT_PRES =
      DISCH_THEN (fun h ->
        ASSUME_TAC h THEN
        EVERY_ASSUM (fun th ->
          if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
          then STRIP_ASSUME_TAC (MP th h)
          else ALL_TAC)) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS]) THEN
      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] in
    INDUCT_TAC THENL
    [
      (* Base case: cnt = 0 (i = val n) -> jae exit_abs *)
      REPEAT GEN_TAC THEN
      REWRITE_TAC[dse_unify_seq; dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN (subst [n_var, `N_LIM:int64`] `i = val (N_LIM:int64) /\ val (word i:int64) = i`) STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [SAFE_ARITH_TAC;
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
        MP_TAC (ISPEC n_var VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
      UNPACK_DSE_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_ds = pc + 0xa36` THEN
      SUBGOAL_THEN (subst [mk_small_numeral loop_off, `OFF:num`] `read RIP s0 = word (pc_ds + OFF)`)
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC THEN NO_TAC) THEN
      TRY (DSE_OUT_PRES THEN NO_TAC) THEN
      TRY (DSE_RO_PRES THEN NO_TAC) THEN
      TRY (DSE_VM_PRES THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `688`;
      (* Inductive step: cnt = SUC cnt' (i < val n) *)
      REPEAT GEN_TAC THEN
      REWRITE_TAC[dse_unify_seq; dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN (subst [n_var, `N_LIM:int64`] `i < val (N_LIM:int64) /\ val (word i:int64) = i`) STRIP_ASSUME_TAC THENL
      [CONJ_TAC THENL [SAFE_ARITH_TAC;
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
        MP_TAC (ISPEC n_var VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
      ABBREV_TAC (subst [a_var, `A_FN:num->int32`; b_var, `B_FN:num->int32`] `ur0:int64#A = (unify_f:A->int32->int32->int64#A) (st:A) (A_FN (i:num)) (B_FN (i:num))`) THEN
      ABBREV_TUPLE_TAC "ur0" ["urc"; "st1"] THEN
      (* Phase 1: load args + call fn_unify via trampoline -> pc + ret_abs *)
      ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs))
       (subst [n_var, `N_LIM:int64`]
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub stackpointer (word 104) /\
              read RAX s = urc /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word i /\
              read (memory :> bytes64 (word_sub stackpointer (word 96))) s = N_LIM /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
              ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                     fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
              (vm_mem:A->x86state->bool) (st1:A) s`) THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc:num`
         (subst [n_var, `N_LIM:int64`; a_var, `A_FN:num->int32`; b_var, `B_FN:num->int32`;
                 mk_small_numeral ret_abs, `RET_ABS:num`]
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 112) /\
                read (memory :> bytes64 (word_sub (stackpointer:int64) (word 112))) s = word (pc + RET_ABS) /\
                read R11 s = fn_unify /\ read RDI s = vm /\ read ESI s = A_FN i /\ read EDX s = B_FN i /\
                read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word i /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = N_LIM /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                       fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                (vm_mem:A->x86state->bool) (st:A) s`) THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
          UNPACK_DSE_NONOVERLAP_TAC THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_decide_step_ro_mem] th in
              STRIP_ASSUME_TAC d THEN
              let idx_el = if is_tells then 13 else 12 in
              STRIP_ASSUME_TAC (MP (SPEC `i:num` (el idx_el (CONJUNCTS d)))
                (ASSUME (subst [n_var, `N_LIM:int64`] `i < val (N_LIM:int64)`)))
            else fail()) THEN
          ABBREV_TAC `pc_ds = pc + 0xa36` THEN
          SUBGOAL_THEN (subst [mk_small_numeral loop_off, `OFF:num`] `read RIP s0 = word (pc_ds + OFF)`)
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--3) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          RULE_ASSUM_TAC (REWRITE_RULE[DSE_UNIFY_WORD_SHL]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (4--step_cnt_pre) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[DSE_UNIFY_WORD_SHL] THEN
          TRY_CONJS_TAC [
            PRESERVE_EXT_BYTES_TAC;
            EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
            EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC;
            PRESERVE_REG32_TAC ESI;
            PRESERVE_REG32_TAC EDX;
            ALL_TAC
          ] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (DSE_OUT_PRES THEN NO_TAC) THEN
          TRY (DSE_RO_PRES THEN NO_TAC) THEN
          TRY (DSE_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `688`;
          (* Trampoline -> fn_unify *)
          UNPACK_DSE_NONOVERLAP_TAC THEN
          let ret_w = mk_comb (`word:num->int64`, mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_abs)) in
          MP_TAC (SPECL [`pc:num`; `fn_unify:int64`; `word_sub (stackpointer:int64) (word 112)`; ret_w]
                        EXT_TRAMPOLINE_DISPATCH) THEN
          DISCH_THEN (fun dth ->
            FIRST_ASSUM (fun cth ->
              if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_unify_contract")) (concl cth) then
                MP_TAC cth
              else fail()) THEN
            DISCH_THEN (fun cth ->
                let uc = SPECL [`st:A`; mk_comb (a_var, `i:num`); mk_comb (b_var, `i:num`);
                                `word_sub (stackpointer:int64) (word 112)`; ret_w]
                               (REWRITE_RULE[ext_unify_contract] cth) in
                MP_TAC (ISPECL
                  [subst [a_var, `A_FN:num->int32`; b_var, `B_FN:num->int32`]
                     `\s. read RDI s = vm /\ read ESI s = A_FN (i:num) /\ read EDX s = B_FN i /\ vm_mem (st:A) s`;
                   subst [a_var, `A_FN:num->int32`; b_var, `B_FN:num->int32`; ret_w, `RW:int64`]
                     `\s. read RIP s = RW /\
                          read RSP s = word_sub (stackpointer:int64) (word 104) /\
                          read RAX s = FST ((unify_f:A->int32->int32->int64#A) (st:A) ((A_FN:num->int32) (i:num)) ((B_FN:num->int32) i)) /\
                          (vm_mem:A->x86state->bool) (SND ((unify_f:A->int32->int32->int64#A) st ((A_FN:num->int32) i) ((B_FN:num->int32) i))) s`;
                   `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                     MAYCHANGE SOME_FLAGS ,,
                     MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 112)) (word 256), 256)] ,,
                     ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs
                                       capbind capenv captrail nnodes capwork mask ,,
                     MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                ANTS_TAC THENL [
                  REPEAT CONJ_TAC THENL [
                    NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `688`) THEN NONOVERLAPPING_TAC;
                    NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `688`) THEN NONOVERLAPPING_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                    TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                    DSE_VM_PRES;
                    BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] THEN TRAMP_ACCEPT_TAC "dse_tramp" (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; ext_core_ws_frame] (NORM_STACK_RULE uc))
                  ];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                ])) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
            NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
            REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
            NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["urc"; "st1"; "ur0"] THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (DSE_OUT_PRES THEN NO_TAC) THEN
            DSE_RO_PRES
          ]
        ];
        (* Phase 2: cmp $1, %rax; jne .Ldse_check_rc; incq (%rsp); jmp loop *)
        ASM_CASES_TAC `urc:int64 = word 1` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral loop_abs))
           (subst [n_var, `N_LIM:int64`]
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub stackpointer (word 104) /\
                  read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                  read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word (SUC i) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 96))) s = N_LIM /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                         fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                  (vm_mem:A->x86state->bool) (st1:A) s`) THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
            UNPACK_DSE_NONOVERLAP_TAC THEN
            ABBREV_TAC `pc_ds = pc + 0xa36` THEN
            SUBGOAL_THEN (subst [mk_small_numeral ret_off, `OFF:num`] `read RIP s0 = word (pc_ds + OFF)`)
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--4) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (DSE_OUT_PRES THEN NO_TAC) THEN
            TRY (DSE_RO_PRES THEN NO_TAC) THEN
            TRY (DSE_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `688`;
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `vm:int64`; `ext:int64`; `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
               `out_fail:int64`; `out_fail0:int64`;
               `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
               `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
               `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`;
               `fn_unify:int64`; `fn_undo:int64`;
               `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
               `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
               `capds:int64`; `capws:int64`; `capwtrail:int64`;
               `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
               `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
               `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `SUC i`; `st1:A`;
               `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
            REWRITE_TAC[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
            ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ];
          (* urc != 1: jump to .Ldse_check_rc (pc + 0xc88) *)
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0xc88`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RAX s = urc /\ read RBX s = vm /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                (vm_mem:A->x86state->bool) (st1:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
              check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_ds = pc + 0xa36` THEN
            SUBGOAL_THEN (subst [mk_small_numeral ret_off, `OFF:num`] `read RIP s0 = word (pc_ds + OFF)`)
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 594 = pc + 3208`] THEN NO_TAC) THEN
            TRY (DSE_OUT_PRES THEN NO_TAC) THEN
            TRY (DSE_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `688`;
            UNPACK_DSE_NONOVERLAP_TAC THEN
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `ext:int64`;
                           `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                           `capbind:num`; `capenv:num`; `captrail:int64`; `nnodes:num`; `capwork:int64`; `mask:int64`;
                           `fn_undo:int64`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
                           `vm_mem:A->x86state->bool`;
                           `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `urc:int64`; `st1:A`;
                           `stackpointer:int64`; `returnaddress:int64`;
                           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                          TCALC_X86_DSE_CHECK_RC) THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
              REPEAT CONJ_TAC THEN
              TRY (MAP_EVERY X_GEN_TAC [`st_m:A`; `s_m:x86state`; `s_m':x86state`] THEN STRIP_TAC THEN
                   FIRST_ASSUM (fun pth ->
                     if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                        can (find_term ((=) `688`)) (concl pth) then
                       MATCH_MP_TAC pth THEN EXISTS_TAC `s_m:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                       STACK_MAYCHANGE_TAC `688`
                     else fail()) THEN NO_TAC) THEN
              REWRITE_TAC (stack_frame_rews `688`) THEN NONOVERLAPPING_TAC;
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
              REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
              ASM_REWRITE_TAC[] THEN DSE_OUT_PRES
            ]
          ]
        ]
      ]
    ]) in
  Printf.printf "[PROVED] %s\n%!" name;
  th;;

let TCALC_X86_DSE_USE_LOOP =
  prove_dse_unify_loop ~name:"TCALC_X86_DSE_USE_LOOP" ~loop_off:0x078 ~exit_off:0x0b2 ~ret_off:0x0a2 ~is_tells:false;;

let TCALC_X86_DSE_AT_TELLS_LOOP =
  prove_dse_unify_loop ~name:"TCALC_X86_DSE_AT_TELLS_LOOP" ~loop_off:0x0cd ~exit_off:0x104 ~ret_off:0x0f4 ~is_tells:true;;

let TCALC_X86_DSE_BT_TELLS_LOOP =
  prove_dse_unify_loop ~name:"TCALC_X86_DSE_BT_TELLS_LOOP" ~loop_off:0x20c ~exit_off:0x23f ~ret_off:0x233 ~is_tells:true;;

(* ========================================================================= *)
(* Top-level Theorem: TCALC_X86_DECIDE_STEP_EXT_CORRECT (off=0xa36, 775B)    *)
(* ========================================================================= *)

let TCALC_X86_DECIDE_STEP_EXT_CORRECT = prove
 (`!pc vm ext step pat lab tells guards apart out_fail out_fail0
    bind_p env_p trail seen_buf work pairs ds ws watched watched_env wtrail
    nuse ntells nguards napart ask_cut fn_unify fn_undo
    pat_fn lab_fn tell_l tell_r
    nnodes capbind capenv captrail capwork mask capds capws capwtrail
    vm_mem vm_ntrail vm_fuel vm_ntold set_fuel set_ntold
    unify_f undo_f apart_f sep_f guards_f (st0:A)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ext_unify_contract fn_unify vm unify_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      ext_undo_contract fn_undo vm undo_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      ext_activate_apart_contract pc vm ext apart napart apart_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask ,,
         ext_ds_watch_frame ext ds ws watched watched_env wtrail capds capbind capenv capws capwtrail) /\
      ext_separated_ext_contract pc vm ext sep_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask ,,
         ext_ds_watch_frame ext ds ws watched watched_env wtrail capds capbind capenv capws capwtrail) /\
      ext_decide_guards_ext_contract pc vm ext guards nguards out_fail guards_f vm_mem
        (ext_core_ws_frame vm bind_p env_p trail seen_buf work pairs capbind capenv captrail nnodes capwork mask) /\
      (!st:A s. vm_mem st s
         ==> read (memory :> bytes64 (word_add vm (word 112))) s = vm_ntrail st /\
             read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st /\
             read (memory :> bytes64 (word_add vm (word 136))) s = vm_ntold st) /\
      (!st:A s s'.
         vm_mem st s /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_sub stackpointer (word 688), 688);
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
         read (memory :> bytes64 (word_add vm (word 136))) s' = v /\
         (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
          MAYCHANGE SOME_FLAGS ,,
          MAYCHANGE [memory :> bytes (word_add vm (word 136), 8)] ,,
          MAYCHANGE [events]) s s'
         ==> vm_mem (set_ntold st v) s') /\
      dse_nonoverlap pc vm ext step pat lab tells out_fail
                     bind_p env_p trail seen_buf work pairs ds ws watched watched_env wtrail
                     nuse ntells nnodes capbind capenv captrail capwork mask capds capws capwtrail stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0xa36) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RDI s = vm /\ read RSI s = ext /\ read RDX s = step /\ read RCX s = out_fail /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                 ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                        fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                 vm_mem st0 s)
            (\s. let res = decide_step_ext_spec vm_ntrail vm_fuel vm_ntold set_fuel set_ntold
                             unify_f undo_f apart_f sep_f guards_f
                             pat_fn lab_fn tell_l tell_r nuse ntells nguards napart ask_cut st0 in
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
            (dse_write_frame stackpointer out_fail vm ext bind_p env_p trail seen_buf work pairs
                             ds ws watched watched_env wtrail
                             capbind capenv captrail nnodes capwork mask capds capws capwtrail)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[decide_step_ext_spec; dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  ABBREV_TAC `entry_mark = (vm_ntrail:A->int64) st0` THEN
  ABBREV_TAC `entry_fuel = (vm_fuel:A->int64) st0` THEN
  ABBREV_TAC `entry_ntold = (vm_ntold:A->int64) st0` THEN
  let DSE_VM_PRES =
    FIRST_ASSUM (fun pth ->
      if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
         can (find_term ((=) `688`)) (concl pth) then
        MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN CONJ_TAC THENL [
          FIRST_X_ASSUM (fun h ->
            if is_comb (concl h) && is_comb (rator (concl h)) &&
               rator (rator (concl h)) = `vm_mem:A->x86state->bool` && rand (concl h) = `s0:x86state`
            then MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
            else fail());
          ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `688`
        ]
      else fail()) in
  let DSE_RO_PRES =
    MATCH_MP_TAC EXT_DSE_RO_PRESERVED THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `vm:int64`; `out_fail:int64`;
                          `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                          `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                          `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                          `capds:int64`; `capws:int64`; `capwtrail:int64`; `stackpointer:int64`; `s0:x86state`] THEN
    REPEAT CONJ_TAC THENL [
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM (fun h ->
        if is_comb (concl h) && fst (strip_comb (concl h)) = `ext_decide_step_ro_mem` then
          MP_TAC h THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
        else fail());
      REWRITE_TAC[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `688`
    ] in
  let DSE_OUT_PRES =
    DISCH_THEN (fun h ->
      ASSUME_TAC h THEN
      EVERY_ASSUM (fun th ->
        if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
        then STRIP_ASSUME_TAC (MP th h)
        else ALL_TAC)) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS]) THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] in
  let DSE_CALL_CHECK_RC_TAC rc_tm st_tm =
    UNPACK_DSE_NONOVERLAP_TAC THEN
    MP_TAC (SPECL [`pc:num`; `vm:int64`; `ext:int64`;
                   `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                   `capbind:num`; `capenv:num`; `captrail:int64`; `nnodes:num`; `capwork:int64`; `mask:int64`;
                   `fn_undo:int64`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
                   `vm_mem:A->x86state->bool`;
                   `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; rc_tm; st_tm;
                   `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                  TCALC_X86_DSE_CHECK_RC) THEN
    ANTS_TAC THENL [
      ASM_REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
      REPEAT CONJ_TAC THEN
      TRY (MAP_EVERY X_GEN_TAC [`st_m:A`; `s_m:x86state`; `s_m':x86state`] THEN STRIP_TAC THEN
           FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                can (find_term ((=) `688`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s_m:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               STACK_MAYCHANGE_TAC `688`
             else fail()) THEN NO_TAC) THEN
      REWRITE_TAC (stack_frame_rews `688`) THEN NONOVERLAPPING_TAC;
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
    ] THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
      REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN DSE_OUT_PRES
    ] in
  let DSE_CALL_SIMPLE_EXIT_TAC exit_th st_tm =
    UNPACK_DSE_NONOVERLAP_TAC THEN
    MP_TAC (SPECL [`pc:num`; `vm:int64`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                   `entry_ntold:int64`; `vm_mem:A->x86state->bool`; `set_ntold:A->int64->A`; st_tm]
                  exit_th) THEN
    ANTS_TAC THENL [
      ASM_REWRITE_TAC[SOME_FLAGS] THEN REWRITE_TAC (stack_frame_rews `688`) THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
    ] THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN DSE_OUT_PRES
    ] in
  let DSE_CALL_ROLLBACK_TAC rc_tm st_tm =
    UNPACK_DSE_NONOVERLAP_TAC THEN
    MP_TAC (SPECL [`pc:num`; `vm:int64`; `ext:int64`;
                   `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                   `capbind:num`; `capenv:num`; `captrail:int64`; `nnodes:num`; `capwork:int64`; `mask:int64`;
                   `fn_undo:int64`; `undo_f:A->int64->A`; `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
                   `vm_mem:A->x86state->bool`;
                   `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; rc_tm; st_tm;
                   `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                  TCALC_X86_DSE_ROLLBACK_RETRY) THEN
    ANTS_TAC THENL [
      ASM_REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
      REPEAT CONJ_TAC THEN
      TRY (MAP_EVERY X_GEN_TAC [`st_m:A`; `s_m:x86state`; `s_m':x86state`] THEN STRIP_TAC THEN
           FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl pth) &&
                can (find_term ((=) `688`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s_m:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               STACK_MAYCHANGE_TAC `688`
             else fail()) THEN NO_TAC) THEN
      REWRITE_TAC (stack_frame_rews `688`) THEN NONOVERLAPPING_TAC;
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
    ] THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
      REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN DSE_OUT_PRES
    ] in
  let DSE_GUARD_RC_DISPATCH_TAC ~ret_off ~ok_abs ~is_bt grc_tm stg_tm out_v_tm =
    let ret_abs = 0xa36 + ret_off in
    let dispatch_non_1 =
      ASM_CASES_TAC (mk_eq (grc_tm, `word 0:int64`)) THENL [
        ASM_REWRITE_TAC[dse_finish_guard_rc; FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0xcbb`
         (subst [stg_tm, `STG:A`; out_v_tm, `OV:int64`]
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RBX s = vm /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
                (vm_mem:A->x86state->bool) (STG:A) s`) THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
          ABBREV_TAC `pc_ds = pc + 0xa36` THEN
          SUBGOAL_THEN (subst [mk_small_numeral ret_off, `OFF:num`] `read RIP s0 = word (pc_ds + OFF)`)
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 645 = pc + 3259`] THEN NO_TAC) THEN
          TRY (DSE_OUT_PRES THEN NO_TAC) THEN
          TRY (DSE_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `688`;
          DSE_CALL_SIMPLE_EXIT_TAC TCALC_X86_DSE_EXIT_GUARD_FAIL stg_tm
        ];
        ASM_CASES_TAC (mk_eq (grc_tm, `word 0xffffffffffffffff:int64`)) THENL [
          ASM_REWRITE_TAC[dse_finish_guard_rc; FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0xcd0`
           (subst [stg_tm, `STG:A`; out_v_tm, `OV:int64`]
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub stackpointer (word 104) /\
                  read RBX s = vm /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
                  (vm_mem:A->x86state->bool) (STG:A) s`) THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
            ABBREV_TAC `pc_ds = pc + 0xa36` THEN
            SUBGOAL_THEN (subst [mk_small_numeral ret_off, `OFF:num`] `read RIP s0 = word (pc_ds + OFF)`)
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (5--6) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 666 = pc + 3280`] THEN NO_TAC) THEN
            TRY (DSE_OUT_PRES THEN NO_TAC) THEN
            TRY (DSE_VM_PRES THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `688`;
            DSE_CALL_SIMPLE_EXIT_TAC TCALC_X86_DSE_EXIT_UNDET stg_tm
          ];
          ASM_CASES_TAC (mk_eq (grc_tm, `word 0xfffffffffffffffe:int64`)) THENL [
            ASM_REWRITE_TAC[dse_finish_guard_rc; FST; SND] THEN
            ENSURES_SEQUENCE_TAC `pc + 0xce5`
             (subst [stg_tm, `STG:A`; out_v_tm, `OV:int64`]
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub stackpointer (word 104) /\
                    read RBX s = vm /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
                    (vm_mem:A->x86state->bool) (STG:A) s`) THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
              ABBREV_TAC `pc_ds = pc + 0xa36` THEN
              SUBGOAL_THEN (subst [mk_small_numeral ret_off, `OFF:num`] `read RIP s0 = word (pc_ds + OFF)`)
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--4) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (5--6) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (7--8) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 687 = pc + 3301`] THEN NO_TAC) THEN
              TRY (DSE_OUT_PRES THEN NO_TAC) THEN
              TRY (DSE_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `688`;
              DSE_CALL_SIMPLE_EXIT_TAC TCALC_X86_DSE_EXIT_BUDGET stg_tm
            ];
            ASM_REWRITE_TAC[dse_finish_guard_rc; FST; SND] THEN
            ENSURES_SEQUENCE_TAC `pc + 0xcfa`
             (subst [grc_tm, `RCG:int64`; stg_tm, `STG:A`; out_v_tm, `OV:int64`]
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub stackpointer (word 104) /\
                    read RAX s = RCG /\ read RBX s = vm /\
                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = OV) /\
                    (vm_mem:A->x86state->bool) (STG:A) s`) THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_ds = pc + 0xa36` THEN
              SUBGOAL_THEN (subst [mk_small_numeral ret_off, `OFF:num`] `read RIP s0 = word (pc_ds + OFF)`)
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--4) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (5--6) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (7--8) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC [9] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 708 = pc + 3322`] THEN NO_TAC) THEN
              TRY (DSE_OUT_PRES THEN NO_TAC) THEN
              TRY (DSE_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `688`;
              DSE_CALL_ROLLBACK_TAC grc_tm stg_tm
            ]
          ]
        ]
      ] in
    let _ = (ret_abs, ok_abs, is_bt) in
    dispatch_non_1 in
  (* ---- Stage 0: Prologue + optional AskAfterTells activate_apart -> pc + 0xa9d or exit ---- *)
  ABBREV_TAC `pre:int64#A = if ask_cut:int32 = word 0 /\ ~(napart:int64 = word 0) then (apart_f:A->int64#A) (st0:A) else (word 1:int64, st0)` THEN
  ABBREV_TUPLE_TAC "pre" ["pre_rc"; "st_pre"] THEN
  let STEP_PROLOGUE_TO_A9D =
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
    UNPACK_DSE_NONOVERLAP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
      check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add vm (word 112))) s0 = entry_mark /\
                  read (memory :> bytes64 (word_add vm (word 144))) s0 = entry_fuel /\
                  read (memory :> bytes64 (word_add vm (word 136))) s0 = entry_ntold`
      STRIP_ASSUME_TAC THENL
    [MAP_EVERY EXPAND_TAC ["entry_mark"; "entry_fuel"; "entry_ntold"] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `pc_ds = pc + 0xa36` in
  (* Split on whether pre-phase runs activate_apart *)
  let AFTER_PRE_TAC =
    (* State is at pc + 0xa9d with st_pre, ready for Phase A (use_loop) *)
    ABBREV_TAC `ur = dse_unify_seq (val (nuse:int64)) unify_f pat_fn lab_fn 0 (st_pre:A)` THEN
    ABBREV_TUPLE_TAC "ur" ["ur_rc"; "st_u"] THEN
    (* Init i=0, n=nuse -> pc + 0xaae, then run TCALC_X86_DSE_USE_LOOP *)
    let AFTER_USES_TAC =
      (* State is at pc + 0xae8 with st_u, branch on ask_cut = 0 *)
      ASM_CASES_TAC `ask_cut:int32 = word 0` THENL [
        (* ==================== AskAfterTells (ask_cut = 0) ==================== *)
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `tr = dse_unify_seq (val (ntells:int64)) unify_f tell_l tell_r 0 (st_u:A)` THEN
        ABBREV_TUPLE_TAC "tr" ["tr_rc"; "st_t"] THEN
        (let AT_AFTER_TELLS_TAC =
          (* State is at pc + 0xb3a with st_t: call separated_ext -> pc + 0xb47 *)
          ABBREV_TAC `sr:int64#A = (sep_f:A->int64#A) (st_t:A)` THEN
          ABBREV_TUPLE_TAC "sr" ["sr_rc"; "st_s"] THEN
          ENSURES_SEQUENCE_TAC `pc + 0xb47`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RAX s = sr_rc /\
                read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                       fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                (vm_mem:A->x86state->bool) (st_s:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x3a7`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 112) /\
                  read (memory :> bytes64 (word_sub (stackpointer:int64) (word 112))) s = word (pc + 0xb47) /\
                  read RDI s = vm /\ read RSI s = ext /\
                  read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                         fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                  (vm_mem:A->x86state->bool) (st_t:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
              UNPACK_DSE_NONOVERLAP_TAC THEN
              ABBREV_TAC `pc_ds = pc + 0xa36` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x104)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 260 = pc + 2874`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--3) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              TRY_CONJS_TAC [
                PRESERVE_EXT_BYTES_TAC;
                EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
                EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 273 = pc + 2887`];
                ALL_TAC
              ] THEN
              REPEAT CONJ_TAC THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (DSE_OUT_PRES THEN NO_TAC) THEN
              TRY (DSE_RO_PRES THEN NO_TAC) THEN
              TRY (DSE_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `688`;
              (* Direct call to separated_ext via contract *)
              UNPACK_DSE_NONOVERLAP_TAC THEN
              GHOST_INTRO_TAC `r13_g:int64` `read R13` THEN
              GHOST_INTRO_TAC `r14_g:int64` `read R14` THEN
              GHOST_INTRO_TAC `r15_g:int64` `read R15` THEN
              FIRST_ASSUM (fun cth ->
                if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_separated_ext_contract")) (concl cth) then
                  let sc = SPECL [`st_t:A`; `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0xb47):int64`;
                                  `vm:int64`; `step:int64`; `out_fail:int64`; `r13_g:int64`; `r14_g:int64`; `r15_g:int64`]
                                 (REWRITE_RULE[ext_separated_ext_contract] cth) in
                  MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE sc))
                else fail()) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS] THEN
                REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS]) THEN
                NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["sr_rc"; "st_s"; "sr"] THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                DSE_RO_PRES
              ]
            ];
            (* Branch on sr_rc = 1 *)
            ASM_CASES_TAC `sr_rc:int64 = word 1` THENL [
              ASM_REWRITE_TAC[] THEN
              ASM_CASES_TAC `nguards:int64 = word 0` THENL [
                (* nguards = 0 -> .Ldse_admitted *)
                ASM_REWRITE_TAC[FST; SND] THEN
                ENSURES_SEQUENCE_TAC `pc + 0xc95`
                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RSP s = word_sub stackpointer (word 104) /\
                      read RBX s = vm /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                      (vm_mem:A->x86state->bool) (st_s:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                    check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                  ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x111)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 273 = pc + 2887`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--5) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 607 = pc + 3221`] THEN NO_TAC) THEN
                  TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                  TRY (DSE_VM_PRES THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `688`;
                  DSE_CALL_SIMPLE_EXIT_TAC TCALC_X86_DSE_EXIT_ADMITTED `st_s:A`
                ];
                (* nguards != 0 -> call decide_guards_ext -> pc + 0xb72 *)
                ASM_REWRITE_TAC[] THEN
                ABBREV_TAC `gr:int64#bool#num#A = (guards_f:A->int64#bool#num#A) (st_s:A)` THEN
                ABBREV_TUPLE_TAC "gr" ["grc"; "gw"; "gidx"; "stg"] THEN
                ENSURES_SEQUENCE_TAC `pc + 0xb72`
                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RSP s = word_sub stackpointer (word 104) /\
                      read RAX s = grc /\ read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                      read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                      ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                             fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                      (vm_mem:A->x86state->bool) (stg:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0x896`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub (stackpointer:int64) (word 112) /\
                        read (memory :> bytes64 (word_sub (stackpointer:int64) (word 112))) s = word (pc + 0xb72) /\
                        read RDI s = vm /\ read RSI s = ext /\ read RDX s = guards /\
                        read RCX s = nguards /\ read R8 s = out_fail /\
                        read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                        ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                               fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                        (vm_mem:A->x86state->bool) (st_s:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                    UNPACK_DSE_NONOVERLAP_TAC THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                      check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                    ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x111)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 273 = pc + 2887`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--5) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (6--10) THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    TRY_CONJS_TAC [
                      PRESERVE_EXT_BYTES_TAC;
                      EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
                      EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 316 = pc + 2930`];
                      ALL_TAC
                    ] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                    TRY (DSE_RO_PRES THEN NO_TAC) THEN
                    TRY (DSE_VM_PRES THEN NO_TAC) THEN
                    STACK_MAYCHANGE_TAC `688`;
                    (* Direct call to decide_guards_ext via contract *)
                    UNPACK_DSE_NONOVERLAP_TAC THEN
                    GHOST_INTRO_TAC `r13_g:int64` `read R13` THEN
                    GHOST_INTRO_TAC `r14_g:int64` `read R14` THEN
                    GHOST_INTRO_TAC `r15_g:int64` `read R15` THEN
                    FIRST_ASSUM (fun cth ->
                      if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_decide_guards_ext_contract")) (concl cth) then
                        let gc = MP (SPECL [`st_s:A`; `out_fail0:int64`; `word_sub (stackpointer:int64) (word 112)`;
                                            `word (pc + 0xb72):int64`;
                                            `vm:int64`; `step:int64`; `out_fail:int64`; `r13_g:int64`; `r14_g:int64`; `r15_g:int64`]
                                           (REWRITE_RULE[ext_decide_guards_ext_contract] cth))
                                    (ASSUME `~(nguards:int64 = word 0)`) in
                        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE gc))
                      else fail()) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
                      REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
                      NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["grc"; "gw"; "gidx"; "stg"; "gr"] THEN
                      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (DSE_RO_PRES THEN NO_TAC) THEN
                      (ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
                        RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; EXT_MAYCHANGE_PAIR_BYTES_0; EXT_MAYCHANGE_BYTES_0]) THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                        FIRST_ASSUM (fun h ->
                          EVERY_ASSUM (fun th ->
                            if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
                            then STRIP_ASSUME_TAC (MP th h)
                            else ALL_TAC)) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(out_fail:int64 = word 0)`]) THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
                      ])
                    ]
                  ];
                  (* Dispatch grc at pc + 0xb72 *)
                  ASM_CASES_TAC `grc:int64 = word 1` THENL [
                    ASM_REWRITE_TAC[FST; SND] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0xc95`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub stackpointer (word 104) /\
                          read RBX s = vm /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                          (vm_mem:A->x86state->bool) (stg:A) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                      ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x13c)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 316 = pc + 2930`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 607 = pc + 3221`] THEN NO_TAC) THEN
                      TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                      TRY (DSE_VM_PRES THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `688`;
                      DSE_CALL_SIMPLE_EXIT_TAC TCALC_X86_DSE_EXIT_ADMITTED `stg:A`
                    ];
                    ASM_REWRITE_TAC[] THEN
                    DSE_GUARD_RC_DISPATCH_TAC ~ret_off:0x13c ~ok_abs:0xc95 ~is_bt:false
                      `grc:int64` `stg:A` `(if gw then word gidx else out_fail0):int64`
                  ]
                ]
              ];
              (* sr_rc != 1 -> .Ldse_check_rc *)
              ASM_REWRITE_TAC[FST; SND] THEN
              ENSURES_SEQUENCE_TAC `pc + 0xc88`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub stackpointer (word 104) /\
                    read RAX s = sr_rc /\ read RBX s = vm /\
                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                    (vm_mem:A->x86state->bool) (st_s:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                  check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x111)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 273 = pc + 2887`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 594 = pc + 3208`] THEN NO_TAC) THEN
                TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                TRY (DSE_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `688`;
                DSE_CALL_CHECK_RC_TAC `sr_rc:int64` `st_s:A`
              ]
            ]
          ] in
        (* Init at_tells (pc+0xae8 -> pc+0xb03), run TCALC_X86_DSE_AT_TELLS_LOOP *)
        ENSURES_SEQUENCE_TAC `pc + 0xb03`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub stackpointer (word 104) /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word 0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 96))) s = ntells /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
              ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                     fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
              (vm_mem:A->x86state->bool) (st_u:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
          UNPACK_DSE_NONOVERLAP_TAC THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
            check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_ds = pc + 0xa36` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x0b2)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 178 = pc + 2792`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--5) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 205 = pc + 2819`] THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (DSE_OUT_PRES THEN NO_TAC) THEN
          TRY (DSE_RO_PRES THEN NO_TAC) THEN
          TRY (DSE_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `688`;
          ASM_CASES_TAC `tr_rc:int64 = word 1` THENL [
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0xb3a`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub stackpointer (word 104) /\
                  read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                         fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                  (vm_mem:A->x86state->bool) (st_t:A) s` THEN
            CONJ_TAC THENL [
              MP_TAC (SPECL
                [`val (ntells:int64)`; `pc:num`; `vm:int64`; `ext:int64`; `step:int64`;
                 `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
                 `out_fail:int64`; `out_fail0:int64`;
                 `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                 `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                 `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`;
                 `fn_unify:int64`; `fn_undo:int64`;
                 `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
                 `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                 `capds:int64`; `capws:int64`; `capwtrail:int64`;
                 `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
                 `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
                 `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `0`; `st_u:A`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                TCALC_X86_DSE_AT_TELLS_LOOP) THEN
              ASM_REWRITE_TAC[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS;
                              LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
              MAP_EVERY UNABBREV_TAC ["tr_rc"; "st_t"; "tr"] THEN ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC;
              AT_AFTER_TELLS_TAC
            ];
            (* tr_rc != 1: TCALC_X86_DSE_AT_TELLS_LOOP exits directly! *)
            ASM_REWRITE_TAC[FST; SND] THEN
            MP_TAC (SPECL
              [`val (ntells:int64)`; `pc:num`; `vm:int64`; `ext:int64`; `step:int64`;
               `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
               `out_fail:int64`; `out_fail0:int64`;
               `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
               `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
               `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`;
               `fn_unify:int64`; `fn_undo:int64`;
               `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
               `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
               `capds:int64`; `capws:int64`; `capwtrail:int64`;
               `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
               `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
               `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `0`; `st_u:A`;
               `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
              TCALC_X86_DSE_AT_TELLS_LOOP) THEN
            ASM_REWRITE_TAC[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS;
                            LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
            MAP_EVERY UNABBREV_TAC ["tr_rc"; "st_t"; "tr"] THEN ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC
          ]
        ]);
        (* ==================== AskBeforeTells (ask_cut != 0) ==================== *)
        UNDISCH_TAC `~(ask_cut:int32 = word 0)` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `st_z = (set_ntold:A->int64->A) st_u (word 0)` THEN
        ABBREV_TAC `sr0:int64#A = (sep_f:A->int64#A) (st_z:A)` THEN
        ABBREV_TUPLE_TAC "sr0" ["sr0_rc"; "st_s0"] THEN
        (* Step B2.1: branch ask_cut!=0 -> pc+0xb9e, set vm->ntold=0, call separated_ext -> pc+0xbb6 *)
        ENSURES_SEQUENCE_TAC `pc + 0xbb6`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub stackpointer (word 104) /\
              read RAX s = sr0_rc /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
              ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                     fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
              (vm_mem:A->x86state->bool) (st_s0:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x3a7`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 112) /\
                read (memory :> bytes64 (word_sub (stackpointer:int64) (word 112))) s = word (pc + 0xbb6) /\
                read RDI s = vm /\ read RSI s = ext /\
                read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                       fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                (vm_mem:A->x86state->bool) (st_z:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0xba9`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub stackpointer (word 104) /\
                  read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                         fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                  (vm_mem:A->x86state->bool) (st_z:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
              UNPACK_DSE_NONOVERLAP_TAC THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_ds = pc + 0xa36` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x0b2)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 178 = pc + 2792`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC [3] THEN
              ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "st_z" THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 371 = pc + 2985`] THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (DSE_OUT_PRES THEN NO_TAC) THEN
              TRY (DSE_RO_PRES THEN NO_TAC) THEN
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
              STACK_MAYCHANGE_TAC `688`;
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
              UNPACK_DSE_NONOVERLAP_TAC THEN
              ABBREV_TAC `pc_ds = pc + 0xa36` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x173)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 371 = pc + 2985`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--3) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              TRY_CONJS_TAC [
                PRESERVE_EXT_BYTES_TAC;
                EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
                EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 384 = pc + 2998`];
                ALL_TAC
              ] THEN
              REPEAT CONJ_TAC THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (DSE_OUT_PRES THEN NO_TAC) THEN
              TRY (DSE_RO_PRES THEN NO_TAC) THEN
              TRY (DSE_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `688`
            ];
            (* Direct call separated_ext *)
            UNPACK_DSE_NONOVERLAP_TAC THEN
            GHOST_INTRO_TAC `r13_g:int64` `read R13` THEN
            GHOST_INTRO_TAC `r14_g:int64` `read R14` THEN
            GHOST_INTRO_TAC `r15_g:int64` `read R15` THEN
            FIRST_ASSUM (fun cth ->
              if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_separated_ext_contract")) (concl cth) then
                let sc = SPECL [`st_z:A`; `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0xbb6):int64`;
                                `vm:int64`; `step:int64`; `out_fail:int64`; `r13_g:int64`; `r14_g:int64`; `r15_g:int64`]
                               (REWRITE_RULE[ext_separated_ext_contract] cth) in
                MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE sc))
              else fail()) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS] THEN
              REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS]) THEN
              NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["sr0_rc"; "st_s0"; "sr0"] THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (DSE_OUT_PRES THEN NO_TAC) THEN
              DSE_RO_PRES
            ]
          ];
          (* Branch on sr0_rc = 1 *)
          ASM_CASES_TAC `sr0_rc:int64 = word 1` THENL [
            ASM_REWRITE_TAC[] THEN
            ABBREV_TAC `gr = if nguards:int64 = word 0 then (word 1:int64, F, 0, st_s0:A) else guards_f st_s0` THEN
            ABBREV_TUPLE_TAC "gr" ["grc"; "gw"; "gidx"; "stg"] THEN
            (let BT_AFTER_GUARDS_TAC =
              (* At pc + 0xc05 (.Ldse_bt_apart) with stg: restore ntold -> optional activate_apart -> bt_tells -> sep *)
              ABBREV_TAC `st_r = (set_ntold:A->int64->A) stg entry_ntold` THEN
              ABBREV_TAC `ar:int64#A = if ~(napart:int64 = word 0) then (apart_f:A->int64#A) (st_r:A) else (word 1:int64, st_r)` THEN
              ABBREV_TUPLE_TAC "ar" ["ar_rc"; "st_a"] THEN
              let BT_AFTER_APART_TAC =
                (* At pc + 0xc31 with st_a: init bt_tells -> run TCALC_X86_DSE_BT_TELLS_LOOP -> sep -> exit *)
                ABBREV_TAC `tr = dse_unify_seq (val (ntells:int64)) unify_f tell_l tell_r 0 (st_a:A)` THEN
                ABBREV_TUPLE_TAC "tr" ["tr_rc"; "st_t"] THEN
                ENSURES_SEQUENCE_TAC `pc + 0xc42`
                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RSP s = word_sub stackpointer (word 104) /\
                      read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                      read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word 0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 96))) s = ntells /\
                      read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                      ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                             fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                      (vm_mem:A->x86state->bool) (st_a:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                  UNPACK_DSE_NONOVERLAP_TAC THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                    check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                  ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1fb)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 507 = pc + 3121`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--3) THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 524 = pc + 3138`] THEN NO_TAC) THEN
                  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                  TRY (DSE_RO_PRES THEN NO_TAC) THEN
                  TRY (DSE_VM_PRES THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `688`;
                  ASM_CASES_TAC `tr_rc:int64 = word 1` THENL [
                    ASM_REWRITE_TAC[] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0xc75`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub stackpointer (word 104) /\
                          read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                          ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                                 fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                          (vm_mem:A->x86state->bool) (st_t:A) s` THEN
                    CONJ_TAC THENL [
                      MP_TAC (SPECL
                        [`val (ntells:int64)`; `pc:num`; `vm:int64`; `ext:int64`; `step:int64`;
                         `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
                         `out_fail:int64`; `(if gw then word gidx else out_fail0):int64`;
                         `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                         `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                         `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`;
                         `fn_unify:int64`; `fn_undo:int64`;
                         `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
                         `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                         `capds:int64`; `capws:int64`; `capwtrail:int64`;
                         `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
                         `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
                         `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `0`; `st_a:A`;
                         `stackpointer:int64`; `returnaddress:int64`;
                         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                        TCALC_X86_DSE_BT_TELLS_LOOP) THEN
                      ASM_REWRITE_TAC[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS;
                                      LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
                      MAP_EVERY UNABBREV_TAC ["tr_rc"; "st_t"; "tr"] THEN ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC;
                      (* Final separated_ext at pc + 0xc75 -> pc + 0xc82 -> admitted or check_rc *)
                      ABBREV_TAC `sr1:int64#A = (sep_f:A->int64#A) (st_t:A)` THEN
                      ABBREV_TUPLE_TAC "sr1" ["sr1_rc"; "st_s1"] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0xc82`
                       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                            read RSP s = word_sub stackpointer (word 104) /\
                            read RAX s = sr1_rc /\ read RBX s = vm /\
                            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                            (vm_mem:A->x86state->bool) (st_s1:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_SEQUENCE_TAC `pc + 0x3a7`
                         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                              read RSP s = word_sub (stackpointer:int64) (word 112) /\
                              read (memory :> bytes64 (word_sub (stackpointer:int64) (word 112))) s = word (pc + 0xc82) /\
                              read RDI s = vm /\ read RSI s = ext /\
                              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                              (vm_mem:A->x86state->bool) (st_t:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                          UNPACK_DSE_NONOVERLAP_TAC THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                            check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                          ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x23f)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 575 = pc + 3189`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--3) THEN
                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_EXT_BYTES_TAC;
                            EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
                            EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 588 = pc + 3202`];
                            ALL_TAC
                          ] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                          TRY (DSE_VM_PRES THEN NO_TAC) THEN
                          STACK_MAYCHANGE_TAC `688`;
                          UNPACK_DSE_NONOVERLAP_TAC THEN
                          GHOST_INTRO_TAC `r13_g:int64` `read R13` THEN
                          GHOST_INTRO_TAC `r14_g:int64` `read R14` THEN
                          GHOST_INTRO_TAC `r15_g:int64` `read R15` THEN
                          FIRST_ASSUM (fun cth ->
                            if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_separated_ext_contract")) (concl cth) then
                              let sc = SPECL [`st_t:A`; `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0xc82):int64`;
                                              `vm:int64`; `step:int64`; `out_fail:int64`; `r13_g:int64`; `r14_g:int64`; `r15_g:int64`]
                                             (REWRITE_RULE[ext_separated_ext_contract] cth) in
                              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE sc))
                            else fail()) THEN
                          REPEAT CONJ_TAC THENL [
                            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                            NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS] THEN
                            REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                            RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS]) THEN
                            NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["sr1_rc"; "st_s1"; "sr1"] THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            DSE_OUT_PRES
                          ]
                        ];
                        ASM_CASES_TAC `sr1_rc:int64 = word 1` THENL [
                          ASM_REWRITE_TAC[FST; SND] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0xc95`
                           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                read RSP s = word_sub stackpointer (word 104) /\
                                read RBX s = vm /\
                                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                                (vm_mem:A->x86state->bool) (st_s1:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                            ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x24c)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 588 = pc + 3202`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 607 = pc + 3221`] THEN NO_TAC) THEN
                            TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                            TRY (DSE_VM_PRES THEN NO_TAC) THEN
                            STACK_MAYCHANGE_TAC `688`;
                            DSE_CALL_SIMPLE_EXIT_TAC TCALC_X86_DSE_EXIT_ADMITTED `st_s1:A`
                          ];
                          ASM_REWRITE_TAC[FST; SND] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0xc88`
                           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                read RSP s = word_sub stackpointer (word 104) /\
                                read RAX s = sr1_rc /\ read RBX s = vm /\
                                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                                (vm_mem:A->x86state->bool) (st_s1:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                            ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x24c)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 588 = pc + 3202`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 594 = pc + 3208`] THEN NO_TAC) THEN
                            TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                            TRY (DSE_VM_PRES THEN NO_TAC) THEN
                            STACK_MAYCHANGE_TAC `688`;
                            DSE_CALL_CHECK_RC_TAC `sr1_rc:int64` `st_s1:A`
                          ]
                        ]
                      ]
                    ];
                    (* tr_rc != 1 in AskBeforeTells *)
                    ASM_REWRITE_TAC[FST; SND] THEN
                    MP_TAC (SPECL
                      [`val (ntells:int64)`; `pc:num`; `vm:int64`; `ext:int64`; `step:int64`;
                       `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
                       `out_fail:int64`; `(if gw then word gidx else out_fail0):int64`;
                       `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
                       `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                       `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`;
                       `fn_unify:int64`; `fn_undo:int64`;
                       `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
                       `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
                       `capds:int64`; `capws:int64`; `capwtrail:int64`;
                       `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
                       `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
                       `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `0`; `st_a:A`;
                       `stackpointer:int64`; `returnaddress:int64`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                      TCALC_X86_DSE_BT_TELLS_LOOP) THEN
                    ASM_REWRITE_TAC[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS;
                                    LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
                    MAP_EVERY UNABBREV_TAC ["tr_rc"; "st_t"; "tr"] THEN ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC
                  ]
                ] in
              (* Execute pc + 0xc05 (restore ntold) -> pc + 0xc11 -> optional activate_apart *)
              ENSURES_SEQUENCE_TAC `pc + 0xc11`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub stackpointer (word 104) /\
                    read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                    ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                           fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                    (vm_mem:A->x86state->bool) (st_r:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                UNPACK_DSE_NONOVERLAP_TAC THEN
                ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1cf)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 463 = pc + 3077`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                ENSURES_FINAL_STATE_TAC THEN UNABBREV_TAC "st_r" THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 475 = pc + 3089`] THEN NO_TAC) THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                TRY (DSE_RO_PRES THEN NO_TAC) THEN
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
                STACK_MAYCHANGE_TAC `688`;
                ASM_CASES_TAC `napart:int64 = word 0` THENL [
                  SUBGOAL_THEN `ar_rc:int64 = word 1 /\ st_a:A = st_r` STRIP_ASSUME_TAC THENL
                  [MAP_EVERY UNABBREV_TAC ["ar_rc"; "st_a"; "ar"] THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
                  REWRITE_TAC[ASSUME `ar_rc:int64 = word 1`] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0xc31`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub stackpointer (word 104) /\
                        read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                        ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                               fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                        (vm_mem:A->x86state->bool) (st_a:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                      check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                    ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1db)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 475 = pc + 3089`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--3) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 507 = pc + 3121`] THEN NO_TAC) THEN
                    TRY (DSE_RO_PRES THEN NO_TAC) THEN
                    TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                    TRY (DSE_VM_PRES THEN NO_TAC) THEN
                    STACK_MAYCHANGE_TAC `688`;
                    BT_AFTER_APART_TAC
                  ];
                  (* napart != 0: call activate_apart -> pc + 0xc2b *)
                  ENSURES_SEQUENCE_TAC `pc + 0xc2b`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub stackpointer (word 104) /\
                        read RAX s = ar_rc /\ read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                        ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                               fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                        (vm_mem:A->x86state->bool) (st_a:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc + 0x4b8`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub (stackpointer:int64) (word 112) /\
                          read (memory :> bytes64 (word_sub (stackpointer:int64) (word 112))) s = word (pc + 0xc2b) /\
                          read RDI s = vm /\ read RSI s = ext /\ read RDX s = apart /\ read RCX s = napart /\
                          read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                          ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                                 fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                          (vm_mem:A->x86state->bool) (st_r:A) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                      UNPACK_DSE_NONOVERLAP_TAC THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                        check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                      ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1db)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 475 = pc + 3089`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--3) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (4--7) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      TRY_CONJS_TAC [
                        PRESERVE_EXT_BYTES_TAC;
                        EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
                        EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 501 = pc + 3115`];
                        ALL_TAC
                      ] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                      TRY (DSE_RO_PRES THEN NO_TAC) THEN
                      TRY (DSE_VM_PRES THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `688`;
                      UNPACK_DSE_NONOVERLAP_TAC THEN
                      GHOST_INTRO_TAC `r13_g:int64` `read R13` THEN
                      GHOST_INTRO_TAC `r14_g:int64` `read R14` THEN
                      GHOST_INTRO_TAC `r15_g:int64` `read R15` THEN
                      FIRST_ASSUM (fun cth ->
                        if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_activate_apart_contract")) (concl cth) then
                          let ac = MP (SPECL [`st_r:A`; `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0xc2b):int64`;
                                              `vm:int64`; `step:int64`; `out_fail:int64`; `r13_g:int64`; `r14_g:int64`; `r15_g:int64`]
                                             (REWRITE_RULE[ext_activate_apart_contract] cth))
                                      (ASSUME `~(napart:int64 = word 0)`) in
                          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE ac))
                        else fail()) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS] THEN
                        REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS]) THEN
                        NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["ar_rc"; "st_a"; "ar"] THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                        DSE_RO_PRES
                      ]
                    ];
                    ASM_CASES_TAC `ar_rc:int64 = word 1` THENL [
                      ASM_REWRITE_TAC[] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0xc31`
                       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                            read RSP s = word_sub stackpointer (word 104) /\
                            read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                            ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                                   fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                            (vm_mem:A->x86state->bool) (st_a:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                        ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1f5)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 501 = pc + 3115`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 507 = pc + 3121`] THEN NO_TAC) THEN
                        TRY (DSE_RO_PRES THEN NO_TAC) THEN
                        TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                        TRY (DSE_VM_PRES THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `688`;
                        BT_AFTER_APART_TAC
                      ];
                      ASM_REWRITE_TAC[FST; SND] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0xc88`
                       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                            read RSP s = word_sub stackpointer (word 104) /\
                            read RAX s = ar_rc /\ read RBX s = vm /\
                            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                            (vm_mem:A->x86state->bool) (st_a:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                          check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                        ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1f5)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 501 = pc + 3115`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 594 = pc + 3208`] THEN NO_TAC) THEN
                        TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                        TRY (DSE_VM_PRES THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `688`;
                        DSE_CALL_CHECK_RC_TAC `ar_rc:int64` `st_a:A`
                      ]
                    ]
                  ]
                ]
              ] in
            (* Step B2.2: optional guards at pc + 0xbb6 -> pc + 0xc05 or exit *)
            ASM_CASES_TAC `nguards:int64 = word 0` THENL [
              SUBGOAL_THEN `grc:int64 = word 1 /\ ~gw /\ gidx = 0 /\ stg:A = st_s0` STRIP_ASSUME_TAC THENL
              [MAP_EVERY UNABBREV_TAC ["grc"; "gw"; "gidx"; "stg"; "gr"] THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
              REWRITE_TAC[ASSUME `grc:int64 = word 1`] THEN
              ENSURES_SEQUENCE_TAC `pc + 0xc05`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub stackpointer (word 104) /\
                    read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                    ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                           fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                    (vm_mem:A->x86state->bool) (stg:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                  check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x180)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 384 = pc + 2998`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--5) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 463 = pc + 3077`] THEN NO_TAC) THEN
                TRY (DSE_RO_PRES THEN NO_TAC) THEN
                TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                TRY (DSE_VM_PRES THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `688`;
                BT_AFTER_GUARDS_TAC
              ];
              (* nguards != 0 -> call decide_guards_ext -> pc + 0xbdd *)
              ENSURES_SEQUENCE_TAC `pc + 0xbdd`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub stackpointer (word 104) /\
                    read RAX s = grc /\ read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                    ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                           fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                    (vm_mem:A->x86state->bool) (stg:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_SEQUENCE_TAC `pc + 0x896`
                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RSP s = word_sub (stackpointer:int64) (word 112) /\
                      read (memory :> bytes64 (word_sub (stackpointer:int64) (word 112))) s = word (pc + 0xbdd) /\
                      read RDI s = vm /\ read RSI s = ext /\ read RDX s = guards /\
                      read RCX s = nguards /\ read R8 s = out_fail /\
                      read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                      read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                      ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                             fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                      (vm_mem:A->x86state->bool) (st_s0:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                  UNPACK_DSE_NONOVERLAP_TAC THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                    check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
                  ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x180)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 384 = pc + 2998`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (3--5) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (6--10) THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  TRY_CONJS_TAC [
                    PRESERVE_EXT_BYTES_TAC;
                    EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
                    EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 423 = pc + 3037`];
                    ALL_TAC
                  ] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                  TRY (DSE_RO_PRES THEN NO_TAC) THEN
                  TRY (DSE_VM_PRES THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `688`;
                  UNPACK_DSE_NONOVERLAP_TAC THEN
                  GHOST_INTRO_TAC `r13_g:int64` `read R13` THEN
                  GHOST_INTRO_TAC `r14_g:int64` `read R14` THEN
                  GHOST_INTRO_TAC `r15_g:int64` `read R15` THEN
                  FIRST_ASSUM (fun cth ->
                    if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_decide_guards_ext_contract")) (concl cth) then
                      let gc = MP (SPECL [`st_s0:A`; `out_fail0:int64`; `word_sub (stackpointer:int64) (word 112)`;
                                          `word (pc + 0xbdd):int64`;
                                          `vm:int64`; `step:int64`; `out_fail:int64`; `r13_g:int64`; `r14_g:int64`; `r15_g:int64`]
                                         (REWRITE_RULE[ext_decide_guards_ext_contract] cth))
                                  (ASSUME `~(nguards:int64 = word 0)`) in
                      MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE gc))
                    else fail()) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                    NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; SOME_FLAGS] THEN
                    REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; SOME_FLAGS]) THEN
                    NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["grc"; "gw"; "gidx"; "stg"; "gr"] THEN
                    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (DSE_RO_PRES THEN NO_TAC) THEN
                    (ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
                      RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; EXT_MAYCHANGE_PAIR_BYTES_0; EXT_MAYCHANGE_BYTES_0]) THEN
                      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                      FIRST_ASSUM (fun h ->
                        EVERY_ASSUM (fun th ->
                          if is_imp (concl th) && fst (dest_imp (concl th)) = concl h
                          then STRIP_ASSUME_TAC (MP th h)
                          else ALL_TAC)) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `~(out_fail:int64 = word 0)`]) THEN
                      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
                    ])
                  ]
                ];
                ASM_CASES_TAC `grc:int64 = word 1` THENL [
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0xc05`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub stackpointer (word 104) /\
                        read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = if gw then word gidx else out_fail0) /\
                        ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                               fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
                        (vm_mem:A->x86state->bool) (stg:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
                    ABBREV_TAC `pc_ds = pc + 0xa36` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1a7)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 423 = pc + 3037`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 463 = pc + 3077`] THEN NO_TAC) THEN
                    TRY (DSE_RO_PRES THEN NO_TAC) THEN
                    TRY (DSE_OUT_PRES THEN NO_TAC) THEN
                    TRY (DSE_VM_PRES THEN NO_TAC) THEN
                    STACK_MAYCHANGE_TAC `688`;
                    BT_AFTER_GUARDS_TAC
                  ];
                  ASM_REWRITE_TAC[] THEN
                  DSE_GUARD_RC_DISPATCH_TAC ~ret_off:0x1a7 ~ok_abs:0xc05 ~is_bt:true
                    `grc:int64` `stg:A` `(if gw then word gidx else out_fail0):int64`
                ]
              ]
            ]);
            (* sr0_rc != 1 -> .Ldse_check_rc *)
            ASM_REWRITE_TAC[FST; SND] THEN
            ENSURES_SEQUENCE_TAC `pc + 0xc88`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub stackpointer (word 104) /\
                  read RAX s = sr0_rc /\ read RBX s = vm /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
                  (vm_mem:A->x86state->bool) (st_s0:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
                check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_ds = pc + 0xa36` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x180)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 384 = pc + 2998`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 594 = pc + 3208`] THEN NO_TAC) THEN
              TRY (DSE_OUT_PRES THEN NO_TAC) THEN
              TRY (DSE_VM_PRES THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `688`;
              DSE_CALL_CHECK_RC_TAC `sr0_rc:int64` `st_s0:A`
            ]
          ]
        ]
      ] in
    ENSURES_SEQUENCE_TAC `pc + 0xaae`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub stackpointer (word 104) /\
          read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
          read (memory :> bytes64 (word_sub stackpointer (word 104))) s = word 0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 96))) s = nuse /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
          ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                 fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
          (vm_mem:A->x86state->bool) (st_pre:A) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
      UNPACK_DSE_NONOVERLAP_TAC THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
        check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_ds = pc + 0xa36` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x067)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 103 = pc + 2717`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--3) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 120 = pc + 2734`] THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (DSE_OUT_PRES THEN NO_TAC) THEN
      TRY (DSE_RO_PRES THEN NO_TAC) THEN
      TRY (DSE_VM_PRES THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `688`;
      ASM_CASES_TAC `ur_rc:int64 = word 1` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0xae8`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub stackpointer (word 104) /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
              ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                     fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
              (vm_mem:A->x86state->bool) (st_u:A) s` THEN
        CONJ_TAC THENL [
          MP_TAC (SPECL
            [`val (nuse:int64)`; `pc:num`; `vm:int64`; `ext:int64`; `step:int64`;
             `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
             `out_fail:int64`; `out_fail0:int64`;
             `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
             `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
             `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`;
             `fn_unify:int64`; `fn_undo:int64`;
             `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
             `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
             `capds:int64`; `capws:int64`; `capwtrail:int64`;
             `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
             `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
             `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `0`; `st_pre:A`;
             `stackpointer:int64`; `returnaddress:int64`;
             `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
            TCALC_X86_DSE_USE_LOOP) THEN
          ASM_REWRITE_TAC[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS;
                          LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
          MAP_EVERY UNABBREV_TAC ["ur_rc"; "st_u"; "ur"] THEN ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC;
          AFTER_USES_TAC
        ];
        (* ur_rc != 1: TCALC_X86_DSE_USE_LOOP exits directly! *)
        ASM_REWRITE_TAC[FST; SND] THEN
        MP_TAC (SPECL
          [`val (nuse:int64)`; `pc:num`; `vm:int64`; `ext:int64`; `step:int64`;
           `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`; `apart:int64`;
           `out_fail:int64`; `out_fail0:int64`;
           `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen_buf:int64`; `work:int64`; `pairs:int64`;
           `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
           `nuse:int64`; `ntells:int64`; `nguards:int64`; `napart:int64`; `ask_cut:int32`;
           `fn_unify:int64`; `fn_undo:int64`;
           `pat_fn:num->int32`; `lab_fn:num->int32`; `tell_l:num->int32`; `tell_r:num->int32`;
           `nnodes:num`; `capbind:num`; `capenv:num`; `captrail:int64`; `capwork:int64`; `mask:int64`;
           `capds:int64`; `capws:int64`; `capwtrail:int64`;
           `vm_mem:A->x86state->bool`; `unify_f:A->int32->int32->int64#A`; `undo_f:A->int64->A`;
           `set_fuel:A->int64->A`; `set_ntold:A->int64->A`;
           `entry_mark:int64`; `entry_fuel:int64`; `entry_ntold:int64`; `0`; `st_pre:A`;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
          TCALC_X86_DSE_USE_LOOP) THEN
        ASM_REWRITE_TAC[dse_write_frame; ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS;
                        LET_DEF; LET_END_DEF; SUB_0; LE_0] THEN
        MAP_EVERY UNABBREV_TAC ["ur_rc"; "st_u"; "ur"] THEN ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC
      ]
    ] in
  ASM_CASES_TAC `ask_cut:int32 = word 0 /\ ~(napart:int64 = word 0)` THENL [
    (* Pre-phase calls activate_apart -> pc + 0xa93 -> pc + 0xa9d or check_rc *)
    FIRST_ASSUM (STRIP_ASSUME_TAC) THEN
    ENSURES_SEQUENCE_TAC `pc + 0xa93`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub stackpointer (word 104) /\
          read RAX s = pre_rc /\ read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
          ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                 fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
          (vm_mem:A->x86state->bool) (st_pre:A) s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x4b8`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 112) /\
            read (memory :> bytes64 (word_sub (stackpointer:int64) (word 112))) s = word (pc + 0xa93) /\
            read RDI s = vm /\ read RSI s = ext /\ read RDX s = apart /\ read RCX s = napart /\
            read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
            ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                   fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
            (vm_mem:A->x86state->bool) (st0:A) s` THEN
      CONJ_TAC THENL [
        STEP_PROLOGUE_TO_A9D THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--19) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (20--22) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (23--26) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        TRY_CONJS_TAC [
          PRESERVE_EXT_BYTES_TAC;
          EXPAND_TAC "pc_ds" THEN WORD_PC_TAC;
          EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 93 = pc + 2707`];
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (DSE_OUT_PRES THEN NO_TAC) THEN
        TRY (DSE_RO_PRES THEN NO_TAC) THEN
        TRY (DSE_VM_PRES THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `688`;
        UNPACK_DSE_NONOVERLAP_TAC THEN
        GHOST_INTRO_TAC `r13_g:int64` `read R13` THEN
        GHOST_INTRO_TAC `r14_g:int64` `read R14` THEN
        GHOST_INTRO_TAC `r15_g:int64` `read R15` THEN
        FIRST_ASSUM (fun cth ->
          if can (find_term (fun t -> is_const t && fst (dest_const t) = "ext_activate_apart_contract")) (concl cth) then
            let ac = MP (SPECL [`st0:A`; `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0xa93):int64`;
                                `vm:int64`; `step:int64`; `out_fail:int64`; `r13_g:int64`; `r14_g:int64`; `r15_g:int64`]
                               (REWRITE_RULE[ext_activate_apart_contract] cth))
                        (ASSUME `~(napart:int64 = word 0)`) in
            MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE ac))
          else fail()) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS] THEN
          REWRITE_TAC (stack_frame_rews `688`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[ext_core_ws_frame; ext_ds_watch_frame; SOME_FLAGS]) THEN
          NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["pre_rc"; "st_pre"; "pre"] THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (DSE_OUT_PRES THEN NO_TAC) THEN
          DSE_RO_PRES
        ]
      ];
      ASM_CASES_TAC `pre_rc:int64 = word 1` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0xa9d`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub stackpointer (word 104) /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
              ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                     fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
              (vm_mem:A->x86state->bool) (st_pre:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
          ABBREV_TAC `pc_ds = pc + 0xa36` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x05d)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 93 = pc + 2707`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 103 = pc + 2717`] THEN NO_TAC) THEN
          TRY (DSE_RO_PRES THEN NO_TAC) THEN
          TRY (DSE_OUT_PRES THEN NO_TAC) THEN
          TRY (DSE_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `688`;
          AFTER_PRE_TAC
        ];
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0xc88`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub stackpointer (word 104) /\
              read RAX s = pre_rc /\ read RBX s = vm /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add ext (word 56))) s = fn_undo /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
              (vm_mem:A->x86state->bool) (st_pre:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_DECIDE_STEP) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_decide_step_ro_mem] o
            check (fun th -> can (find_term ((=) `ext_decide_step_ro_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_ds = pc + 0xa36` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x05d)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 93 = pc + 2707`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 594 = pc + 3208`] THEN NO_TAC) THEN
          TRY (DSE_OUT_PRES THEN NO_TAC) THEN
          TRY (DSE_VM_PRES THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `688`;
          DSE_CALL_CHECK_RC_TAC `pre_rc:int64` `st_pre:A`
        ]
      ]
    ];
    (* Pre-phase skipped: either ask_cut != 0 or napart = 0 -> straight to pc + 0xa9d *)
    SUBGOAL_THEN `pre_rc:int64 = word 1 /\ st_pre:A = st0` STRIP_ASSUME_TAC THENL
    [MAP_EVERY UNABBREV_TAC ["pre_rc"; "st_pre"; "pre"] THEN ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `pre_rc:int64 = word 1`] THEN
    ENSURES_SEQUENCE_TAC `pc + 0xa9d`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub stackpointer (word 104) /\
          read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = ext /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_mark /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = entry_ntold /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
          ext_decide_step_ro_mem ext step pat lab tells guards apart nuse ntells nguards napart ask_cut
                                 fn_unify fn_undo pat_fn lab_fn tell_l tell_r s /\
          (vm_mem:A->x86state->bool) (st_pre:A) s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `ask_cut:int32 = word 0` THENL [
        SUBGOAL_THEN `napart:int64 = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        STEP_PROLOGUE_TO_A9D THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--19) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (20--22) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 103 = pc + 2717`] THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (DSE_OUT_PRES THEN NO_TAC) THEN
        TRY (DSE_RO_PRES THEN NO_TAC) THEN
        TRY (DSE_VM_PRES THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `688`;
        STEP_PROLOGUE_TO_A9D THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXT_EXEC (1--19) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 2614) + 103 = pc + 2717`] THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `688`)) THEN REWRITE_TAC (stack_frame_rews `688`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (DSE_OUT_PRES THEN NO_TAC) THEN
        TRY (DSE_RO_PRES THEN NO_TAC) THEN
        TRY (DSE_VM_PRES THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `688`
      ];
      AFTER_PRE_TAC
    ]
  ]);;

(* ========================================================================= *)
(* Top-level Strict Vericore Soundness & Rollback Contract Theorem           *)
(* ========================================================================= *)

let TCALC_X86_DECIDE_STEP_EXT_VERICORE_SOUND = prove
 (`!vm_ntrail vm_fuel vm_ntold set_fuel set_ntold
    unify_f undo_f apart_f sep_f guards_f
    pat_fn lab_fn tell_l tell_r nuse ntells nguards napart ask_cut (st0:A).
     let res = decide_step_ext_spec vm_ntrail vm_fuel vm_ntold set_fuel set_ntold
                 unify_f undo_f apart_f sep_f guards_f
                 pat_fn lab_fn tell_l tell_r nuse ntells nguards napart ask_cut st0 in
     (?st_mid. SND (SND (SND res)) = set_ntold st_mid (vm_ntold st0)) /\
     (~(FST res = word 1) /\ ~(FST res = word 0) /\
      ~(FST res = word 0xffffffffffffffff) /\ ~(FST res = word 0xfffffffffffffffe) /\
      ~(FST res = word 0xfffffffffffffff8)
      ==> ?st_pre_rb.
            SND (SND (SND res)) =
              set_ntold (set_fuel (undo_f st_pre_rb (vm_ntrail st0)) (vm_fuel st0)) (vm_ntold st0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
  REWRITE_TAC[decide_step_ext_spec; dse_finish_rc; dse_finish_guard_rc; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL [
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN MESON_TAC[];
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]
  ]);;

Printf.printf "[PROVED] TCALC_X86_DECIDE_STEP_EXT_CORRECT (off=0xa36, 775B) + VERICORE_SOUND\n%!";;
