(* ========================================================================= *)
(* HOL Light / s2n-bignum verification of Slices 23..27 of                   *)
(* build/tcalc_x86_ho.o ([0x279f .. 0x2e28), 1,673 bytes):                   *)
(*   Slice 23: [0x279f .. 0x289e) (255B, .Lho_eval_arith)                    *)
(*   Slice 24: [0x289e .. 0x28cb) ( 45B, .Lho_bsearch_u64)                   *)
(*   Slice 25: [0x28cb .. 0x2aa7) (476B, .Lho_guard_scan)                    *)
(*   Slice 26: [0x2aa7 .. 0x2c18) (369B, .Lho_decide_guards)                 *)
(*   Slice 27: [0x2c18 .. 0x2e28) (528B, tcalc_x86_ho_decide_step)           *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Slice 23: .Lho_eval_arith [0x279f .. 0x289e) (255 bytes)                  *)
(* ========================================================================= *)

let tcalc_x86_ho_eval_arith_mc =
  assert_elf_slice "tcalc_x86_ho_eval_arith_mc" tcalc_x86_core_object 0x279f
[
  0x53;                                                (* 0x279f (+0x000): push   %rbx *)
  0x55;                                                (* 0x27a0 (+0x001): push   %rbp *)
  0x41; 0x54;                                          (* 0x27a1 (+0x002): push   %r12 *)
  0x41; 0x55;                                          (* 0x27a3 (+0x004): push   %r13 *)
  0x48; 0x83; 0xec; 0x08;                              (* 0x27a5 (+0x006): sub    $0x8,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x27a9 (+0x00a): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                                    (* 0x27ac (+0x00d): mov    %esi,%r12d *)
  0x48; 0x89; 0xd5;                                    (* 0x27af (+0x010): mov    %rdx,%rbp *)
  0x44; 0x89; 0xe0;                                    (* 0x27b2 (+0x013): mov    %r12d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                              (* 0x27b5 (+0x016): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                              (* 0x27b9 (+0x01a): shl    $0x3,%rax *)
  0x48; 0x03; 0x03;                                    (* 0x27bd (+0x01e): add    (%rbx),%rax *)
  0x80; 0x38; 0x00;                                    (* 0x27c0 (+0x021): cmpb   $0x0,(%rax) *)
  0x0f; 0x85; 0x8c; 0x00; 0x00; 0x00;                  (* 0x27c3 (+0x024): jne    0x2855 (+0x0b6) *)
  0x83; 0x78; 0x04; 0x02;                              (* 0x27c9 (+0x02a): cmpl   $0x2,0x4(%rax) *)
  0x0f; 0x85; 0x82; 0x00; 0x00; 0x00;                  (* 0x27cd (+0x02e): jne    0x2855 (+0x0b6) *)
  0x8b; 0x8b; 0xb4; 0x00; 0x00; 0x00;                  (* 0x27d3 (+0x034): mov    0xb4(%rbx),%ecx *)
  0x83; 0xf9; 0xff;                                    (* 0x27d9 (+0x03a): cmp    $0xffffffff,%ecx *)
  0x74; 0x77;                                          (* 0x27dc (+0x03d): je     0x2855 (+0x0b6) *)
  0x48; 0x39; 0x48; 0x18;                              (* 0x27de (+0x03f): cmp    %rcx,0x18(%rax) *)
  0x75; 0x71;                                          (* 0x27e2 (+0x043): jne    0x2855 (+0x0b6) *)
  0x44; 0x8b; 0x68; 0x08;                              (* 0x27e4 (+0x045): mov    0x8(%rax),%r13d *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x27e8 (+0x049): mov    0x8(%rbx),%rcx *)
  0x42; 0x8b; 0x34; 0xa9;                              (* 0x27ec (+0x04d): mov    (%rcx,%r13,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x27f0 (+0x051): mov    %rbx,%rdi *)
  0x31; 0xd2;                                          (* 0x27f3 (+0x054): xor    %edx,%edx *)
  0xe8; 0xc9; 0xe3; 0xff; 0xff;                        (* 0x27f5 (+0x056): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x27fa (+0x05b): test   %rax,%rax *)
  0x0f; 0x88; 0x90; 0x00; 0x00; 0x00;                  (* 0x27fd (+0x05e): js     0x2893 (+0x0f4) *)
  0x48; 0x8d; 0x0c; 0x80;                              (* 0x2803 (+0x064): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x2807 (+0x068): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x280b (+0x06c): add    (%rbx),%rcx *)
  0x80; 0x39; 0x01;                                    (* 0x280e (+0x06f): cmpb   $0x1,(%rcx) *)
  0x75; 0x7e;                                          (* 0x2811 (+0x072): jne    0x2891 (+0x0f2) *)
  0x4c; 0x8b; 0x61; 0x18;                              (* 0x2813 (+0x074): mov    0x18(%rcx),%r12 *)
  0x48; 0x8b; 0x4b; 0x08;                              (* 0x2817 (+0x078): mov    0x8(%rbx),%rcx *)
  0x42; 0x8b; 0x74; 0xa9; 0x04;                        (* 0x281b (+0x07c): mov    0x4(%rcx,%r13,4),%esi *)
  0x48; 0x89; 0xdf;                                    (* 0x2820 (+0x081): mov    %rbx,%rdi *)
  0x31; 0xd2;                                          (* 0x2823 (+0x084): xor    %edx,%edx *)
  0xe8; 0x99; 0xe3; 0xff; 0xff;                        (* 0x2825 (+0x086): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x282a (+0x08b): test   %rax,%rax *)
  0x78; 0x64;                                          (* 0x282d (+0x08e): js     0x2893 (+0x0f4) *)
  0x48; 0x8d; 0x0c; 0x80;                              (* 0x282f (+0x090): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x2833 (+0x094): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x2837 (+0x098): add    (%rbx),%rcx *)
  0x80; 0x39; 0x01;                                    (* 0x283a (+0x09b): cmpb   $0x1,(%rcx) *)
  0x75; 0x52;                                          (* 0x283d (+0x09e): jne    0x2891 (+0x0f2) *)
  0x48; 0x8b; 0x41; 0x18;                              (* 0x283f (+0x0a0): mov    0x18(%rcx),%rax *)
  0x4c; 0x01; 0xe0;                                    (* 0x2843 (+0x0a4): add    %r12,%rax *)
  0x70; 0x40;                                          (* 0x2846 (+0x0a7): jo     0x2888 (+0x0e9) *)
  0x48; 0x89; 0x45; 0x00;                              (* 0x2848 (+0x0a9): mov    %rax,0x0(%rbp) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;            (* 0x284c (+0x0ad): mov    $0x1,%rax *)
  0xeb; 0x3e;                                          (* 0x2853 (+0x0b4): jmp    0x2893 (+0x0f4) *)
  0x48; 0x89; 0xdf;                                    (* 0x2855 (+0x0b6): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                                    (* 0x2858 (+0x0b9): mov    %r12d,%esi *)
  0x31; 0xd2;                                          (* 0x285b (+0x0bc): xor    %edx,%edx *)
  0xe8; 0x61; 0xe3; 0xff; 0xff;                        (* 0x285d (+0x0be): call   0x0bc3 (.Lho_deref_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x2862 (+0x0c3): test   %rax,%rax *)
  0x78; 0x2c;                                          (* 0x2865 (+0x0c6): js     0x2893 (+0x0f4) *)
  0x48; 0x8d; 0x0c; 0x80;                              (* 0x2867 (+0x0c8): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                              (* 0x286b (+0x0cc): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                                    (* 0x286f (+0x0d0): add    (%rbx),%rcx *)
  0x80; 0x39; 0x01;                                    (* 0x2872 (+0x0d3): cmpb   $0x1,(%rcx) *)
  0x75; 0x1a;                                          (* 0x2875 (+0x0d6): jne    0x2891 (+0x0f2) *)
  0x48; 0x8b; 0x41; 0x18;                              (* 0x2877 (+0x0d8): mov    0x18(%rcx),%rax *)
  0x48; 0x89; 0x45; 0x00;                              (* 0x287b (+0x0dc): mov    %rax,0x0(%rbp) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;            (* 0x287f (+0x0e0): mov    $0x1,%rax *)
  0xeb; 0x0b;                                          (* 0x2886 (+0x0e7): jmp    0x2893 (+0x0f4) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;            (* 0x2888 (+0x0e9): mov    $-1,%rax *)
  0xeb; 0x02;                                          (* 0x288f (+0x0f0): jmp    0x2893 (+0x0f4) *)
  0x31; 0xc0;                                          (* 0x2891 (+0x0f2): xor    %eax,%eax *)
  0x48; 0x83; 0xc4; 0x08;                              (* 0x2893 (+0x0f4): add    $0x8,%rsp *)
  0x41; 0x5d;                                          (* 0x2897 (+0x0f8): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x2899 (+0x0fa): pop    %r12 *)
  0x5d;                                                (* 0x289b (+0x0fc): pop    %rbp *)
  0x5b;                                                (* 0x289c (+0x0fd): pop    %rbx *)
  0xc3                                                 (* 0x289d (+0x0fe): ret *)
];;

let TCALC_X86_HO_EVAL_ARITH_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_eval_arith_mc;;
let BYTES_LOADED_HO_EVAL_ARITH = prove_ho_slice_loaded 0x279f tcalc_x86_ho_eval_arith_mc;;
let HO_EVAL_ARITH_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x279f tcalc_x86_ho_eval_arith_mc;;

(* ========================================================================= *)
(* Slice 24: .Lho_bsearch_u64 [0x289e .. 0x28cb) (45 bytes)                  *)
(* ========================================================================= *)

let tcalc_x86_ho_bsearch_u64_mc =
  assert_elf_slice "tcalc_x86_ho_bsearch_u64_mc" tcalc_x86_core_object 0x289e
[
  0x31; 0xc9;                                          (* 0x289e (+0x000): xor    %ecx,%ecx *)
  0x48; 0x39; 0xf1;                                    (* 0x28a0 (+0x002): cmp    %rsi,%rcx *)
  0x73; 0x23;                                          (* 0x28a3 (+0x005): jae    0x28c8 (+0x02a) *)
  0x48; 0x8d; 0x04; 0x31;                              (* 0x28a5 (+0x007): lea    (%rcx,%rsi,1),%rax *)
  0x48; 0xd1; 0xe8;                                    (* 0x28a9 (+0x00b): shr    $1,%rax *)
  0x4c; 0x8b; 0x04; 0xc7;                              (* 0x28ac (+0x00e): mov    (%rdi,%rax,8),%r8 *)
  0x49; 0x39; 0xd0;                                    (* 0x28b0 (+0x012): cmp    %rdx,%r8 *)
  0x74; 0x0d;                                          (* 0x28b3 (+0x015): je     0x28c2 (+0x024) *)
  0x72; 0x05;                                          (* 0x28b5 (+0x017): jb     0x28bc (+0x01e) *)
  0x48; 0x89; 0xc6;                                    (* 0x28b7 (+0x019): mov    %rax,%rsi *)
  0xeb; 0xe4;                                          (* 0x28ba (+0x01c): jmp    0x28a0 (+0x002) *)
  0x48; 0x8d; 0x48; 0x01;                              (* 0x28bc (+0x01e): lea    0x1(%rax),%rcx *)
  0xeb; 0xde;                                          (* 0x28c0 (+0x022): jmp    0x28a0 (+0x002) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;                        (* 0x28c2 (+0x024): mov    $0x1,%eax *)
  0xc3;                                                (* 0x28c7 (+0x029): ret *)
  0x31; 0xc0;                                          (* 0x28c8 (+0x02a): xor    %eax,%eax *)
  0xc3                                                 (* 0x28ca (+0x02c): ret *)
];;

let TCALC_X86_HO_BSEARCH_U64_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_bsearch_u64_mc;;
let BYTES_LOADED_HO_BSEARCH_U64 = prove_ho_slice_loaded 0x289e tcalc_x86_ho_bsearch_u64_mc;;
let HO_BSEARCH_U64_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x289e tcalc_x86_ho_bsearch_u64_mc;;

(* ========================================================================= *)
(* Slice 25: .Lho_guard_scan [0x28cb .. 0x2aa7) (476 bytes)                  *)
(* ========================================================================= *)

let tcalc_x86_ho_guard_scan_mc =
  assert_elf_slice "tcalc_x86_ho_guard_scan_mc" tcalc_x86_core_object 0x28cb
[
  0x53;                                                (* 0x28cb (+0x000): push   %rbx *)
  0x55;                                                (* 0x28cc (+0x001): push   %rbp *)
  0x41; 0x54;                                          (* 0x28cd (+0x002): push   %r12 *)
  0x41; 0x55;                                          (* 0x28cf (+0x004): push   %r13 *)
  0x41; 0x56;                                          (* 0x28d1 (+0x006): push   %r14 *)
  0x41; 0x57;                                          (* 0x28d3 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                              (* 0x28d5 (+0x00a): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x28d9 (+0x00e): mov    %rdi,%rbx *)
  0x49; 0x89; 0xf4;                                    (* 0x28dc (+0x011): mov    %rsi,%r12 *)
  0x41; 0x8b; 0x04; 0x24;                              (* 0x28df (+0x014): mov    (%r12),%eax *)
  0x89; 0x44; 0x24; 0x04;                              (* 0x28e3 (+0x018): mov    %eax,0x4(%rsp) *)
  0x41; 0x8b; 0x44; 0x24; 0x08;                        (* 0x28e7 (+0x01c): mov    0x8(%r12),%eax *)
  0x89; 0x44; 0x24; 0x10;                              (* 0x28ec (+0x021): mov    %eax,0x10(%rsp) *)
  0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00;            (* 0x28f0 (+0x025): movl   $0x0,(%rsp) *)
  0x48; 0xc7; 0x44; 0x24; 0x08; 0x00; 0x00; 0x00; 0x00;(* 0x28f7 (+0x02c): movq   $0x0,0x8(%rsp) *)
  0x83; 0x7c; 0x24; 0x04; 0x09;                        (* 0x2900 (+0x035): cmpl   $0x9,0x4(%rsp) *)
  0x75; 0x14;                                          (* 0x2905 (+0x03a): jne    0x291b (+0x050) *)
  0x49; 0x83; 0x7c; 0x24; 0x10; 0x00;                  (* 0x2907 (+0x03c): cmpq   $0x0,0x10(%r12) *)
  0x74; 0x0c;                                          (* 0x290d (+0x042): je     0x291b (+0x050) *)
  0x49; 0x83; 0x7c; 0x24; 0x20; 0x00;                  (* 0x290f (+0x044): cmpq   $0x0,0x20(%r12) *)
  0x0f; 0x84; 0x64; 0x01; 0x00; 0x00;                  (* 0x2915 (+0x04a): je     0x2a7f (+0x1b4) *)
  0x44; 0x8b; 0xab; 0xb8; 0x00; 0x00; 0x00;            (* 0x291b (+0x050): mov    0xb8(%rbx),%r13d *)
  0x41; 0x83; 0xfd; 0xff;                              (* 0x2922 (+0x057): cmp    $0xffffffff,%r13d *)
  0x0f; 0x84; 0x1e; 0x01; 0x00; 0x00;                  (* 0x2926 (+0x05b): je     0x2a4a (+0x17f) *)
  0x48; 0x89; 0xdf;                                    (* 0x292c (+0x061): mov    %rbx,%rdi *)
  0xe8; 0x21; 0xd7; 0xff; 0xff;                        (* 0x292f (+0x064): call   0x0055 (.Lho_fuel_tick) *)
  0x48; 0x85; 0xc0;                                    (* 0x2934 (+0x069): test   %rax,%rax *)
  0x0f; 0x88; 0x5b; 0x01; 0x00; 0x00;                  (* 0x2937 (+0x06c): js     0x2a98 (+0x1cd) *)
  0x44; 0x89; 0xe8;                                    (* 0x293d (+0x072): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x34; 0x80;                              (* 0x2940 (+0x075): lea    (%rax,%rax,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                              (* 0x2944 (+0x079): shl    $0x3,%r14 *)
  0x4c; 0x03; 0x73; 0x58;                              (* 0x2948 (+0x07d): add    0x58(%rbx),%r14 *)
  0x45; 0x8b; 0x7e; 0x18;                              (* 0x294c (+0x081): mov    0x18(%r14),%r15d *)
  0x41; 0x8b; 0x44; 0x24; 0x04;                        (* 0x2950 (+0x085): mov    0x4(%r12),%eax *)
  0x83; 0xf8; 0xff;                                    (* 0x2955 (+0x08a): cmp    $0xffffffff,%eax *)
  0x74; 0x0a;                                          (* 0x2958 (+0x08d): je     0x2964 (+0x099) *)
  0x41; 0x3b; 0x46; 0x10;                              (* 0x295a (+0x08f): cmp    0x10(%r14),%eax *)
  0x0f; 0x85; 0xde; 0x00; 0x00; 0x00;                  (* 0x295e (+0x093): jne    0x2a42 (+0x177) *)
  0x41; 0x83; 0x7e; 0x0c; 0x00;                        (* 0x2964 (+0x099): cmpl   $0x0,0xc(%r14) *)
  0x0f; 0x85; 0x8b; 0x00; 0x00; 0x00;                  (* 0x2969 (+0x09e): jne    0x29fa (+0x12f) *)
  0x41; 0x8b; 0x6e; 0x08;                              (* 0x296f (+0x0a4): mov    0x8(%r14),%ebp *)
  0x48; 0x89; 0xdf;                                    (* 0x2973 (+0x0a8): mov    %rbx,%rdi *)
  0x8b; 0x74; 0x24; 0x10;                              (* 0x2976 (+0x0ab): mov    0x10(%rsp),%esi *)
  0x89; 0xea;                                          (* 0x297a (+0x0af): mov    %ebp,%edx *)
  0x31; 0xc9;                                          (* 0x297c (+0x0b1): xor    %ecx,%ecx *)
  0xe8; 0x46; 0xe5; 0xff; 0xff;                        (* 0x297e (+0x0b3): call   0x0ec9 (.Lho_same_rec) *)
  0x48; 0x85; 0xc0;                                    (* 0x2983 (+0x0b8): test   %rax,%rax *)
  0x0f; 0x88; 0x0c; 0x01; 0x00; 0x00;                  (* 0x2986 (+0x0bb): js     0x2a98 (+0x1cd) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x298c (+0x0c1): cmp    $0x1,%rax *)
  0x75; 0x3e;                                          (* 0x2990 (+0x0c5): jne    0x29d0 (+0x105) *)
  0x83; 0x7c; 0x24; 0x04; 0x05;                        (* 0x2992 (+0x0c7): cmpl   $0x5,0x4(%rsp) *)
  0x0f; 0x84; 0xd9; 0x00; 0x00; 0x00;                  (* 0x2997 (+0x0cc): je     0x2a76 (+0x1ab) *)
  0x83; 0x7c; 0x24; 0x04; 0x01;                        (* 0x299d (+0x0d2): cmpl   $0x1,0x4(%rsp) *)
  0x0f; 0x84; 0xd7; 0x00; 0x00; 0x00;                  (* 0x29a2 (+0x0d7): je     0x2a7f (+0x1b4) *)
  0x83; 0x7c; 0x24; 0x04; 0x09;                        (* 0x29a8 (+0x0dd): cmpl   $0x9,0x4(%rsp) *)
  0x75; 0x1a;                                          (* 0x29ad (+0x0e2): jne    0x29c9 (+0x0fe) *)
  0x49; 0x8b; 0x7c; 0x24; 0x20;                        (* 0x29af (+0x0e4): mov    0x20(%r12),%rdi *)
  0x49; 0x8b; 0x74; 0x24; 0x10;                        (* 0x29b4 (+0x0e9): mov    0x10(%r12),%rsi *)
  0x49; 0x8b; 0x16;                                    (* 0x29b9 (+0x0ee): mov    (%r14),%rdx *)
  0xe8; 0xdd; 0xfe; 0xff; 0xff;                        (* 0x29bc (+0x0f1): call   0x289e (.Lho_bsearch_u64) *)
  0x85; 0xc0;                                          (* 0x29c1 (+0x0f6): test   %eax,%eax *)
  0x0f; 0x84; 0xb6; 0x00; 0x00; 0x00;                  (* 0x29c3 (+0x0f8): je     0x2a7f (+0x1b4) *)
  0x48; 0xff; 0x44; 0x24; 0x08;                        (* 0x29c9 (+0x0fe): incq   0x8(%rsp) *)
  0xeb; 0x72;                                          (* 0x29ce (+0x103): jmp    0x2a42 (+0x177) *)
  0x83; 0x7c; 0x24; 0x04; 0x05;                        (* 0x29d0 (+0x105): cmpl   $0x5,0x4(%rsp) *)
  0x74; 0x6b;                                          (* 0x29d5 (+0x10a): je     0x2a42 (+0x177) *)
  0x48; 0x89; 0xdf;                                    (* 0x29d7 (+0x10c): mov    %rbx,%rdi *)
  0x8b; 0x74; 0x24; 0x10;                              (* 0x29da (+0x10f): mov    0x10(%rsp),%esi *)
  0x89; 0xea;                                          (* 0x29de (+0x113): mov    %ebp,%edx *)
  0xe8; 0x64; 0xfd; 0xff; 0xff;                        (* 0x29e0 (+0x115): call   0x2749 (tcalc_x86_ho_possible) *)
  0x48; 0x85; 0xc0;                                    (* 0x29e5 (+0x11a): test   %rax,%rax *)
  0x0f; 0x88; 0xaa; 0x00; 0x00; 0x00;                  (* 0x29e8 (+0x11d): js     0x2a98 (+0x1cd) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x29ee (+0x123): cmp    $0x1,%rax *)
  0x0f; 0x84; 0x87; 0x00; 0x00; 0x00;                  (* 0x29f2 (+0x127): je     0x2a7f (+0x1b4) *)
  0xeb; 0x48;                                          (* 0x29f8 (+0x12d): jmp    0x2a42 (+0x177) *)
  0x83; 0x7c; 0x24; 0x04; 0x05;                        (* 0x29fa (+0x12f): cmpl   $0x5,0x4(%rsp) *)
  0x74; 0x41;                                          (* 0x29ff (+0x134): je     0x2a42 (+0x177) *)
  0x48; 0x8b; 0x83; 0xa8; 0x01; 0x00; 0x00;            (* 0x2a01 (+0x136): mov    0x1a8(%rbx),%rax *)
  0x48; 0x85; 0xc0;                                    (* 0x2a08 (+0x13d): test   %rax,%rax *)
  0x0f; 0x84; 0x80; 0x00; 0x00; 0x00;                  (* 0x2a0b (+0x140): je     0x2a91 (+0x1c6) *)
  0x44; 0x89; 0xe9;                                    (* 0x2a11 (+0x146): mov    %r13d,%ecx *)
  0x48; 0x3b; 0x8b; 0xb0; 0x01; 0x00; 0x00;            (* 0x2a14 (+0x149): cmp    0x1b0(%rbx),%rcx *)
  0x73; 0x74;                                          (* 0x2a1b (+0x150): jae    0x2a91 (+0x1c6) *)
  0x8b; 0x14; 0x88;                                    (* 0x2a1d (+0x152): mov    (%rax,%rcx,4),%edx *)
  0x85; 0xd2;                                          (* 0x2a20 (+0x155): test   %edx,%edx *)
  0x74; 0x6d;                                          (* 0x2a22 (+0x157): je     0x2a91 (+0x1c6) *)
  0x48; 0x89; 0xdf;                                    (* 0x2a24 (+0x159): mov    %rbx,%rdi *)
  0x8b; 0x74; 0x24; 0x10;                              (* 0x2a27 (+0x15c): mov    0x10(%rsp),%esi *)
  0xe8; 0x19; 0xfd; 0xff; 0xff;                        (* 0x2a2b (+0x160): call   0x2749 (tcalc_x86_ho_possible) *)
  0x48; 0x85; 0xc0;                                    (* 0x2a30 (+0x165): test   %rax,%rax *)
  0x78; 0x63;                                          (* 0x2a33 (+0x168): js     0x2a98 (+0x1cd) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2a35 (+0x16a): cmp    $0x1,%rax *)
  0x75; 0x07;                                          (* 0x2a39 (+0x16e): jne    0x2a42 (+0x177) *)
  0xc7; 0x04; 0x24; 0x01; 0x00; 0x00; 0x00;            (* 0x2a3b (+0x170): movl   $0x1,(%rsp) *)
  0x45; 0x89; 0xfd;                                    (* 0x2a42 (+0x177): mov    %r15d,%r13d *)
  0xe9; 0xd8; 0xfe; 0xff; 0xff;                        (* 0x2a45 (+0x17a): jmp    0x2922 (+0x057) *)
  0x83; 0x7c; 0x24; 0x04; 0x05;                        (* 0x2a4a (+0x17f): cmpl   $0x5,0x4(%rsp) *)
  0x74; 0x2e;                                          (* 0x2a4f (+0x184): je     0x2a7f (+0x1b4) *)
  0x83; 0x3c; 0x24; 0x00;                              (* 0x2a51 (+0x186): cmpl   $0x0,(%rsp) *)
  0x75; 0x31;                                          (* 0x2a55 (+0x18a): jne    0x2a88 (+0x1bd) *)
  0x83; 0x7c; 0x24; 0x04; 0x01;                        (* 0x2a57 (+0x18c): cmpl   $0x1,0x4(%rsp) *)
  0x75; 0x0a;                                          (* 0x2a5c (+0x191): jne    0x2a68 (+0x19d) *)
  0x48; 0x83; 0x7c; 0x24; 0x08; 0x00;                  (* 0x2a5e (+0x193): cmpq   $0x0,0x8(%rsp) *)
  0x74; 0x10;                                          (* 0x2a64 (+0x199): je     0x2a76 (+0x1ab) *)
  0xeb; 0x17;                                          (* 0x2a66 (+0x19b): jmp    0x2a7f (+0x1b4) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;                        (* 0x2a68 (+0x19d): mov    0x8(%rsp),%rax *)
  0x49; 0x3b; 0x44; 0x24; 0x10;                        (* 0x2a6d (+0x1a2): cmp    0x10(%r12),%rax *)
  0x74; 0x02;                                          (* 0x2a72 (+0x1a7): je     0x2a76 (+0x1ab) *)
  0xeb; 0x09;                                          (* 0x2a74 (+0x1a9): jmp    0x2a7f (+0x1b4) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;            (* 0x2a76 (+0x1ab): mov    $0x1,%rax *)
  0xeb; 0x19;                                          (* 0x2a7d (+0x1b2): jmp    0x2a98 (+0x1cd) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00;            (* 0x2a7f (+0x1b4): mov    $0x0,%rax *)
  0xeb; 0x10;                                          (* 0x2a86 (+0x1bb): jmp    0x2a98 (+0x1cd) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;            (* 0x2a88 (+0x1bd): mov    $-1,%rax *)
  0xeb; 0x07;                                          (* 0x2a8f (+0x1c4): jmp    0x2a98 (+0x1cd) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x2a91 (+0x1c6): mov    $-7,%rax *)
  0x48; 0x83; 0xc4; 0x18;                              (* 0x2a98 (+0x1cd): add    $0x18,%rsp *)
  0x41; 0x5f;                                          (* 0x2a9c (+0x1d1): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x2a9e (+0x1d3): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x2aa0 (+0x1d5): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x2aa2 (+0x1d7): pop    %r12 *)
  0x5d;                                                (* 0x2aa4 (+0x1d9): pop    %rbp *)
  0x5b;                                                (* 0x2aa5 (+0x1da): pop    %rbx *)
  0xc3                                                 (* 0x2aa6 (+0x1db): ret *)
];;

let TCALC_X86_HO_GUARD_SCAN_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_guard_scan_mc;;
let BYTES_LOADED_HO_GUARD_SCAN = prove_ho_slice_loaded 0x28cb tcalc_x86_ho_guard_scan_mc;;
let HO_GUARD_SCAN_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x28cb tcalc_x86_ho_guard_scan_mc;;

(* ========================================================================= *)
(* Slice 26: .Lho_decide_guards [0x2aa7 .. 0x2c18) (369 bytes)               *)
(* ========================================================================= *)

let tcalc_x86_ho_decide_guards_mc =
  assert_elf_slice "tcalc_x86_ho_decide_guards_mc" tcalc_x86_core_object 0x2aa7
[
  0x53;                                                (* 0x2aa7 (+0x000): push   %rbx *)
  0x55;                                                (* 0x2aa8 (+0x001): push   %rbp *)
  0x41; 0x54;                                          (* 0x2aa9 (+0x002): push   %r12 *)
  0x41; 0x55;                                          (* 0x2aab (+0x004): push   %r13 *)
  0x41; 0x56;                                          (* 0x2aad (+0x006): push   %r14 *)
  0x41; 0x57;                                          (* 0x2aaf (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                              (* 0x2ab1 (+0x00a): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x2ab5 (+0x00e): mov    %rdi,%rbx *)
  0x49; 0x89; 0xf4;                                    (* 0x2ab8 (+0x011): mov    %rsi,%r12 *)
  0x49; 0x89; 0xd5;                                    (* 0x2abb (+0x014): mov    %rdx,%r13 *)
  0x48; 0x89; 0x4c; 0x24; 0x18;                        (* 0x2abe (+0x017): mov    %rcx,0x18(%rsp) *)
  0xc7; 0x44; 0x24; 0x10; 0x00; 0x00; 0x00; 0x00;      (* 0x2ac3 (+0x01c): movl   $0x0,0x10(%rsp) *)
  0x45; 0x31; 0xf6;                                    (* 0x2acb (+0x024): xor    %r14d,%r14d *)
  0x4d; 0x39; 0xee;                                    (* 0x2ace (+0x027): cmp    %r13,%r14 *)
  0x0f; 0x83; 0x1b; 0x01; 0x00; 0x00;                  (* 0x2ad1 (+0x02a): jae    0x2bf2 (+0x14b) *)
  0x4c; 0x89; 0xf0;                                    (* 0x2ad7 (+0x030): mov    %r14,%rax *)
  0x4c; 0x8d; 0x3c; 0x80;                              (* 0x2ada (+0x033): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                              (* 0x2ade (+0x037): shl    $0x3,%r15 *)
  0x4d; 0x01; 0xe7;                                    (* 0x2ae2 (+0x03b): add    %r12,%r15 *)
  0x41; 0x8b; 0x2f;                                    (* 0x2ae5 (+0x03e): mov    (%r15),%ebp *)
  0x83; 0xfd; 0x00;                                    (* 0x2ae8 (+0x041): cmp    $0x0,%ebp *)
  0x74; 0x3f;                                          (* 0x2aeb (+0x044): je     0x2b2c (+0x085) *)
  0x83; 0xfd; 0x06;                                    (* 0x2aed (+0x046): cmp    $0x6,%ebp *)
  0x74; 0x4e;                                          (* 0x2af0 (+0x049): je     0x2b40 (+0x099) *)
  0x83; 0xfd; 0x07;                                    (* 0x2af2 (+0x04b): cmp    $0x7,%ebp *)
  0x74; 0x68;                                          (* 0x2af5 (+0x04e): je     0x2b5f (+0x0b8) *)
  0x83; 0xfd; 0x08;                                    (* 0x2af7 (+0x050): cmp    $0x8,%ebp *)
  0x74; 0x63;                                          (* 0x2afa (+0x053): je     0x2b5f (+0x0b8) *)
  0x83; 0xfd; 0x01;                                    (* 0x2afc (+0x055): cmp    $0x1,%ebp *)
  0x0f; 0x84; 0xaa; 0x00; 0x00; 0x00;                  (* 0x2aff (+0x058): je     0x2baf (+0x108) *)
  0x83; 0xfd; 0x02;                                    (* 0x2b05 (+0x05e): cmp    $0x2,%ebp *)
  0x0f; 0x84; 0xa1; 0x00; 0x00; 0x00;                  (* 0x2b08 (+0x061): je     0x2baf (+0x108) *)
  0x83; 0xfd; 0x05;                                    (* 0x2b0e (+0x067): cmp    $0x5,%ebp *)
  0x0f; 0x84; 0x98; 0x00; 0x00; 0x00;                  (* 0x2b11 (+0x06a): je     0x2baf (+0x108) *)
  0x83; 0xfd; 0x09;                                    (* 0x2b17 (+0x070): cmp    $0x9,%ebp *)
  0x0f; 0x84; 0x8f; 0x00; 0x00; 0x00;                  (* 0x2b1a (+0x073): je     0x2baf (+0x108) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;            (* 0x2b20 (+0x079): mov    $-7,%rax *)
  0xe9; 0xdd; 0x00; 0x00; 0x00;                        (* 0x2b27 (+0x080): jmp    0x2c09 (+0x162) *)
  0x48; 0x89; 0xdf;                                    (* 0x2b2c (+0x085): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x77; 0x08;                              (* 0x2b2f (+0x088): mov    0x8(%r15),%esi *)
  0x41; 0x8b; 0x57; 0x0c;                              (* 0x2b33 (+0x08c): mov    0xc(%r15),%edx *)
  0x31; 0xc9;                                          (* 0x2b37 (+0x090): xor    %ecx,%ecx *)
  0xe8; 0x8b; 0xe3; 0xff; 0xff;                        (* 0x2b39 (+0x092): call   0x0ec9 (.Lho_same_rec) *)
  0xeb; 0x7a;                                          (* 0x2b3e (+0x097): jmp    0x2bba (+0x113) *)
  0x48; 0x89; 0xdf;                                    (* 0x2b40 (+0x099): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x77; 0x08;                              (* 0x2b43 (+0x09c): mov    0x8(%r15),%esi *)
  0x41; 0x8b; 0x57; 0x0c;                              (* 0x2b47 (+0x0a0): mov    0xc(%r15),%edx *)
  0xe8; 0xf9; 0xfb; 0xff; 0xff;                        (* 0x2b4b (+0x0a4): call   0x2749 (tcalc_x86_ho_possible) *)
  0x48; 0x85; 0xc0;                                    (* 0x2b50 (+0x0a9): test   %rax,%rax *)
  0x0f; 0x88; 0xb0; 0x00; 0x00; 0x00;                  (* 0x2b53 (+0x0ac): js     0x2c09 (+0x162) *)
  0x48; 0x83; 0xf0; 0x01;                              (* 0x2b59 (+0x0b2): xor    $0x1,%rax *)
  0xeb; 0x5b;                                          (* 0x2b5d (+0x0b6): jmp    0x2bba (+0x113) *)
  0x48; 0x89; 0xdf;                                    (* 0x2b5f (+0x0b8): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x77; 0x08;                              (* 0x2b62 (+0x0bb): mov    0x8(%r15),%esi *)
  0x48; 0x8d; 0x14; 0x24;                              (* 0x2b66 (+0x0bf): lea    (%rsp),%rdx *)
  0xe8; 0x30; 0xfc; 0xff; 0xff;                        (* 0x2b6a (+0x0c3): call   0x279f (.Lho_eval_arith) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2b6f (+0x0c8): cmp    $0x1,%rax *)
  0x75; 0x45;                                          (* 0x2b73 (+0x0cc): jne    0x2bba (+0x113) *)
  0x48; 0x89; 0xdf;                                    (* 0x2b75 (+0x0ce): mov    %rbx,%rdi *)
  0x41; 0x8b; 0x77; 0x0c;                              (* 0x2b78 (+0x0d1): mov    0xc(%r15),%esi *)
  0x48; 0x8d; 0x54; 0x24; 0x08;                        (* 0x2b7c (+0x0d5): lea    0x8(%rsp),%rdx *)
  0xe8; 0x19; 0xfc; 0xff; 0xff;                        (* 0x2b81 (+0x0da): call   0x279f (.Lho_eval_arith) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2b86 (+0x0df): cmp    $0x1,%rax *)
  0x75; 0x2e;                                          (* 0x2b8a (+0x0e3): jne    0x2bba (+0x113) *)
  0x48; 0x8b; 0x04; 0x24;                              (* 0x2b8c (+0x0e5): mov    (%rsp),%rax *)
  0x83; 0xfd; 0x07;                                    (* 0x2b90 (+0x0e9): cmp    $0x7,%ebp *)
  0x74; 0x0d;                                          (* 0x2b93 (+0x0ec): je     0x2ba2 (+0x0fb) *)
  0x48; 0x3b; 0x44; 0x24; 0x08;                        (* 0x2b95 (+0x0ee): cmp    0x8(%rsp),%rax *)
  0x0f; 0x9e; 0xc0;                                    (* 0x2b9a (+0x0f3): setle  %al *)
  0x0f; 0xb6; 0xc0;                                    (* 0x2b9d (+0x0f6): movzbl %al,%eax *)
  0xeb; 0x18;                                          (* 0x2ba0 (+0x0f9): jmp    0x2bba (+0x113) *)
  0x48; 0x3b; 0x44; 0x24; 0x08;                        (* 0x2ba2 (+0x0fb): cmp    0x8(%rsp),%rax *)
  0x0f; 0x9c; 0xc0;                                    (* 0x2ba7 (+0x100): setl   %al *)
  0x0f; 0xb6; 0xc0;                                    (* 0x2baa (+0x103): movzbl %al,%eax *)
  0xeb; 0x0b;                                          (* 0x2bad (+0x106): jmp    0x2bba (+0x113) *)
  0x48; 0x89; 0xdf;                                    (* 0x2baf (+0x108): mov    %rbx,%rdi *)
  0x4c; 0x89; 0xfe;                                    (* 0x2bb2 (+0x10b): mov    %r15,%rsi *)
  0xe8; 0x11; 0xfd; 0xff; 0xff;                        (* 0x2bb5 (+0x10e): call   0x28cb (.Lho_guard_scan) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2bba (+0x113): cmp    $0x1,%rax *)
  0x74; 0x14;                                          (* 0x2bbe (+0x117): je     0x2bd4 (+0x12d) *)
  0x48; 0x83; 0xf8; 0x00;                              (* 0x2bc0 (+0x119): cmp    $0x0,%rax *)
  0x74; 0x16;                                          (* 0x2bc4 (+0x11d): je     0x2bdc (+0x135) *)
  0x48; 0x83; 0xf8; 0xff;                              (* 0x2bc6 (+0x11f): cmp    $-1,%rax *)
  0x75; 0x3d;                                          (* 0x2bca (+0x123): jne    0x2c09 (+0x162) *)
  0xc7; 0x44; 0x24; 0x10; 0x01; 0x00; 0x00; 0x00;      (* 0x2bcc (+0x125): movl   $0x1,0x10(%rsp) *)
  0x49; 0xff; 0xc6;                                    (* 0x2bd4 (+0x12d): inc    %r14 *)
  0xe9; 0xf2; 0xfe; 0xff; 0xff;                        (* 0x2bd7 (+0x130): jmp    0x2ace (+0x027) *)
  0x48; 0x8b; 0x4c; 0x24; 0x18;                        (* 0x2bdc (+0x135): mov    0x18(%rsp),%rcx *)
  0x48; 0x85; 0xc9;                                    (* 0x2be1 (+0x13a): test   %rcx,%rcx *)
  0x74; 0x03;                                          (* 0x2be4 (+0x13d): je     0x2be9 (+0x142) *)
  0x4c; 0x89; 0x31;                                    (* 0x2be6 (+0x13f): mov    %r14,(%rcx) *)
  0x48; 0xc7; 0xc0; 0xf8; 0xff; 0xff; 0xff;            (* 0x2be9 (+0x142): mov    $-8,%rax *)
  0xeb; 0x17;                                          (* 0x2bf0 (+0x149): jmp    0x2c09 (+0x162) *)
  0x83; 0x7c; 0x24; 0x10; 0x00;                        (* 0x2bf2 (+0x14b): cmpl   $0x0,0x10(%rsp) *)
  0x75; 0x09;                                          (* 0x2bf7 (+0x150): jne    0x2c02 (+0x15b) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;            (* 0x2bf9 (+0x152): mov    $0x1,%rax *)
  0xeb; 0x07;                                          (* 0x2c00 (+0x159): jmp    0x2c09 (+0x162) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;            (* 0x2c02 (+0x15b): mov    $-1,%rax *)
  0x48; 0x83; 0xc4; 0x28;                              (* 0x2c09 (+0x162): add    $0x28,%rsp *)
  0x41; 0x5f;                                          (* 0x2c0d (+0x166): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x2c0f (+0x168): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x2c11 (+0x16a): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x2c13 (+0x16c): pop    %r12 *)
  0x5d;                                                (* 0x2c15 (+0x16e): pop    %rbp *)
  0x5b;                                                (* 0x2c16 (+0x16f): pop    %rbx *)
  0xc3                                                 (* 0x2c17 (+0x170): ret *)
];;

let TCALC_X86_HO_DECIDE_GUARDS_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_decide_guards_mc;;
let BYTES_LOADED_HO_DECIDE_GUARDS = prove_ho_slice_loaded 0x2aa7 tcalc_x86_ho_decide_guards_mc;;
let HO_DECIDE_GUARDS_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x2aa7 tcalc_x86_ho_decide_guards_mc;;

(* ========================================================================= *)
(* Slice 27: tcalc_x86_ho_decide_step [0x2c18 .. 0x2e28) (528 bytes)         *)
(* ========================================================================= *)

let tcalc_x86_ho_decide_step_mc =
  assert_elf_slice "tcalc_x86_ho_decide_step_mc" tcalc_x86_core_object 0x2c18
[
  0x53;                                                (* 0x2c18 (+0x000): push   %rbx *)
  0x55;                                                (* 0x2c19 (+0x001): push   %rbp *)
  0x41; 0x54;                                          (* 0x2c1a (+0x002): push   %r12 *)
  0x41; 0x55;                                          (* 0x2c1c (+0x004): push   %r13 *)
  0x41; 0x56;                                          (* 0x2c1e (+0x006): push   %r14 *)
  0x41; 0x57;                                          (* 0x2c20 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x38;                              (* 0x2c22 (+0x00a): sub    $0x38,%rsp *)
  0x48; 0x89; 0xfb;                                    (* 0x2c26 (+0x00e): mov    %rdi,%rbx *)
  0x49; 0x89; 0xf4;                                    (* 0x2c29 (+0x011): mov    %rsi,%r12 *)
  0x48; 0x89; 0x14; 0x24;                              (* 0x2c2c (+0x014): mov    %rdx,(%rsp) *)
  0x48; 0x8b; 0x43; 0x70;                              (* 0x2c30 (+0x018): mov    0x70(%rbx),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x08;                        (* 0x2c34 (+0x01c): mov    %rax,0x8(%rsp) *)
  0x8b; 0x83; 0x5c; 0x01; 0x00; 0x00;                  (* 0x2c39 (+0x021): mov    0x15c(%rbx),%eax *)
  0x89; 0x44; 0x24; 0x10;                              (* 0x2c3f (+0x027): mov    %eax,0x10(%rsp) *)
  0x48; 0x8b; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x2c43 (+0x02b): mov    0x190(%rbx),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x18;                        (* 0x2c4a (+0x032): mov    %rax,0x18(%rsp) *)
  0x48; 0x8b; 0x83; 0x90; 0x00; 0x00; 0x00;            (* 0x2c4f (+0x037): mov    0x90(%rbx),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x20;                        (* 0x2c56 (+0x03e): mov    %rax,0x20(%rsp) *)
  0x41; 0x83; 0x7c; 0x24; 0x48; 0x00;                  (* 0x2c5b (+0x043): cmpl   $0x0,0x48(%r12) *)
  0x75; 0x17;                                          (* 0x2c61 (+0x049): jne    0x2c7a (+0x062) *)
  0x49; 0x8b; 0x44; 0x24; 0x20;                        (* 0x2c63 (+0x04b): mov    0x20(%r12),%rax *)
  0x48; 0x89; 0x43; 0x38;                              (* 0x2c68 (+0x050): mov    %rax,0x38(%rbx) *)
  0x49; 0x8b; 0x44; 0x24; 0x40;                        (* 0x2c6c (+0x054): mov    0x40(%r12),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00;            (* 0x2c71 (+0x059): mov    %rax,0x88(%rbx) *)
  0xeb; 0x13;                                          (* 0x2c78 (+0x060): jmp    0x2c8d (+0x075) *)
  0x48; 0xc7; 0x43; 0x38; 0x00; 0x00; 0x00; 0x00;      (* 0x2c7a (+0x062): movq   $0x0,0x38(%rbx) *)
  0x48; 0xc7; 0x83; 0x88; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; (* 0x2c82 (+0x06a): movq $0x0,0x88(%rbx) *)
  0x45; 0x31; 0xed;                                    (* 0x2c8d (+0x075): xor    %r13d,%r13d *)
  0x4d; 0x8b; 0x74; 0x24; 0x28;                        (* 0x2c90 (+0x078): mov    0x28(%r12),%r14 *)
  0x4d; 0x39; 0xf5;                                    (* 0x2c95 (+0x07d): cmp    %r14,%r13 *)
  0x73; 0x28;                                          (* 0x2c98 (+0x080): jae    0x2cc2 (+0x0aa) *)
  0x49; 0x8b; 0x04; 0x24;                              (* 0x2c9a (+0x082): mov    (%r12),%rax *)
  0x42; 0x8b; 0x34; 0xa8;                              (* 0x2c9e (+0x086): mov    (%rax,%r13,4),%esi *)
  0x49; 0x8b; 0x44; 0x24; 0x08;                        (* 0x2ca2 (+0x08a): mov    0x8(%r12),%rax *)
  0x42; 0x8b; 0x14; 0xa8;                              (* 0x2ca7 (+0x08f): mov    (%rax,%r13,4),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x2cab (+0x093): mov    %rbx,%rdi *)
  0xe8; 0xaa; 0xef; 0xff; 0xff;                        (* 0x2cae (+0x096): call   0x1c5d (tcalc_x86_ho_unify) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2cb3 (+0x09b): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x0e; 0x01; 0x00; 0x00;                  (* 0x2cb7 (+0x09f): jne    0x2dcb (+0x1b3) *)
  0x49; 0xff; 0xc5;                                    (* 0x2cbd (+0x0a5): inc    %r13 *)
  0xeb; 0xd3;                                          (* 0x2cc0 (+0x0a8): jmp    0x2c95 (+0x07d) *)
  0x41; 0x83; 0x7c; 0x24; 0x48; 0x00;                  (* 0x2cc2 (+0x0aa): cmpl   $0x0,0x48(%r12) *)
  0x75; 0x66;                                          (* 0x2cc8 (+0x0b0): jne    0x2d30 (+0x118) *)
  0x45; 0x31; 0xed;                                    (* 0x2cca (+0x0b2): xor    %r13d,%r13d *)
  0x4d; 0x8b; 0x74; 0x24; 0x30;                        (* 0x2ccd (+0x0b5): mov    0x30(%r12),%r14 *)
  0x4d; 0x39; 0xf5;                                    (* 0x2cd2 (+0x0ba): cmp    %r14,%r13 *)
  0x73; 0x25;                                          (* 0x2cd5 (+0x0bd): jae    0x2cfc (+0x0e4) *)
  0x49; 0x8b; 0x44; 0x24; 0x10;                        (* 0x2cd7 (+0x0bf): mov    0x10(%r12),%rax *)
  0x42; 0x8b; 0x34; 0xe8;                              (* 0x2cdc (+0x0c4): mov    (%rax,%r13,8),%esi *)
  0x42; 0x8b; 0x54; 0xe8; 0x04;                        (* 0x2ce0 (+0x0c8): mov    0x4(%rax,%r13,8),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x2ce5 (+0x0cd): mov    %rbx,%rdi *)
  0xe8; 0x70; 0xef; 0xff; 0xff;                        (* 0x2ce8 (+0x0d0): call   0x1c5d (tcalc_x86_ho_unify) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2ced (+0x0d5): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xd4; 0x00; 0x00; 0x00;                  (* 0x2cf1 (+0x0d9): jne    0x2dcb (+0x1b3) *)
  0x49; 0xff; 0xc5;                                    (* 0x2cf7 (+0x0df): inc    %r13 *)
  0xeb; 0xd6;                                          (* 0x2cfa (+0x0e2): jmp    0x2cd2 (+0x0ba) *)
  0x48; 0x89; 0xdf;                                    (* 0x2cfc (+0x0e4): mov    %rbx,%rdi *)
  0xe8; 0xaf; 0xf9; 0xff; 0xff;                        (* 0x2cff (+0x0e7): call   0x26b3 (tcalc_x86_ho_separated) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2d04 (+0x0ec): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xbd; 0x00; 0x00; 0x00;                  (* 0x2d08 (+0x0f0): jne    0x2dcb (+0x1b3) *)
  0x48; 0x89; 0xdf;                                    (* 0x2d0e (+0x0f6): mov    %rbx,%rdi *)
  0x49; 0x8b; 0x74; 0x24; 0x18;                        (* 0x2d11 (+0x0f9): mov    0x18(%r12),%rsi *)
  0x49; 0x8b; 0x54; 0x24; 0x38;                        (* 0x2d16 (+0x0fe): mov    0x38(%r12),%rdx *)
  0x48; 0x8b; 0x0c; 0x24;                              (* 0x2d1b (+0x103): mov    (%rsp),%rcx *)
  0xe8; 0x83; 0xfd; 0xff; 0xff;                        (* 0x2d1f (+0x107): call   0x2aa7 (.Lho_decide_guards) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2d24 (+0x10c): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x9d; 0x00; 0x00; 0x00;                  (* 0x2d28 (+0x110): jne    0x2dcb (+0x1b3) *)
  0xeb; 0x7f;                                          (* 0x2d2e (+0x116): jmp    0x2daf (+0x197) *)
  0x48; 0x89; 0xdf;                                    (* 0x2d30 (+0x118): mov    %rbx,%rdi *)
  0xe8; 0x7b; 0xf9; 0xff; 0xff;                        (* 0x2d33 (+0x11b): call   0x26b3 (tcalc_x86_ho_separated) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2d38 (+0x120): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x89; 0x00; 0x00; 0x00;                  (* 0x2d3c (+0x124): jne    0x2dcb (+0x1b3) *)
  0x48; 0x89; 0xdf;                                    (* 0x2d42 (+0x12a): mov    %rbx,%rdi *)
  0x49; 0x8b; 0x74; 0x24; 0x18;                        (* 0x2d45 (+0x12d): mov    0x18(%r12),%rsi *)
  0x49; 0x8b; 0x54; 0x24; 0x38;                        (* 0x2d4a (+0x132): mov    0x38(%r12),%rdx *)
  0x48; 0x8b; 0x0c; 0x24;                              (* 0x2d4f (+0x137): mov    (%rsp),%rcx *)
  0xe8; 0x4f; 0xfd; 0xff; 0xff;                        (* 0x2d53 (+0x13b): call   0x2aa7 (.Lho_decide_guards) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2d58 (+0x140): cmp    $0x1,%rax *)
  0x75; 0x6d;                                          (* 0x2d5c (+0x144): jne    0x2dcb (+0x1b3) *)
  0x49; 0x8b; 0x44; 0x24; 0x20;                        (* 0x2d5e (+0x146): mov    0x20(%r12),%rax *)
  0x48; 0x89; 0x43; 0x38;                              (* 0x2d63 (+0x14b): mov    %rax,0x38(%rbx) *)
  0x49; 0x8b; 0x44; 0x24; 0x40;                        (* 0x2d67 (+0x14f): mov    0x40(%r12),%rax *)
  0x48; 0x89; 0x83; 0x88; 0x00; 0x00; 0x00;            (* 0x2d6c (+0x154): mov    %rax,0x88(%rbx) *)
  0x45; 0x31; 0xed;                                    (* 0x2d73 (+0x15b): xor    %r13d,%r13d *)
  0x4d; 0x8b; 0x74; 0x24; 0x30;                        (* 0x2d76 (+0x15e): mov    0x30(%r12),%r14 *)
  0x4d; 0x39; 0xf5;                                    (* 0x2d7b (+0x163): cmp    %r14,%r13 *)
  0x73; 0x21;                                          (* 0x2d7e (+0x166): jae    0x2da1 (+0x189) *)
  0x49; 0x8b; 0x44; 0x24; 0x10;                        (* 0x2d80 (+0x168): mov    0x10(%r12),%rax *)
  0x42; 0x8b; 0x34; 0xe8;                              (* 0x2d85 (+0x16d): mov    (%rax,%r13,8),%esi *)
  0x42; 0x8b; 0x54; 0xe8; 0x04;                        (* 0x2d89 (+0x171): mov    0x4(%rax,%r13,8),%edx *)
  0x48; 0x89; 0xdf;                                    (* 0x2d8e (+0x176): mov    %rbx,%rdi *)
  0xe8; 0xc7; 0xee; 0xff; 0xff;                        (* 0x2d91 (+0x179): call   0x1c5d (tcalc_x86_ho_unify) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2d96 (+0x17e): cmp    $0x1,%rax *)
  0x75; 0x2f;                                          (* 0x2d9a (+0x182): jne    0x2dcb (+0x1b3) *)
  0x49; 0xff; 0xc5;                                    (* 0x2d9c (+0x184): inc    %r13 *)
  0xeb; 0xda;                                          (* 0x2d9f (+0x187): jmp    0x2d7b (+0x163) *)
  0x48; 0x89; 0xdf;                                    (* 0x2da1 (+0x189): mov    %rbx,%rdi *)
  0xe8; 0x0a; 0xf9; 0xff; 0xff;                        (* 0x2da4 (+0x18c): call   0x26b3 (tcalc_x86_ho_separated) *)
  0x48; 0x83; 0xf8; 0x01;                              (* 0x2da9 (+0x191): cmp    $0x1,%rax *)
  0x75; 0x1c;                                          (* 0x2dad (+0x195): jne    0x2dcb (+0x1b3) *)
  0x48; 0xc7; 0x43; 0x38; 0x00; 0x00; 0x00; 0x00;      (* 0x2daf (+0x197): movq   $0x0,0x38(%rbx) *)
  0x48; 0xc7; 0x83; 0x88; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; (* 0x2db7 (+0x19f): movq $0x0,0x88(%rbx) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;            (* 0x2dc2 (+0x1aa): mov    $0x1,%rax *)
  0xeb; 0x4e;                                          (* 0x2dc9 (+0x1b1): jmp    0x2e19 (+0x201) *)
  0x49; 0x89; 0xc7;                                    (* 0x2dcb (+0x1b3): mov    %rax,%r15 *)
  0x48; 0xc7; 0x43; 0x38; 0x00; 0x00; 0x00; 0x00;      (* 0x2dce (+0x1b6): movq   $0x0,0x38(%rbx) *)
  0x48; 0xc7; 0x83; 0x88; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; (* 0x2dd6 (+0x1be): movq $0x0,0x88(%rbx) *)
  0x48; 0x8b; 0x44; 0x24; 0x18;                        (* 0x2de1 (+0x1c9): mov    0x18(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x90; 0x01; 0x00; 0x00;            (* 0x2de6 (+0x1ce): mov    %rax,0x190(%rbx) *)
  0x48; 0x89; 0xdf;                                    (* 0x2ded (+0x1d5): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x74; 0x24; 0x08;                        (* 0x2df0 (+0x1d8): mov    0x8(%rsp),%rsi *)
  0x8b; 0x54; 0x24; 0x10;                              (* 0x2df5 (+0x1dd): mov    0x10(%rsp),%edx *)
  0xe8; 0x02; 0xd2; 0xff; 0xff;                        (* 0x2df9 (+0x1e1): call   0x0000 (.Lho_undo) *)
  0x49; 0x83; 0xff; 0xf8;                              (* 0x2dfe (+0x1e6): cmp    $-8,%r15 *)
  0x74; 0x12;                                          (* 0x2e02 (+0x1ea): je     0x2e16 (+0x1fe) *)
  0x49; 0x83; 0xff; 0xfd;                              (* 0x2e04 (+0x1ec): cmp    $-3,%r15 *)
  0x7f; 0x0c;                                          (* 0x2e08 (+0x1f0): jg     0x2e16 (+0x1fe) *)
  0x48; 0x8b; 0x44; 0x24; 0x20;                        (* 0x2e0a (+0x1f2): mov    0x20(%rsp),%rax *)
  0x48; 0x89; 0x83; 0x90; 0x00; 0x00; 0x00;            (* 0x2e0f (+0x1f7): mov    %rax,0x90(%rbx) *)
  0x4c; 0x89; 0xf8;                                    (* 0x2e16 (+0x1fe): mov    %r15,%rax *)
  0x48; 0x83; 0xc4; 0x38;                              (* 0x2e19 (+0x201): add    $0x38,%rsp *)
  0x41; 0x5f;                                          (* 0x2e1d (+0x205): pop    %r15 *)
  0x41; 0x5e;                                          (* 0x2e1f (+0x207): pop    %r14 *)
  0x41; 0x5d;                                          (* 0x2e21 (+0x209): pop    %r13 *)
  0x41; 0x5c;                                          (* 0x2e23 (+0x20b): pop    %r12 *)
  0x5d;                                                (* 0x2e25 (+0x20d): pop    %rbp *)
  0x5b;                                                (* 0x2e26 (+0x20e): pop    %rbx *)
  0xc3                                                 (* 0x2e27 (+0x20f): ret *)
];;

let TCALC_X86_HO_DECIDE_STEP_EXEC = X86_MK_EXEC_RULE tcalc_x86_ho_decide_step_mc;;
let BYTES_LOADED_HO_DECIDE_STEP = prove_ho_slice_loaded 0x2c18 tcalc_x86_ho_decide_step_mc;;
let HO_DECIDE_STEP_NONOVERLAP_SLICE = prove_ho_slice_nonoverlap 0x2c18 tcalc_x86_ho_decide_step_mc;;

(* ========================================================================= *)
(* Slice 24 Proofs: .Lho_bsearch_u64 (soundness, completeness, machine code) *)
(* ========================================================================= *)

let HO_WORD_USHR1_DIV2 = prove
 (`!w:int64. val (word_ushr w 1) = val w DIV 2`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_USHR; ARITH_RULE `2 EXP 1 = 2`]);;

let ho_bsearch_aux = new_recursive_definition num_RECURSION
 `(ho_bsearch_aux 0 (arr_fn:num->int64) (key:int64) (lo:num) (hi:num) = F) /\
  (ho_bsearch_aux (SUC k) arr_fn key lo hi =
     if hi <= lo then F
     else
       let mid = (lo + hi) DIV 2 in
       let v = arr_fn mid in
       if v = key then T
       else if val v < val key then ho_bsearch_aux k arr_fn key (mid + 1) hi
       else ho_bsearch_aux k arr_fn key lo mid)`;;

let HO_BSEARCH_SOUND_COMPLETE = prove
 (`!k arr_fn key lo hi.
     hi - lo <= k /\
     (!i j. lo <= i /\ i < j /\ j < hi ==> val (arr_fn i) < val (arr_fn j))
     ==> (ho_bsearch_aux k arr_fn key lo hi <=> ?i. lo <= i /\ i < hi /\ arr_fn i = key)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ho_bsearch_aux; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN
    SUBGOAL_THEN `~(?i. lo <= i /\ i < hi /\ (arr_fn:num->int64) i = key)`
      (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN GEN_TAC THEN SAFE_ARITH_TAC;
    STRIP_TAC THEN ASM_CASES_TAC `hi <= lo` THENL [
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(?i. lo <= i /\ i < hi /\ (arr_fn:num->int64) i = key)`
        (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN GEN_TAC THEN SAFE_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `mid = (lo + hi) DIV 2` THEN
      SUBGOAL_THEN `lo <= mid /\ mid < hi` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "mid" THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `(arr_fn:num->int64) mid = key` THENL [
        ASM_REWRITE_TAC[] THEN EXISTS_TAC `mid:num` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `val ((arr_fn:num->int64) mid) < val (key:int64)` THENL [
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM (MP_TAC o SPECL [`arr_fn:num->int64`; `key:int64`; `mid + 1`; `hi:num`]) THEN
          ANTS_TAC THENL [
            CONJ_TAC THENL [SAFE_ARITH_TAC; REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC];
            DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL [
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `~(i < mid) /\ ~(i = mid)` STRIP_ASSUME_TAC THENL [
                CONJ_TAC THENL [
                  DISCH_TAC THEN
                  SUBGOAL_THEN `val ((arr_fn:num->int64) i) < val (arr_fn mid)` MP_TAC THENL
                  [FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
                  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]
                ];
                SAFE_ARITH_TAC
              ]
            ]
          ];
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM (MP_TAC o SPECL [`arr_fn:num->int64`; `key:int64`; `lo:num`; `mid:num`]) THEN
          ANTS_TAC THENL [
            CONJ_TAC THENL [SAFE_ARITH_TAC; REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC];
            DISCH_THEN SUBST1_TAC THEN EQ_TAC THENL [
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
              STRIP_TAC THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `~(mid < i) /\ ~(i = mid)` STRIP_ASSUME_TAC THENL [
                CONJ_TAC THENL [
                  DISCH_TAC THEN
                  SUBGOAL_THEN `val ((arr_fn:num->int64) mid) < val (arr_fn i)` MP_TAC THENL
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

let TCALC_X86_HO_BSEARCH_LOOP = prove
 (`!k pc arr n arr_fn key lo hi stackpointer returnaddress.
     hi - lo <= k /\ lo <= hi /\ hi <= n /\ 8 * n <= 2 EXP 64
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x289e)) tcalc_x86_ho_bsearch_u64_mc /\
                read RIP s = word (pc + 0x28a0) /\
                read RDI s = arr /\ read RDX s = key /\
                read RCX s = word lo /\ read RSI s = word hi /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if ho_bsearch_aux k arr_fn key lo hi then word 1 else word 0))
           (MAYCHANGE [RIP; RSP; RAX; RCX; RSI; R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ho_bsearch_aux; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN SUBGOAL_THEN `hi:num = lo` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_bs = pc + 0x289e` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_bs + 2)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN WORD_PC_TAC; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_CASES_TAC `hi <= lo` THENL [
      ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `hi:num = lo` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      ABBREV_TAC `pc_bs = pc + 0x289e` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_bs + 2)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `mid = (lo + hi) DIV 2` THEN
      SUBGOAL_THEN
        `lo < hi /\ lo <= mid /\ mid < hi /\ mid < n /\
         val (word lo:int64) = lo /\ val (word hi:int64) = hi /\
         word_ushr (word_add (word lo:int64) (word hi)) 1 = word mid /\
         val (word mid:int64) = mid`
        STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THEN
       TRY (EXPAND_TAC "mid" THEN SAFE_ARITH_TAC) THEN
       TRY (REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN EXPAND_TAC "mid" THEN SAFE_ARITH_TAC) THEN
       REWRITE_TAC[GSYM VAL_EQ; HO_WORD_USHR1_DIV2; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `lo MOD 2 EXP 64 = lo /\ hi MOD 2 EXP 64 = hi /\
                     (lo + hi) MOD 2 EXP 64 = lo + hi /\ mid MOD 2 EXP 64 = mid`
         (fun th -> REWRITE_TAC[th] THEN EXPAND_TAC "mid" THEN REFL_TAC) THEN
       REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN EXPAND_TAC "mid" THEN SAFE_ARITH_TAC;
       ALL_TAC] THEN
      SUBGOAL_THEN `word_add (word lo:int64) (word (1 * hi)) = word_add (word lo) (word hi) /\
                    word_ushr (word_add (word lo:int64) (word (1 * hi))) 1 = word mid` STRIP_ASSUME_TAC THENL
      [ASM_REWRITE_TAC[MULT_CLAUSES]; ALL_TAC] THEN
      ASM_CASES_TAC `(arr_fn:num->int64) mid = key` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        SUBGOAL_THEN `read (memory :> bytes64 (word_add arr (word (8 * mid)))) s0 = arr_fn mid` ASSUME_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ABBREV_TAC `pc_bs = pc + 0x289e` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_bs + 2)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (3--7) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (8--9) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `val ((arr_fn:num->int64) mid) < val (key:int64)` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x28a0`
           `\s. bytes_loaded s (word (pc + 0x289e)) tcalc_x86_ho_bsearch_u64_mc /\
                read RDI s = arr /\ read RDX s = key /\
                read RCX s = word (mid + 1) /\ read RSI s = word hi /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            SUBGOAL_THEN `read (memory :> bytes64 (word_add arr (word (8 * mid)))) s0 = arr_fn mid` ASSUME_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `pc_bs = pc + 0x289e` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_bs + 2)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (3--7) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC [8] THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(val (key:int64) <= val ((arr_fn:num->int64) mid)) <=> val (arr_fn mid) < val key`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (9--10) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
            SUBGOAL_THEN `read memory s10 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN
                         PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_bs" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC);
            FIRST_X_ASSUM (MP_TAC o SPECL [`pc:num`; `arr:int64`; `n:num`; `arr_fn:num->int64`;
                                           `key:int64`; `mid + 1`; `hi:num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
            ASM_REWRITE_TAC[SOME_FLAGS] THEN ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ];
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x28a0`
           `\s. bytes_loaded s (word (pc + 0x289e)) tcalc_x86_ho_bsearch_u64_mc /\
                read RDI s = arr /\ read RDX s = key /\
                read RCX s = word lo /\ read RSI s = word mid /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i)` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            SUBGOAL_THEN `read (memory :> bytes64 (word_add arr (word (8 * mid)))) s0 = arr_fn mid` ASSUME_TAC THENL
            [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `pc_bs = pc + 0x289e` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_bs + 2)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_bs" THEN WORD_PC_TAC; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (3--7) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC [8] THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(val (key:int64) <= val ((arr_fn:num->int64) mid)) <=> val (arr_fn mid) < val key`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC (9--10) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s10 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN
                         PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_bs" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC);
            FIRST_X_ASSUM (MP_TAC o SPECL [`pc:num`; `arr:int64`; `n:num`; `arr_fn:num->int64`;
                                           `key:int64`; `lo:num`; `mid:num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
            ASM_REWRITE_TAC[SOME_FLAGS] THEN ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_HO_BSEARCH_U64_CORRECT = prove
 (`!pc arr n arr_fn key stackpointer returnaddress.
     8 * n <= 2 EXP 64
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x289e)) tcalc_x86_ho_bsearch_u64_mc /\
                read RIP s = word (pc + 0x289e) /\
                read RDI s = arr /\ read RSI s = word n /\ read RDX s = key /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = (if ho_bsearch_aux n arr_fn key 0 n then word 1 else word 0))
           (MAYCHANGE [RIP; RSP; RAX; RCX; RSI; R8] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x28a0`
   `\s. bytes_loaded s (word (pc + 0x289e)) tcalc_x86_ho_bsearch_u64_mc /\
        read RDI s = arr /\ read RDX s = key /\
        read RCX s = word 0 /\ read RSI s = word n /\
        read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (!i. i < n ==> read (memory :> bytes64 (word_add arr (word (8 * i)))) s = arr_fn i)` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_bs = pc + 0x289e` THEN
    X86_STEPS_NORM_TAC TCALC_X86_HO_BSEARCH_U64_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s1 = read memory s0`
      (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN
                 PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_bs" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC);
    MP_TAC (SPECL [`n:num`; `pc:num`; `arr:int64`; `n:num`; `arr_fn:num->int64`;
                   `key:int64`; `0`; `n:num`; `stackpointer:int64`; `returnaddress:int64`]
                  TCALC_X86_HO_BSEARCH_LOOP) THEN
    ASM_REWRITE_TAC[SUB_0; LE_REFL; LE_0; SOME_FLAGS] THEN IH_ENSURES_TAC
  ]);;

(* ========================================================================= *)
(* Slice 23 Proofs: .Lho_eval_arith (255 bytes)                              *)
(* ========================================================================= *)

let ho_i64_add_ovf = new_definition
 `ho_i64_add_ovf (a:int64) (b:int64) <=> ~(ival a + ival b = ival (word_add a b))`;;

let ho_eval_arith_contract = new_definition
 `ho_eval_arith_contract (pc:num) (ho:int64) (st_sz:num)
      (arith_f:A->int32->int64#int64#A)
      (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A t:int32 out_p:int64 out0:int64 stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      nonoverlapping (word_sub stk_p (word st_sz), st_sz + 8) (out_p, 8)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                 read RIP s = word (pc + 0x279f) /\
                 read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
                 read RDI s = ho /\ read ESI s = t /\ read RDX s = out_p /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 read (memory :> bytes64 out_p) s = out0 /\
                 ho_mem st s)
            (\s. let res = arith_f st t in
                 read RIP s = ret /\
                 read RSP s = word_add stk_p (word 8) /\
                 read RAX s = FST res /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (FST res = word 1 ==> read (memory :> bytes64 out_p) s = FST (SND res)) /\
                 ho_mem (SND (SND res)) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz);
                        memory :> bytes (out_p, 8)] ,,
             ws_frame ,,
             MAYCHANGE [events])`;;

let TCALC_X86_HO_EVAL_ARITH_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x279f)) tcalc_x86_ho_eval_arith_mc /\
            read RIP s = word (pc + 0x2893) /\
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
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_ea = pc + 0x279f` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x0f4)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let ho_eval_arith_atom_spec = new_definition
 `ho_eval_arith_atom_spec
    (kind_of:A->int32->byte) (val_of:A->int32->int64)
    (deref_f:A->int32->int32->int64#A)
    (st:A) (t:int32) (out0:int64) : int64#int64#A =
    let dr = deref_f st t (word 0) in
    let u = FST dr in
    let st1 = SND dr in
    if ival u < &0 then (u, out0, st1)
    else if kind_of st1 (word_zx u) = word 1 then (word 1, val_of st1 (word_zx u), st1)
    else (word 0, out0, st1)`;;

let TCALC_X86_HO_EVAL_ARITH_ATOM = prove
 (`!(pc:num) (ho:int64) (st_sz:num) (t:int32) (out_p:int64) (out0:int64)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (nodes_of:A->int64) (kind_of:A->int32->byte) (val_of:A->int32->int64)
    (deref_f:A->int32->int32->int64#A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     is_mem_ws_frame ws_frame /\
     ho_deref_contract pc ho st_sz deref_f ho_mem ws_frame /\
     (!st0 x. ~(ival (FST (deref_f st0 x (word 0))) < &0)
              ==> val (FST (deref_f st0 x (word 0))) < 2 EXP 32) /\
     (!st0 s. ho_mem st0 s ==>
        read (memory :> bytes64 ho) s = nodes_of st0 /\
        (!u:int32.
           read (memory :> bytes8 (word_add (nodes_of st0) (word (40 * val u)))) s = kind_of st0 u /\
           read (memory :> bytes64 (word_add (word_add (nodes_of st0) (word (40 * val u))) (word 24))) s = val_of st0 u)) /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), st_sz)] ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 32) \/ a = word_sub stackpointer (word 24) \/
                 a = word_sub stackpointer (word 16) \/ a = word_sub stackpointer (word 8) \/
                 a = stackpointer \/ a = out_p) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), st_sz)] ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48);
                    memory :> bytes (out_p, 8)] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     nonoverlapping (word (pc + 0x279f), 255) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (word (pc + 0x279f), 255) (out_p, 8) /\
     nonoverlapping (word pc, 11816) (out_p, 8) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (out_p, 8)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x2855) /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RBX s = ho /\ read RBP s = out_p /\
                read R12 s = word_zx t /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 out_p) s = out0 /\
                ho_mem st s)
           (\s. let res = ho_eval_arith_atom_spec kind_of val_of deref_f st t out0 in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 out_p) s = FST (SND res) /\
                ho_mem (SND (SND res)) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (48 + st_sz)), 48 + st_sz);
                       memory :> bytes (out_p, 8)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ho_eval_arith_atom_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `dr:int64#A = (deref_f:A->int32->int32->int64#A) st t (word 0)` THEN
  ABBREV_TUPLE_TAC "dr" ["u"; "st1"] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x2862`
   `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
        read RSP s = word_sub stackpointer (word 40) /\
        read RAX s = u /\
        read RBX s = ho /\ read RBP s = out_p /\ read R14 s = r14_0 /\ read R15 s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 out_p) s = out0 /\
        ho_mem st1 s` THEN
  CONJ_TAC THENL [
    GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0bc3`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 48) /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x2862) /\
          read RDI s = ho /\ read ESI s = t /\ read EDX s = word 0 /\
          read RBX s = ho /\ read RBP s = out_p /\ read R12 s = word_zx t /\ read R13 s = r13_c /\
          read R14 s = r14_0 /\ read R15 s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 out_p) s = out0 /\
          ho_mem st s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_EVAL_ARITH) THEN
      ABBREV_TAC `pc_ea = pc + 0x279f` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x0b6)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (1--4) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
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
        if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_deref_contract")) (concl cth) then
          let dc = SPECL [`st:A`; `t:int32`; `word 0:int32`;
                          `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x2862):int64`;
                          `ho:int64`; `out_p:int64`; `word_zx (t:int32):int64`; `r13_c:int64`;
                          `r14_0:int64`; `r15_0:int64`]
                         (REWRITE_RULE[ho_deref_contract] cth) in
          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE dc))
        else fail()) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS; WORD_SUB_SUB_NORM] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS; WORD_SUB_SUB_NORM]) THEN
        NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["u"; "st1"; "dr"] THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `tcalc_x86_ho_mc`)) (concl h) then
                 MP_TAC (SPECL [`s0:x86state`; `s1:x86state`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
               else fail()) THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `word 32:int64`)) (concl h) && can (find_term ((=) `out_p:int64`)) (concl h) then
                 W (fun (_, w) ->
                   let a_tm = rand (rand (lhand (lhs w))) in
                   MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
               else fail()) THEN NO_TAC)
      ]
    ];
    ASM_CASES_TAC `ival (u:int64) < &0` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_EVAL_ARITH) THEN
      ABBREV_TAC `pc_ea = pc + 0x279f` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x0c3)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (3--8) THEN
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
      SUBGOAL_THEN `word_zx (word_zx (u:int64):int32):int64 = u` ASSUME_TAC THENL
      [SUBGOAL_THEN `val (u:int64) < 2 EXP 32` ASSUME_TAC THENL
       [EXPAND_TAC "u" THEN EXPAND_TAC "dr" THEN
        FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `2 EXP 32`)) (concl th) then
          MATCH_MP_TAC th THEN UNDISCH_TAC `~(ival (u:int64) < &0)` THEN
          EXPAND_TAC "u" THEN EXPAND_TAC "dr" THEN REWRITE_TAC[] else fail());
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64;
                    MOD_MOD_EXP_MIN; ARITH_RULE `MIN 64 32 = 32 /\ MIN 32 64 = 32`] THEN
        MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]];
       ALL_TAC] THEN
      ASM_CASES_TAC `(kind_of:A->int32->byte) st1 (word_zx u) = word 1` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_EVAL_ARITH) THEN
        SUBGOAL_THEN
          `read (memory :> bytes64 ho) s0 = nodes_of st1 /\
           read (memory :> bytes8 (word_add (nodes_of st1) (word (40 * val (word_zx (u:int64):int32))))) s0 = kind_of st1 (word_zx u) /\
           read (memory :> bytes64 (word_add (word_add (nodes_of st1) (word (40 * val (word_zx u:int32)))) (word 24))) s0 = val_of st1 (word_zx u)`
          STRIP_ASSUME_TAC THENL
        [FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `nodes_of:A->int64`)) (concl th) then
           MP_TAC (MP (SPECL [`st1:A`; `s0:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st1 s0`)) THEN
           STRIP_TAC THEN ASM_REWRITE_TAC[] else fail()); ALL_TAC] THEN
        ABBREV_TAC `pc_ea = pc + 0x279f` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x0c3)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (3--5) THEN
        SUBGOAL_THEN `read RCX s5 = word_add (nodes_of st1) (word (40 * val (word_zx (u:int64):int32)))`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s5` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN
         GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM (ASSUME `word_zx (word_zx (u:int64):int32):int64 = u`)] THEN
         REWRITE_TAC[HO_NODE_ADDR_SIB]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (6--7) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (8--17) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `48`
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_EVAL_ARITH) THEN
        SUBGOAL_THEN
          `read (memory :> bytes64 ho) s0 = nodes_of st1 /\
           read (memory :> bytes8 (word_add (nodes_of st1) (word (40 * val (word_zx (u:int64):int32))))) s0 = kind_of st1 (word_zx u)`
          STRIP_ASSUME_TAC THENL
        [FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `nodes_of:A->int64`)) (concl th) then
           MP_TAC (MP (SPECL [`st1:A`; `s0:x86state`] th) (ASSUME `(ho_mem:A->x86state->bool) st1 s0`)) THEN
           STRIP_TAC THEN ASM_REWRITE_TAC[] else fail()); ALL_TAC] THEN
        ABBREV_TAC `pc_ea = pc + 0x279f` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x0c3)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; HO_BIT63_EQ_IVAL_LT_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (3--5) THEN
        SUBGOAL_THEN `read RCX s5 = word_add (nodes_of st1) (word (40 * val (word_zx (u:int64):int32)))`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s5` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN
         GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM (ASSUME `word_zx (word_zx (u:int64):int32):int64 = u`)] THEN
         REWRITE_TAC[HO_NODE_ADDR_SIB]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (6--7) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_EVAL_ARITH_EXEC (8--14) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `word 48:int64`)) (concl pth) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 25: .Lho_guard_scan pure specification & soundness theorems         *)
(* ========================================================================= *)

let ho_guard_scan_contract = new_definition
 `ho_guard_scan_contract (pc:num) (ho:int64) (st_sz:num) (guards:int64) (nguards:int64)
      (scan_f:A->num->int64#A)
      (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A i:num stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      i < val nguards
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                 read RIP s = word (pc + 0x28cb) /\
                 read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
                 read RDI s = ho /\ read RSI s = word_add guards (word (40 * i)) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 ho_mem st s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add stk_p (word 8) /\
                 read RAX s = FST (scan_f st i) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 ho_mem (SND (scan_f st i)) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz)] ,,
             ws_frame ,,
             MAYCHANGE [events])`;;

let ho_gs_loop_spec = new_recursive_definition num_RECURSION
 `(ho_gs_loop_spec 0 (fuel_en:int32) (fuel_of:A->int64) (fuel_dec:A->A)
      (same_f:A->int32->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
      (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
      (sl_space:int32->int32) (sl_next:int32->int32)
      (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32) (seen_fn:num->int64)
      (g_kind:int32) (g_space:int32) (g_a:int32) (g_num:int64)
      (def_cnt:int64) (undet:int32) (cur:int32) (st:A) =
      (word 0xfffffffffffffffe:int64, st)) /\
  (ho_gs_loop_spec (SUC nsteps) fuel_en fuel_of fuel_dec same_f poss_f
      sl_id sl_label sl_schema sl_space sl_next
      slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
      def_cnt undet cur st =
      if cur = word 0xffffffff then
        if g_kind = word 5 then (word 0:int64, st)
        else if ~(undet = word 0) then (word 0xffffffffffffffff:int64, st)
        else if g_kind = word 1 then ((if def_cnt = word 0 then word 1 else word 0), st)
        else ((if def_cnt = g_num then word 1 else word 0), st)
      else if ~(fuel_en = word 0) /\ fuel_of st = word 0 then
        (word 0xfffffffffffffffe:int64, st)
      else
        let st1 = if ~(fuel_en = word 0) then fuel_dec st else st in
        let nxt = sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          ho_gs_loop_spec nsteps fuel_en fuel_of fuel_dec same_f poss_f
            sl_id sl_label sl_schema sl_space sl_next
            slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
            def_cnt undet nxt st1
        else if ~(sl_schema cur = word 0) then
          if g_kind = word 5 then
            ho_gs_loop_spec nsteps fuel_en fuel_of fuel_dec same_f poss_f
              sl_id sl_label sl_schema sl_space sl_next
              slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
              def_cnt undet nxt st1
          else if slot_opened = word 0 \/ val nsl <= val cur \/ opened_fn cur = word 0 then
            (word 0xfffffffffffffff9:int64, st1)
          else
            let pr = poss_f st1 g_a (opened_fn cur) in
            if ival (FST pr) < &0 then pr
            else
              let undet' = if FST pr = word 1 then word 1 else undet in
              ho_gs_loop_spec nsteps fuel_en fuel_of fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                def_cnt undet' nxt (SND pr)
        else
          let sr = same_f st1 g_a (sl_label cur) (word 0) in
          if ival (FST sr) < &0 then sr
          else if FST sr = word 1 then
            if g_kind = word 5 then (word 1:int64, SND sr)
            else if g_kind = word 1 then (word 0:int64, SND sr)
            else if g_kind = word 9 /\ ~ho_bsearch_aux (val g_num) seen_fn (sl_id cur) 0 (val g_num) then
              (word 0:int64, SND sr)
            else
              ho_gs_loop_spec nsteps fuel_en fuel_of fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                (word_add def_cnt (word 1)) undet nxt (SND sr)
          else if g_kind = word 5 then
            ho_gs_loop_spec nsteps fuel_en fuel_of fuel_dec same_f poss_f
              sl_id sl_label sl_schema sl_space sl_next
              slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
              def_cnt undet nxt (SND sr)
          else
            let pr = poss_f (SND sr) g_a (sl_label cur) in
            if ival (FST pr) < &0 then pr
            else if FST pr = word 1 then (word 0:int64, SND pr)
            else
              ho_gs_loop_spec nsteps fuel_en fuel_of fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                def_cnt undet nxt (SND pr))`;;

let HO_GUARD_SCAN_POSSIBLE_REFUTES_BEATS_UNDET = prove
 (`!nsteps fuel_en fuel_of fuel_dec same_f poss_f
    sl_id sl_label sl_schema sl_space sl_next
    slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
    def_cnt undet cur st:A.
     ~(cur = word 0xffffffff) /\
     (fuel_en = word 0 \/ ~(fuel_of st = word 0)) /\
     (g_space = word 0xffffffff \/ sl_space cur = g_space) /\
     sl_schema cur = word 0 /\
     ~(g_kind = word 5) /\
     (let st1 = if ~(fuel_en = word 0) then fuel_dec st else st in
      let sr = same_f st1 g_a (sl_label cur) (word 0) in
      ~(ival (FST sr) < &0) /\ ~(FST sr = word 1) /\
      FST (poss_f (SND sr) g_a (sl_label cur)) = word 1)
     ==> FST (ho_gs_loop_spec (SUC nsteps) fuel_en fuel_of fuel_dec same_f poss_f
                sl_id sl_label sl_schema sl_space sl_next
                slot_opened nsl opened_fn seen_fn g_kind g_space g_a g_num
                def_cnt undet cur st) = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ho_gs_loop_spec; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(~(fuel_en:int32 = word 0) /\ (fuel_of:A->int64) st = word 0) /\
                ~(~(g_space:int32 = word 0xffffffff) /\ ~(sl_space (cur:int32) = g_space))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[HO_IVAL_WORD_0; FST] THEN
  SUBGOAL_THEN `~(ival (word 1:int64) < &0)` (fun th -> REWRITE_TAC[th; FST]) THEN
  REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let TCALC_X86_HO_GUARD_SCAN_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x28cb)) tcalc_x86_ho_guard_scan_mc /\
            read RIP s = word (pc + 0x2a98) /\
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
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_gs = pc + 0x28cb` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_gs + 0x1cd)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_gs" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_GUARD_SCAN_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_GUARD_SCAN_COLLECT_NULL = prove
 (`!pc ho g stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 g_a g_num.
     ~(g_num = word 0) /\
     nonoverlapping (word (pc + 0x28cb), 476) (word_sub stackpointer (word 72), 80) /\
     nonoverlapping (g, 40) (word_sub stackpointer (word 72), 80)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x28cb)) tcalc_x86_ho_guard_scan_mc /\
                read RIP s = word (pc + 0x28cb) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read RSI s = g /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes32 g) s = word 9 /\
                read (memory :> bytes32 (word_add g (word 8))) s = g_a /\
                read (memory :> bytes64 (word_add g (word 16))) s = g_num /\
                read (memory :> bytes64 (word_add g (word 32))) s = word 0)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 0 /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 72), 72)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_gs = pc + 0x28cb` THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_GUARD_SCAN_EXEC (1--17) THEN
  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_GUARD_SCAN_EXEC (18--19) THEN
  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_GUARD_SCAN_EXEC (20--21) THEN
  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_GUARD_SCAN_EXEC (22--31) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `72`)) THEN REWRITE_TAC (stack_frame_rews `72`) THEN
  SAFE_MONOTONE_MAYCHANGE_TAC);;

(* ========================================================================= *)
(* Slice 26: .Lho_decide_guards pure specification & compositional proofs    *)
(* ========================================================================= *)

let ho_decide_guards_contract = new_definition
 `ho_decide_guards_contract (pc:num) (ho:int64) (st_sz:num)
      (dg_f:A->int64->int64->int64#bool#num#A)
      (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st:A guards:int64 nguards:int64 out_fail:int64 out_fail0:int64
     stk_p:int64 ret:int64 rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ensures x86
        (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
             read RIP s = word (pc + 0x2aa7) /\
             read RSP s = stk_p /\ read (memory :> bytes64 stk_p) s = ret /\
             read RDI s = ho /\ read RSI s = guards /\ read RDX s = nguards /\ read RCX s = out_fail /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = out_fail0) /\
             ho_mem st s)
        (\s. let res = dg_f st guards nguards in
             read RIP s = ret /\
             read RSP s = word_add stk_p (word 8) /\
             read RAX s = FST res /\
             read RBX s = rbx0 /\ read RBP s = rbp0 /\
             read R12 s = r12_0 /\ read R13 s = r13_0 /\
             read R14 s = r14_0 /\ read R15 s = r15_0 /\
             (~(out_fail = word 0)
              ==> read (memory :> bytes64 out_fail) s =
                  if FST (SND res) then word (FST (SND (SND res))) else out_fail0) /\
             ho_mem (SND (SND (SND res))) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word st_sz), st_sz);
                    memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let ho_dg_eval_one = new_definition
 `ho_dg_eval_one
    (same_f:A->int32->int32->int32->int64#A)
    (poss_f:A->int32->int32->int64#A)
    (arith_f:A->int32->int64#int64#A)
    (scan_f:A->num->int64#A)
    (g_kind:num->int32) (g_a:num->int32) (g_b:num->int32)
    (i:num) (st:A) : int64#A =
    let k = g_kind i in
    if k = word 0 then same_f st (g_a i) (g_b i) (word 0)
    else if k = word 6 then
      let pr = poss_f st (g_a i) (g_b i) in
      if ival (FST pr) < &0 then pr
      else (word_xor (FST pr) (word 1), SND pr)
    else if k = word 7 \/ k = word 8 then
      let ra = arith_f st (g_a i) in
      if ~(FST ra = word 1) then (FST ra, SND (SND ra))
      else
        let rb = arith_f (SND (SND ra)) (g_b i) in
        if ~(FST rb = word 1) then (FST rb, SND (SND rb))
        else
          let va = FST (SND ra) in
          let vb = FST (SND rb) in
          let ok = if k = word 7 then ival va < ival vb else ival va <= ival vb in
          ((if ok then word 1 else word 0), SND (SND rb))
    else if k = word 1 \/ k = word 2 \/ k = word 5 \/ k = word 9 then
      scan_f st i
    else (word 0xfffffffffffffff9, st)`;;

let ho_dg_loop_spec = new_recursive_definition num_RECURSION
 `(ho_dg_loop_spec 0 same_f poss_f arith_f scan_f g_kind g_a g_b (i:num) (undet:bool) (st:A) =
     ((if undet then word 0xffffffffffffffff else word 1), F, 0, st)) /\
  (ho_dg_loop_spec (SUC rem_n) same_f poss_f arith_f scan_f g_kind g_a g_b i undet st =
     let r = ho_dg_eval_one same_f poss_f arith_f scan_f g_kind g_a g_b i st in
     let rc = FST r in
     let st1 = SND r in
     if rc = word 1 then
       ho_dg_loop_spec rem_n same_f poss_f arith_f scan_f g_kind g_a g_b (SUC i) undet st1
     else if rc = word 0 then
       (word 0xfffffffffffffff8, T, i, st1)
     else if rc = word 0xffffffffffffffff then
       ho_dg_loop_spec rem_n same_f poss_f arith_f scan_f g_kind g_a g_b (SUC i) T st1
     else (rc, F, 0, st1))`;;

let ho_decide_guards_spec = new_definition
 `ho_decide_guards_spec same_f poss_f arith_f scan_f g_kind g_a g_b (nguards:int64) (st:A) =
    ho_dg_loop_spec (val nguards) same_f poss_f arith_f scan_f g_kind g_a g_b 0 F st`;;

let HO_DECIDE_GUARDS_REFUSAL_BEATS_UNDET = prove
 (`!rem_n same_f poss_f arith_f scan_f g_kind g_a g_b i undet st:A.
     FST (ho_dg_eval_one same_f poss_f arith_f scan_f g_kind g_a g_b i st) = word 0
     ==> FST (ho_dg_loop_spec (SUC rem_n) same_f poss_f arith_f scan_f g_kind g_a g_b i undet st) =
         word 0xfffffffffffffff8 /\
         FST (SND (ho_dg_loop_spec (SUC rem_n) same_f poss_f arith_f scan_f g_kind g_a g_b i undet st)) = T /\
         FST (SND (SND (ho_dg_loop_spec (SUC rem_n) same_f poss_f arith_f scan_f g_kind g_a g_b i undet st))) = i`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ho_dg_loop_spec; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN `~(word 0:int64 = word 1)` (fun th -> REWRITE_TAC[th; FST; SND]) THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC);;

let TCALC_X86_HO_DECIDE_GUARDS_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x2aa7)) tcalc_x86_ho_decide_guards_mc /\
            read RIP s = word (pc + 0x2c09) /\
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
       (MAYCHANGE [RIP; RSP; RBX; RBP; R12; R13; R14; R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_dg = pc + 0x2aa7` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_dg + 0x162)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dg" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_GUARDS_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_HO_DECIDE_GUARDS_EMPTY = prove
 (`!pc ho guards out_fail stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     nonoverlapping (word (pc + 0x2aa7), 369) (word_sub stackpointer (word 88), 96)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x2aa7)) tcalc_x86_ho_decide_guards_mc /\
                read RIP s = word (pc + 0x2aa7) /\
                read RSP s = stackpointer /\ read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ho /\ read RSI s = guards /\ read RDX s = word 0 /\ read RCX s = out_fail /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 1 /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 88), 88)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  MAP_EVERY ENSURES_EXISTING_PRESERVED_TAC [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_dg = pc + 0x2aa7` THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_GUARDS_EXEC (1--15) THEN
  RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL; WORD_XOR_REFL] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_GUARDS_EXEC (16--17) THEN
  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_GUARDS_EXEC (18--27) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `88`)) THEN REWRITE_TAC (stack_frame_rews `88`) THEN
  SAFE_MONOTONE_MAYCHANGE_TAC);;

(* ========================================================================= *)
(* Slice 27: tcalc_x86_ho_decide_step pure specification, rollback & proofs  *)
(* ========================================================================= *)

let ho_unify_list_spec = new_recursive_definition num_RECURSION
 `(ho_unify_list_spec 0 (unify_f:A->int32->int32->int64#A)
      (lhs_fn:num->int32) (rhs_fn:num->int32) (i:num) (st:A) : int64#A =
      (word 1, st)) /\
  (ho_unify_list_spec (SUC rem_n) unify_f lhs_fn rhs_fn i st =
      let ur = unify_f st (lhs_fn i) (rhs_fn i) in
      if FST ur = word 1 then
        ho_unify_list_spec rem_n unify_f lhs_fn rhs_fn (SUC i) (SND ur)
      else ur)`;;

let ho_decide_step_abort_spec = new_definition
 `ho_decide_step_abort_spec
    (told_set:A->int64->int64->A) (sp_set:A->int64->A) (fuel_set:A->int64->A)
    (undo_f:A->int64->int32->A)
    (entry_mark:int64) (entry_top:int32) (entry_sp:int64) (entry_fuel:int64)
    (rc:int64) (st:A) : int64#A =
    let st1 = undo_f (sp_set (told_set st (word 0) (word 0)) entry_sp) entry_mark entry_top in
    let st2 = if ~(rc = word 0xfffffffffffffff8) /\ ival rc <= --(&3)
              then fuel_set st1 entry_fuel else st1 in
    (rc, st2)`;;

let ho_decide_step_spec = new_definition
 `ho_decide_step_spec
    (mark_of:A->int64) (top_of:A->int32) (sp_of:A->int64) (fuel_of:A->int64)
    (told_set:A->int64->int64->A) (sp_set:A->int64->A) (fuel_set:A->int64->A)
    (undo_f:A->int64->int32->A)
    (unify_f:A->int32->int32->int64#A)
    (sep_f:A->int64#A)
    (dg_f:A->int64->int64->int64#bool#num#A)
    (pat_fn:num->int32) (lab_fn:num->int32)
    (tell_l:num->int32) (tell_r:num->int32)
    (guards:int64) (apart:int64) (nuse:int64) (ntells:int64) (nguards:int64) (napart:int64)
    (ask_cut:int32) (st:A) : int64#bool#num#A =
    let entry_mark = mark_of st in
    let entry_top = top_of st in
    let entry_sp = sp_of st in
    let entry_fuel = fuel_of st in
    let abort = \(rc:int64) (fail_wr:bool) (fail_idx:num) (stx:A).
      let r = ho_decide_step_abort_spec told_set sp_set fuel_set undo_f
                entry_mark entry_top entry_sp entry_fuel rc stx in
      (FST r, fail_wr, fail_idx, SND r) in
    let st0 = if ask_cut = word 0 then told_set st apart napart
              else told_set st (word 0) (word 0) in
    let ur = ho_unify_list_spec (val nuse) unify_f pat_fn lab_fn 0 st0 in
    if ~(FST ur = word 1) then abort (FST ur) F 0 (SND ur)
    else if ask_cut = word 0 then
      let tr = ho_unify_list_spec (val ntells) unify_f tell_l tell_r 0 (SND ur) in
      if ~(FST tr = word 1) then abort (FST tr) F 0 (SND tr)
      else
        let sr = sep_f (SND tr) in
        if ~(FST sr = word 1) then abort (FST sr) F 0 (SND sr)
        else
          let gr = dg_f (SND sr) guards nguards in
          if ~(FST gr = word 1) then abort (FST gr) (FST (SND gr)) (FST (SND (SND gr))) (SND (SND (SND gr)))
          else (word 1, FST (SND gr), FST (SND (SND gr)), told_set (SND (SND (SND gr))) (word 0) (word 0))
    else
      let sr1 = sep_f (SND ur) in
      if ~(FST sr1 = word 1) then abort (FST sr1) F 0 (SND sr1)
      else
        let gr = dg_f (SND sr1) guards nguards in
        if ~(FST gr = word 1) then abort (FST gr) (FST (SND gr)) (FST (SND (SND gr))) (SND (SND (SND gr)))
        else
          let st_ap = told_set (SND (SND (SND gr))) apart napart in
          let tr = ho_unify_list_spec (val ntells) unify_f tell_l tell_r 0 st_ap in
          if ~(FST tr = word 1) then abort (FST tr) (FST (SND gr)) (FST (SND (SND gr))) (SND tr)
          else
            let sr2 = sep_f (SND tr) in
            if ~(FST sr2 = word 1) then abort (FST sr2) (FST (SND gr)) (FST (SND (SND gr))) (SND sr2)
            else (word 1, FST (SND gr), FST (SND (SND gr)), told_set (SND sr2) (word 0) (word 0))`;;

let HO_DECIDE_STEP_SOUND_ROLLBACK = prove
 (`!told_set sp_set fuel_set undo_f entry_mark entry_top entry_sp entry_fuel rc st:A.
     FST (ho_decide_step_abort_spec told_set sp_set fuel_set undo_f
            entry_mark entry_top entry_sp entry_fuel rc st) = rc /\
     ((rc = word 0xfffffffffffffff8 \/ --(&3) < ival rc)
      ==> SND (ho_decide_step_abort_spec told_set sp_set fuel_set undo_f
                 entry_mark entry_top entry_sp entry_fuel rc st) =
          undo_f (sp_set (told_set st (word 0) (word 0)) entry_sp) entry_mark entry_top) /\
     (~(rc = word 0xfffffffffffffff8) /\ ival rc <= --(&3)
      ==> SND (ho_decide_step_abort_spec told_set sp_set fuel_set undo_f
                 entry_mark entry_top entry_sp entry_fuel rc st) =
          fuel_set (undo_f (sp_set (told_set st (word 0) (word 0)) entry_sp) entry_mark entry_top) entry_fuel)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ho_decide_step_abort_spec; LET_DEF; LET_END_DEF; FST; SND] THEN
  CONJ_TAC THENL [
    DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL [
      ASM_REWRITE_TAC[];
      COND_CASES_TAC THENL [POP_ASSUM (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC; REFL_TAC]
    ];
    STRIP_TAC THEN ASM_REWRITE_TAC[]
  ]);;

let TCALC_X86_HO_DECIDE_STEP_ABORT_CORRECT = prove
 (`!(pc:num) (ho:int64) (st_sz:num) (rc:int64)
    (entry_mark:int64) (entry_top:int32) (entry_sp:int64) (entry_fuel:int64)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (told_set:A->int64->int64->A) (sp_set:A->int64->A) (fuel_set:A->int64->A)
    (undo_f:A->int64->int32->A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     is_mem_ws_frame ws_frame /\
     ho_undo_contract pc ho undo_f ho_mem ws_frame /\
     (!s0 s1. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
               MAYCHANGE SOME_FLAGS ,,
               ws_frame ,, MAYCHANGE [events]) s0 s1
              ==> bytes_loaded s0 (word pc) tcalc_x86_ho_mc ==> bytes_loaded s1 (word pc) tcalc_x86_ho_mc) /\
     (!s0 s1 a. (a = word_sub stackpointer (word 72) \/
                 a = word_sub stackpointer (word 48) \/ a = word_sub stackpointer (word 40) \/
                 a = word_sub stackpointer (word 32) \/ a = word_sub stackpointer (word 24) \/
                 a = word_sub stackpointer (word 16) \/ a = word_sub stackpointer (word 8) \/
                 a = stackpointer) /\
                (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 ws_frame ,, MAYCHANGE [events]) s0 s1
                ==> read (memory :> bytes64 a) s1 = read (memory :> bytes64 a) s0) /\
     (!st0 v1 v2 v3 s0 s1. ho_mem st0 s0 /\
        read (memory :> bytes64 (word_add ho (word 56))) s1 = v1 /\
        read (memory :> bytes64 (word_add ho (word 136))) s1 = v2 /\
        read (memory :> bytes64 (word_add ho (word 400))) s1 = v3 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R15] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 112), 112)] ,,
         MAYCHANGE [memory :> bytes64 (word_add ho (word 56));
                    memory :> bytes64 (word_add ho (word 136));
                    memory :> bytes64 (word_add ho (word 400))] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem (sp_set (told_set st0 v1 v2) v3) s1) /\
     (!st0 vf s0 s1. ho_mem st0 s0 /\
        read (memory :> bytes64 (word_add ho (word 144))) s1 = vf /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes64 (word_add ho (word 144))] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem (fuel_set st0 vf) s1) /\
     (!st0 s0 s1. ho_mem st0 s0 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem st0 s1) /\
     (!s0 s1. MAYCHANGE [memory :> bytes64 (word_add ho (word 56));
                         memory :> bytes64 (word_add ho (word 136));
                         memory :> bytes64 (word_add ho (word 144));
                         memory :> bytes64 (word_add ho (word 400))] s0 s1 ==> ws_frame s0 s1) /\
     nonoverlapping (word (pc + 0x2c18), 528) (word_sub stackpointer (word 112), 120) /\
     nonoverlapping (word pc, 11816) (word_sub stackpointer (word 112), 120) /\
     nonoverlapping (word (pc + 0x2c18), 528) (ho, 456) /\
     nonoverlapping (word pc, 11816) (ho, 456) /\
     nonoverlapping (ho, 456) (word_sub stackpointer (word 112), 120)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
                read RIP s = word (pc + 0x2dcb) /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RAX s = rc /\ read RBX s = ho /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = entry_mark /\
                read (memory :> bytes32 (word_sub stackpointer (word 88))) s = entry_top /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = entry_sp /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_mem st s)
           (\s. let res = ho_decide_step_abort_spec told_set sp_set fuel_set undo_f
                            entry_mark entry_top entry_sp entry_fuel rc st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (SND res) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (112 + st_sz)), 112 + st_sz)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ho_decide_step_abort_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `st1:A = (undo_f:A->int64->int32->A) ((sp_set:A->int64->A) ((told_set:A->int64->int64->A) st (word 0) (word 0)) entry_sp) entry_mark entry_top` THEN
  ENSURES_SEQUENCE_TAC `pc + 0x2dfe`
   `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
        read RSP s = word_sub stackpointer (word 104) /\
        read RBX s = ho /\ read R15 s = rc /\
        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        ho_mem st1 s` THEN
  CONJ_TAC THENL [
    GHOST_INTRO_TAC `rbp_c:int64` `read RBP` THEN
    GHOST_INTRO_TAC `r12_c:int64` `read R12` THEN
    GHOST_INTRO_TAC `r13_c:int64` `read R13` THEN
    GHOST_INTRO_TAC `r14_c:int64` `read R14` THEN
    ENSURES_SEQUENCE_TAC `pc:num`
     `\s. bytes_loaded s (word pc) tcalc_x86_ho_mc /\
          read RSP s = word_sub stackpointer (word 112) /\
          read (memory :> bytes64 (word_sub stackpointer (word 112))) s = word (pc + 0x2dfe) /\
          read RDI s = ho /\ read RSI s = entry_mark /\ read EDX s = entry_top /\
          read RBX s = ho /\ read RBP s = rbp_c /\ read R12 s = r12_c /\
          read R13 s = r13_c /\ read R14 s = r14_c /\ read R15 s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = entry_fuel /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          ho_mem (sp_set (told_set st (word 0) (word 0)) entry_sp) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_DECIDE_STEP) THEN
      ABBREV_TAC `pc_ds = pc + 0x2c18` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1b3)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (1--9) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[HO_READ_32_REGS_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_HO_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && can (find_term ((=) `told_set:A->int64->int64->A`)) (concl pth) then
               MATCH_MP_TAC pth THEN
               EXISTS_TAC `s0:x86state` THEN
               ASM_REWRITE_TAC[SOME_FLAGS] THEN
               REPEAT CONJ_TAC THEN
               TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
               RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN
               SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN
       SUBGOAL_THEN `word_sub (stackpointer:int64) (word 112) = word_add (word_sub stackpointer (word (112 + st_sz))) (word st_sz)`
         (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
       [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
       MATCH_MP_TAC HO_WS_FRAME_LIFT THEN
       EXISTS_TAC `MAYCHANGE [memory :> bytes64 (word_add ho (word 56));
                              memory :> bytes64 (word_add ho (word 136));
                              memory :> bytes64 (word_add ho (word 144));
                              memory :> bytes64 (word_add ho (word 400))]` THEN
       CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC]);
      FIRST_ASSUM (fun cth ->
        if can (find_term (fun t -> is_const t && fst (dest_const t) = "ho_undo_contract")) (concl cth) then
          let uc = SPECL [`(sp_set:A->int64->A) ((told_set:A->int64->int64->A) st (word 0) (word 0)) entry_sp`;
                          `entry_mark:int64`; `entry_top:int32`;
                          `word_sub (stackpointer:int64) (word 112)`; `word (pc + 0x2dfe):int64`;
                          `ho:int64`; `rbp_c:int64`; `r12_c:int64`; `r13_c:int64`; `r14_c:int64`; `rc:int64`]
                         (REWRITE_RULE[ho_undo_contract] cth) in
          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (NORM_STACK_RULE uc))
        else fail()) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
        NORM_STACK_ASSUMS_TAC THEN UNABBREV_TAC "st1" THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `tcalc_x86_ho_mc`)) (concl h) then
                 MP_TAC (SPECL [`s0:x86state`; `s1:x86state`] h) THEN ASM_SIMP_TAC[SOME_FLAGS]
               else fail()) THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `word 72:int64`)) (concl h) then
                 W (fun (_, w) ->
                   let a_tm = rand (rand (lhand (lhs w))) in
                   MP_TAC (SPECL [`s0:x86state`; `s1:x86state`; a_tm] h) THEN ASM_SIMP_TAC[SOME_FLAGS])
               else fail()) THEN NO_TAC)
      ]
    ];
    ASM_CASES_TAC `rc:int64 = word 0xfffffffffffffff8` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_DECIDE_STEP) THEN
      ABBREV_TAC `pc_ds = pc + 0x2c18` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1e6)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (3--11) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (FIRST_ASSUM (fun pth ->
             if is_forall (concl pth) && not (can (find_term ((=) `told_set:A->int64->int64->A`)) (concl pth)) &&
                not (can (find_term ((=) `fuel_set:A->int64->A`)) (concl pth)) &&
                can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
               MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
               ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      SAFE_MONOTONE_MAYCHANGE_TAC;
      ASM_CASES_TAC `ival (rc:int64) <= --(&3)` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0x2c18` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1e6)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (3--4) THEN
        SUBGOAL_THEN `ival (word 0xfffffffffffffffd:int64) = --(&3)` ASSUME_TAC THENL
        [REWRITE_TAC[ival; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `((ival (word_sub rc (word 0xfffffffffffffffd)) < &0 <=>
             ~(ival rc - --(&3) = ival (word_sub rc (word 0xfffffffffffffffd)))) /\
            ~(val (word_sub rc (word 0xfffffffffffffffd)) = 0)) <=>
           --(&3) < ival rc`
          (fun h -> RESOLVE_RIP_TAC[h; INT_ARITH `--(&3) < (x:int) <=> ~(x <= --(&3))`]) THENL
        [MP_TAC (SPECL [`rc:int64`; `word 0xfffffffffffffffd:int64`] SIGNED_CMP64_FLAGS) THEN
         ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (5--15) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && can (find_term ((=) `fuel_set:A->int64->A`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 REPEAT CONJ_TAC THEN
                 TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                 SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        MATCH_MP_TAC HO_WS_FRAME_LIFT THEN
        EXISTS_TAC `MAYCHANGE [memory :> bytes64 (word_add ho (word 56));
                               memory :> bytes64 (word_add ho (word 136));
                               memory :> bytes64 (word_add ho (word 144));
                               memory :> bytes64 (word_add ho (word 400))]` THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC];
        ASM_REWRITE_TAC[FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_HO_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0x2c18` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1e6)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (3--4) THEN
        SUBGOAL_THEN `ival (word 0xfffffffffffffffd:int64) = --(&3)` ASSUME_TAC THENL
        [REWRITE_TAC[ival; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `((ival (word_sub rc (word 0xfffffffffffffffd)) < &0 <=>
             ~(ival rc - --(&3) = ival (word_sub rc (word 0xfffffffffffffffd)))) /\
            ~(val (word_sub rc (word 0xfffffffffffffffd)) = 0)) <=>
           --(&3) < ival rc`
          (fun h -> RESOLVE_RIP_TAC[h; INT_ARITH `--(&3) < (x:int) <=> ~(x <= --(&3))`]) THENL
        [MP_TAC (SPECL [`rc:int64`; `word 0xfffffffffffffffd:int64`] SIGNED_CMP64_FLAGS) THEN
         ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (5--13) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun pth ->
               if is_forall (concl pth) && not (can (find_term ((=) `told_set:A->int64->int64->A`)) (concl pth)) &&
                  not (can (find_term ((=) `fuel_set:A->int64->A`)) (concl pth)) &&
                  can (find_term ((=) `ho_mem:A->x86state->bool`)) (concl pth) then
                 MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ]
  ]);;

let TCALC_X86_HO_DECIDE_STEP_OK_EPILOGUE = prove
 (`!(pc:num) (ho:int64) (st_sz:num)
    (stackpointer:int64) (returnaddress:int64)
    (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64)
    (told_set:A->int64->int64->A)
    (ho_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) (st:A).
     is_mem_ws_frame ws_frame /\
     (!st0 v1 v2 s0 s1. ho_mem st0 s0 /\
        read (memory :> bytes64 (word_add ho (word 56))) s1 = v1 /\
        read (memory :> bytes64 (word_add ho (word 136))) s1 = v2 /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes64 (word_add ho (word 56));
                    memory :> bytes64 (word_add ho (word 136))] ,,
         MAYCHANGE [events]) s0 s1 ==> ho_mem (told_set st0 v1 v2) s1) /\
     (!s0 s1. MAYCHANGE [memory :> bytes64 (word_add ho (word 56));
                         memory :> bytes64 (word_add ho (word 136))] s0 s1 ==> ws_frame s0 s1) /\
     nonoverlapping (word (pc + 0x2c18), 528) (ho, 456) /\
     nonoverlapping (ho, 456) (word_sub stackpointer (word 112), 120)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x2c18)) tcalc_x86_ho_decide_step_mc /\
                read RIP s = word (pc + 0x2daf) /\
                read RSP s = word_sub stackpointer (word 104) /\
                read RBX s = ho /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                ho_mem st s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word 1 /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                ho_mem (told_set st (word 0) (word 0)) s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word (112 + st_sz)), 112 + st_sz)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_ds = pc + 0x2c18` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x197)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN WORD_PC_TAC; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_HO_DECIDE_STEP_EXEC (1--12) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `112`)) THEN REWRITE_TAC (stack_frame_rews `112`) THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (fun pth ->
         if is_forall (concl pth) && can (find_term ((=) `told_set:A->int64->int64->A`)) (concl pth) then
           MATCH_MP_TAC pth THEN EXISTS_TAC `s0:x86state` THEN
           ASM_REWRITE_TAC[SOME_FLAGS] THEN
           REPEAT CONJ_TAC THEN
           TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
           SAFE_MONOTONE_MAYCHANGE_TAC
         else fail()) THEN NO_TAC) THEN
  MATCH_MP_TAC HO_WS_FRAME_LIFT THEN
  EXISTS_TAC `MAYCHANGE [memory :> bytes64 (word_add ho (word 56));
                         memory :> bytes64 (word_add ho (word 136))]` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC]);;

let () = Printf.printf "[PROVED] ho_guards_decide (Slices 23..27 [0x279f..0x2e28), 1,673B)\n%!";;
