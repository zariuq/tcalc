(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_separated_ext and        *)
(* .Lext_activate_apart                                                      *)
(* Target: build/tcalc_x86_ext.o, section .text slices:                      *)
(*   Slice 5: [0x03a7 .. 0x04b8) (273 bytes, tcalc_x86_separated_ext)        *)
(*   Slice 6: [0x04b8 .. 0x05a6) (238 bytes, .Lext_activate_apart)           *)
(* Composes fn_separated (via .Lext_trampoline), TCALC_X86_FIND_RESIDUAL_    *)
(* CORRECT (Slice 3), and TCALC_X86_WATCH_PUSH_CORRECT (Slice 4).            *)
(* ========================================================================= *)

let tcalc_x86_separated_ext_mc =
  assert_elf_slice "tcalc_x86_separated_ext_mc" tcalc_x86_core_object 0x03a7
[
  0x53;                                    (* 3a7 (+0x000): push   %rbx *)
  0x55;                                    (* 3a8 (+0x001): push   %rbp *)
  0x41; 0x54;                              (* 3a9 (+0x002): push   %r12 *)
  0x41; 0x55;                              (* 3ab (+0x004): push   %r13 *)
  0x41; 0x56;                              (* 3ad (+0x006): push   %r14 *)
  0x41; 0x57;                              (* 3af (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                  (* 3b1 (+0x00a): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                        (* 3b5 (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                        (* 3b8 (+0x011): mov    %rsi,%rbp *)
  0x4c; 0x8b; 0x5d; 0x18;                  (* 3bb (+0x014): mov    0x18(%rbp),%r11 *)
  0xe8; 0x3c; 0xfc; 0xff; 0xff;            (* 3bf (+0x018): call   0 (.Lext_trampoline) *)
  0x48; 0x83; 0xf8; 0x02;                  (* 3c4 (+0x01d): cmp    $0x2,%rax *)
  0x0f; 0x85; 0xdb; 0x00; 0x00; 0x00;      (* 3c8 (+0x021): jne    4a9 (+0x102) *)
  0x44; 0x8b; 0xa3; 0xdc; 0x00; 0x00; 0x00; (* 3ce (+0x027): mov    0xdc(%rbx),%r12d *)
  0x4c; 0x8b; 0x6b; 0x70;                  (* 3d5 (+0x02e): mov    0x70(%rbx),%r13 *)
  0x4d; 0x39; 0xec;                        (* 3d9 (+0x032): cmp    %r13,%r12 *)
  0x0f; 0x83; 0xbb; 0x00; 0x00; 0x00;      (* 3dc (+0x035): jae    49d (+0x0f6) *)
  0x48; 0x8b; 0x43; 0x20;                  (* 3e2 (+0x03b): mov    0x20(%rbx),%rax *)
  0x42; 0x83; 0x7c; 0xe0; 0x04; 0x00;      (* 3e6 (+0x03f): cmpl   $0x0,0x4(%rax,%r12,8) *)
  0x0f; 0x85; 0xa3; 0x00; 0x00; 0x00;      (* 3ec (+0x045): jne    495 (+0x0ee) *)
  0x42; 0x8b; 0x0c; 0xe0;                  (* 3f2 (+0x04b): mov    (%rax,%r12,8),%ecx *)
  0xf7; 0xc1; 0x00; 0x00; 0x00; 0x80;      (* 3f6 (+0x04f): test   $0x80000000,%ecx *)
  0x75; 0x0a;                              (* 3fc (+0x055): jne    408 (+0x061) *)
  0x48; 0x8b; 0x45; 0x50;                  (* 3fe (+0x057): mov    0x50(%rbp),%rax *)
  0x44; 0x8b; 0x34; 0x88;                  (* 402 (+0x05b): mov    (%rax,%rcx,4),%r14d *)
  0xeb; 0x0e;                              (* 406 (+0x05f): jmp    416 (+0x06f) *)
  0x81; 0xe1; 0xff; 0xff; 0xff; 0x7f;      (* 408 (+0x061): and    $0x7fffffff,%ecx *)
  0x48; 0x8b; 0x45; 0x58;                  (* 40e (+0x067): mov    0x58(%rbp),%rax *)
  0x44; 0x8b; 0x34; 0x88;                  (* 412 (+0x06b): mov    (%rax,%rcx,4),%r14d *)
  0x41; 0x83; 0xfe; 0xff;                  (* 416 (+0x06f): cmp    $0xffffffff,%r14d *)
  0x74; 0x79;                              (* 41a (+0x073): je     495 (+0x0ee) *)
  0x48; 0x8b; 0x45; 0x48;                  (* 41c (+0x075): mov    0x48(%rbp),%rax *)
  0x46; 0x8b; 0x3c; 0xf0;                  (* 420 (+0x079): mov    (%rax,%r14,8),%r15d *)
  0x46; 0x8b; 0x74; 0xf0; 0x04;            (* 424 (+0x07d): mov    0x4(%rax,%r14,8),%r14d *)
  0x48; 0x8b; 0x55; 0x40;                  (* 429 (+0x082): mov    0x40(%rbp),%rdx *)
  0x44; 0x89; 0xf9;                        (* 42d (+0x086): mov    %r15d,%ecx *)
  0x48; 0xc1; 0xe1; 0x04;                  (* 430 (+0x089): shl    $0x4,%rcx *)
  0x48; 0x01; 0xd1;                        (* 434 (+0x08d): add    %rdx,%rcx *)
  0x83; 0x79; 0x08; 0x00;                  (* 437 (+0x090): cmpl   $0x0,0x8(%rcx) *)
  0x74; 0xd9;                              (* 43b (+0x094): je     416 (+0x06f) *)
  0x48; 0x89; 0xdf;                        (* 43d (+0x096): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                        (* 440 (+0x099): mov    %rbp,%rsi *)
  0x8b; 0x11;                              (* 443 (+0x09c): mov    (%rcx),%edx *)
  0x8b; 0x49; 0x04;                        (* 445 (+0x09e): mov    0x4(%rcx),%ecx *)
  0x4c; 0x8d; 0x04; 0x24;                  (* 448 (+0x0a1): lea    (%rsp),%r8 *)
  0x4c; 0x8d; 0x4c; 0x24; 0x04;            (* 44c (+0x0a5): lea    0x4(%rsp),%r9 *)
  0xe8; 0x31; 0xfc; 0xff; 0xff;            (* 451 (+0x0aa): call   87 (tcalc_x86_find_residual) *)
  0x48; 0x85; 0xc0;                        (* 456 (+0x0af): test   %rax,%rax *)
  0x78; 0x4e;                              (* 459 (+0x0b2): js     4a9 (+0x102) *)
  0x74; 0x4c;                              (* 45b (+0x0b4): je     4a9 (+0x102) *)
  0x83; 0xf8; 0x02;                        (* 45d (+0x0b6): cmp    $0x2,%eax *)
  0x75; 0xb4;                              (* 460 (+0x0b9): jne    416 (+0x06f) *)
  0x8b; 0x34; 0x24;                        (* 462 (+0x0bb): mov    (%rsp),%esi *)
  0x83; 0xfe; 0xff;                        (* 465 (+0x0be): cmp    $0xffffffff,%esi *)
  0x74; 0x10;                              (* 468 (+0x0c1): je     47a (+0x0d3) *)
  0x48; 0x89; 0xef;                        (* 46a (+0x0c3): mov    %rbp,%rdi *)
  0x44; 0x89; 0xfa;                        (* 46d (+0x0c6): mov    %r15d,%edx *)
  0xe8; 0x9a; 0xfe; 0xff; 0xff;            (* 470 (+0x0c9): call   30f (tcalc_x86_watch_push) *)
  0x48; 0x85; 0xc0;                        (* 475 (+0x0ce): test   %rax,%rax *)
  0x78; 0x2f;                              (* 478 (+0x0d1): js     4a9 (+0x102) *)
  0x8b; 0x74; 0x24; 0x04;                  (* 47a (+0x0d3): mov    0x4(%rsp),%esi *)
  0x83; 0xfe; 0xff;                        (* 47e (+0x0d7): cmp    $0xffffffff,%esi *)
  0x74; 0x93;                              (* 481 (+0x0da): je     416 (+0x06f) *)
  0x48; 0x89; 0xef;                        (* 483 (+0x0dc): mov    %rbp,%rdi *)
  0x44; 0x89; 0xfa;                        (* 486 (+0x0df): mov    %r15d,%edx *)
  0xe8; 0x81; 0xfe; 0xff; 0xff;            (* 489 (+0x0e2): call   30f (tcalc_x86_watch_push) *)
  0x48; 0x85; 0xc0;                        (* 48e (+0x0e7): test   %rax,%rax *)
  0x78; 0x16;                              (* 491 (+0x0ea): js     4a9 (+0x102) *)
  0xeb; 0x81;                              (* 493 (+0x0ec): jmp    416 (+0x06f) *)
  0x49; 0xff; 0xc4;                        (* 495 (+0x0ee): inc    %r12 *)
  0xe9; 0x3c; 0xff; 0xff; 0xff;            (* 498 (+0x0f1): jmp    3d9 (+0x032) *)
  0x44; 0x89; 0xab; 0xdc; 0x00; 0x00; 0x00; (* 49d (+0x0f6): mov    %r13d,0xdc(%rbx) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;            (* 4a4 (+0x0fd): mov    $0x1,%eax *)
  0x48; 0x83; 0xc4; 0x18;                  (* 4a9 (+0x102): add    $0x18,%rsp *)
  0x41; 0x5f;                              (* 4ad (+0x106): pop    %r15 *)
  0x41; 0x5e;                              (* 4af (+0x108): pop    %r14 *)
  0x41; 0x5d;                              (* 4b1 (+0x10a): pop    %r13 *)
  0x41; 0x5c;                              (* 4b3 (+0x10c): pop    %r12 *)
  0x5d;                                    (* 4b5 (+0x10e): pop    %rbp *)
  0x5b;                                    (* 4b6 (+0x10f): pop    %rbx *)
  0xc3                                     (* 4b7 (+0x110): ret *)
];;

let tcalc_x86_activate_apart_mc =
  assert_elf_slice "tcalc_x86_activate_apart_mc" tcalc_x86_core_object 0x04b8
[
  0x53;                                    (* 4b8 (+0x000): push   %rbx *)
  0x55;                                    (* 4b9 (+0x001): push   %rbp *)
  0x41; 0x54;                              (* 4ba (+0x002): push   %r12 *)
  0x41; 0x55;                              (* 4bc (+0x004): push   %r13 *)
  0x41; 0x56;                              (* 4be (+0x006): push   %r14 *)
  0x41; 0x57;                              (* 4c0 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                  (* 4c2 (+0x00a): sub    $0x18,%rsp *)
  0x48; 0x89; 0xfb;                        (* 4c6 (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                        (* 4c9 (+0x011): mov    %rsi,%rbp *)
  0x49; 0x89; 0xd4;                        (* 4cc (+0x014): mov    %rdx,%r12 *)
  0x49; 0x89; 0xcd;                        (* 4cf (+0x017): mov    %rcx,%r13 *)
  0x4d; 0x31; 0xf6;                        (* 4d2 (+0x01a): xor    %r14,%r14 *)
  0x4d; 0x39; 0xee;                        (* 4d5 (+0x01d): cmp    %r13,%r14 *)
  0x0f; 0x83; 0xab; 0x00; 0x00; 0x00;      (* 4d8 (+0x020): jae    589 (+0x0d1) *)
  0x43; 0x8b; 0x14; 0xf4;                  (* 4de (+0x026): mov    (%r12,%r14,8),%edx *)
  0x43; 0x8b; 0x4c; 0xf4; 0x04;            (* 4e2 (+0x02a): mov    0x4(%r12,%r14,8),%ecx *)
  0x48; 0x89; 0xdf;                        (* 4e7 (+0x02f): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                        (* 4ea (+0x032): mov    %rbp,%rsi *)
  0x4c; 0x8d; 0x04; 0x24;                  (* 4ed (+0x035): lea    (%rsp),%r8 *)
  0x4c; 0x8d; 0x4c; 0x24; 0x04;            (* 4f1 (+0x039): lea    0x4(%rsp),%r9 *)
  0xe8; 0x8c; 0xfb; 0xff; 0xff;            (* 4f6 (+0x03e): call   87 (tcalc_x86_find_residual) *)
  0x48; 0x85; 0xc0;                        (* 4fb (+0x043): test   %rax,%rax *)
  0x0f; 0x88; 0x93; 0x00; 0x00; 0x00;      (* 4fe (+0x046): js     597 (+0x0df) *)
  0x0f; 0x84; 0x8d; 0x00; 0x00; 0x00;      (* 504 (+0x04c): je     597 (+0x0df) *)
  0x83; 0xf8; 0x01;                        (* 50a (+0x052): cmp    $0x1,%eax *)
  0x74; 0x72;                              (* 50d (+0x055): je     581 (+0x0c9) *)
  0x4c; 0x8b; 0x7d; 0x68;                  (* 50f (+0x057): mov    0x68(%rbp),%r15 *)
  0x4c; 0x3b; 0x7d; 0x70;                  (* 513 (+0x05b): cmp    0x70(%rbp),%r15 *)
  0x73; 0x77;                              (* 517 (+0x05f): jae    590 (+0x0d8) *)
  0x48; 0x8b; 0x45; 0x40;                  (* 519 (+0x061): mov    0x40(%rbp),%rax *)
  0x4c; 0x89; 0xf9;                        (* 51d (+0x065): mov    %r15,%rcx *)
  0x48; 0xc1; 0xe1; 0x04;                  (* 520 (+0x068): shl    $0x4,%rcx *)
  0x48; 0x01; 0xc1;                        (* 524 (+0x06c): add    %rax,%rcx *)
  0x43; 0x8b; 0x14; 0xf4;                  (* 527 (+0x06f): mov    (%r12,%r14,8),%edx *)
  0x47; 0x8b; 0x44; 0xf4; 0x04;            (* 52b (+0x073): mov    0x4(%r12,%r14,8),%r8d *)
  0x89; 0x11;                              (* 530 (+0x078): mov    %edx,(%rcx) *)
  0x44; 0x89; 0x41; 0x04;                  (* 532 (+0x07a): mov    %r8d,0x4(%rcx) *)
  0xc7; 0x41; 0x08; 0x01; 0x00; 0x00; 0x00; (* 536 (+0x07e): movl   $0x1,0x8(%rcx) *)
  0xc7; 0x41; 0x0c; 0x00; 0x00; 0x00; 0x00; (* 53d (+0x085): movl   $0x0,0xc(%rcx) *)
  0x49; 0x8d; 0x47; 0x01;                  (* 544 (+0x08c): lea    0x1(%r15),%rax *)
  0x48; 0x89; 0x45; 0x68;                  (* 548 (+0x090): mov    %rax,0x68(%rbp) *)
  0x48; 0xff; 0x45; 0x78;                  (* 54c (+0x094): incq   0x78(%rbp) *)
  0x8b; 0x34; 0x24;                        (* 550 (+0x098): mov    (%rsp),%esi *)
  0x83; 0xfe; 0xff;                        (* 553 (+0x09b): cmp    $0xffffffff,%esi *)
  0x74; 0x10;                              (* 556 (+0x09e): je     568 (+0x0b0) *)
  0x48; 0x89; 0xef;                        (* 558 (+0x0a0): mov    %rbp,%rdi *)
  0x44; 0x89; 0xfa;                        (* 55b (+0x0a3): mov    %r15d,%edx *)
  0xe8; 0xac; 0xfd; 0xff; 0xff;            (* 55e (+0x0a6): call   30f (tcalc_x86_watch_push) *)
  0x48; 0x85; 0xc0;                        (* 563 (+0x0ab): test   %rax,%rax *)
  0x78; 0x2f;                              (* 566 (+0x0ae): js     597 (+0x0df) *)
  0x8b; 0x74; 0x24; 0x04;                  (* 568 (+0x0b0): mov    0x4(%rsp),%esi *)
  0x83; 0xfe; 0xff;                        (* 56c (+0x0b4): cmp    $0xffffffff,%esi *)
  0x74; 0x10;                              (* 56f (+0x0b7): je     581 (+0x0c9) *)
  0x48; 0x89; 0xef;                        (* 571 (+0x0b9): mov    %rbp,%rdi *)
  0x44; 0x89; 0xfa;                        (* 574 (+0x0bc): mov    %r15d,%edx *)
  0xe8; 0x93; 0xfd; 0xff; 0xff;            (* 577 (+0x0bf): call   30f (tcalc_x86_watch_push) *)
  0x48; 0x85; 0xc0;                        (* 57c (+0x0c4): test   %rax,%rax *)
  0x78; 0x16;                              (* 57f (+0x0c7): js     597 (+0x0df) *)
  0x49; 0xff; 0xc6;                        (* 581 (+0x0c9): inc    %r14 *)
  0xe9; 0x4c; 0xff; 0xff; 0xff;            (* 584 (+0x0cc): jmp    4d5 (+0x01d) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;            (* 589 (+0x0d1): mov    $0x1,%eax *)
  0xeb; 0x07;                              (* 58e (+0x0d6): jmp    597 (+0x0df) *)
  0x48; 0xc7; 0xc0; 0xf7; 0xff; 0xff; 0xff; (* 590 (+0x0d8): mov    $-9,%rax *)
  0x48; 0x83; 0xc4; 0x18;                  (* 597 (+0x0df): add    $0x18,%rsp *)
  0x41; 0x5f;                              (* 59b (+0x0e3): pop    %r15 *)
  0x41; 0x5e;                              (* 59d (+0x0e5): pop    %r14 *)
  0x41; 0x5d;                              (* 59f (+0x0e7): pop    %r13 *)
  0x41; 0x5c;                              (* 5a1 (+0x0e9): pop    %r12 *)
  0x5d;                                    (* 5a3 (+0x0eb): pop    %rbp *)
  0x5b;                                    (* 5a4 (+0x0ec): pop    %rbx *)
  0xc3                                     (* 5a5 (+0x0ed): ret *)
];;

let TCALC_X86_SEPARATED_EXT_EXEC = X86_MK_EXEC_RULE tcalc_x86_separated_ext_mc;;
let TCALC_X86_ACTIVATE_APART_EXEC = X86_MK_EXEC_RULE tcalc_x86_activate_apart_mc;;
let BYTES_LOADED_EXT_SEPARATED =
  prove_ext_slice_loaded 0x03a7 tcalc_x86_separated_ext_mc;;
let BYTES_LOADED_EXT_ACTIVATE_APART =
  prove_ext_slice_loaded 0x04b8 tcalc_x86_activate_apart_mc;;
let SEP_EXT_NONOVERLAP_SLICE =
  prove_ext_slice_nonoverlap 0x03a7 tcalc_x86_separated_ext_mc;;
let AA_NONOVERLAP_SLICE =
  prove_ext_slice_nonoverlap 0x04b8 tcalc_x86_activate_apart_mc;;

(* Pure watch-key well-formedness predicates and preservation lemmas. *)
let ext_var_key_wf = new_definition
 `ext_var_key_wf (capbind:num) (capenv:num) (k:int32) <=>
    k = word 0xffffffff \/
    (~bit 31 k /\ val k < capbind) \/
    (bit 31 k /\ val (word_and k (word 0x7fffffff)) < capenv)`;;

let ext_watch_heads_wf = new_definition
 `ext_watch_heads_wf (capbind:num) (capenv:num) (nws:int64)
                     (watch_hd:int32->int32) (watch_env_hd:int32->int32) <=>
    (!v:int32. val v < capbind /\ ~(watch_hd v = word 0xffffffff) ==> val (watch_hd v) < val nws) /\
    (!v:int32. val v < capenv /\ ~(watch_env_hd v = word 0xffffffff) ==> val (watch_env_hd v) < val nws)`;;

let EXT_VAR_KEY_WF_NODE = prove
 (`!capbind capenv k v.
     (k = word 3 ==> val (word_zx v:int32) < capbind /\ ~bit 31 (word_zx v:int32)) /\
     (k = word 4 ==> val (word_zx v:int32) < capenv /\ ~bit 31 (word_zx v:int32))
     ==> ext_var_key_wf capbind capenv (ext_var_key k v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ext_var_key; ext_var_key_wf] THEN STRIP_TAC THEN
  ASM_CASES_TAC `k:byte = word 3` THENL [
    ASM_SIMP_TAC[];
    ASM_CASES_TAC `k:byte = word 4` THENL [
      ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
      SUBGOAL_THEN `bit 31 (word_or (word_zx (v:int64):int32) (word 0x80000000)) /\
                    word_and (word_or (word_zx v:int32) (word 0x80000000)) (word 0x7fffffff) = word_zx v`
        (fun th -> ASM_SIMP_TAC[th]) THEN
      CONJ_TAC THENL [
        CONV_TAC WORD_BLAST;
        SUBGOAL_THEN `word_and (word_zx (v:int64):int32) (word 0x80000000) = word 0` MP_TAC THENL
        [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN
         MP_TAC (SPECL [`word_zx (v:int64):int32`; `31`] TESTL_BIT) THEN
         CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[];
         SPEC_TAC (`word_zx (v:int64):int32`, `w:int32`) THEN CONV_TAC WORD_BLAST]
      ];
      ASM_REWRITE_TAC[]
    ]
  ]);;

let FIND_RESIDUAL_LOOP_KEYS_WF = prove
 (`!nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    nnodes nargv capbind capenv capwork mask pgen ps has_app v1 v2 pkey_fn pgen_fn.
      (!t:int32. val t < nnodes ==> val (deref_f t) < nnodes) /\
      (!u:int32. val u < nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
      (!j:int32. val j < nargv ==> val (argv_fn j) < nnodes) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 3
                 ==> val (word_zx (val_fn u):int32) < capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 4
                 ==> val (word_zx (val_fn u):int32) < capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      ALL (\(x,y). val x < nnodes /\ val y < nnodes) ps /\
      ext_var_key_wf capbind capenv v1 /\ ext_var_key_wf capbind capenv v2 /\
      nargv < 2 EXP 32
      ==> let res = find_residual_loop_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                      capwork mask pgen ps has_app v1 v2 pkey_fn pgen_fn in
          ext_var_key_wf capbind capenv (FST (SND res)) /\
          ext_var_key_wf capbind capenv (FST (SND (SND res)))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[find_residual_loop_aux; LET_DEF; LET_END_DEF; FST; SND] THENL [
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `h:int32#int32` (X_CHOOSE_THEN `t:(int32#int32)list` SUBST_ALL_TAC))
      (ISPEC `ps:(int32#int32)list` list_CASES) THENL [
      REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      SPEC_TAC (`h:int32#int32`, `p:int32#int32`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`a0:int32`; `b0:int32`] THEN
      REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC (DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
      SUBGOAL_THEN `val ((deref_f:int32->int32) (a0:int32)) < nnodes /\ val ((deref_f:int32->int32) (b0:int32)) < nnodes` STRIP_ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
        `ext_var_key_wf capbind capenv (ext_var_key ((kind_fn:int32->byte) ((deref_f:int32->int32) (a0:int32))) ((val_fn:int32->int64) (deref_f a0))) /\
         ext_var_key_wf capbind capenv (ext_var_key ((kind_fn:int32->byte) ((deref_f:int32->int32) (b0:int32))) ((val_fn:int32->int64) (deref_f b0)))`
        STRIP_ASSUME_TAC THENL
      [CONJ_TAC THEN MATCH_MP_TAC EXT_VAR_KEY_WF_NODE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[FST; SND]) THEN
      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_X_ASSUM (fun ih ->
             let ih' = CONV_RULE (DEPTH_CONV BETA_CONV)
               (REWRITE_RULE[LET_DEF; LET_END_DEF]
                 (SPECL
                   [`deref_f:int32->int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                    `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                    `argv_fn:int32->int32`; `nnodes:num`; `nargv:num`; `capbind:num`; `capenv:num`;
                    `capwork:int64`; `mask:int64`; `pgen:int32`] ih)) in
             MATCH_MP_TAC ih' THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[ext_var_key_wf]) THEN NO_TAC) THEN
      (* push children branch *)
      FIRST_X_ASSUM (fun ih ->
        let ih' = CONV_RULE (DEPTH_CONV BETA_CONV)
          (REWRITE_RULE[LET_DEF; LET_END_DEF]
            (SPECL
              [`deref_f:int32->int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
               `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
               `argv_fn:int32->int32`; `nnodes:num`; `nargv:num`; `capbind:num`; `capenv:num`;
               `capwork:int64`; `mask:int64`; `pgen:int32`] ih)) in
        MATCH_MP_TAC ih' THEN ASM_REWRITE_TAC[]) THEN
      MATCH_MP_TAC EXT_ALL_PUSH_PAIR_CHILDREN THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[ADD_CLAUSES] THEN
      SUBGOAL_THEN
        `val ((args_fn:int32->int32) ((deref_f:int32->int32) (a0:int32))) + val ((nargs_fn:int32->int32) (deref_f a0)) <= nargv /\
         val ((args_fn:int32->int32) (deref_f (b0:int32))) + val ((nargs_fn:int32->int32) (deref_f b0)) <= nargv /\
         (nargs_fn:int32->int32) (deref_f a0) = nargs_fn (deref_f b0)`
        STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [
         FIRST_ASSUM (fun th ->
           if is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th) then
             MATCH_MP_TAC th THEN ASM_MESON_TAC[]
           else fail());
         FIRST_ASSUM (fun th ->
           if is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th) then
             MATCH_MP_TAC th THEN ASM_MESON_TAC[]
           else fail());
         ASM_MESON_TAC[]
       ]; ALL_TAC] THEN
      SUBGOAL_THEN `val ((nargs_fn:int32->int32) ((deref_f:int32->int32) (a0:int32))) = val (nargs_fn (deref_f (b0:int32)))`
        ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
        `val ((args_fn:int32->int32) ((deref_f:int32->int32) (a0:int32))) + i < 2 EXP 32 /\
         val ((args_fn:int32->int32) (deref_f (b0:int32))) + i < 2 EXP 32`
        STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THEN
      (FIRST_ASSUM (fun th ->
         if is_forall (concl th) && can (find_term ((=) `argv_fn:int32->int32`)) (concl th) then
           MATCH_MP_TAC th
         else fail()) THEN
       ASM_SIMP_TAC[EXT_WORD_ADD_32_LT] THEN SAFE_ARITH_TAC)
    ]
  ]);;

let WATCH_PUSH_PRESERVES_WF = prove
 (`!capbind capenv capws capwtrail nws nwtrail
    watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old key diseq.
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd
      ==> let res = watch_push_spec capws capwtrail nws nwtrail
                      watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old key diseq in
          let nws' = FST (SND res) in
          let nwtrail' = FST (SND (SND res)) in
          let wh' = FST (SND (SND (SND res))) in
          let weh' = FST (SND (SND (SND (SND res)))) in
          let wsd' = FST (SND (SND (SND (SND (SND res))))) in
          let wsn' = FST (SND (SND (SND (SND (SND (SND res)))))) in
          val nws <= val nws' /\ val nws' <= val capws /\ val nwtrail' <= val capwtrail /\
          ext_watch_heads_wf capbind capenv nws' wh' weh' /\
          (!wi:int32. val wi < val nws ==> wsd' wi = ws_diseq wi /\ wsn' wi = ws_next wi)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[watch_push_spec; ext_watch_heads_wf; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[FST; SND]) THEN
  TRY (ASM_SIMP_TAC[LE_REFL] THEN NO_TAC) THEN
  (SUBGOAL_THEN
     `val (word_add (nws:int64) (word 1)) = val nws + 1 /\
      val (word_add (nwtrail:int64) (word 1)) = val nwtrail + 1 /\
      val (word_zx (nws:int64):int32) = val nws`
     STRIP_ASSUME_TAC THENL
   [(REPEAT CONJ_TAC THENL [
       REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
       MP_TAC (ISPEC `capws:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
       REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
       MP_TAC (ISPEC `capwtrail:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
       REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
     ]); ALL_TAC]) THEN
  (REPEAT CONJ_TAC THENL [
     ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
     ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
     ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
     X_GEN_TAC `v:int32` THEN BETA_TAC THEN
     TRY (COND_CASES_TAC THENL
          [DISCH_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
           ASM_MESON_TAC[ARITH_RULE `a < b ==> a < b + 1`]]) THEN
     ASM_MESON_TAC[ARITH_RULE `a < b ==> a < b + 1`];
     X_GEN_TAC `v:int32` THEN BETA_TAC THEN
     TRY (COND_CASES_TAC THENL
          [DISCH_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
           ASM_MESON_TAC[ARITH_RULE `a < b ==> a < b + 1`]]) THEN
     ASM_MESON_TAC[ARITH_RULE `a < b ==> a < b + 1`];
     X_GEN_TAC `wi:int32` THEN DISCH_TAC THEN BETA_TAC THEN
     SUBGOAL_THEN `~(wi:int32 = word_zx (nws:int64))` (fun th -> REWRITE_TAC[th]) THEN
     REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
   ]));;

(* Helper: push up to 2 residual watch keys (v1, v2) for diseq `didx`. *)
let watch_push_pair_spec = new_definition
 `watch_push_pair_spec capws capwtrail nws nwtrail
                       watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
                       v1 v2 didx =
    let s1 =
      if v1 = word 0xffffffff then
        (word 1:int64, nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
      else
        watch_push_spec capws capwtrail nws nwtrail
                        watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx in
    if ival (FST s1) < &0 then s1
    else if v2 = word 0xffffffff then s1
    else
      watch_push_spec capws capwtrail
        (FST (SND s1)) (FST (SND (SND s1)))
        (FST (SND (SND (SND s1)))) (FST (SND (SND (SND (SND s1)))))
        (FST (SND (SND (SND (SND (SND s1)))))) (FST (SND (SND (SND (SND (SND (SND s1)))))))
        (FST (SND (SND (SND (SND (SND (SND (SND s1)))))))) (SND (SND (SND (SND (SND (SND (SND (SND s1))))))))
        v2 didx`;;

let WATCH_PUSH_PAIR_PRESERVES_WF_DISEQ = prove
 (`!capbind capenv capws capwtrail nws nwtrail nds
    watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx.
      val (didx:int32) < val (nds:int64) /\
      (!w:int32. val w < val nws ==> val (ws_diseq w) < val (nds:int64)) /\
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd
      ==> let wp = watch_push_pair_spec capws capwtrail nws nwtrail
                     watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx in
          val (FST (SND wp)) <= val capws /\
          val (FST (SND (SND wp))) <= val capwtrail /\
          ext_watch_heads_wf capbind capenv (FST (SND wp))
            (FST (SND (SND (SND wp)))) (FST (SND (SND (SND (SND wp))))) /\
          (!w:int32. val w < val (FST (SND wp))
                     ==> val (FST (SND (SND (SND (SND (SND wp))))) w) < val nds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `wp = watch_push_pair_spec capws capwtrail nws nwtrail
                     watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx` THEN
  ABBREV_TUPLE_TAC "wp" ["wrc"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"] THEN
  MAP_EVERY EXPAND_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wp"] THEN
  REWRITE_TAC[watch_push_pair_spec; LET_DEF; LET_END_DEF] THEN
  (let ONE_WP_DISEQ_TAC key_tm =
    REWRITE_TAC[watch_push_spec; LET_DEF; LET_END_DEF] THEN
    REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[FST; SND]) THEN
    TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
    (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN BETA_TAC THEN
     COND_CASES_TAC THENL [
       ASM_REWRITE_TAC[];
       FIRST_ASSUM MATCH_MP_TAC THEN
       (SUBGOAL_THEN `val (word_add (nws:int64) (word 1)) = val nws + 1 /\ val (word_zx (nws:int64):int32) = val nws`
          STRIP_ASSUME_TAC THENL
        [(CONJ_TAC THENL [
            REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
            MP_TAC (ISPEC `capws:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
            REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
          ]); ALL_TAC]) THEN
       UNDISCH_TAC `~(w:int32 = word_zx (nws:int64))` THEN REWRITE_TAC[GSYM VAL_EQ] THEN
       ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
     ]) in
   ASM_CASES_TAC `v1:int32 = word 0xffffffff` THEN ASM_REWRITE_TAC[FST; SND] THENL [
     COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                    `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                    `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                    `v2:int32`; `didx:int32`] WATCH_PUSH_PRESERVES_WF) THEN
     ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     ONE_WP_DISEQ_TAC `v2:int32`;
     MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                    `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                    `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                    `v1:int32`; `didx:int32`] WATCH_PUSH_PRESERVES_WF) THEN
     ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
     ABBREV_TAC `s1 = watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx` THEN
     ABBREV_TUPLE_TAC "s1" ["s1_rc"; "s1_nws"; "s1_nwt"; "s1_wh"; "s1_weh"; "s1_wsd"; "s1_wsn"; "s1_wtk"; "s1_wto"] THEN
     SUBGOAL_THEN `!w:int32. val w < val (s1_nws:int64) ==> val ((s1_wsd:int32->int32) w) < val (nds:int64)`
       ASSUME_TAC THENL [MAP_EVERY EXPAND_TAC ["s1_nws"; "s1_wsd"; "s1"] THEN ONE_WP_DISEQ_TAC `v1:int32`; ALL_TAC] THEN
     COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                    `s1_nws:int64`; `s1_nwt:int64`;
                    `s1_wh:int32->int32`; `s1_weh:int32->int32`;
                    `s1_wsd:int32->int32`; `s1_wsn:int32->int32`;
                    `s1_wtk:num->int32`; `s1_wto:num->int32`;
                    `v2:int32`; `didx:int32`] WATCH_PUSH_PRESERVES_WF) THEN
     ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[watch_push_spec; LET_DEF; LET_END_DEF] THEN
     REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[FST; SND]) THEN
     TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
     (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN BETA_TAC THEN
      COND_CASES_TAC THENL [
        ASM_REWRITE_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN
        (SUBGOAL_THEN `val (word_add (s1_nws:int64) (word 1)) = val (s1_nws:int64) + 1 /\
                       val (word_zx (s1_nws:int64):int32) = val (s1_nws:int64)`
           STRIP_ASSUME_TAC THENL
         [(CONJ_TAC THENL [
             REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
             MP_TAC (ISPEC `capws:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
             REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
           ]); ALL_TAC]) THEN
        UNDISCH_TAC `~(w:int32 = word_zx (s1_nws:int64))` THEN REWRITE_TAC[GSYM VAL_EQ] THEN
        ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
      ])
   ]));;

(* Diseq array memory predicate for ext->ds, nds, capds, ndiseq_live. *)
let ext_ds_mem = new_definition
 `ext_ds_mem (ext:int64) (ds:int64) (nds:int64) (capds:int64) (nlive:int64)
             (ds_l:int32->int32) (ds_r:int32->int32) (ds_live:int32->int32) (s:x86state) <=>
    read (memory :> bytes64 (word_add ext (word 64))) s = ds /\
    read (memory :> bytes64 (word_add ext (word 104))) s = nds /\
    read (memory :> bytes64 (word_add ext (word 112))) s = capds /\
    read (memory :> bytes64 (word_add ext (word 120))) s = nlive /\
    (!d:int32. val d < val nds
       ==> let p = word_add ds (word (16 * val d)) in
           read (memory :> bytes32 p) s = ds_l d /\
           read (memory :> bytes32 (word_add p (word 4))) s = ds_r d /\
           read (memory :> bytes32 (word_add p (word 8))) s = ds_live d)`;;

(* Read-only trail memory for separated_ext. *)
let ext_trail_ro_mem = new_definition
 `ext_trail_ro_mem (vm:int64) (trail:int64) (ntrail:int64)
                   (trail_slot:num->int32) (trail_old:num->int32) (s:x86state) <=>
    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
    read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
    (!j:num. j < val ntrail
       ==> read (memory :> bytes32 (word_add trail (word (8 * j)))) s = trail_slot j /\
           read (memory :> bytes32 (word_add trail (word (8 * j + 4)))) s = trail_old j)`;;

(* ========================================================================= *)
(* Slice 6: .Lext_activate_apart [0x04b8 .. 0x05a6) (238 bytes)              *)
(* ========================================================================= *)

let activate_apart_loop_spec = new_recursive_definition num_RECURSION
 `(activate_apart_loop_spec 0 deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask fr_steps (capds:int64) capws capwtrail apart_l apart_r idx
      pairgen pkey_fn pgen_fn (nds:int64) (nlive:int64) ds_l ds_r (ds_live:int32->int32)
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old =
      (word 1:int64, pairgen, pkey_fn, pgen_fn, nds, nlive, ds_l, ds_r, ds_live,
       nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)) /\
  (activate_apart_loop_spec (SUC rem_n) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask fr_steps capds capws capwtrail apart_l apart_r idx
      pairgen pkey_fn pgen_fn nds nlive ds_l ds_r ds_live
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old =
      let a = apart_l idx in
      let b = apart_r idx in
      let fr = find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 capwork mask pairgen (fr_steps idx) a b pkey_fn pgen_fn in
      let rc = FST fr in
      let pg1 = FST (SND fr) in
      let v1 = FST (SND (SND fr)) in
      let v2 = FST (SND (SND (SND fr))) in
      let pk1 = FST (SND (SND (SND (SND fr)))) in
      let pgn1 = SND (SND (SND (SND (SND fr)))) in
      if ival rc < &0 \/ rc = word 0 then
        (rc, pg1, pk1, pgn1, nds, nlive, ds_l, ds_r, ds_live,
         nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
      else if word_zx rc:int32 = word 1 then
        activate_apart_loop_spec rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capwork mask fr_steps capds capws capwtrail apart_l apart_r (SUC idx)
          pg1 pk1 pgn1 nds nlive ds_l ds_r ds_live
          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
      else if val capds <= val nds then
        (word 0xfffffffffffffff7:int64, pg1, pk1, pgn1, nds, nlive, ds_l, ds_r, ds_live,
         nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
      else
        let didx:int32 = word_zx nds in
        let nds1 = word_add nds (word 1) in
        let nlive1 = word_add nlive (word 1) in
        let ds_l1 = (\d. if d = didx then a else ds_l d) in
        let ds_r1 = (\d. if d = didx then b else ds_r d) in
        let ds_live1 = (\d. if d = didx then (word 1:int32) else ds_live d) in
        let wp = watch_push_pair_spec capws capwtrail nws nwtrail
                   watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx in
        let wrc = FST wp in
        let nws1 = FST (SND wp) in
        let nwt1 = FST (SND (SND wp)) in
        let wh1 = FST (SND (SND (SND wp))) in
        let weh1 = FST (SND (SND (SND (SND wp)))) in
        let wsd1 = FST (SND (SND (SND (SND (SND wp))))) in
        let wsn1 = FST (SND (SND (SND (SND (SND (SND wp)))))) in
        let wtk1 = FST (SND (SND (SND (SND (SND (SND (SND wp))))))) in
        let wto1 = SND (SND (SND (SND (SND (SND (SND (SND wp))))))) in
        if ival wrc < &0 then
          (wrc, pg1, pk1, pgn1, nds1, nlive1, ds_l1, ds_r1, ds_live1,
           nws1, nwt1, wh1, weh1, wsd1, wsn1, wtk1, wto1)
        else
          activate_apart_loop_spec rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
            capwork mask fr_steps capds capws capwtrail apart_l apart_r (SUC idx)
            pg1 pk1 pgn1 nds1 nlive1 ds_l1 ds_r1 ds_live1
            nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1)`;;

let activate_apart_halts_spec = new_recursive_definition num_RECURSION
 `(activate_apart_halts_spec 0 deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask fr_steps (capds:int64) capws capwtrail apart_l apart_r idx
      pairgen pkey_fn pgen_fn (nds:int64) (nlive:int64) ds_l ds_r (ds_live:int32->int32)
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old <=> T) /\
  (activate_apart_halts_spec (SUC rem_n) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask fr_steps capds capws capwtrail apart_l apart_r idx
      pairgen pkey_fn pgen_fn nds nlive ds_l ds_r ds_live
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old <=>
      let a = apart_l idx in
      let b = apart_r idx in
      (~(word_add pairgen (word 1):int32 = word 0) /\ 2 <= val capwork
       ==> find_residual_halts_aux (fr_steps idx) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
             capwork mask (word_add pairgen (word 1)) [(a, b)] F (word 0xffffffff) (word 0xffffffff) pkey_fn pgen_fn) /\
      (let fr = find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork mask pairgen (fr_steps idx) a b pkey_fn pgen_fn in
       let rc = FST fr in
       let pg1 = FST (SND fr) in
       let v1 = FST (SND (SND fr)) in
       let v2 = FST (SND (SND (SND fr))) in
       let pk1 = FST (SND (SND (SND (SND fr)))) in
       let pgn1 = SND (SND (SND (SND (SND fr)))) in
       if ival rc < &0 \/ rc = word 0 then T
       else if word_zx rc:int32 = word 1 then
         activate_apart_halts_spec rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
           capwork mask fr_steps capds capws capwtrail apart_l apart_r (SUC idx)
           pg1 pk1 pgn1 nds nlive ds_l ds_r ds_live
           nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
       else if val capds <= val nds then T
       else
         let didx:int32 = word_zx nds in
         let nds1 = word_add nds (word 1) in
         let nlive1 = word_add nlive (word 1) in
         let ds_l1 = (\d. if d = didx then a else ds_l d) in
         let ds_r1 = (\d. if d = didx then b else ds_r d) in
         let ds_live1 = (\d. if d = didx then (word 1:int32) else ds_live d) in
         let wp = watch_push_pair_spec capws capwtrail nws nwtrail
                    watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx in
         if ival (FST wp) < &0 then T
         else
           activate_apart_halts_spec rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
             capwork mask fr_steps capds capws capwtrail apart_l apart_r (SUC idx)
             pg1 pk1 pgn1 nds1 nlive1 ds_l1 ds_r1 ds_live1
             (FST (SND wp)) (FST (SND (SND wp)))
             (FST (SND (SND (SND wp)))) (FST (SND (SND (SND (SND wp)))))
             (FST (SND (SND (SND (SND (SND wp)))))) (FST (SND (SND (SND (SND (SND (SND wp)))))))
             (FST (SND (SND (SND (SND (SND (SND (SND wp)))))))) (SND (SND (SND (SND (SND (SND (SND (SND wp))))))))))`;;

let aa_write_frame = new_definition
 `aa_write_frame (stackpointer:int64) (vm:int64) (ext:int64) (work:int64) (pairs:int64)
                 (ds:int64) (ws:int64) (watched:int64) (watched_env:int64) (wtrail:int64)
                 (capwork:int64) (mask:int64) (capds:int64) (capbind:num) (capenv:num)
                 (capws:int64) (capwtrail:int64) =
    (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 184), 184);
                memory :> bytes (word_add vm (word 172), 4);
                memory :> bytes (work, 4 * val capwork);
                memory :> bytes (pairs, 16 * (val mask + 1));
                memory :> bytes (ds, 16 * val capds);
                memory :> bytes (word_add ext (word 104), 8);
                memory :> bytes (word_add ext (word 120), 16);
                memory :> bytes (word_add ext (word 144), 8);
                memory :> bytes (watched, 4 * capbind);
                memory :> bytes (watched_env, 4 * capenv);
                memory :> bytes (ws, 8 * val capws);
                memory :> bytes (wtrail, 8 * val capwtrail)] ,,
     MAYCHANGE [events])`;;

let aa_nonoverlap = new_definition
 `aa_nonoverlap (pc:num) (vm:int64) (ext:int64) (nodes:int64) (argv:int64)
                (work:int64) (pairs:int64) (apart:int64)
                (ds:int64) (ws:int64) (watched:int64) (watched_env:int64) (wtrail:int64)
                (nnodes:num) (nargv:num) (capwork:int64) (mask:int64) (napart:int64)
                (capds:int64) (capbind:num) (capenv:num) (capws:int64) (capwtrail:int64)
                (stackpointer:int64) <=>
    let code_r = (word pc, 3389) in
    let sp_r = (word_sub stackpointer (word 184), 192) in
    let vm_r = (vm, 232) in
    let ext_r = (ext, 176) in
    let nodes_r = (nodes, 40 * nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let apart_r = (apart, 8 * val napart) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let ds_r = (ds, 16 * val capds) in
    let ws_r = (ws, 8 * val capws) in
    let w_r = (watched, 4 * capbind) in
    let we_r = (watched_env, 4 * capenv) in
    let wt_r = (wtrail, 8 * val capwtrail) in
    let pgen_r = (word_add vm (word 172), 4) in
    nonoverlapping code_r sp_r /\ nonoverlapping code_r vm_r /\ nonoverlapping code_r ext_r /\
    nonoverlapping code_r work_r /\ nonoverlapping code_r pairs_r /\ nonoverlapping code_r ds_r /\
    nonoverlapping code_r ws_r /\ nonoverlapping code_r w_r /\ nonoverlapping code_r we_r /\
    nonoverlapping code_r wt_r /\
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r ext_r /\ nonoverlapping sp_r nodes_r /\
    nonoverlapping sp_r argv_r /\ nonoverlapping sp_r apart_r /\ nonoverlapping sp_r work_r /\
    nonoverlapping sp_r pairs_r /\ nonoverlapping sp_r ds_r /\ nonoverlapping sp_r ws_r /\
    nonoverlapping sp_r w_r /\ nonoverlapping sp_r we_r /\ nonoverlapping sp_r wt_r /\
    nonoverlapping vm_r ext_r /\ nonoverlapping vm_r nodes_r /\ nonoverlapping vm_r argv_r /\
    nonoverlapping vm_r apart_r /\ nonoverlapping vm_r work_r /\ nonoverlapping vm_r pairs_r /\
    nonoverlapping vm_r ds_r /\ nonoverlapping vm_r ws_r /\ nonoverlapping vm_r w_r /\
    nonoverlapping vm_r we_r /\ nonoverlapping vm_r wt_r /\
    nonoverlapping ext_r nodes_r /\ nonoverlapping ext_r argv_r /\ nonoverlapping ext_r apart_r /\
    nonoverlapping ext_r work_r /\ nonoverlapping ext_r pairs_r /\ nonoverlapping ext_r ds_r /\
    nonoverlapping ext_r ws_r /\ nonoverlapping ext_r w_r /\ nonoverlapping ext_r we_r /\
    nonoverlapping ext_r wt_r /\
    nonoverlapping nodes_r work_r /\ nonoverlapping nodes_r pairs_r /\ nonoverlapping nodes_r ds_r /\
    nonoverlapping nodes_r ws_r /\ nonoverlapping nodes_r w_r /\ nonoverlapping nodes_r we_r /\
    nonoverlapping nodes_r wt_r /\
    nonoverlapping argv_r work_r /\ nonoverlapping argv_r pairs_r /\ nonoverlapping argv_r ds_r /\
    nonoverlapping argv_r ws_r /\ nonoverlapping argv_r w_r /\ nonoverlapping argv_r we_r /\
    nonoverlapping argv_r wt_r /\
    nonoverlapping apart_r work_r /\ nonoverlapping apart_r pairs_r /\ nonoverlapping apart_r ds_r /\
    nonoverlapping apart_r ws_r /\ nonoverlapping apart_r w_r /\ nonoverlapping apart_r we_r /\
    nonoverlapping apart_r wt_r /\
    nonoverlapping work_r pairs_r /\ nonoverlapping work_r ds_r /\ nonoverlapping work_r ws_r /\
    nonoverlapping work_r w_r /\ nonoverlapping work_r we_r /\ nonoverlapping work_r wt_r /\
    nonoverlapping pairs_r ds_r /\ nonoverlapping pairs_r ws_r /\ nonoverlapping pairs_r w_r /\
    nonoverlapping pairs_r we_r /\ nonoverlapping pairs_r wt_r /\
    nonoverlapping ds_r ws_r /\ nonoverlapping ds_r w_r /\ nonoverlapping ds_r we_r /\
    nonoverlapping ds_r wt_r /\
    nonoverlapping ws_r w_r /\ nonoverlapping ws_r we_r /\ nonoverlapping ws_r wt_r /\
    nonoverlapping w_r we_r /\ nonoverlapping w_r wt_r /\ nonoverlapping we_r wt_r /\
    nonoverlapping pgen_r sp_r`;;

(* Shared epilogue for .Lext_activate_apart (+0x0df -> ret). *)
let TCALC_X86_AA_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_activate_apart_mc /\
            read RIP s = word (pc + 0x0df) /\
            read RSP s = word_sub (stackpointer:int64) (word 72) /\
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
  X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Shared epilogue for tcalc_x86_separated_ext (+0x102 -> ret). *)
let TCALC_X86_SEP_EXT_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_separated_ext_mc /\
            read RIP s = word (pc + 0x102) /\
            read RSP s = word_sub (stackpointer:int64) (word 72) /\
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
  X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

(* Sub-lemma: Push residual watch pair (v1, v2) at +0x098..+0x0c9 of activate_apart. *)
let TCALC_X86_AA_WATCH_PAIR = prove
 (`!pc ext ws watched watched_env wtrail capbind capenv capws capwtrail
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
    v1 v2 didx stackpointer.
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      4 * capbind <= 2 EXP 64 /\ 4 * capenv <= 2 EXP 64 /\
      8 * val capws <= 2 EXP 64 /\ 8 * val capwtrail <= 2 EXP 64 /\
      ext_var_key_wf capbind capenv v1 /\ ext_var_key_wf capbind capenv v2 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd /\
      nonoverlapping (word pc, 3389) (word_sub (stackpointer:int64) (word 80), 80) /\
      nonoverlapping (word pc, 3389) (ext, 176) /\
      nonoverlapping (word pc, 3389) (watched, 4 * capbind) /\
      nonoverlapping (word pc, 3389) (watched_env, 4 * capenv) /\
      nonoverlapping (word pc, 3389) (ws, 8 * val capws) /\
      nonoverlapping (word pc, 3389) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (ext, 176) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (watched, 4 * capbind) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (watched_env, 4 * capenv) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (ws, 8 * val capws) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (ext, 176) (watched, 4 * capbind) /\
      nonoverlapping (ext, 176) (watched_env, 4 * capenv) /\
      nonoverlapping (ext, 176) (ws, 8 * val capws) /\
      nonoverlapping (ext, 176) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (watched, 4 * capbind) (watched_env, 4 * capenv) /\
      nonoverlapping (watched, 4 * capbind) (ws, 8 * val capws) /\
      nonoverlapping (watched, 4 * capbind) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (watched_env, 4 * capenv) (ws, 8 * val capws) /\
      nonoverlapping (watched_env, 4 * capenv) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (ws, 8 * val capws) (wtrail, 8 * val capwtrail)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x550) /\
                 read RSP s = word_sub (stackpointer:int64) (word 72) /\
                 read RBP s = ext /\
                 read R15 s = word_zx (didx:int32) /\
                 read (memory :> bytes32 (word_sub (stackpointer:int64) (word 72))) s = v1 /\
                 read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s)
            (\s. let wp = watch_push_pair_spec capws capwtrail nws nwtrail
                            watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx in
                 read RIP s = (if ival (FST wp) < &0 then word (pc + 0x597) else word (pc + 0x581)) /\
                 read RSP s = word_sub (stackpointer:int64) (word 72) /\
                 (ival (FST wp) < &0 ==> read RAX s = FST wp) /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                   (FST (SND wp)) (FST (SND (SND wp)))
                   (FST (SND (SND (SND wp)))) (FST (SND (SND (SND (SND wp)))))
                   (FST (SND (SND (SND (SND (SND wp)))))) (FST (SND (SND (SND (SND (SND (SND wp)))))))
                   (FST (SND (SND (SND (SND (SND (SND (SND wp))))))))
                   (SND (SND (SND (SND (SND (SND (SND (SND wp)))))))) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes64 (word_sub (stackpointer:int64) (word 80));
                        memory :> bytes64 (word_add ext (word 128));
                        memory :> bytes64 (word_add ext (word 144))] ,,
             MAYCHANGE [memory :> bytes (watched, 4 * capbind);
                        memory :> bytes (watched_env, 4 * capenv);
                        memory :> bytes (ws, 8 * val capws);
                        memory :> bytes (wtrail, 8 * val capwtrail)] ,,
             MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[watch_push_pair_spec; LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
  STRIP_TAC THEN
  EVERY_ASSUM (fun th -> if can (MATCH_MP AA_NONOVERLAP_SLICE) th then ASSUME_TAC (MATCH_MP AA_NONOVERLAP_SLICE th) else ALL_TAC) THEN
  (* Factor via the join point pc + 0x568 after handling v1 *)
  ABBREV_TAC `wp1 = if v1:int32 = word 0xffffffff then
                     (word 1:int64, nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
                   else watch_push_spec capws capwtrail nws nwtrail
                          watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx` THEN
  ABBREV_TUPLE_TAC "wp1" ["rc1"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"] THEN
  SUBGOAL_THEN
    `val (nws:int64) <= val (nws1:int64) /\ val nws1 <= val (capws:int64) /\
     val (nwt1:int64) <= val (capwtrail:int64) /\
     ext_watch_heads_wf capbind capenv nws1 wh1 weh1`
    STRIP_ASSUME_TAC THENL
  [ASM_CASES_TAC `v1:int32 = word 0xffffffff` THENL [
     MAP_EVERY UNABBREV_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wp1"] THEN ASM_REWRITE_TAC[FST; SND; LE_REFL];
     MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                    `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                    `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                    `v1:int32`; `didx:int32`] WATCH_PUSH_PRESERVES_WF) THEN
     ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
     MAP_EVERY UNABBREV_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wp1"] THEN ASM_REWRITE_TAC[]
   ]; ALL_TAC] THEN
  ASM_CASES_TAC `ival (rc1:int64) < &0` THENL [
    (* v1 push failed (so v1 != -1) -> direct jump to pc + 0x597 *)
    SUBGOAL_THEN `~(v1:int32 = word 0xffffffff)` ASSUME_TAC THENL
    [DISCH_TAC THEN UNDISCH_TAC `ival (rc1:int64) < &0` THEN
     MAP_EVERY UNABBREV_TAC ["rc1"; "wp1"] THEN ASM_REWRITE_TAC[FST; ival; VAL_WORD_1; DIMINDEX_64] THEN
     CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x563`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 72) /\
          read RAX s = rc1 /\
          ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                        nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x30f`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 80) /\
            read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = word (pc + 0x563) /\
            read RDI s = ext /\ read ESI s = v1 /\ read EDX s = didx /\
            ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
        ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x098)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 152 = pc + 1360`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (4--6) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_aa" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 171 = pc + 1379`] THEN NO_TAC) THEN
        TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
        TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
        TRY (STACK_MAYCHANGE_TAC `80` THEN NO_TAC) THEN
        REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
        TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN
        TRY CONJ_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
          check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
        ASM_SIMP_TAC[];
        MP_TAC (SPECL [`pc + 0x30f`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                       `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                       `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                       `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                       `v1:int32`; `didx:int32`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x563):int64`]
                      TCALC_X86_WATCH_PUSH_CORRECT) THEN
        ANTS_TAC THENL [
          ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
          TRY (REWRITE_TAC (stack_frame_rews `80`) THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_var_key_wf] o
            check (fun th -> can (find_term ((=) `v1:int32`)) (concl th) && can (find_term ((=) `ext_var_key_wf`)) (concl th))) THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_heads_wf] o
            check (fun th -> can (find_term ((=) `watch_hd:int32->int32`)) (concl th) && can (find_term ((=) `ext_watch_heads_wf`)) (concl th))) THEN
          ASM_MESON_TAC[];
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
        ] THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC BYTES_LOADED_EXT_WATCH_PUSH THEN ASM_REWRITE_TAC[];
          SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN
          MAP_EVERY UNABBREV_TAC ["rc1"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp1"] THEN
          ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN PRESERVE_EXT_BYTES_TAC
        ]
      ];
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
      ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x0ab)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 171 = pc + 1379`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL [
        EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 223 = pc + 1431`];
        MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
      ]
    ];
    (* v1 succeeded (or was -1) -> reach pc + 0x568, then handle v2 *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x568`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 72) /\
          read RBP s = ext /\
          read R15 s = word_zx (didx:int32) /\
          read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
          ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                        nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `v1:int32 = word 0xffffffff` THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
        ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x098)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 152 = pc + 1360`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN
        MAP_EVERY UNABBREV_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp1"] THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 176 = pc + 1384`] THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
        ENSURES_SEQUENCE_TAC `pc + 0x563`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 72) /\
              read RAX s = rc1 /\ read RBP s = ext /\ read R15 s = word_zx (didx:int32) /\
              read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
              ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                            nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x30f`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 80) /\
                read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = word (pc + 0x563) /\
                read RDI s = ext /\ read ESI s = v1 /\ read EDX s = didx /\
                read RBP s = ext /\ read R15 s = word_zx (didx:int32) /\
                read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
            ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x098)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 152 = pc + 1360`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--3) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (4--6) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_aa" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 171 = pc + 1379`] THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (STACK_MAYCHANGE_TAC `80` THEN NO_TAC) THEN
            REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
            TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN
            TRY CONJ_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
              check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
            ASM_SIMP_TAC[];
            MP_TAC (SPECL [`pc + 0x30f`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                           `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                           `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                           `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                           `v1:int32`; `didx:int32`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x563):int64`]
                          TCALC_X86_WATCH_PUSH_CORRECT) THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
              TRY (REWRITE_TAC (stack_frame_rews `80`) THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_var_key_wf] o
                check (fun th -> can (find_term ((=) `v1:int32`)) (concl th) && can (find_term ((=) `ext_var_key_wf`)) (concl th))) THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_heads_wf] o
                check (fun th -> can (find_term ((=) `watch_hd:int32->int32`)) (concl th) && can (find_term ((=) `ext_watch_heads_wf`)) (concl th))) THEN
              ASM_MESON_TAC[];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC BYTES_LOADED_EXT_WATCH_PUSH THEN ASM_REWRITE_TAC[];
              SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN
              MAP_EVERY UNABBREV_TAC ["rc1"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp1"] THEN
              ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
            ]
          ];
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
          ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x0ab)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 171 = pc + 1379`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 176 = pc + 1384`] THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
        ]
      ];
      (* Handle v2 from pc + 0x568 *)
      ASM_CASES_TAC `v2:int32 = word 0xffffffff` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
        ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x0b0)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 176 = pc + 1384`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THENL [
          EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 201 = pc + 1409`];
          MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
        ];
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `wp2 = watch_push_spec capws capwtrail nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 v2 didx` THEN
        ABBREV_TUPLE_TAC "wp2" ["rc2"; "nws2"; "nwt2"; "wh2"; "weh2"; "wsd2"; "wsn2"; "wtk2"; "wto2"] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x57c`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 72) /\
              read RAX s = rc2 /\
              ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                            nws2 nwt2 wh2 weh2 wsd2 wsn2 wtk2 wto2 s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x30f`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 80) /\
                read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = word (pc + 0x57c) /\
                read RDI s = ext /\ read ESI s = v2 /\ read EDX s = didx /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
            ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x0b0)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 176 = pc + 1384`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--3) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (4--6) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_aa" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 196 = pc + 1404`] THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
            TRY (STACK_MAYCHANGE_TAC `80` THEN NO_TAC) THEN
            REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
            TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN
            TRY CONJ_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
              check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
            ASM_SIMP_TAC[];
            MP_TAC (SPECL [`pc + 0x30f`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                           `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                           `nws1:int64`; `nwt1:int64`; `wh1:int32->int32`; `weh1:int32->int32`;
                           `wsd1:int32->int32`; `wsn1:int32->int32`; `wtk1:num->int32`; `wto1:num->int32`;
                           `v2:int32`; `didx:int32`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x57c):int64`]
                          TCALC_X86_WATCH_PUSH_CORRECT) THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
              TRY (REWRITE_TAC (stack_frame_rews `80`) THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_var_key_wf] o
                check (fun th -> can (find_term ((=) `v2:int32`)) (concl th) && can (find_term ((=) `ext_var_key_wf`)) (concl th))) THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_heads_wf] o
                check (fun th -> can (find_term ((=) `wh1:int32->int32`)) (concl th) && can (find_term ((=) `ext_watch_heads_wf`)) (concl th))) THEN
              ASM_MESON_TAC[];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC BYTES_LOADED_EXT_WATCH_PUSH THEN ASM_REWRITE_TAC[];
              SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN
              MAP_EVERY UNABBREV_TAC ["rc2"; "nws2"; "nwt2"; "wh2"; "weh2"; "wsd2"; "wsn2"; "wtk2"; "wto2"; "wp2"] THEN
              ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN PRESERVE_EXT_BYTES_TAC
            ]
          ];
          ASM_CASES_TAC `ival (rc2:int64) < &0` THENL [
            ASM_REWRITE_TAC[] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
            ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x0c4)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 196 = pc + 1404`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THENL [
              EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 223 = pc + 1431`];
              MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
            ];
            ASM_REWRITE_TAC[] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
            ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x0c4)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 196 = pc + 1404`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THENL [
              EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 201 = pc + 1409`];
              MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
            ]
          ]
        ]
      ]
    ]
  ]);;

(* Same 2-watch helper inside tcalc_x86_separated_ext (+0x0bb .. +0x0ec). *)
let TCALC_X86_SEP_WATCH_PAIR = prove
 (`!pc ext ws watched watched_env wtrail capbind capenv capws capwtrail
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
    v1 v2 didx stackpointer.
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      4 * capbind <= 2 EXP 64 /\ 4 * capenv <= 2 EXP 64 /\
      8 * val capws <= 2 EXP 64 /\ 8 * val capwtrail <= 2 EXP 64 /\
      ext_var_key_wf capbind capenv v1 /\ ext_var_key_wf capbind capenv v2 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd /\
      nonoverlapping (word pc, 3389) (word_sub (stackpointer:int64) (word 80), 80) /\
      nonoverlapping (word pc, 3389) (ext, 176) /\
      nonoverlapping (word pc, 3389) (watched, 4 * capbind) /\
      nonoverlapping (word pc, 3389) (watched_env, 4 * capenv) /\
      nonoverlapping (word pc, 3389) (ws, 8 * val capws) /\
      nonoverlapping (word pc, 3389) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (ext, 176) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (watched, 4 * capbind) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (watched_env, 4 * capenv) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (ws, 8 * val capws) /\
      nonoverlapping (word_sub (stackpointer:int64) (word 80), 80) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (ext, 176) (watched, 4 * capbind) /\
      nonoverlapping (ext, 176) (watched_env, 4 * capenv) /\
      nonoverlapping (ext, 176) (ws, 8 * val capws) /\
      nonoverlapping (ext, 176) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (watched, 4 * capbind) (watched_env, 4 * capenv) /\
      nonoverlapping (watched, 4 * capbind) (ws, 8 * val capws) /\
      nonoverlapping (watched, 4 * capbind) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (watched_env, 4 * capenv) (ws, 8 * val capws) /\
      nonoverlapping (watched_env, 4 * capenv) (wtrail, 8 * val capwtrail) /\
      nonoverlapping (ws, 8 * val capws) (wtrail, 8 * val capwtrail)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x462) /\
                 read RSP s = word_sub (stackpointer:int64) (word 72) /\
                 read RBP s = ext /\
                 read R15 s = word_zx (didx:int32) /\
                 read (memory :> bytes32 (word_sub (stackpointer:int64) (word 72))) s = v1 /\
                 read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s)
            (\s. let wp = watch_push_pair_spec capws capwtrail nws nwtrail
                            watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx in
                 read RIP s = (if ival (FST wp) < &0 then word (pc + 0x4a9) else word (pc + 0x416)) /\
                 read RSP s = word_sub (stackpointer:int64) (word 72) /\
                 (ival (FST wp) < &0 ==> read RAX s = FST wp) /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                   (FST (SND wp)) (FST (SND (SND wp)))
                   (FST (SND (SND (SND wp)))) (FST (SND (SND (SND (SND wp)))))
                   (FST (SND (SND (SND (SND (SND wp)))))) (FST (SND (SND (SND (SND (SND (SND wp)))))))
                   (FST (SND (SND (SND (SND (SND (SND (SND wp))))))))
                   (SND (SND (SND (SND (SND (SND (SND (SND wp)))))))) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes64 (word_sub (stackpointer:int64) (word 80));
                        memory :> bytes64 (word_add ext (word 128));
                        memory :> bytes64 (word_add ext (word 144))] ,,
             MAYCHANGE [memory :> bytes (watched, 4 * capbind);
                        memory :> bytes (watched_env, 4 * capenv);
                        memory :> bytes (ws, 8 * val capws);
                        memory :> bytes (wtrail, 8 * val capwtrail)] ,,
             MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[watch_push_pair_spec; LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
  STRIP_TAC THEN
  EVERY_ASSUM (fun th -> if can (MATCH_MP SEP_EXT_NONOVERLAP_SLICE) th then ASSUME_TAC (MATCH_MP SEP_EXT_NONOVERLAP_SLICE th) else ALL_TAC) THEN
  ABBREV_TAC `wp1 = if v1:int32 = word 0xffffffff then
                     (word 1:int64, nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
                   else watch_push_spec capws capwtrail nws nwtrail
                          watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx` THEN
  ABBREV_TUPLE_TAC "wp1" ["rc1"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"] THEN
  SUBGOAL_THEN
    `val (nws:int64) <= val (nws1:int64) /\ val nws1 <= val (capws:int64) /\
     val (nwt1:int64) <= val (capwtrail:int64) /\
     ext_watch_heads_wf capbind capenv nws1 wh1 weh1`
    STRIP_ASSUME_TAC THENL
  [ASM_CASES_TAC `v1:int32 = word 0xffffffff` THENL [
     MAP_EVERY UNABBREV_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wp1"] THEN ASM_REWRITE_TAC[FST; SND; LE_REFL];
     MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                    `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                    `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                    `v1:int32`; `didx:int32`] WATCH_PUSH_PRESERVES_WF) THEN
     ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
     MAP_EVERY UNABBREV_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wp1"] THEN ASM_REWRITE_TAC[]
   ]; ALL_TAC] THEN
  ASM_CASES_TAC `ival (rc1:int64) < &0` THENL [
    SUBGOAL_THEN `~(v1:int32 = word 0xffffffff)` ASSUME_TAC THENL
    [DISCH_TAC THEN UNDISCH_TAC `ival (rc1:int64) < &0` THEN
     MAP_EVERY UNABBREV_TAC ["rc1"; "wp1"] THEN ASM_REWRITE_TAC[FST; ival; VAL_WORD_1; DIMINDEX_64] THEN
     CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x475`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 72) /\
          read RAX s = rc1 /\
          ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                        nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x30f`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 80) /\
            read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = word (pc + 0x475) /\
            read RDI s = ext /\ read ESI s = v1 /\ read EDX s = didx /\
            ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
        ABBREV_TAC `pc_se = pc + 0x3a7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0bb)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 187 = pc + 1122`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (4--6) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_se" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 206 = pc + 1141`] THEN NO_TAC) THEN
        TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
        TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
        TRY (STACK_MAYCHANGE_TAC `80` THEN NO_TAC) THEN
        REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
        TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN
        TRY CONJ_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
          check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
        ASM_SIMP_TAC[];
        MP_TAC (SPECL [`pc + 0x30f`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                       `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                       `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                       `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                       `v1:int32`; `didx:int32`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x475):int64`]
                      TCALC_X86_WATCH_PUSH_CORRECT) THEN
        ANTS_TAC THENL [
          ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
          TRY (REWRITE_TAC (stack_frame_rews `80`) THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_var_key_wf] o
            check (fun th -> can (find_term ((=) `v1:int32`)) (concl th) && can (find_term ((=) `ext_var_key_wf`)) (concl th))) THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_heads_wf] o
            check (fun th -> can (find_term ((=) `watch_hd:int32->int32`)) (concl th) && can (find_term ((=) `ext_watch_heads_wf`)) (concl th))) THEN
          ASM_MESON_TAC[];
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
        ] THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC BYTES_LOADED_EXT_WATCH_PUSH THEN ASM_REWRITE_TAC[];
          SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN
          MAP_EVERY UNABBREV_TAC ["rc1"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp1"] THEN
          ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN PRESERVE_EXT_BYTES_TAC
        ]
      ];
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
      ABBREV_TAC `pc_se = pc + 0x3a7` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0ce)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 206 = pc + 1141`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL [
        EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 258 = pc + 1193`];
        MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
      ]
    ];
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x47a`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 72) /\
          read RBP s = ext /\
          read R15 s = word_zx (didx:int32) /\
          read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
          ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                        nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `v1:int32 = word 0xffffffff` THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
        ABBREV_TAC `pc_se = pc + 0x3a7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0bb)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 187 = pc + 1122`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN
        MAP_EVERY UNABBREV_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp1"] THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 211 = pc + 1146`] THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
        ENSURES_SEQUENCE_TAC `pc + 0x475`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 72) /\
              read RAX s = rc1 /\ read RBP s = ext /\ read R15 s = word_zx (didx:int32) /\
              read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
              ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                            nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x30f`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 80) /\
                read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = word (pc + 0x475) /\
                read RDI s = ext /\ read ESI s = v1 /\ read EDX s = didx /\
                read RBP s = ext /\ read R15 s = word_zx (didx:int32) /\
                read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
            ABBREV_TAC `pc_se = pc + 0x3a7` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0bb)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 187 = pc + 1122`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--3) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (4--6) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_se" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 206 = pc + 1141`] THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (STACK_MAYCHANGE_TAC `80` THEN NO_TAC) THEN
            REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
            TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN
            TRY CONJ_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
              check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
            ASM_SIMP_TAC[];
            MP_TAC (SPECL [`pc + 0x30f`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                           `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                           `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                           `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                           `v1:int32`; `didx:int32`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x475):int64`]
                          TCALC_X86_WATCH_PUSH_CORRECT) THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
              TRY (REWRITE_TAC (stack_frame_rews `80`) THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_var_key_wf] o
                check (fun th -> can (find_term ((=) `v1:int32`)) (concl th) && can (find_term ((=) `ext_var_key_wf`)) (concl th))) THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_heads_wf] o
                check (fun th -> can (find_term ((=) `watch_hd:int32->int32`)) (concl th) && can (find_term ((=) `ext_watch_heads_wf`)) (concl th))) THEN
              ASM_MESON_TAC[];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC BYTES_LOADED_EXT_WATCH_PUSH THEN ASM_REWRITE_TAC[];
              SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN
              MAP_EVERY UNABBREV_TAC ["rc1"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp1"] THEN
              ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
            ]
          ];
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
          ABBREV_TAC `pc_se = pc + 0x3a7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0ce)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 206 = pc + 1141`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 211 = pc + 1146`] THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
        ]
      ];
      ASM_CASES_TAC `v2:int32 = word 0xffffffff` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
        ABBREV_TAC `pc_se = pc + 0x3a7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0d3)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 211 = pc + 1146`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THENL [
          EXPAND_TAC "pc_se" THEN WORD_PC_TAC;
          MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
        ];
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `wp2 = watch_push_spec capws capwtrail nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 v2 didx` THEN
        ABBREV_TUPLE_TAC "wp2" ["rc2"; "nws2"; "nwt2"; "wh2"; "weh2"; "wsd2"; "wsn2"; "wtk2"; "wto2"] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x48e`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 72) /\
              read RAX s = rc2 /\
              ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                            nws2 nwt2 wh2 weh2 wsd2 wsn2 wtk2 wto2 s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x30f`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 80) /\
                read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = word (pc + 0x48e) /\
                read RDI s = ext /\ read ESI s = v2 /\ read EDX s = didx /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
            ABBREV_TAC `pc_se = pc + 0x3a7` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0d3)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 211 = pc + 1146`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--3) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (4--6) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_se" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 231 = pc + 1166`] THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
            TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
            TRY (STACK_MAYCHANGE_TAC `80` THEN NO_TAC) THEN
            REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
            TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN
            TRY CONJ_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `80`)) THEN REWRITE_TAC (stack_frame_rews `80`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
              check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
            ASM_SIMP_TAC[];
            MP_TAC (SPECL [`pc + 0x30f`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                           `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                           `nws1:int64`; `nwt1:int64`; `wh1:int32->int32`; `weh1:int32->int32`;
                           `wsd1:int32->int32`; `wsn1:int32->int32`; `wtk1:num->int32`; `wto1:num->int32`;
                           `v2:int32`; `didx:int32`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x48e):int64`]
                          TCALC_X86_WATCH_PUSH_CORRECT) THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
              TRY (REWRITE_TAC (stack_frame_rews `80`) THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_var_key_wf] o
                check (fun th -> can (find_term ((=) `v2:int32`)) (concl th) && can (find_term ((=) `ext_var_key_wf`)) (concl th))) THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_heads_wf] o
                check (fun th -> can (find_term ((=) `wh1:int32->int32`)) (concl th) && can (find_term ((=) `ext_watch_heads_wf`)) (concl th))) THEN
              ASM_MESON_TAC[];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC BYTES_LOADED_EXT_WATCH_PUSH THEN ASM_REWRITE_TAC[];
              SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN
              MAP_EVERY UNABBREV_TAC ["rc2"; "nws2"; "nwt2"; "wh2"; "weh2"; "wsd2"; "wsn2"; "wtk2"; "wto2"; "wp2"] THEN
              ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN PRESERVE_EXT_BYTES_TAC
            ]
          ];
          ASM_CASES_TAC `ival (rc2:int64) < &0` THENL [
            ASM_REWRITE_TAC[] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
            ABBREV_TAC `pc_se = pc + 0x3a7` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0e7)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 231 = pc + 1166`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THENL [
              EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 258 = pc + 1193`];
              MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
            ];
            ASM_REWRITE_TAC[] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
            ABBREV_TAC `pc_se = pc + 0x3a7` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0e7)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 231 = pc + 1166`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--3) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THENL [
              EXPAND_TAC "pc_se" THEN WORD_PC_TAC;
              MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
            ]
          ]
        ]
      ]
    ]
  ]);;

let EXT_DS_MEM_EQ_MEM = prove
 (`!ext ds nds capds nlive ds_l ds_r ds_live s s'.
     read memory s' = read memory s /\
     ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s
     ==> ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s'`,
  REWRITE_TAC[ext_ds_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let EXT_TRAIL_RO_MEM_EQ_MEM = prove
 (`!vm trail ntrail trail_slot trail_old s s'.
     read memory s' = read memory s /\
     ext_trail_ro_mem vm trail ntrail trail_slot trail_old s
     ==> ext_trail_ro_mem vm trail ntrail trail_slot trail_old s'`,
  REWRITE_TAC[ext_trail_ro_mem; READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let EXT_SHL4_EQ_MUL16 = prove
 (`!x:int64. word_shl x 4 = word_mul (word 16) x`,
  CONV_TAC WORD_BLAST);;

let EXT_DS_ADDR_NORM = prove
 (`!(ds:int64) (d:int32).
     word_add (word_shl (word_zx d:int64) 4) ds = word_add ds (word (16 * val d)) /\
     word_add ds (word_shl (word_zx d:int64) 4) = word_add ds (word (16 * val d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXT_SHL4_EQ_MUL16; WORD_ZX_32_64_EQ_WORD; GSYM WORD_MUL] THEN
  CONV_TAC WORD_RULE);;

let EXT_DS_ADDR_64_NORM = prove
 (`!(ds:int64) (n:int64).
     word_add (word_shl n 4) ds = word_add ds (word (16 * val n)) /\
     word_add ds (word_shl n 4) = word_add ds (word (16 * val n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXT_SHL4_EQ_MUL16] THEN
  SUBGOAL_THEN `n:int64 = word (val n)` (fun th -> GEN_REWRITE_TAC (BINOP_CONV o LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
  [REWRITE_TAC[WORD_VAL];
   REWRITE_TAC[GSYM WORD_MUL] THEN CONV_TAC WORD_RULE]);;

let AA_SP_SUB_NONOVERLAP = prove_sp_subframe_nonoverlap 184 72;;
let UNPACK_AA_NONOVERLAP_TAC =
  UNPACK_EXT_NONOVERLAP_TAC aa_nonoverlap AA_NONOVERLAP_SLICE AA_SP_SUB_NONOVERLAP `pc + 0x4b8`;;

(* Loop theorem for .Lext_activate_apart: from +0x01d (pc + 0x4d5) to ret. *)
let TCALC_X86_ACTIVATE_APART_LOOP = prove
 (`!rem_n pc vm ext nodes argv work pairs apart ds ws watched watched_env wtrail
    nnodes nargv capwork mask napart capds capbind capenv capws capwtrail
    fn_deref deref_f P_deref
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    apart_l apart_r fr_steps idx
    pairgen pkey_fn pgen_fn nds nlive ds_l ds_r ds_live
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      idx + rem_n = val napart /\
      activate_apart_halts_spec rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capwork mask fr_steps capds capws capwtrail apart_l apart_r idx
        pairgen pkey_fn pgen_fn nds nlive ds_l ds_r ds_live
        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old /\
      ext_deref_contract fn_deref vm nnodes deref_f P_deref /\
      (!s s'. aa_write_frame stackpointer vm ext work pairs ds ws watched watched_env wtrail
                             capwork mask capds capbind capenv capws capwtrail s s'
              ==> P_deref s ==> P_deref s') /\
      (!t:int32. val t < nnodes ==> val (deref_f t) < nnodes) /\
      (!u:int32. val u < nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
      (!j:int32. val j < nargv ==> val (argv_fn j) < nnodes) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 3
                 ==> val (word_zx (val_fn u):int32) < capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 4
                 ==> val (word_zx (val_fn u):int32) < capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!i:num. i < val napart ==> val (apart_l i) < nnodes /\ val (apart_r i) < nnodes) /\
      val nds <= val capds /\ val capds < 2 EXP 32 /\
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd /\
      val capwork < 2 EXP 62 /\ 4 * val capwork <= 2 EXP 64 /\
      16 * (val mask + 1) <= 2 EXP 64 /\ 16 * val capds <= 2 EXP 64 /\
      8 * val napart <= 2 EXP 64 /\ val napart < 2 EXP 63 /\
      4 * capbind <= 2 EXP 64 /\ 4 * capenv <= 2 EXP 64 /\
      8 * val capws <= 2 EXP 64 /\ 8 * val capwtrail <= 2 EXP 64 /\
      nnodes < 2 EXP 32 /\ nargv < 2 EXP 32 /\ 40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\
      aa_nonoverlap pc vm ext nodes argv work pairs apart ds ws watched watched_env wtrail
                    nnodes nargv capwork mask napart capds capbind capenv capws capwtrail stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x4d5) /\
                 read RSP s = word_sub (stackpointer:int64) (word 72) /\
                 read RBX s = vm /\ read RBP s = ext /\
                 read R12 s = apart /\ read R13 s = napart /\
                 read R14 s = word idx /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                 read (memory :> bytes64 ext) s = fn_deref /\
                 (!i:num. i < val napart
                    ==> read (memory :> bytes32 (word_add apart (word (8 * i)))) s = apart_l i /\
                        read (memory :> bytes32 (word_add apart (word (8 * i + 4)))) s = apart_r i) /\
                 ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                 ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                 ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                 P_deref s)
            (\s. let res = activate_apart_loop_spec rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capwork mask fr_steps capds capws capwtrail apart_l apart_r idx
                             pairgen pkey_fn pgen_fn nds nlive ds_l ds_r ds_live
                             nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old in
                 let rc = FST res in
                 let pg' = FST (SND res) in
                 let pk' = FST (SND (SND res)) in
                 let pgn' = FST (SND (SND (SND res))) in
                 let nds' = FST (SND (SND (SND (SND res)))) in
                 let nlive' = FST (SND (SND (SND (SND (SND res))))) in
                 let dsl' = FST (SND (SND (SND (SND (SND (SND res)))))) in
                 let dsr' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
                 let dslv' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
                 let nws' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
                 let nwt' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
                 let wh' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                 let weh' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                 let wsd' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))))) in
                 let wsn' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))))) in
                 let wtk' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))))))) in
                 let wto' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))))))) in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = rc /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pg' /\
                 ext_pairs_mem pairs mask pk' pgn' s /\
                 ext_ds_mem ext ds nds' capds nlive' dsl' dsr' dslv' s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws' nwt' wh' weh' wsd' wsn' wtk' wto' s)
            (aa_write_frame stackpointer vm ext work pairs ds ws watched watched_env wtrail
                            capwork mask capds capbind capenv capws capwtrail)`,
  let AA_EPILOGUE_DISCHARGE_TAC =
    MP_TAC (SPECL [`pc + 0x4b8`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                  TCALC_X86_AA_EPILOGUE) THEN
    DISCH_THEN (fun th ->
      W (fun (_, w) ->
        let pre = lhand (rator w) in
        let rv = find_term (fun t -> is_eq t && lhs t = `read RAX s`) pre in
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (SPEC (rhs rv) th)))) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `(pc + 1208) + 223 = pc + 1431`] THEN
      MATCH_MP_TAC BYTES_LOADED_EXT_ACTIVATE_APART THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[aa_write_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `read memory s1 = read memory s0`
        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
    ] in
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[activate_apart_loop_spec; activate_apart_halts_spec; aa_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    (* rem = 0: idx = val napart -> return 1 *)
    REWRITE_TAC[ADD_CLAUSES; FST; SND] THEN STRIP_TAC THEN
    ENSURES_SEQUENCE_TAC `pc + 0x597`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 72) /\
          read RAX s = word 1 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
          ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
          ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
          ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
      ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x01d)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 29 = pc + 1237`]; ALL_TAC] THEN
      SUBGOAL_THEN `word idx:int64 = napart` SUBST_ALL_TAC THENL [ASM_REWRITE_TAC[WORD_VAL]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 223 = pc + 1431`] THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
      PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      AA_EPILOGUE_DISCHARGE_TAC
    ];
    (* rem = SUC rem': idx < val napart *)
    STRIP_TAC THEN
    ABBREV_TAC `a:int32 = apart_l (idx:num)` THEN
    ABBREV_TAC `b:int32 = apart_r (idx:num)` THEN
    SUBGOAL_THEN `idx < val (napart:int64) /\ val (a:int32) < nnodes /\ val (b:int32) < nnodes` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [SAFE_ARITH_TAC; EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ABBREV_TAC `fr = find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                       capwork mask pairgen (fr_steps (idx:num)) a b pkey_fn pgen_fn` THEN
    ABBREV_TUPLE_TAC "fr" ["rc"; "pg1"; "v1"; "v2"; "pk1"; "pgn1"] THEN
    (* Step 1: call tcalc_x86_find_residual -> arrive at pc + 0x4fb (+0x043) *)
    ENSURES_SEQUENCE_TAC `pc + 0x4fb`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 72) /\
          read RAX s = rc /\
          read RBX s = vm /\ read RBP s = ext /\
          read R12 s = apart /\ read R13 s = napart /\
          read R14 s = word idx /\
          read (memory :> bytes32 (word_sub (stackpointer:int64) (word 72))) s = v1 /\
          read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
          read (memory :> bytes64 ext) s = fn_deref /\
          (!i:num. i < val napart
             ==> read (memory :> bytes32 (word_add apart (word (8 * i)))) s = apart_l i /\
                 read (memory :> bytes32 (word_add apart (word (8 * i + 4)))) s = apart_r i) /\
          ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          ext_pairs_mem pairs mask pk1 pgn1 s /\
          ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
          ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
          P_deref s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x087`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 80) /\
            read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = word (pc + 0x4fb) /\
            read RDI s = vm /\ read RSI s = ext /\
            read EDX s = a /\ read ECX s = b /\
            read R8 s = word_sub (stackpointer:int64) (word 72) /\
            read R9 s = word_sub (stackpointer:int64) (word 68) /\
            read RBX s = vm /\ read RBP s = ext /\
            read R12 s = apart /\ read R13 s = napart /\
            read R14 s = word idx /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
            read (memory :> bytes64 ext) s = fn_deref /\
            (!i:num. i < val napart
               ==> read (memory :> bytes32 (word_add apart (word (8 * i)))) s = apart_l i /\
                   read (memory :> bytes32 (word_add apart (word (8 * i + 4)))) s = apart_r i) /\
            ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
            ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
            ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
            P_deref s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
        UNPACK_AA_NONOVERLAP_TAC THEN
        SUBGOAL_THEN `val (word idx:int64) = idx` ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add apart (word (8 * idx)))) s0 = a /\
                      read (memory :> bytes32 (word_add apart (word (8 * idx + 4)))) s0 = b`
          STRIP_ASSUME_TAC THENL
        [EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x01d)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 29 = pc + 1237`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(val (napart:int64) <= idx) <=> idx < val napart`] THEN
        SUBGOAL_THEN `word_add (word_add (apart:int64) (word (8 * idx))) (word 4) = word_add apart (word (8 * idx + 4))`
          ASSUME_TAC THENL [REWRITE_TAC[WORD_ADD_4_MUL_8]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (3--9) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        TRY_CONJS_TAC [
          PRESERVE_EXT_BYTES_TAC;
          EXPAND_TAC "pc_aa" THEN WORD_PC_TAC;
          EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 67 = pc + 1275`];
          PRESERVE_REG32_TAC EDX;
          PRESERVE_REG32_TAC ECX;
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (STACK_MAYCHANGE_TAC `184` THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
              if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS] THEN
                STACK_MAYCHANGE_TAC `184`
              else fail()) THEN NO_TAC) THEN
        TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
             TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
             X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
             SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
             TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
        TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN TRY CONJ_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
          check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
        ASM_SIMP_TAC[];
        (* Call TCALC_X86_FIND_RESIDUAL_CORRECT *)
        UNPACK_AA_NONOVERLAP_TAC THEN
        GHOST_INTRO_TAC `r15_cur:int64` `read R15` THEN
        MP_TAC (SPECL
          [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
           `word_sub (stackpointer:int64) (word 72)`; `word_sub (stackpointer:int64) (word 68)`;
           `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`;
           `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `pairgen:int32`; `(fr_steps:num->num) idx`; `a:int32`; `b:int32`;
           `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
           `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x4fb):int64`;
           `vm:int64`; `ext:int64`; `apart:int64`; `napart:int64`; `word idx:int64`; `r15_cur:int64`]
          TCALC_X86_FIND_RESIDUAL_CORRECT) THEN
        ANTS_TAC THENL [
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (MAP_EVERY EXPAND_TAC ["a"; "b"] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN REPEAT STRIP_TAC THEN
               FIRST_ASSUM (fun pth ->
                 if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                   MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS] THEN
                   FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `fr_write_frame`)) (concl th))) THEN
                   REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
                   DISCH_TAC THEN STACK_MAYCHANGE_TAC `184`
                 else fail()) THEN NO_TAC) THEN
          REWRITE_TAC[find_residual_nonoverlap; LET_DEF; LET_END_DEF] THEN
          NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `184`) THEN
          REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
        ] THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
          REWRITE_TAC (stack_frame_rews `184`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE[fr_write_frame; SOME_FLAGS]) THEN
          NORM_STACK_ASSUMS_TAC THEN
          MAP_EVERY EXPAND_TAC ["rc"; "pg1"; "v1"; "v2"; "pk1"; "pgn1"; "fr"] THEN
          ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS] THEN
                  STACK_MAYCHANGE_TAC `184`
                else fail()) THEN NO_TAC) THEN
          TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
               RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
               TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
               RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                 check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
               ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
               TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
               RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                 check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
               ASM_SIMP_TAC[] THEN NO_TAC) THEN
          REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
          TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN TRY CONJ_TAC THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
            check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
          ASM_SIMP_TAC[]
        ]
      ];
      (* Step 2: branch on rc *)
      ASM_CASES_TAC `ival (rc:int64) < &0 \/ rc = word 0` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x597`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 72) /\
              read RAX s = rc /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
              ext_pairs_mem pairs mask pk1 pgn1 s /\
              ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
              ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                            nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
        CONJ_TAC THENL [
          ASM_CASES_TAC `ival (rc:int64) < &0` THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
            ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x043)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 67 = pc + 1275`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 223 = pc + 1431`] THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
            MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
            SUBGOAL_THEN `rc:int64 = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
            ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x043)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 67 = pc + 1275`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC [3] THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 223 = pc + 1431`] THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
            MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
          ];
          AA_EPILOGUE_DISCHARGE_TAC
        ];
        SUBGOAL_THEN `~(ival (rc:int64) < &0) /\ ~(rc = word 0)` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `word_zx (rc:int64):int32 = word 1` THENL [
          (* rc = 1: already separated -> inc r14 and loop *)
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x4d5`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 72) /\
                read RBX s = vm /\ read RBP s = ext /\
                read R12 s = apart /\ read R13 s = napart /\
                read R14 s = word (SUC idx) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                read (memory :> bytes64 ext) s = fn_deref /\
                (!i:num. i < val napart
                   ==> read (memory :> bytes32 (word_add apart (word (8 * i)))) s = apart_l i /\
                       read (memory :> bytes32 (word_add apart (word (8 * i + 4)))) s = apart_r i) /\
                ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                ext_pairs_mem pairs mask pk1 pgn1 s /\
                ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                P_deref s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
            ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x043)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 67 = pc + 1275`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC [3] THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (4--5) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (6--7) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
            SUBGOAL_THEN `read memory s7 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_aa" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun pth ->
                  if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                    MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS] THEN
                    SAFE_MONOTONE_MAYCHANGE_TAC
                  else fail()) THEN NO_TAC) THEN
            TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
            SIMP_HALTS_ASSUM_TAC "activate_apart_halts_spec" THEN
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
               `apart:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
               `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `napart:int64`;
               `capds:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
               `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
               `apart_l:num->int32`; `apart_r:num->int32`; `fr_steps:num->num`; `SUC idx`;
               `pg1:int32`; `pk1:int64->int64`; `pgn1:int64->int32`;
               `nds:int64`; `nlive:int64`; `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
               `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
               `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
               `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
            ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
            ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ];
          (* Open residual: check capds <= nds, append ds[nds], push watches, loop *)
          ASM_REWRITE_TAC[] THEN
          ASM_CASES_TAC `val (capds:int64) <= val (nds:int64)` THENL [
            (* Need ds grow (-9) *)
            ASM_REWRITE_TAC[FST; SND] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x597`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 72) /\
                  read RAX s = word 0xfffffffffffffff7 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                  ext_pairs_mem pairs mask pk1 pgn1 s /\
                  ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                  ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                                nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x043)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 67 = pc + 1275`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC [3] THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (4--5) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (6--8) THEN
              RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC [9] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 223 = pc + 1431`] THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
              MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
              AA_EPILOGUE_DISCHARGE_TAC
            ];
            (* Append ds[nds], push watches via TCALC_X86_AA_WATCH_PAIR, then epilogue or IH *)
            ASM_REWRITE_TAC[] THEN
            ABBREV_TAC `didx:int32 = word_zx (nds:int64)` THEN
            ABBREV_TAC `nds1:int64 = word_add nds (word 1)` THEN
            ABBREV_TAC `nlive1:int64 = word_add nlive (word 1)` THEN
            SUBGOAL_THEN `val (nds:int64) < val (capds:int64) /\ val (nds1:int64) = val nds + 1 /\ val (nds1:int64) <= val (capds:int64)`
              STRIP_ASSUME_TAC THENL
            [REPEAT CONJ_TAC THENL [
               SAFE_ARITH_TAC;
               EXPAND_TAC "nds1" THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN
               MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capds:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
               EXPAND_TAC "nds1" THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN
               SUBGOAL_THEN `(val (nds:int64) + 1) MOD 2 EXP 64 = val nds + 1` SUBST1_TAC THENL
               [MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capds:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
                SAFE_ARITH_TAC]
             ]; ALL_TAC] THEN
            ABBREV_TAC `ds_l1:int32->int32 = (\d. if d = didx then a else ds_l d)` THEN
            ABBREV_TAC `ds_r1:int32->int32 = (\d. if d = didx then b else ds_r d)` THEN
            ABBREV_TAC `ds_live1:int32->int32 = (\d. if d = didx then word 1 else ds_live d)` THEN
            ABBREV_TAC `wp = watch_push_pair_spec capws capwtrail nws nwtrail
                               watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx` THEN
            ABBREV_TUPLE_TAC "wp" ["wrc"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"] THEN
            SUBGOAL_THEN `ext_var_key_wf capbind capenv v1 /\ ext_var_key_wf capbind capenv v2` STRIP_ASSUME_TAC THENL
            [MAP_EVERY EXPAND_TAC ["v1"; "v2"; "fr"] THEN
             REWRITE_TAC[find_residual_spec; LET_DEF; LET_END_DEF] THEN
             COND_CASES_TAC THENL [REWRITE_TAC[FST; SND; ext_var_key_wf]; ALL_TAC] THEN
             COND_CASES_TAC THENL [REWRITE_TAC[FST; SND; ext_var_key_wf]; ALL_TAC] THEN
             REWRITE_TAC[FST; SND] THEN
             MP_TAC (SPECL
               [`(fr_steps:num->num) idx`; `deref_f:int32->int32`;
                `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                `nnodes:num`; `nargv:num`; `capbind:num`; `capenv:num`;
                `capwork:int64`; `mask:int64`; `word_add (pairgen:int32) (word 1)`;
                `[(a:int32, b:int32)]`; `F`; `word 0xffffffff:int32`; `word 0xffffffff:int32`;
                `pkey_fn:int64->int64`; `pgen_fn:int64->int32`] FIND_RESIDUAL_LOOP_KEYS_WF) THEN
             ASM_REWRITE_TAC[ALL; FST; SND; ext_var_key_wf; LET_DEF; LET_END_DEF]; ALL_TAC] THEN
            (* Phase A: append ds[nds] -> pc + 0x550 (+0x098) *)
            ENSURES_SEQUENCE_TAC `pc + 0x550`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 72) /\
                  read RBX s = vm /\ read RBP s = ext /\
                  read R12 s = apart /\ read R13 s = napart /\
                  read R14 s = word idx /\ read R15 s = word_zx (didx:int32) /\
                  read (memory :> bytes32 (word_sub (stackpointer:int64) (word 72))) s = v1 /\
                  read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                  read (memory :> bytes64 ext) s = fn_deref /\
                  (!i:num. i < val napart
                     ==> read (memory :> bytes32 (word_add apart (word (8 * i)))) s = apart_l i /\
                         read (memory :> bytes32 (word_add apart (word (8 * i + 4)))) s = apart_r i) /\
                  ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  ext_pairs_mem pairs mask pk1 pgn1 s /\
                  ext_ds_mem ext ds nds1 capds nlive1 ds_l1 ds_r1 ds_live1 s /\
                  ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                                nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                  P_deref s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
              UNPACK_AA_NONOVERLAP_TAC THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
              SUBGOAL_THEN `val (nds:int64) < val (capds:int64) /\
                            16 * val nds + 16 <= 16 * val capds /\
                            val (nds1:int64) = val nds + 1 /\
                            val (didx:int32) = val nds /\
                            word_zx (didx:int32):int64 = nds /\
                            val (word idx:int64) = idx`
                STRIP_ASSUME_TAC THENL
              [REPEAT CONJ_TAC THENL [
                 SAFE_ARITH_TAC;
                 SAFE_ARITH_TAC;
                 EXPAND_TAC "nds1" THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN
                 MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capds:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
                 EXPAND_TAC "didx" THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
                 EXPAND_TAC "didx" THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
                 SUBGOAL_THEN `val (nds:int64) MOD 2 EXP 32 = val nds` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                 MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `nds:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
                 REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
               ]; ALL_TAC] THEN
              SUBGOAL_THEN `read (memory :> bytes32 (word_add apart (word (8 * idx)))) s0 = a /\
                            read (memory :> bytes32 (word_add apart (word (8 * idx + 4)))) s0 = b`
                STRIP_ASSUME_TAC THENL [EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
              ABBREV_TAC `ds_slot:int64 = word_add ds (word (16 * val (nds:int64)))` THEN
              SUBGOAL_THEN `nonoverlapping (word pc:int64, 3389) (ds_slot:int64, 16) /\
                            nonoverlapping (word (pc + 0x4b8):int64, 238) (ds_slot:int64, 16) /\
                            nonoverlapping (vm:int64, 232) (ds_slot:int64, 16) /\
                            nonoverlapping (ext:int64, 176) (ds_slot:int64, 16) /\
                            nonoverlapping (nodes:int64, 40 * nnodes) (ds_slot:int64, 16) /\
                            nonoverlapping (argv:int64, 4 * nargv) (ds_slot:int64, 16) /\
                            nonoverlapping (apart:int64, 8 * val (napart:int64)) (ds_slot:int64, 16) /\
                            nonoverlapping (pairs:int64, 16 * (val (mask:int64) + 1)) (ds_slot:int64, 16) /\
                            nonoverlapping (ws:int64, 8 * val (capws:int64)) (ds_slot:int64, 16) /\
                            nonoverlapping (watched:int64, 4 * capbind) (ds_slot:int64, 16) /\
                            nonoverlapping (watched_env:int64, 4 * capenv) (ds_slot:int64, 16) /\
                            nonoverlapping (wtrail:int64, 8 * val (capwtrail:int64)) (ds_slot:int64, 16) /\
                            nonoverlapping (word_sub stackpointer (word 184), 192) (ds_slot:int64, 16)`
                STRIP_ASSUME_TAC THENL [EXPAND_TAC "ds_slot" THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
              ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x043)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 67 = pc + 1275`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC [3] THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (4--5) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (6--8) THEN
              RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (9--12) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[EXT_DS_ADDR_64_NORM; ASSUME `word_add ds (word (16 * val (nds:int64))) = ds_slot`]) THEN
              SUBGOAL_THEN `word_add (word_add (apart:int64) (word (8 * idx))) (word 4) = word_add apart (word (8 * idx + 4))`
                ASSUME_TAC THENL [REWRITE_TAC[WORD_ADD_4_MUL_8]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (13--21) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              TRY_CONJS_TAC [
                PRESERVE_EXT_BYTES_TAC;
                EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 152 = pc + 1360`];
                ALL_TAC
              ] THEN
              REPEAT CONJ_TAC THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (UNDISCH_THEN `word_add (ds:int64) (word (16 * val (nds:int64))) = (ds_slot:int64)` (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[GSYM th; WORD_ADD_0; WORD_ADD_ADD_NORM])) THEN EXPAND_TAC "nds1" THEN EXPAND_TAC "nlive1" THEN STACK_MAYCHANGE_TAC `184` THEN NO_TAC) THEN
              W (fun (_, w) ->
                if is_comb w && rator w = `P_deref:x86state->bool` then
                  FIRST_ASSUM (fun pth ->
                    if is_forall (concl pth) && can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) &&
                       not (can (find_term ((=) `ensures`)) (concl pth)) then
                      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN
                      ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS] THEN
                      UNDISCH_THEN `word_add (ds:int64) (word (16 * val (nds:int64))) = (ds_slot:int64)`
                        (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[GSYM th; WORD_ADD_0; WORD_ADD_ADD_NORM])) THEN
                      STACK_MAYCHANGE_TAC `184`
                    else fail())
                else ALL_TAC) THEN
              TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                   TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                        TRY (SUBGOAL_THEN `40 * val (w:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC;
                             SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (w:int32))), 40) (ds_slot:int64, 16) /\
                                           nonoverlapping (ext:int64, 176) (word_add nodes (word (40 * val (w:int32))), 40)`
                               STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC]]) THEN
                        REPEAT CONJ_TAC) THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                     check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                   ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                   X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                   SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   SUBGOAL_THEN `nonoverlapping (word_add pairs (word (16 * val (sl:int64))), 16) (ds_slot:int64, 16) /\
                                 nonoverlapping (ext:int64, 176) (word_add pairs (word (16 * val (sl:int64))), 16)`
                     STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                   CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
              W (fun (_, w) ->
                if is_comb w && fst (strip_comb w) = `ext_ds_mem` then
                  REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THENL [
                    ASM_REWRITE_TAC[];
                    ASM_REWRITE_TAC[];
                    ASM_REWRITE_TAC[];
                    ASM_REWRITE_TAC[];
                    X_GEN_TAC `d:int32` THEN DISCH_TAC THEN
                    MAP_EVERY EXPAND_TAC ["ds_l1"; "ds_r1"; "ds_live1"] THEN BETA_TAC THEN
                    ASM_CASES_TAC `d:int32 = didx` THENL [
                      ASM_REWRITE_TAC[] THEN
                      SUBGOAL_THEN `word_add (ds:int64) (word (16 * val (didx:int32))) = ds_slot` SUBST1_TAC THENL
                      [EXPAND_TAC "ds_slot" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ADD_0];
                      ASM_REWRITE_TAC[] THEN
                      SUBGOAL_THEN `val (d:int32) < val (nds:int64) /\
                                    16 * val (d:int32) + 16 <= 16 * val (capds:int64)` STRIP_ASSUME_TAC THENL
                      [UNDISCH_TAC `~(d:int32 = didx)` THEN REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                      SUBGOAL_THEN `nonoverlapping (word_add ds (word (16 * val (d:int32))), 16) (ds_slot:int64, 16) /\
                                    nonoverlapping (ext:int64, 176) (word_add ds (word (16 * val (d:int32))), 16)` STRIP_ASSUME_TAC THENL
                      [CONJ_TAC THENL [
                         EXPAND_TAC "ds_slot" THEN MATCH_MP_TAC EXT_NONOVERLAPPING_ARRAY_SLOT THEN
                         EXISTS_TAC `val (capds:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
                         NONOVERLAPPING_TAC
                       ]; ALL_TAC] THEN
                      RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_0]) THEN
                      REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
                      ASM_SIMP_TAC[]
                    ]
                  ]
                else ALL_TAC) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_0]) THEN
              REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THENL [
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                     SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * capbind` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                     SUBGOAL_THEN `nonoverlapping (word_add watched (word (4 * val (v:int32))), 4) (ds_slot:int64, 16) /\
                                   nonoverlapping (ext:int64, 176) (word_add watched (word (4 * val (v:int32))), 4)` STRIP_ASSUME_TAC THENL
                     [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                     FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                     SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * capenv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                     SUBGOAL_THEN `nonoverlapping (word_add watched_env (word (4 * val (v:int32))), 4) (ds_slot:int64, 16) /\
                                   nonoverlapping (ext:int64, 176) (word_add watched_env (word (4 * val (v:int32))), 4)` STRIP_ASSUME_TAC THENL
                     [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                     FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     X_GEN_TAC `wi:int32` THEN DISCH_TAC THEN
                     SUBGOAL_THEN `8 * val (wi:int32) + 8 <= 8 * val (capws:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                     SUBGOAL_THEN `nonoverlapping (word_add ws (word (8 * val (wi:int32))), 8) (ds_slot:int64, 16) /\
                                   nonoverlapping (ext:int64, 176) (word_add ws (word (8 * val (wi:int32))), 8)` STRIP_ASSUME_TAC THENL
                     [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                     CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                     FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                     X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                     SUBGOAL_THEN `8 * j + 8 <= 8 * val (capwtrail:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                     SUBGOAL_THEN `nonoverlapping (word_add wtrail (word (8 * j)), 8) (ds_slot:int64, 16) /\
                                   nonoverlapping (ext:int64, 176) (word_add wtrail (word (8 * j)), 8)` STRIP_ASSUME_TAC THENL
                     [CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                     CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                     FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
                   ];
              (* Phase B: call TCALC_X86_AA_WATCH_PAIR, then epilogue or loop *)
              ASM_CASES_TAC `ival (wrc:int64) < &0` THENL [
                ASM_REWRITE_TAC[FST; SND] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x597`
                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RSP s = word_sub (stackpointer:int64) (word 72) /\
                      read RAX s = wrc /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                      ext_pairs_mem pairs mask pk1 pgn1 s /\
                      ext_ds_mem ext ds nds1 capds nlive1 ds_l1 ds_r1 ds_live1 s /\
                      ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                                    nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
                CONJ_TAC THENL [
                  UNPACK_AA_NONOVERLAP_TAC THEN
                  MP_TAC (SPECL [`pc:num`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                                 `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                                 `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                                 `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                                 `v1:int32`; `v2:int32`; `didx:int32`; `stackpointer:int64`] TCALC_X86_AA_WATCH_PAIR) THEN
                  ANTS_TAC THENL [
                    ASM_REWRITE_TAC[] THEN REWRITE_TAC (stack_frame_rews `184`) THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                  ] THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                    REWRITE_TAC (stack_frame_rews `184`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
                    MAP_EVERY UNABBREV_TAC ["wrc"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp"] THEN
                    ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                         X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                         SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                         CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                    REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                    TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN
                         SUBGOAL_THEN `16 * val (d:int32) + 16 <= 16 * val (capds:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                         REPEAT CONJ_TAC) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
                    ASM_SIMP_TAC[]
                  ];
                  AA_EPILOGUE_DISCHARGE_TAC
                ];
                (* Watch push succeeded -> lands at pc + 0x581 -> inc r14; jmp 0x4d5 -> IH *)
                ASM_REWRITE_TAC[] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x4d5`
                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RSP s = word_sub (stackpointer:int64) (word 72) /\
                      read RBX s = vm /\ read RBP s = ext /\
                      read R12 s = apart /\ read R13 s = napart /\
                      read R14 s = word (SUC idx) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                      read (memory :> bytes64 ext) s = fn_deref /\
                      (!i:num. i < val napart
                         ==> read (memory :> bytes32 (word_add apart (word (8 * i)))) s = apart_l i /\
                             read (memory :> bytes32 (word_add apart (word (8 * i + 4)))) s = apart_r i) /\
                      ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                      ext_pairs_mem pairs mask pk1 pgn1 s /\
                      ext_ds_mem ext ds nds1 capds nlive1 ds_l1 ds_r1 ds_live1 s /\
                      ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                                    nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s /\
                      P_deref s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0x581`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub (stackpointer:int64) (word 72) /\
                        read RBX s = vm /\ read RBP s = ext /\
                        read R12 s = apart /\ read R13 s = napart /\
                        read R14 s = word idx /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                        read (memory :> bytes64 ext) s = fn_deref /\
                        (!i:num. i < val napart
                           ==> read (memory :> bytes32 (word_add apart (word (8 * i)))) s = apart_l i /\
                               read (memory :> bytes32 (word_add apart (word (8 * i + 4)))) s = apart_r i) /\
                        ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        ext_pairs_mem pairs mask pk1 pgn1 s /\
                        ext_ds_mem ext ds nds1 capds nlive1 ds_l1 ds_r1 ds_live1 s /\
                        ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                                      nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s /\
                        P_deref s` THEN
                  CONJ_TAC THENL [
                    UNPACK_AA_NONOVERLAP_TAC THEN
                    MP_TAC (SPECL [`pc:num`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                                   `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                                   `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                                   `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                                   `v1:int32`; `v2:int32`; `didx:int32`; `stackpointer:int64`] TCALC_X86_AA_WATCH_PAIR) THEN
                    ANTS_TAC THENL [
                      ASM_REWRITE_TAC[] THEN REWRITE_TAC (stack_frame_rews `184`) THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                    ] THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      REWRITE_TAC (stack_frame_rews `184`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
                      MAP_EVERY UNABBREV_TAC ["wrc"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp"] THEN
                      ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (FIRST_ASSUM (fun pth ->
                            if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) &&
                               not (can (find_term ((=) `ensures`)) (concl pth)) then
                              MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS] THEN
                              STACK_MAYCHANGE_TAC `184`
                            else fail()) THEN NO_TAC) THEN
                      TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                           SUBGOAL_THEN `8 * i + 8 <= 8 * val (napart:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                           CONJ_TAC THEN
                           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                           TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                                TRY (SUBGOAL_THEN `40 * val (w:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) THEN
                                TRY (SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC]) THEN
                                REPEAT CONJ_TAC) THEN
                           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                             check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                           ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                           X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                           SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                           CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                      REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                      TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN
                           SUBGOAL_THEN `16 * val (d:int32) + 16 <= 16 * val (capds:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                           REPEAT CONJ_TAC) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
                      ASM_SIMP_TAC[]
                    ];
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
                    ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_aa + 0x0c9)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 201 = pc + 1409`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--2) THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
                    SUBGOAL_THEN `read memory s2 = read memory s0`
                      (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
                    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_aa" THEN WORD_PC_TAC THEN NO_TAC) THEN
                    TRY (FIRST_ASSUM (fun pth ->
                          if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                            MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS] THEN
                            SAFE_MONOTONE_MAYCHANGE_TAC
                          else fail()) THEN NO_TAC) THEN
                    TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]
                  ];
                  (* Apply IH with nds1, nws1, nwt1, wh1, weh1 *)
                  SUBGOAL_THEN
                    `val (nds1:int64) <= val (capds:int64) /\
                     val (nws1:int64) <= val (capws:int64) /\
                     val (nwt1:int64) <= val (capwtrail:int64) /\
                     ext_watch_heads_wf capbind capenv nws1 wh1 weh1`
                    STRIP_ASSUME_TAC THENL
                  [CONJ_TAC THENL [
                     EXPAND_TAC "nds1" THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN
                     SUBGOAL_THEN `(val (nds:int64) + 1) MOD 2 EXP 64 = val nds + 1` SUBST1_TAC THENL
                     [MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capds:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
                      SAFE_ARITH_TAC];
                     MAP_EVERY EXPAND_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wp"] THEN
                     REWRITE_TAC[watch_push_pair_spec; LET_DEF; LET_END_DEF] THEN
                     ASM_CASES_TAC `v1:int32 = word 0xffffffff` THEN ASM_REWRITE_TAC[FST; SND] THENL [
                       COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
                       COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
                       MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                                      `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                                      `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                                      `v2:int32`; `didx:int32`] WATCH_PUSH_PRESERVES_WF) THEN
                       ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                       MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                                      `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                                      `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                                      `v1:int32`; `didx:int32`] WATCH_PUSH_PRESERVES_WF) THEN
                       ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                       COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
                       COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
                       MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                                      `FST (SND (watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx))`;
                                      `FST (SND (SND (watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx)))`;
                                      `FST (SND (SND (SND (watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx))))`;
                                      `FST (SND (SND (SND (SND (watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx)))))`;
                                      `FST (SND (SND (SND (SND (SND (watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx))))))`;
                                      `FST (SND (SND (SND (SND (SND (SND (watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx)))))))`;
                                      `FST (SND (SND (SND (SND (SND (SND (SND (watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx))))))))`;
                                      `SND (SND (SND (SND (SND (SND (SND (SND (watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 didx))))))))`;
                                      `v2:int32`; `didx:int32`] WATCH_PUSH_PRESERVES_WF) THEN
                       ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
                     ]
                   ]; ALL_TAC] THEN
                  SIMP_HALTS_ASSUM_TAC "activate_apart_halts_spec" THEN
                  FIRST_X_ASSUM (MP_TAC o SPECL
                    [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
                     `apart:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                     `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `napart:int64`;
                     `capds:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                     `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
                     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                     `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                     `apart_l:num->int32`; `apart_r:num->int32`; `fr_steps:num->num`; `SUC idx`;
                     `pg1:int32`; `pk1:int64->int64`; `pgn1:int64->int32`;
                     `nds1:int64`; `nlive1:int64`; `ds_l1:int32->int32`; `ds_r1:int32->int32`; `ds_live1:int32->int32`;
                     `nws1:int64`; `nwt1:int64`; `wh1:int32->int32`; `weh1:int32->int32`;
                     `wsd1:int32->int32`; `wsn1:int32->int32`; `wtk1:num->int32`; `wto1:num->int32`;
                     `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                  ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                  ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
                ]
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

(* Full entry-to-ret theorem for .Lext_activate_apart (Slice 6, off=0x4b8, 238B). *)
let TCALC_X86_ACTIVATE_APART_CORRECT = prove
 (`!pc vm ext nodes argv work pairs apart ds ws watched watched_env wtrail
    nnodes nargv capwork mask napart capds capbind capenv capws capwtrail
    fn_deref deref_f P_deref
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    apart_l apart_r fr_steps
    pairgen pkey_fn pgen_fn nds nlive ds_l ds_r ds_live
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      activate_apart_halts_spec (val napart) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capwork mask fr_steps capds capws capwtrail apart_l apart_r 0
        pairgen pkey_fn pgen_fn nds nlive ds_l ds_r ds_live
        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old /\
      ext_deref_contract fn_deref vm nnodes deref_f P_deref /\
      (!s s'. aa_write_frame stackpointer vm ext work pairs ds ws watched watched_env wtrail
                             capwork mask capds capbind capenv capws capwtrail s s'
              ==> P_deref s ==> P_deref s') /\
      (!t:int32. val t < nnodes ==> val (deref_f t) < nnodes) /\
      (!u:int32. val u < nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
      (!j:int32. val j < nargv ==> val (argv_fn j) < nnodes) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 3
                 ==> val (word_zx (val_fn u):int32) < capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 4
                 ==> val (word_zx (val_fn u):int32) < capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!i:num. i < val napart ==> val (apart_l i) < nnodes /\ val (apart_r i) < nnodes) /\
      val nds <= val capds /\ val capds < 2 EXP 32 /\
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd /\
      val capwork < 2 EXP 62 /\ 4 * val capwork <= 2 EXP 64 /\
      16 * (val mask + 1) <= 2 EXP 64 /\ 16 * val capds <= 2 EXP 64 /\
      8 * val napart <= 2 EXP 64 /\ val napart < 2 EXP 63 /\
      4 * capbind <= 2 EXP 64 /\ 4 * capenv <= 2 EXP 64 /\
      8 * val capws <= 2 EXP 64 /\ 8 * val capwtrail <= 2 EXP 64 /\
      nnodes < 2 EXP 32 /\ nargv < 2 EXP 32 /\ 40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\
      aa_nonoverlap pc vm ext nodes argv work pairs apart ds ws watched watched_env wtrail
                    nnodes nargv capwork mask napart capds capbind capenv capws capwtrail stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x4b8) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RDI s = vm /\ read RSI s = ext /\
                 read RDX s = apart /\ read RCX s = napart /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                 read (memory :> bytes64 ext) s = fn_deref /\
                 (!i:num. i < val napart
                    ==> read (memory :> bytes32 (word_add apart (word (8 * i)))) s = apart_l i /\
                        read (memory :> bytes32 (word_add apart (word (8 * i + 4)))) s = apart_r i) /\
                 ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                 ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                 ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                 P_deref s)
            (\s. let res = activate_apart_loop_spec (val napart) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capwork mask fr_steps capds capws capwtrail apart_l apart_r 0
                             pairgen pkey_fn pgen_fn nds nlive ds_l ds_r ds_live
                             nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old in
                 let rc = FST res in
                 let pg' = FST (SND res) in
                 let pk' = FST (SND (SND res)) in
                 let pgn' = FST (SND (SND (SND res))) in
                 let nds' = FST (SND (SND (SND (SND res)))) in
                 let nlive' = FST (SND (SND (SND (SND (SND res))))) in
                 let dsl' = FST (SND (SND (SND (SND (SND (SND res)))))) in
                 let dsr' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
                 let dslv' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
                 let nws' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
                 let nwt' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
                 let wh' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                 let weh' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                 let wsd' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))))) in
                 let wsn' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))))) in
                 let wtk' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))))))) in
                 let wto' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))))))) in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = rc /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pg' /\
                 ext_pairs_mem pairs mask pk' pgn' s /\
                 ext_ds_mem ext ds nds' capds nlive' dsl' dsr' dslv' s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws' nwt' wh' weh' wsd' wsn' wtk' wto' s)
            (aa_write_frame stackpointer vm ext work pairs ds ws watched watched_env wtrail
                            capwork mask capds capbind capenv capws capwtrail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aa_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x4d5`
   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
        read RSP s = word_sub (stackpointer:int64) (word 72) /\
        read RBX s = vm /\ read RBP s = ext /\
        read R12 s = apart /\ read R13 s = napart /\
        read R14 s = word 0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
        read (memory :> bytes64 ext) s = fn_deref /\
        (!i:num. i < val napart
           ==> read (memory :> bytes32 (word_add apart (word (8 * i)))) s = apart_l i /\
               read (memory :> bytes32 (word_add apart (word (8 * i + 4)))) s = apart_r i) /\
        ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
        ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
        ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
        ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
        P_deref s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_ACTIVATE_APART) THEN
    UNPACK_AA_NONOVERLAP_TAC THEN
    ABBREV_TAC `pc_aa = pc + 0x4b8` THEN
    X86_STEPS_NORM_TAC TCALC_X86_ACTIVATE_APART_EXEC (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY_CONJS_TAC [
      PRESERVE_EXT_BYTES_TAC;
      EXPAND_TAC "pc_aa" THEN REWRITE_TAC[ARITH_RULE `(pc + 1208) + 29 = pc + 1237`];
      ALL_TAC
    ] THEN
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (STACK_MAYCHANGE_TAC `184` THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun pth ->
          if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
            MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[aa_write_frame; SOME_FLAGS] THEN
            STACK_MAYCHANGE_TAC `184`
          else fail()) THEN NO_TAC) THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
         TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
         ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
         SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
    TRY (REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
         TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
         ASM_SIMP_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
    TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN TRY CONJ_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `184`)) THEN REWRITE_TAC (stack_frame_rews `184`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
    FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
      check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    MP_TAC (SPECL
      [`val (napart:int64)`; `pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
       `apart:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
       `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `napart:int64`;
       `capds:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
       `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
       `apart_l:num->int32`; `apart_r:num->int32`; `fr_steps:num->num`; `0`;
       `pairgen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
       `nds:int64`; `nlive:int64`; `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
       `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
       `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
       `stackpointer:int64`; `returnaddress:int64`;
       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
      TCALC_X86_ACTIVATE_APART_LOOP) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; aa_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    IH_ENSURES_TAC
  ]);;

(* ========================================================================= *)
(* Slice 5: tcalc_x86_separated_ext [0x03a7 .. 0x04b8) (273 bytes)           *)
(* ========================================================================= *)

let sep_ext_write_frame = new_definition
 `sep_ext_write_frame (stackpointer:int64) (vm:int64) (ext:int64) (work:int64) (pairs:int64)
                      (ws:int64) (watched:int64) (watched_env:int64) (wtrail:int64)
                      (capwork:int64) (mask:int64) (capbind:num) (capenv:num)
                      (capws:int64) (capwtrail:int64) =
    (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 216), 216);
                memory :> bytes (word_add vm (word 144), 8);
                memory :> bytes (word_add vm (word 172), 4);
                memory :> bytes (word_add vm (word 220), 4);
                memory :> bytes (work, 4 * val capwork);
                memory :> bytes (pairs, 16 * (val mask + 1));
                memory :> bytes (word_add ext (word 128), 8);
                memory :> bytes (word_add ext (word 144), 8);
                memory :> bytes (watched, 4 * capbind);
                memory :> bytes (watched_env, 4 * capenv);
                memory :> bytes (ws, 8 * val capws);
                memory :> bytes (wtrail, 8 * val capwtrail)] ,,
     MAYCHANGE [events])`;;

let sep_ext_nonoverlap = new_definition
 `sep_ext_nonoverlap (pc:num) (vm:int64) (ext:int64) (nodes:int64) (argv:int64)
                     (work:int64) (pairs:int64) (trail:int64)
                     (ds:int64) (ws:int64) (watched:int64) (watched_env:int64) (wtrail:int64)
                     (nnodes:num) (nargv:num) (capwork:int64) (mask:int64) (ntrail:int64)
                     (nds:int64) (capbind:num) (capenv:num) (capws:int64) (capwtrail:int64)
                     (stackpointer:int64) <=>
    let code_r = (word pc, 3389) in
    let sp_r = (word_sub stackpointer (word 216), 224) in
    let vm_r = (vm, 232) in
    let ext_r = (ext, 176) in
    let nodes_r = (nodes, 40 * nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let trail_r = (trail, 8 * val ntrail) in
    let ds_r = (ds, 16 * val nds) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let ws_r = (ws, 8 * val capws) in
    let w_r = (watched, 4 * capbind) in
    let we_r = (watched_env, 4 * capenv) in
    let wt_r = (wtrail, 8 * val capwtrail) in
    nonoverlapping code_r sp_r /\ nonoverlapping code_r vm_r /\ nonoverlapping code_r ext_r /\
    nonoverlapping code_r work_r /\ nonoverlapping code_r pairs_r /\
    nonoverlapping code_r ws_r /\ nonoverlapping code_r w_r /\ nonoverlapping code_r we_r /\
    nonoverlapping code_r wt_r /\
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r ext_r /\ nonoverlapping sp_r nodes_r /\
    nonoverlapping sp_r argv_r /\ nonoverlapping sp_r trail_r /\ nonoverlapping sp_r ds_r /\
    nonoverlapping sp_r work_r /\ nonoverlapping sp_r pairs_r /\
    nonoverlapping sp_r ws_r /\ nonoverlapping sp_r w_r /\ nonoverlapping sp_r we_r /\
    nonoverlapping sp_r wt_r /\
    nonoverlapping vm_r ext_r /\ nonoverlapping vm_r nodes_r /\ nonoverlapping vm_r argv_r /\
    nonoverlapping vm_r trail_r /\ nonoverlapping vm_r ds_r /\
    nonoverlapping vm_r work_r /\ nonoverlapping vm_r pairs_r /\
    nonoverlapping vm_r ws_r /\ nonoverlapping vm_r w_r /\ nonoverlapping vm_r we_r /\
    nonoverlapping vm_r wt_r /\
    nonoverlapping ext_r nodes_r /\ nonoverlapping ext_r argv_r /\ nonoverlapping ext_r trail_r /\
    nonoverlapping ext_r ds_r /\ nonoverlapping ext_r work_r /\ nonoverlapping ext_r pairs_r /\
    nonoverlapping ext_r ws_r /\ nonoverlapping ext_r w_r /\ nonoverlapping ext_r we_r /\
    nonoverlapping ext_r wt_r /\
    nonoverlapping nodes_r work_r /\ nonoverlapping nodes_r pairs_r /\
    nonoverlapping nodes_r ws_r /\ nonoverlapping nodes_r w_r /\ nonoverlapping nodes_r we_r /\
    nonoverlapping nodes_r wt_r /\
    nonoverlapping argv_r work_r /\ nonoverlapping argv_r pairs_r /\
    nonoverlapping argv_r ws_r /\ nonoverlapping argv_r w_r /\ nonoverlapping argv_r we_r /\
    nonoverlapping argv_r wt_r /\
    nonoverlapping trail_r work_r /\ nonoverlapping trail_r pairs_r /\
    nonoverlapping trail_r ws_r /\ nonoverlapping trail_r w_r /\ nonoverlapping trail_r we_r /\
    nonoverlapping trail_r wt_r /\
    nonoverlapping ds_r work_r /\ nonoverlapping ds_r pairs_r /\
    nonoverlapping ds_r ws_r /\ nonoverlapping ds_r w_r /\ nonoverlapping ds_r we_r /\
    nonoverlapping ds_r wt_r /\
    nonoverlapping work_r pairs_r /\ nonoverlapping work_r ws_r /\
    nonoverlapping work_r w_r /\ nonoverlapping work_r we_r /\ nonoverlapping work_r wt_r /\
    nonoverlapping pairs_r ws_r /\ nonoverlapping pairs_r w_r /\
    nonoverlapping pairs_r we_r /\ nonoverlapping pairs_r wt_r /\
    nonoverlapping ws_r w_r /\ nonoverlapping ws_r we_r /\ nonoverlapping ws_r wt_r /\
    nonoverlapping w_r we_r /\ nonoverlapping w_r wt_r /\ nonoverlapping we_r wt_r`;;

let SEP_EXT_SP_SUB_NONOVERLAP = prove_sp_subframe_nonoverlap 216 72;;
let UNPACK_SEP_EXT_NONOVERLAP_TAC =
  UNPACK_EXT_NONOVERLAP_TAC sep_ext_nonoverlap SEP_EXT_NONOVERLAP_SLICE SEP_EXT_SP_SUB_NONOVERLAP `pc + 0x3a7`;;

(* Compositional contract for frozen core tcalc_x86_separated (matches TCALC_X86_SEPARATED_CORRECT). *)
let ext_separated_contract = new_definition
 `ext_separated_contract (fn_sep:int64) (vm:int64) (work:int64) (pairs:int64)
                         (capwork:int64) (mask:int64)
                         (rc0:int64) (pg1:int32) (pk1:int64->int64) (pgn1:int64->int32) (sep1:int32)
                         (P_sep:x86state->bool) <=>
    !sp:int64 ret:int64.
      ensures x86
        (\s. read RIP s = fn_sep /\
             read RSP s = sp /\
             read (memory :> bytes64 sp) s = ret /\
             read RDI s = vm /\
             P_sep s)
        (\s. read RIP s = ret /\
             read RSP s = word_add sp (word 8) /\
             read RAX s = rc0 /\
             read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
             read (memory :> bytes32 (word_add vm (word 220))) s = sep1 /\
             ext_pairs_mem pairs mask pk1 pgn1 s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub sp (word 128), 128);
                    memory :> bytes (word_add vm (word 144), 8);
                    memory :> bytes (word_add vm (word 172), 4);
                    memory :> bytes (word_add vm (word 220), 4);
                    memory :> bytes (work, 4 * val capwork);
                    memory :> bytes (pairs, 16 * (val mask + 1))] ,,
         MAYCHANGE [events])`;;

(* Pure recursive specification of inner watch-chain re-anchoring loop (+0x06f). *)
let sep_ext_watch_spec = new_recursive_definition num_RECURSION
 `(sep_ext_watch_spec 0 deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask capws capwtrail ds_l ds_r (ds_live:int32->int32) fr_steps
      wi pairgen pkey_fn pgen_fn
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old =
      (word 0xfffffffffffffffe:int64, pairgen, pkey_fn, pgen_fn,
       nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)) /\
  (sep_ext_watch_spec (SUC wsteps) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
      wi pairgen pkey_fn pgen_fn
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old =
      if wi = word 0xffffffff then
        (word 1:int64, pairgen, pkey_fn, pgen_fn,
         nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
      else
        let didx = ws_diseq wi in
        let wi' = ws_next wi in
        if ds_live didx = word 0 then
          sep_ext_watch_spec wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
            capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
            wi' pairgen pkey_fn pgen_fn
            nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
        else
          let fr = find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capwork mask pairgen (fr_steps didx) (ds_l didx) (ds_r didx) pkey_fn pgen_fn in
          let rc = FST fr in
          let pg1 = FST (SND fr) in
          let v1 = FST (SND (SND fr)) in
          let v2 = FST (SND (SND (SND fr))) in
          let pk1 = FST (SND (SND (SND (SND fr)))) in
          let pgn1 = SND (SND (SND (SND (SND fr)))) in
          if ival rc < &0 \/ rc = word 0 then
            (rc, pg1, pk1, pgn1,
             nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
          else if ~(word_zx rc:int32 = word 2) then
            sep_ext_watch_spec wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
              wi' pg1 pk1 pgn1
              nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
          else
            let wp = watch_push_pair_spec capws capwtrail nws nwtrail
                       watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx in
            let wrc = FST wp in
            let nws1 = FST (SND wp) in
            let nwt1 = FST (SND (SND wp)) in
            let wh1 = FST (SND (SND (SND wp))) in
            let weh1 = FST (SND (SND (SND (SND wp)))) in
            let wsd1 = FST (SND (SND (SND (SND (SND wp))))) in
            let wsn1 = FST (SND (SND (SND (SND (SND (SND wp)))))) in
            let wtk1 = FST (SND (SND (SND (SND (SND (SND (SND wp))))))) in
            let wto1 = SND (SND (SND (SND (SND (SND (SND (SND wp))))))) in
            if ival wrc < &0 then
              (wrc, pg1, pk1, pgn1, nws1, nwt1, wh1, weh1, wsd1, wsn1, wtk1, wto1)
            else
              sep_ext_watch_spec wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
                wi' pg1 pk1 pgn1 nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1)`;;

let sep_ext_watch_halts = new_recursive_definition num_RECURSION
 `(sep_ext_watch_halts 0 deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask capws capwtrail ds_l ds_r (ds_live:int32->int32) fr_steps
      wi pairgen pkey_fn pgen_fn
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old <=> F) /\
  (sep_ext_watch_halts (SUC wsteps) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
      wi pairgen pkey_fn pgen_fn
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old <=>
      if wi = word 0xffffffff then T
      else
        let didx = ws_diseq wi in
        let wi' = ws_next wi in
        val wi < val nws /\
        (if ds_live didx = word 0 then
           sep_ext_watch_halts wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
             capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
             wi' pairgen pkey_fn pgen_fn
             nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
         else
           (~(word_add pairgen (word 1):int32 = word 0) /\ 2 <= val capwork
            ==> find_residual_halts_aux (fr_steps didx) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork mask (word_add pairgen (word 1)) [(ds_l didx, ds_r didx)] F
                  (word 0xffffffff) (word 0xffffffff) pkey_fn pgen_fn) /\
           (let fr = find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                       capwork mask pairgen (fr_steps didx) (ds_l didx) (ds_r didx) pkey_fn pgen_fn in
            let rc = FST fr in
            let pg1 = FST (SND fr) in
            let v1 = FST (SND (SND fr)) in
            let v2 = FST (SND (SND (SND fr))) in
            let pk1 = FST (SND (SND (SND (SND fr)))) in
            let pgn1 = SND (SND (SND (SND (SND fr)))) in
            if ival rc < &0 \/ rc = word 0 then T
            else if ~(word_zx rc:int32 = word 2) then
              sep_ext_watch_halts wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
                wi' pg1 pk1 pgn1
                nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
            else
              let wp = watch_push_pair_spec capws capwtrail nws nwtrail
                         watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx in
              if ival (FST wp) < &0 then T
              else
                sep_ext_watch_halts wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
                  wi' pg1 pk1 pgn1
                  (FST (SND wp)) (FST (SND (SND wp)))
                  (FST (SND (SND (SND wp)))) (FST (SND (SND (SND (SND wp)))))
                  (FST (SND (SND (SND (SND (SND wp)))))) (FST (SND (SND (SND (SND (SND (SND wp)))))))
                  (FST (SND (SND (SND (SND (SND (SND (SND wp)))))))) (SND (SND (SND (SND (SND (SND (SND (SND wp)))))))))))`;;

let sep_ext_trail_spec = new_recursive_definition num_RECURSION
 `(sep_ext_trail_spec 0 deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask capws capwtrail ds_l ds_r (ds_live:int32->int32) trail_slot (trail_old:num->int32) fr_steps wsteps_fn
      ntrail idx pairgen pkey_fn pgen_fn
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old =
      (word 1:int64, word_zx ntrail:int32, pairgen, pkey_fn, pgen_fn,
       nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)) /\
  (sep_ext_trail_spec (SUC rem_n) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
      ntrail idx pairgen pkey_fn pgen_fn
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old =
      if ~(trail_old idx = word 0) then
        sep_ext_trail_spec rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
          ntrail (SUC idx) pairgen pkey_fn pgen_fn
          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
      else
        let key = trail_slot idx in
        let wi0 = if bit 31 key then watch_env_hd (word_and key (word 0x7fffffff)) else watch_hd key in
        let wr = sep_ext_watch_spec (wsteps_fn idx) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                   capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
                   wi0 pairgen pkey_fn pgen_fn
                   nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old in
        let wrc = FST wr in
        let pg1 = FST (SND wr) in
        let pk1 = FST (SND (SND wr)) in
        let pgn1 = FST (SND (SND (SND wr))) in
        let nws1 = FST (SND (SND (SND (SND wr)))) in
        let nwt1 = FST (SND (SND (SND (SND (SND wr))))) in
        let wh1 = FST (SND (SND (SND (SND (SND (SND wr)))))) in
        let weh1 = FST (SND (SND (SND (SND (SND (SND (SND wr))))))) in
        let wsd1 = FST (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))) in
        let wsn1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND wr))))))))) in
        let wtk1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))))) in
        let wto1 = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))))) in
        if ~(wrc = word 1) then
          (wrc, word 0xffffffff:int32, pg1, pk1, pgn1,
           nws1, nwt1, wh1, weh1, wsd1, wsn1, wtk1, wto1)
        else
          sep_ext_trail_spec rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
            capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
            ntrail (SUC idx) pg1 pk1 pgn1
            nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1)`;;

let sep_ext_trail_halts = new_recursive_definition num_RECURSION
 `(sep_ext_trail_halts 0 deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask capws capwtrail ds_l ds_r (ds_live:int32->int32) trail_slot (trail_old:num->int32) fr_steps wsteps_fn
      idx pairgen pkey_fn pgen_fn
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old <=> T) /\
  (sep_ext_trail_halts (SUC rem_n) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
      idx pairgen pkey_fn pgen_fn
      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old <=>
      if ~(trail_old idx = word 0) then
        sep_ext_trail_halts rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
          (SUC idx) pairgen pkey_fn pgen_fn
          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
      else
        let key = trail_slot idx in
        let wi0 = if bit 31 key then watch_env_hd (word_and key (word 0x7fffffff)) else watch_hd key in
        sep_ext_watch_halts (wsteps_fn idx) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
          capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
          wi0 pairgen pkey_fn pgen_fn
          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old /\
        (let wr = sep_ext_watch_spec (wsteps_fn idx) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
                    wi0 pairgen pkey_fn pgen_fn
                    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old in
         if ~(FST wr = word 1) then T
         else
           sep_ext_trail_halts rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
             capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
             (SUC idx) (FST (SND wr)) (FST (SND (SND wr))) (FST (SND (SND (SND wr))))
             (FST (SND (SND (SND (SND wr))))) (FST (SND (SND (SND (SND (SND wr))))))
             (FST (SND (SND (SND (SND (SND (SND wr))))))) (FST (SND (SND (SND (SND (SND (SND (SND wr))))))))
             (FST (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))))
             (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND wr))))))))))
             (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))))))
             (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))))))))`;;

(* Watch-chain loop preserves watch-head WF and bounds. *)
let SEP_EXT_WATCH_PRESERVES_WF = prove
 (`!wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
    wi pairgen pkey_fn pgen_fn
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old.
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd /\
      (!w:int32. val w < val nws ==> val (ws_diseq w) < 2 EXP 32)
      ==> let wr = sep_ext_watch_spec wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
                     wi pairgen pkey_fn pgen_fn
                     nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old in
          let nws' = FST (SND (SND (SND (SND wr)))) in
          let nwt' = FST (SND (SND (SND (SND (SND wr))))) in
          let wh' = FST (SND (SND (SND (SND (SND (SND wr)))))) in
          let weh' = FST (SND (SND (SND (SND (SND (SND (SND wr))))))) in
          val nws <= val nws' /\ val nws' <= val capws /\ val nwt' <= val capwtrail /\
          ext_watch_heads_wf capbind capenv nws' wh' weh'`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[sep_ext_watch_spec; LET_DEF; LET_END_DEF] THENL [
    REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LE_REFL];
    STRIP_TAC THEN COND_CASES_TAC THENL [
      ASM_REWRITE_TAC[FST; SND; LE_REFL];
      COND_CASES_TAC THENL [
        FIRST_X_ASSUM (fun ih -> MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] ih) THEN ASM_REWRITE_TAC[]);
        REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[FST; SND]) THEN
        TRY (ASM_REWRITE_TAC[LE_REFL] THEN NO_TAC) THEN
        TRY (FIRST_X_ASSUM (fun ih -> MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] ih) THEN ASM_REWRITE_TAC[]) THEN NO_TAC) THEN
        (* watch_push_pair_spec preserves WF *)
        ABBREV_TAC `fr = find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capwork mask pairgen ((fr_steps:int32->num) ((ws_diseq:int32->int32) (wi:int32)))
                           ((ds_l:int32->int32) (ws_diseq wi)) ((ds_r:int32->int32) (ws_diseq wi)) pkey_fn pgen_fn` THEN
        ABBREV_TUPLE_TAC "fr" ["frc"; "pg1"; "fv1"; "fv2"; "pk1"; "pgn1"] THEN
        ABBREV_TAC `wp = watch_push_pair_spec capws capwtrail nws nwtrail
                           watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
                           (fv1:int32) (fv2:int32) (ws_diseq (wi:int32))` THEN
        ABBREV_TUPLE_TAC "wp" ["wrc"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"] THEN
        (SUBGOAL_THEN
          `val (nws:int64) <= val (nws1:int64) /\
           val (nws1:int64) <= val (capws:int64) /\
           val (nwt1:int64) <= val (capwtrail:int64) /\
           ext_watch_heads_wf capbind capenv nws1 wh1 weh1`
          STRIP_ASSUME_TAC THENL
        [MAP_EVERY EXPAND_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wp"] THEN
         REWRITE_TAC[watch_push_pair_spec; LET_DEF; LET_END_DEF] THEN
         ASM_CASES_TAC `fv1:int32 = word 0xffffffff` THEN
         ASM_REWRITE_TAC[FST; SND] THENL [
           COND_CASES_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
           COND_CASES_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
           MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                          `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                          `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                          `fv2:int32`; `(ws_diseq:int32->int32) (wi:int32)`] WATCH_PUSH_PRESERVES_WF) THEN
           ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
           MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                          `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                          `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                          `fv1:int32`; `(ws_diseq:int32->int32) (wi:int32)`] WATCH_PUSH_PRESERVES_WF) THEN
           ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
           COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
           COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
           ABBREV_TAC `s1 = watch_push_spec capws capwtrail nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
                              (fv1:int32) (ws_diseq (wi:int32))` THEN
           ABBREV_TUPLE_TAC "s1" ["s1_rc"; "s1_nws"; "s1_nwt"; "s1_wh"; "s1_weh"; "s1_wsd"; "s1_wsn"; "s1_wtk"; "s1_wto"] THEN
           MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                          `s1_nws:int64`; `s1_nwt:int64`;
                          `s1_wh:int32->int32`; `s1_weh:int32->int32`;
                          `s1_wsd:int32->int32`; `s1_wsn:int32->int32`;
                          `s1_wtk:num->int32`; `s1_wto:num->int32`;
                          `fv2:int32`; `(ws_diseq:int32->int32) (wi:int32)`] WATCH_PUSH_PRESERVES_WF) THEN
           ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
         ]; ALL_TAC]) THEN
        TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`deref_f:int32->int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
           `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `capbind:num`; `capenv:num`; `capwork:int64`; `mask:int64`; `capws:int64`; `capwtrail:int64`;
           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`; `fr_steps:int32->num`;
           `(ws_next:int32->int32) (wi:int32)`; `pg1:int32`;
           `pk1:int64->int64`; `pgn1:int64->int32`;
           `nws1:int64`; `nwt1:int64`;
           `wh1:int32->int32`; `weh1:int32->int32`;
           `wsd1:int32->int32`; `wsn1:int32->int32`;
           `wtk1:num->int32`; `wto1:num->int32`]) THEN
        ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ANTS_TAC THENL [
          X_GEN_TAC `w:int32` THEN DISCH_TAC THEN W (fun (_, g) -> MP_TAC (ISPEC (rand (lhand g)) VAL_BOUND)) THEN
          REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC;
          STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
        ]
      ]
    ]
  ]);;

let SEP_EXT_WATCH_PRESERVES_DISEQ = prove
 (`!wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv capwork mask capws capwtrail nds ds_l ds_r ds_live fr_steps
    wi pairgen pkey_fn pgen_fn
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old.
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd /\
      (!w:int32. val w < val nws ==> val (ws_diseq w) < val (nds:int64)) /\
      sep_ext_watch_halts wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
        wi pairgen pkey_fn pgen_fn
        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
      ==> let wr = sep_ext_watch_spec wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
                     wi pairgen pkey_fn pgen_fn
                     nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old in
          val (FST (SND (SND (SND (SND wr)))):int64) <= val capws /\
          val (FST (SND (SND (SND (SND (SND wr))))):int64) <= val capwtrail /\
          ext_watch_heads_wf capbind capenv (FST (SND (SND (SND (SND wr)))))
            (FST (SND (SND (SND (SND (SND (SND wr)))))))
            (FST (SND (SND (SND (SND (SND (SND (SND wr)))))))) /\
          (!w:int32. val w < val (FST (SND (SND (SND (SND wr)))):int64)
                     ==> val (FST (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))) w) < val nds)`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[sep_ext_watch_halts];
    REPEAT GEN_TAC THEN REWRITE_TAC[sep_ext_watch_halts; sep_ext_watch_spec; LET_DEF; LET_END_DEF] THEN
    ASM_CASES_TAC `wi:int32 = word 0xffffffff` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `val ((ws_diseq:int32->int32) (wi:int32)) < val (nds:int64)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[] THEN NO_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `(ds_live:int32->int32) ((ws_diseq:int32->int32) (wi:int32)) = (word 0:int32)` THENL [
        ASM_REWRITE_TAC[] THEN SIMP_HALTS_ASSUM_TAC "sep_ext_watch_halts" THEN
        FIRST_X_ASSUM (fun ih -> MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] ih) THEN ASM_REWRITE_TAC[]);
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `fr = find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capwork mask pairgen ((fr_steps:int32->num) ((ws_diseq:int32->int32) (wi:int32)))
                           ((ds_l:int32->int32) (ws_diseq wi)) ((ds_r:int32->int32) (ws_diseq wi)) pkey_fn pgen_fn` THEN
        ABBREV_TUPLE_TAC "fr" ["frc"; "pg1"; "fv1"; "fv2"; "pk1"; "pgn1"] THEN
        ASM_CASES_TAC `ival (frc:int64) < &0 \/ frc = word 0` THENL [
          ASM_REWRITE_TAC[FST; SND];
          ASM_REWRITE_TAC[] THEN
          ASM_CASES_TAC `word_zx (frc:int64):int32 = word 2` THENL [
            ASM_REWRITE_TAC[] THEN
            ABBREV_TAC `wp = watch_push_pair_spec capws capwtrail nws nwtrail
                               watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
                               (fv1:int32) (fv2:int32) ((ws_diseq:int32->int32) (wi:int32))` THEN
            ABBREV_TUPLE_TAC "wp" ["wrc"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"] THEN
            MP_TAC (SPECL
              [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
               `nws:int64`; `nwtrail:int64`; `nds:int64`;
               `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
               `ws_diseq:int32->int32`; `ws_next:int32->int32`;
               `wt_key:num->int32`; `wt_old:num->int32`;
               `fv1:int32`; `fv2:int32`; `(ws_diseq:int32->int32) (wi:int32)`]
              WATCH_PUSH_PAIR_PRESERVES_WF_DISEQ) THEN
            ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
            ASM_CASES_TAC `ival (wrc:int64) < &0` THENL [
              ASM_REWRITE_TAC[FST; SND];
              ASM_REWRITE_TAC[] THEN SIMP_HALTS_ASSUM_TAC "sep_ext_watch_halts" THEN
              FIRST_X_ASSUM (fun ih -> MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] ih) THEN ASM_REWRITE_TAC[])
            ];
            ASM_REWRITE_TAC[] THEN SIMP_HALTS_ASSUM_TAC "sep_ext_watch_halts" THEN
            FIRST_X_ASSUM (fun ih -> MATCH_MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] ih) THEN ASM_REWRITE_TAC[])
          ]
        ]
      ]
    ]
  ]);;

(* Watch-chain loop theorem for tcalc_x86_separated_ext: +0x06f (pc + 0x416) -> +0x0ee (pc + 0x495) or +0x102 (pc + 0x4a9). *)
let TCALC_X86_SEP_EXT_WATCH_LOOP = prove
 (`!wsteps pc vm ext nodes argv work pairs trail ds ws watched watched_env wtrail
    nnodes nargv capwork mask ntrail nds capds nlive capbind capenv capws capwtrail
    fn_deref deref_f P_deref
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    ds_l ds_r ds_live trail_slot trail_old fr_steps
    idx wi pairgen pkey_fn pgen_fn
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
    stackpointer.
      sep_ext_watch_halts wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
        wi pairgen pkey_fn pgen_fn
        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old /\
      ext_deref_contract fn_deref vm nnodes deref_f P_deref /\
      (!s s'. sep_ext_write_frame stackpointer vm ext work pairs ws watched watched_env wtrail
                                  capwork mask capbind capenv capws capwtrail s s'
              ==> P_deref s ==> P_deref s') /\
      (!t:int32. val t < nnodes ==> val (deref_f t) < nnodes) /\
      (!u:int32. val u < nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
      (!j:int32. val j < nargv ==> val (argv_fn j) < nnodes) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 3
                 ==> val (word_zx (val_fn u):int32) < capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 4
                 ==> val (word_zx (val_fn u):int32) < capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!d:int32. val d < val nds ==> val (ds_l d) < nnodes /\ val (ds_r d) < nnodes) /\
      (!w:int32. val w < val nws ==> val (ws_diseq w) < val (nds:int64)) /\
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd /\
      val capwork < 2 EXP 62 /\ 4 * val capwork <= 2 EXP 64 /\
      16 * (val mask + 1) <= 2 EXP 64 /\ 16 * val nds <= 2 EXP 64 /\
      8 * val ntrail <= 2 EXP 64 /\
      4 * capbind <= 2 EXP 64 /\ 4 * capenv <= 2 EXP 64 /\
      8 * val capws <= 2 EXP 64 /\ 8 * val capwtrail <= 2 EXP 64 /\
      nnodes < 2 EXP 32 /\ nargv < 2 EXP 32 /\ 40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\
      sep_ext_nonoverlap pc vm ext nodes argv work pairs trail ds ws watched watched_env wtrail
                         nnodes nargv capwork mask ntrail nds capbind capenv capws capwtrail stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x416) /\
                 read RSP s = word_sub (stackpointer:int64) (word 72) /\
                 read RBX s = vm /\ read RBP s = ext /\
                 read R12 s = word idx /\ read R13 s = ntrail /\
                 read R14 s = word_zx (wi:int32) /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                 read (memory :> bytes64 ext) s = fn_deref /\
                 ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                 ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                 ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                 ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                 P_deref s)
            (\s. let wr = sep_ext_watch_spec wsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
                            wi pairgen pkey_fn pgen_fn
                            nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old in
                 let wrc = FST wr in
                 let pg' = FST (SND wr) in
                 let pk' = FST (SND (SND wr)) in
                 let pgn' = FST (SND (SND (SND wr))) in
                 let nws' = FST (SND (SND (SND (SND wr)))) in
                 let nwt' = FST (SND (SND (SND (SND (SND wr))))) in
                 let wh' = FST (SND (SND (SND (SND (SND (SND wr)))))) in
                 let weh' = FST (SND (SND (SND (SND (SND (SND (SND wr))))))) in
                 let wsd' = FST (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))) in
                 let wsn' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND wr))))))))) in
                 let wtk' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))))) in
                 let wto' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND wr)))))))))) in
                 bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = (if wrc = word 1 then word (pc + 0x495) else word (pc + 0x4a9)) /\
                 read RSP s = word_sub (stackpointer:int64) (word 72) /\
                 (~(wrc = word 1) ==> read RAX s = wrc) /\
                 read RBX s = vm /\ read RBP s = ext /\
                 read R12 s = word idx /\ read R13 s = ntrail /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pg' /\
                 read (memory :> bytes64 ext) s = fn_deref /\
                 ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                 ext_pairs_mem pairs mask pk' pgn' s /\
                 ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                 ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws' nwt' wh' weh' wsd' wsn' wtk' wto' s /\
                 P_deref s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stackpointer (word 184), 120);
                        memory :> bytes (word_add vm (word 172), 4);
                        memory :> bytes (work, 4 * val capwork);
                        memory :> bytes (pairs, 16 * (val mask + 1));
                        memory :> bytes (word_add ext (word 128), 8);
                        memory :> bytes (word_add ext (word 144), 8);
                        memory :> bytes (watched, 4 * capbind);
                        memory :> bytes (watched_env, 4 * capenv);
                        memory :> bytes (ws, 8 * val capws);
                        memory :> bytes (wtrail, 8 * val capwtrail)] ,,
             MAYCHANGE [events])`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[sep_ext_watch_halts];
    REPEAT GEN_TAC THEN REWRITE_TAC[sep_ext_watch_halts; sep_ext_watch_spec; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    ASM_CASES_TAC `wi:int32 = word 0xffffffff` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
      ABBREV_TAC `pc_se = pc + 0x3a7` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x06f)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 111 = pc + 1046`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s2 = read memory s0`
        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 238 = pc + 1173`] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
            if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
              MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
              SAFE_MONOTONE_MAYCHANGE_TAC
            else fail()) THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
      (* wi != -1: load didx = ws[wi].diseq, wi' = ws[wi].next, check ds[didx].live *)
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ABBREV_TAC `didx:int32 = ws_diseq (wi:int32)` THEN
      ABBREV_TAC `wi':int32 = ws_next (wi:int32)` THEN
      SUBGOAL_THEN `val (didx:int32) < val (nds:int64) /\ val ((ds_l:int32->int32) didx) < nnodes /\ val ((ds_r:int32->int32) didx) < nnodes`
        STRIP_ASSUME_TAC THENL
      [SUBGOAL_THEN `val (didx:int32) < val (nds:int64)` ASSUME_TAC THENL
       [EXPAND_TAC "didx" THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
       ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `(ds_live:int32->int32) (didx:int32) = word 0` THENL [
        (* Dead diseq: loop back to pc + 0x416 with wi' -> IH *)
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x416`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 72) /\
              read RBX s = vm /\ read RBP s = ext /\
              read R12 s = word idx /\ read R13 s = ntrail /\
              read R14 s = word_zx (wi':int32) /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
              read (memory :> bytes64 ext) s = fn_deref /\
              ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
              ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
              ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
              ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                            nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
              P_deref s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_watch_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_watch_mem] th in
              STRIP_ASSUME_TAC d THEN
              STRIP_ASSUME_TAC (MP (SPEC `wi:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d)))))))))))) (ASSUME `val (wi:int32) < val (nws:int64)`))
            else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_ds_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC d THEN
              STRIP_ASSUME_TAC (MP (SPEC `didx:int32` (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (didx:int32) < val (nds:int64)`))
            else fail()) THEN
          ABBREV_TAC `pc_se = pc + 0x3a7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x06f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 111 = pc + 1046`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          SUBGOAL_THEN `val (word_zx (wi:int32):int64) = val wi /\
                        word_add (word_add (ws:int64) (word (8 * val wi))) (word 4) = word_add ws (word (8 * val wi + 4)) /\
                        word_add (ws:int64) (word (8 * val (word_zx (wi:int32):int64))) = word_add ws (word (8 * val wi)) /\
                        word_add (word_add (ws:int64) (word (8 * val (word_zx wi:int64)))) (word 4) = word_add ws (word (8 * val wi + 4))`
            STRIP_ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD_ZX_32_64; WORD_ADD_4_MUL_8]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (3--9) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_DS_ADDR_NORM]) THEN
          SUBGOAL_THEN `word_add (word_add (ds:int64) (word (16 * val (didx:int32)))) (word 4) = word_add ds (word (16 * val didx + 4)) /\
                        word_add (word_add (ds:int64) (word (16 * val (didx:int32)))) (word 8) = word_add ds (word (16 * val didx + 8))`
            (fun th -> ASSUME_TAC th THEN RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
          [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (10--11) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `read memory s11 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_se" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                  SAFE_MONOTONE_MAYCHANGE_TAC
                else fail()) THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
          SIMP_HALTS_ASSUM_TAC "sep_ext_watch_halts" THEN
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
             `trail:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
             `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `ntrail:int64`;
             `nds:int64`; `capds:int64`; `nlive:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
             `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
             `trail_slot:num->int32`; `trail_old:num->int32`; `fr_steps:int32->num`;
             `idx:num`; `wi':int32`; `pairgen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
             `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
             `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
             `stackpointer:int64`]) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC
        ];
        (* Live diseq: call tcalc_x86_find_residual -> check rc -> watch_push_pair if rc == 2 *)
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `fr = find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capwork mask pairgen (fr_steps (didx:int32)) (ds_l didx) (ds_r didx) pkey_fn pgen_fn` THEN
        ABBREV_TUPLE_TAC "fr" ["rc"; "pg1"; "v1"; "v2"; "pk1"; "pgn1"] THEN
        SIMP_HALTS_ASSUM_TAC "sep_ext_watch_halts" THEN
        ENSURES_SEQUENCE_TAC `pc + 0x456`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub (stackpointer:int64) (word 72) /\
              read RAX s = rc /\
              read RBX s = vm /\ read RBP s = ext /\
              read R12 s = word idx /\ read R13 s = ntrail /\
              read R14 s = word_zx (wi':int32) /\ read R15 s = word_zx (didx:int32) /\
              read (memory :> bytes32 (word_sub (stackpointer:int64) (word 72))) s = v1 /\
              read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
              read (memory :> bytes64 ext) s = fn_deref /\
              ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              ext_pairs_mem pairs mask pk1 pgn1 s /\
              ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
              ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
              ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                            nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
              P_deref s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x087`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 80) /\
                read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = word (pc + 0x456) /\
                read RDI s = vm /\ read RSI s = ext /\
                read EDX s = ds_l didx /\ read ECX s = ds_r didx /\
                read R8 s = word_sub (stackpointer:int64) (word 72) /\
                read R9 s = word_sub (stackpointer:int64) (word 68) /\
                read RBX s = vm /\ read RBP s = ext /\
                read R12 s = word idx /\ read R13 s = ntrail /\
                read R14 s = word_zx (wi':int32) /\ read R15 s = word_zx (didx:int32) /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                read (memory :> bytes64 ext) s = fn_deref /\
                ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                P_deref s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
            UNPACK_SEP_EXT_NONOVERLAP_TAC THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `ext_watch_mem`)) (concl th) then
                let d = REWRITE_RULE[ext_watch_mem] th in
                STRIP_ASSUME_TAC d THEN
                STRIP_ASSUME_TAC (MP (SPEC `wi:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d)))))))))))) (ASSUME `val (wi:int32) < val (nws:int64)`))
              else fail()) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `ext_ds_mem`)) (concl th) then
                let d = REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] th in
                STRIP_ASSUME_TAC d THEN
                STRIP_ASSUME_TAC (MP (SPEC `didx:int32` (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (didx:int32) < val (nds:int64)`))
              else fail()) THEN
            ABBREV_TAC `pc_se = pc + 0x3a7` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x06f)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 111 = pc + 1046`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            SUBGOAL_THEN `val (word_zx (wi:int32):int64) = val wi /\
                          word_add (word_add (ws:int64) (word (8 * val wi))) (word 4) = word_add ws (word (8 * val wi + 4)) /\
                          word_add (ws:int64) (word (8 * val (word_zx (wi:int32):int64))) = word_add ws (word (8 * val wi)) /\
                          word_add (word_add (ws:int64) (word (8 * val (word_zx wi:int64)))) (word 4) = word_add ws (word (8 * val wi + 4))`
              STRIP_ASSUME_TAC THENL [REWRITE_TAC[VAL_WORD_ZX_32_64; WORD_ADD_4_MUL_8]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (3--9) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EXT_DS_ADDR_NORM]) THEN
            SUBGOAL_THEN `word_add (word_add (ds:int64) (word (16 * val (didx:int32)))) (word 4) = word_add ds (word (16 * val didx + 4)) /\
                          word_add (word_add (ds:int64) (word (16 * val (didx:int32)))) (word 8) = word_add ds (word (16 * val didx + 8))`
              (fun th -> ASSUME_TAC th THEN RULE_ASSUM_TAC (REWRITE_RULE[th])) THENL
            [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (10--11) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (12--18) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            TRY_CONJS_TAC [
              PRESERVE_EXT_BYTES_TAC;
              EXPAND_TAC "pc_se" THEN WORD_PC_TAC;
              EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 175 = pc + 1110`];
              PRESERVE_REG32_TAC EDX;
              PRESERVE_REG32_TAC ECX;
              ALL_TAC
            ] THEN
            REPEAT CONJ_TAC THEN
            TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (STACK_MAYCHANGE_TAC `184` THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun pth ->
                  if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) &&
                     not (can (find_term ((=) `ensures`)) (concl pth)) then
                    MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                    STACK_MAYCHANGE_TAC `216`
                  else fail()) THEN NO_TAC) THEN
            TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                 TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                 RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                   check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                 ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                 X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                 SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                 CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
            TRY (REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                 TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                 RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                   check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
                 ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[ext_trail_ro_mem] THEN REPEAT CONJ_TAC THEN
                 TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC) THEN
                 RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                 FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_trail_ro_mem] o
                   check (fun th -> can (find_term ((=) `ext_trail_ro_mem`)) (concl th))) THEN
                 ASM_SIMP_TAC[] THEN NO_TAC) THEN
            REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
            TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN TRY CONJ_TAC THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
              check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
            ASM_SIMP_TAC[];
            (* Call TCALC_X86_FIND_RESIDUAL_CORRECT *)
            UNPACK_SEP_EXT_NONOVERLAP_TAC THEN
            MP_TAC (SPECL
              [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
               `word_sub (stackpointer:int64) (word 72)`; `word_sub (stackpointer:int64) (word 68)`;
               `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`;
               `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
               `pairgen:int32`; `(fr_steps:int32->num) didx`; `(ds_l:int32->int32) (didx:int32)`; `(ds_r:int32->int32) (didx:int32)`;
               `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
               `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x456):int64`;
               `vm:int64`; `ext:int64`; `word idx:int64`; `ntrail:int64`;
               `word_zx (wi':int32):int64`; `word_zx (didx:int32):int64`]
              TCALC_X86_FIND_RESIDUAL_CORRECT) THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN REPEAT STRIP_TAC THEN
                   FIRST_ASSUM (fun pth ->
                     if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                       MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                       FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `fr_write_frame`)) (concl th))) THEN
                       REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN DISCH_TAC THEN
                       STACK_MAYCHANGE_TAC `216`
                     else fail()) THEN NO_TAC) THEN
              REWRITE_TAC[find_residual_nonoverlap; LET_DEF; LET_END_DEF] THEN
              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `216`) THEN
              REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN NORM_STACK_ASSUMS_TAC THEN
              REWRITE_TAC (stack_frame_rews `184`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE[fr_write_frame; SOME_FLAGS]) THEN
              NORM_STACK_ASSUMS_TAC THEN
              MAP_EVERY EXPAND_TAC ["rc"; "pg1"; "v1"; "v2"; "pk1"; "pgn1"; "fr"] THEN
              ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (fun pth ->
                    if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                      STACK_MAYCHANGE_TAC `216`
                    else fail()) THEN NO_TAC) THEN
              TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                   TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                   RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                     check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                   ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                   TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                   RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                     check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
                   ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[ext_trail_ro_mem] THEN REPEAT CONJ_TAC THEN
                   TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC) THEN
                   RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_trail_ro_mem] o
                     check (fun th -> can (find_term ((=) `ext_trail_ro_mem`)) (concl th))) THEN
                   ASM_SIMP_TAC[] THEN NO_TAC) THEN
              REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
              TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN TRY CONJ_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
              FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
                check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
              ASM_SIMP_TAC[]
            ]
          ];
          (* Branch on rc after find_residual (+0x0af) *)
          ASM_CASES_TAC `ival (rc:int64) < &0 \/ rc = word 0` THENL [
            SUBGOAL_THEN `~(rc:int64 = word 1)` ASSUME_TAC THENL
            [DISCH_THEN SUBST_ALL_TAC THEN
             UNDISCH_TAC `ival (word 1:int64) < &0 \/ (word 1:int64) = word 0` THEN
             REWRITE_TAC[ival; GSYM VAL_EQ; VAL_WORD_1; VAL_WORD_0; DIMINDEX_64] THEN
             CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
            ASM_REWRITE_TAC[FST; SND] THEN
            ASM_CASES_TAC `ival (rc:int64) < &0` THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
              ABBREV_TAC `pc_se = pc + 0x3a7` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0af)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 175 = pc + 1110`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `read memory s2 = read memory s0`
                (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 258 = pc + 1193`] THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (fun pth ->
                    if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                      SAFE_MONOTONE_MAYCHANGE_TAC
                    else fail()) THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
              SUBGOAL_THEN `rc:int64 = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
              ABBREV_TAC `pc_se = pc + 0x3a7` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0af)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 175 = pc + 1110`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC [3] THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `read memory s3 = read memory s0`
                (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 258 = pc + 1193`] THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (fun pth ->
                    if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                      SAFE_MONOTONE_MAYCHANGE_TAC
                    else fail()) THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]
            ];
            SUBGOAL_THEN `~(ival (rc:int64) < &0) /\ ~(rc = word 0)` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `word_zx (rc:int64):int32 = word 2` THENL [
              (* rc == 2: step to pc + 0x462 -> TCALC_X86_SEP_WATCH_PAIR -> exit or IH *)
              ASM_REWRITE_TAC[] THEN
              ABBREV_TAC `wp = watch_push_pair_spec capws capwtrail nws nwtrail
                                 watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old v1 v2 didx` THEN
              ABBREV_TUPLE_TAC "wp" ["wrc"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"] THEN
              SUBGOAL_THEN `ext_var_key_wf capbind capenv v1 /\ ext_var_key_wf capbind capenv v2` STRIP_ASSUME_TAC THENL
              [MAP_EVERY EXPAND_TAC ["v1"; "v2"; "fr"] THEN
               REWRITE_TAC[find_residual_spec; LET_DEF; LET_END_DEF] THEN
               COND_CASES_TAC THENL [REWRITE_TAC[FST; SND; ext_var_key_wf]; ALL_TAC] THEN
               COND_CASES_TAC THENL [REWRITE_TAC[FST; SND; ext_var_key_wf]; ALL_TAC] THEN
               REWRITE_TAC[FST; SND] THEN
               MP_TAC (SPECL
                 [`(fr_steps:int32->num) didx`; `deref_f:int32->int32`;
                  `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                  `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                  `nnodes:num`; `nargv:num`; `capbind:num`; `capenv:num`;
                  `capwork:int64`; `mask:int64`; `word_add (pairgen:int32) (word 1)`;
                  `[((ds_l:int32->int32) (didx:int32), (ds_r:int32->int32) didx)]`; `F`; `word 0xffffffff:int32`; `word 0xffffffff:int32`;
                  `pkey_fn:int64->int64`; `pgen_fn:int64->int32`] FIND_RESIDUAL_LOOP_KEYS_WF) THEN
               ASM_REWRITE_TAC[ALL; FST; SND; ext_var_key_wf; LET_DEF; LET_END_DEF]; ALL_TAC] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x462`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub (stackpointer:int64) (word 72) /\
                    read RBX s = vm /\ read RBP s = ext /\
                    read R12 s = word idx /\ read R13 s = ntrail /\
                    read R14 s = word_zx (wi':int32) /\ read R15 s = word_zx (didx:int32) /\
                    read (memory :> bytes32 (word_sub (stackpointer:int64) (word 72))) s = v1 /\
                    read (memory :> bytes32 (word_sub (stackpointer:int64) (word 68))) s = v2 /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                    read (memory :> bytes64 ext) s = fn_deref /\
                    ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    ext_pairs_mem pairs mask pk1 pgn1 s /\
                    ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                    ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                    ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                                  nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                    P_deref s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
                ABBREV_TAC `pc_se = pc + 0x3a7` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0af)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 175 = pc + 1110`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC [3] THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (4--5) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s5 = read memory s0`
                  (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 187 = pc + 1122`] THEN NO_TAC) THEN
                TRY (FIRST_ASSUM (fun pth ->
                      if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                        MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                        SAFE_MONOTONE_MAYCHANGE_TAC
                      else fail()) THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
                (* Invoke TCALC_X86_SEP_WATCH_PAIR *)
                ASM_CASES_TAC `ival (wrc:int64) < &0` THENL [
                  SUBGOAL_THEN `~(wrc:int64 = word 1)` ASSUME_TAC THENL
                  [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ival (word 1:int64) < &0` THEN
                   REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC; ALL_TAC] THEN
                  ASM_REWRITE_TAC[FST; SND] THEN
                  UNPACK_SEP_EXT_NONOVERLAP_TAC THEN
                  MP_TAC (SPECL [`pc:num`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                                 `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                                 `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                                 `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                                 `v1:int32`; `v2:int32`; `didx:int32`; `stackpointer:int64`] TCALC_X86_SEP_WATCH_PAIR) THEN
                  ANTS_TAC THENL [
                    ASM_REWRITE_TAC[] THEN REWRITE_TAC (stack_frame_rews `216`) THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                  ] THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                    REWRITE_TAC (stack_frame_rews `184`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
                    MAP_EVERY UNABBREV_TAC ["wrc"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp"] THEN
                    ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (FIRST_ASSUM (fun pth ->
                          if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                            MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                            STACK_MAYCHANGE_TAC `216`
                          else fail()) THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                         TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                         FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                           check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                         ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                         X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                         SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                         CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                    TRY (REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                         TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                         FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                           check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
                         ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    REWRITE_TAC[ext_trail_ro_mem] THEN REPEAT CONJ_TAC THEN
                    TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                    FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_trail_ro_mem] o
                      check (fun th -> can (find_term ((=) `ext_trail_ro_mem`)) (concl th))) THEN
                    ASM_SIMP_TAC[]
                  ];
                  (* Watch push succeeded -> lands at pc + 0x416 -> apply IH *)
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x416`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub (stackpointer:int64) (word 72) /\
                        read RBX s = vm /\ read RBP s = ext /\
                        read R12 s = word idx /\ read R13 s = ntrail /\
                        read R14 s = word_zx (wi':int32) /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                        read (memory :> bytes64 ext) s = fn_deref /\
                        ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        ext_pairs_mem pairs mask pk1 pgn1 s /\
                        ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                        ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                        ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                                      nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s /\
                        P_deref s` THEN
                  CONJ_TAC THENL [
                    UNPACK_SEP_EXT_NONOVERLAP_TAC THEN
                    MP_TAC (SPECL [`pc:num`; `ext:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                                   `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                                   `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                                   `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                                   `v1:int32`; `v2:int32`; `didx:int32`; `stackpointer:int64`] TCALC_X86_SEP_WATCH_PAIR) THEN
                    ANTS_TAC THENL [
                      ASM_REWRITE_TAC[] THEN REWRITE_TAC (stack_frame_rews `216`) THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                    ] THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      REWRITE_TAC (stack_frame_rews `184`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
                      MAP_EVERY UNABBREV_TAC ["wrc"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wp"] THEN
                      ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (FIRST_ASSUM (fun pth ->
                            if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                              MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                              STACK_MAYCHANGE_TAC `216`
                            else fail()) THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                           TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                             check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                           ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                           X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                           SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                           CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                      TRY (REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                           TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
                             check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
                           ASM_SIMP_TAC[] THEN NO_TAC) THEN
                      REWRITE_TAC[ext_trail_ro_mem] THEN REPEAT CONJ_TAC THEN
                      TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC) THEN
                      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_trail_ro_mem] o
                        check (fun th -> can (find_term ((=) `ext_trail_ro_mem`)) (concl th))) THEN
                      ASM_SIMP_TAC[]
                    ];
                    (* Check WF preserved by watch_push_pair_spec + apply IH *)
                    SUBGOAL_THEN
                      `val (nws1:int64) <= val (capws:int64) /\
                       val (nwt1:int64) <= val (capwtrail:int64) /\
                       ext_watch_heads_wf capbind capenv nws1 wh1 weh1 /\
                       (!w:int32. val w < val nws1 ==> val ((wsd1:int32->int32) w) < val (nds:int64))`
                      STRIP_ASSUME_TAC THENL
                    [MP_TAC (SPECL [`capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                                    `nws:int64`; `nwtrail:int64`; `nds:int64`;
                                    `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                                    `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                                    `wt_key:num->int32`; `wt_old:num->int32`;
                                    `v1:int32`; `v2:int32`; `didx:int32`]
                                   WATCH_PUSH_PAIR_PRESERVES_WF_DISEQ) THEN
                     ANTS_TAC THENL
                     [ASM_REWRITE_TAC[];
                      MAP_EVERY EXPAND_TAC ["nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wp"] THEN
                      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
                      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN NO_TAC]; ALL_TAC] THEN
                    SIMP_HALTS_ASSUM_TAC "sep_ext_watch_halts" THEN
                    FIRST_X_ASSUM (MP_TAC o SPECL
                      [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
                       `trail:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                       `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `ntrail:int64`;
                       `nds:int64`; `capds:int64`; `nlive:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                       `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                       `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                       `trail_slot:num->int32`; `trail_old:num->int32`; `fr_steps:int32->num`;
                       `idx:num`; `wi':int32`; `pg1:int32`; `pk1:int64->int64`; `pgn1:int64->int32`;
                       `nws1:int64`; `nwt1:int64`; `wh1:int32->int32`; `weh1:int32->int32`;
                       `wsd1:int32->int32`; `wsn1:int32->int32`; `wtk1:num->int32`; `wto1:num->int32`;
                       `stackpointer:int64`]) THEN
                    ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC
                  ]
                ]
              ];
              (* rc != 2 (definitely separated, rc == 1): loop back to pc + 0x416 -> IH *)
              ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x416`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub (stackpointer:int64) (word 72) /\
                    read RBX s = vm /\ read RBP s = ext /\
                    read R12 s = word idx /\ read R13 s = ntrail /\
                    read R14 s = word_zx (wi':int32) /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                    read (memory :> bytes64 ext) s = fn_deref /\
                    ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    ext_pairs_mem pairs mask pk1 pgn1 s /\
                    ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                    ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                    ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                                  nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                    P_deref s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
                ABBREV_TAC `pc_se = pc + 0x3a7` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0af)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 175 = pc + 1110`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC [3] THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (4--5) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s5 = read memory s0`
                  (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_se" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (FIRST_ASSUM (fun pth ->
                      if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                        MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                        SAFE_MONOTONE_MAYCHANGE_TAC
                      else fail()) THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
                SIMP_HALTS_ASSUM_TAC "sep_ext_watch_halts" THEN
                FIRST_X_ASSUM (MP_TAC o SPECL
                  [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
                   `trail:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                   `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `ntrail:int64`;
                   `nds:int64`; `capds:int64`; `nlive:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                   `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                   `trail_slot:num->int32`; `trail_old:num->int32`; `fr_steps:int32->num`;
                   `idx:num`; `wi':int32`; `pg1:int32`; `pk1:int64->int64`; `pgn1:int64->int32`;
                   `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                   `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                   `stackpointer:int64`]) THEN
                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

(* Outer trail loop theorem for tcalc_x86_separated_ext: +0x032 (pc + 0x3d9) -> ret. *)
let TCALC_X86_SEP_EXT_TRAIL_LOOP = prove
 (`!rem_n pc vm ext nodes argv work pairs trail ds ws watched watched_env wtrail
    nnodes nargv capwork mask ntrail nds capds nlive capbind capenv capws capwtrail
    fn_deref deref_f P_deref
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
    idx pairgen pkey_fn pgen_fn
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      idx + rem_n = val ntrail /\
      sep_ext_trail_halts rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
        idx pairgen pkey_fn pgen_fn
        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old /\
      ext_deref_contract fn_deref vm nnodes deref_f P_deref /\
      (!s s'. sep_ext_write_frame stackpointer vm ext work pairs ws watched watched_env wtrail
                                  capwork mask capbind capenv capws capwtrail s s'
              ==> P_deref s ==> P_deref s') /\
      (!t:int32. val t < nnodes ==> val (deref_f t) < nnodes) /\
      (!u:int32. val u < nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
      (!j:int32. val j < nargv ==> val (argv_fn j) < nnodes) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 3
                 ==> val (word_zx (val_fn u):int32) < capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 4
                 ==> val (word_zx (val_fn u):int32) < capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!d:int32. val d < val nds ==> val (ds_l d) < nnodes /\ val (ds_r d) < nnodes) /\
      (!w:int32. val w < val nws ==> val (ws_diseq w) < val (nds:int64)) /\
      (!j:num. j < val ntrail /\ trail_old j = word 0
               ==> (~bit 31 (trail_slot j) ==> val (trail_slot j) < capbind) /\
                   (bit 31 (trail_slot j) ==> val (word_and (trail_slot j) (word 0x7fffffff)) < capenv)) /\
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd /\
      val capwork < 2 EXP 62 /\ 4 * val capwork <= 2 EXP 64 /\
      16 * (val mask + 1) <= 2 EXP 64 /\ 16 * val nds <= 2 EXP 64 /\
      8 * val ntrail <= 2 EXP 64 /\ val ntrail < 2 EXP 63 /\
      4 * capbind <= 2 EXP 64 /\ 4 * capenv <= 2 EXP 64 /\
      8 * val capws <= 2 EXP 64 /\ 8 * val capwtrail <= 2 EXP 64 /\
      nnodes < 2 EXP 32 /\ nargv < 2 EXP 32 /\ 40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\
      sep_ext_nonoverlap pc vm ext nodes argv work pairs trail ds ws watched watched_env wtrail
                         nnodes nargv capwork mask ntrail nds capbind capenv capws capwtrail stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x3d9) /\
                 read RSP s = word_sub (stackpointer:int64) (word 72) /\
                 read RBX s = vm /\ read RBP s = ext /\
                 read R12 s = word idx /\ read R13 s = ntrail /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                 read (memory :> bytes64 ext) s = fn_deref /\
                 ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                 ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                 ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                 ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                 P_deref s)
            (\s. let res = sep_ext_trail_spec rem_n deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
                             ntrail idx pairgen pkey_fn pgen_fn
                             nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old in
                 let rc = FST res in
                 let sep' = FST (SND res) in
                 let pg' = FST (SND (SND res)) in
                 let pk' = FST (SND (SND (SND res))) in
                 let pgn' = FST (SND (SND (SND (SND res)))) in
                 let nws' = FST (SND (SND (SND (SND (SND res))))) in
                 let nwt' = FST (SND (SND (SND (SND (SND (SND res)))))) in
                 let wh' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
                 let weh' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
                 let wsd' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
                 let wsn' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
                 let wtk' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                 let wto' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = rc /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (rc = word 1 ==> read (memory :> bytes32 (word_add vm (word 220))) s = sep') /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pg' /\
                 ext_pairs_mem pairs mask pk' pgn' s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws' nwt' wh' weh' wsd' wsn' wtk' wto' s)
            (sep_ext_write_frame stackpointer vm ext work pairs ws watched watched_env wtrail
                                 capwork mask capbind capenv capws capwtrail)`,
  let SE_EPILOGUE_DISCHARGE_TAC =
    MP_TAC (SPECL [`pc + 0x3a7`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                  TCALC_X86_SEP_EXT_EPILOGUE) THEN
    DISCH_THEN (fun th ->
      W (fun (_, w) ->
        let pre = lhand (rator w) in
        let rv = find_term (fun t -> is_eq t && lhs t = `read RAX s`) pre in
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (SPEC (rhs rv) th)))) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `(pc + 935) + 258 = pc + 1193`] THEN
      MATCH_MP_TAC BYTES_LOADED_EXT_SEPARATED THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `read memory s1 = read memory s0`
        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (ASM_SIMP_TAC[READ_COMPONENT_COMPOSE] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]
    ] in
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[sep_ext_trail_spec; sep_ext_trail_halts; sep_ext_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    (* rem = 0: write vm->sep_mark = r13d, return 1 *)
    REWRITE_TAC[ADD_CLAUSES; FST; SND] THEN STRIP_TAC THEN
    ENSURES_SEQUENCE_TAC `pc + 0x4a9`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 72) /\
          read RAX s = word 1 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes32 (word_add vm (word 220))) s = word_zx (ntrail:int64) /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
          ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
          ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
      UNPACK_SEP_EXT_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_se = pc + 0x3a7` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x032)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 50 = pc + 985`]; ALL_TAC] THEN
      SUBGOAL_THEN `word idx:int64 = ntrail` SUBST_ALL_TAC THENL [ASM_REWRITE_TAC[WORD_VAL]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      TRY_CONJS_TAC [
        PRESERVE_EXT_BYTES_TAC;
        EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 258 = pc + 1193`];
        ALL_TAC
      ] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (STACK_MAYCHANGE_TAC `216` THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
           SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
      TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN TRY CONJ_TAC THEN
      PRESERVE_READ_BY_MAYCHANGE_TAC THEN
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
        check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      SE_EPILOGUE_DISCHARGE_TAC
    ];
    (* rem = SUC rem': idx < val ntrail *)
    STRIP_TAC THEN
    SUBGOAL_THEN `idx < val (ntrail:int64) /\ val (word idx:int64) = idx` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [SAFE_ARITH_TAC; REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
    ASM_CASES_TAC `(trail_old:num->int32) (idx:num) = (word 0:int32)` THENL [
      (* Binding entry: load wi0 -> TCALC_X86_SEP_EXT_WATCH_LOOP -> epilogue or IH *)
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `key:int32 = trail_slot (idx:num)` THEN
      ABBREV_TAC `wi0:int32 = if bit 31 (key:int32) then watch_env_hd (word_and key (word 0x7fffffff)) else watch_hd key` THEN
      ABBREV_TAC `wr = sep_ext_watch_spec (wsteps_fn (idx:num)) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                         capwork mask capws capwtrail ds_l ds_r ds_live fr_steps
                         wi0 pairgen pkey_fn pgen_fn
                         nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old` THEN
      ABBREV_TUPLE_TAC "wr" ["wrc"; "pg1"; "pk1"; "pgn1"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"] THEN
      SIMP_HALTS_ASSUM_TAC "sep_ext_trail_halts" THEN
      (* Phase 1: step from +0x032 (pc+0x3d9) to +0x06f (pc+0x416) with R14 = word_zx wi0 *)
      ENSURES_SEQUENCE_TAC `pc + 0x416`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 72) /\
            read RBX s = vm /\ read RBP s = ext /\
            read R12 s = word idx /\ read R13 s = ntrail /\
            read R14 s = word_zx (wi0:int32) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
            read (memory :> bytes64 ext) s = fn_deref /\
            ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
            ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
            ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
            ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
            P_deref s` THEN
      CONJ_TAC THENL [
        ASM_CASES_TAC `bit 31 (key:int32)` THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_trail_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_trail_ro_mem] th in
              STRIP_ASSUME_TAC d THEN
              STRIP_ASSUME_TAC (MP (SPEC `idx:num` (CONJUNCT2 (CONJUNCT2 d))) (ASSUME `idx < val (ntrail:int64)`))
            else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_watch_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_watch_mem] th in
              STRIP_ASSUME_TAC d THEN
              SUBGOAL_THEN `val (word_and (key:int32) (word 0x7fffffff)) < capenv` ASSUME_TAC THENL
              [FIRST_X_ASSUM (fun t ->
                 if is_forall (concl t) &&
                    not (can (find_term (fun x -> is_const x && fst (dest_const x) = "ensures")) (concl t)) &&
                    can (find_term ((=) `capenv:num`)) (concl t) &&
                    can (find_term ((=) `trail_slot:num->int32`)) (concl t) then
                   MP_TAC (SPEC `idx:num` t) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
                 else fail()); ALL_TAC] THEN
              ASSUME_TAC (MP (SPEC `word_and (key:int32) (word 0x7fffffff)` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d)))))))))))
                             (ASSUME `val (word_and (key:int32) (word 0x7fffffff)) < capenv`))
            else fail()) THEN
          ABBREV_TAC `pc_se = pc + 0x3a7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x032)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 50 = pc + 985`]; ALL_TAC] THEN
          SUBGOAL_THEN `word_add (word_add (trail:int64) (word (8 * idx))) (word 4) = word_add trail (word (8 * idx + 4)) /\
                        read (memory :> bytes32 (word_add (trail:int64) (word (8 * val (word idx:int64))))) s0 = trail_slot idx /\
                        read (memory :> bytes32 (word_add (trail:int64) (word (8 * val (word idx:int64) + 4)))) s0 = trail_old idx /\
                        read (memory :> bytes32 (word_add (word_add (trail:int64) (word (8 * val (word idx:int64)))) (word 4))) s0 = trail_old idx /\
                        read (memory :> bytes32 (word_add (watched_env:int64) (word (4 * val (word_zx (word_and (key:int32) (word 0x7fffffff)):int64))))) s0 = watch_env_hd (word_and key (word 0x7fffffff))`
            STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[WORD_ADD_4_MUL_8; WORD_4_MUL_ZX32] THEN NO_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (6--8) THEN
          SUBGOAL_THEN `~(val (word_and (key:int32) (word 0x80000000)) = 0)` ASSUME_TAC THENL
          [MP_TAC (SPECL [`key:int32`; `31`] TESTL_BIT) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC [9] THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (10--11) THEN
          ENSURES_FINAL_STATE_TAC THEN
          UNABBREV_TAC "wi0" THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32] THEN
          SUBGOAL_THEN `read memory s11 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 111 = pc + 1046`] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                  SAFE_MONOTONE_MAYCHANGE_TAC
                else fail()) THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_trail_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_trail_ro_mem] th in
              STRIP_ASSUME_TAC d THEN
              STRIP_ASSUME_TAC (MP (SPEC `idx:num` (CONJUNCT2 (CONJUNCT2 d))) (ASSUME `idx < val (ntrail:int64)`))
            else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `ext_watch_mem`)) (concl th) then
              let d = REWRITE_RULE[ext_watch_mem] th in
              STRIP_ASSUME_TAC d THEN
              SUBGOAL_THEN `val (key:int32) < capbind` ASSUME_TAC THENL
              [FIRST_X_ASSUM (fun t ->
                 if is_forall (concl t) &&
                    not (can (find_term (fun x -> is_const x && fst (dest_const x) = "ensures")) (concl t)) &&
                    can (find_term ((=) `capbind:num`)) (concl t) &&
                    can (find_term ((=) `trail_slot:num->int32`)) (concl t) then
                   MP_TAC (SPEC `idx:num` t) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
                 else fail()); ALL_TAC] THEN
              ASSUME_TAC (MP (SPEC `key:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))))))))
                             (ASSUME `val (key:int32) < capbind`))
            else fail()) THEN
          ABBREV_TAC `pc_se = pc + 0x3a7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x032)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 50 = pc + 985`]; ALL_TAC] THEN
          SUBGOAL_THEN `word_add (word_add (trail:int64) (word (8 * idx))) (word 4) = word_add trail (word (8 * idx + 4)) /\
                        read (memory :> bytes32 (word_add (trail:int64) (word (8 * val (word idx:int64))))) s0 = trail_slot idx /\
                        read (memory :> bytes32 (word_add (trail:int64) (word (8 * val (word idx:int64) + 4)))) s0 = trail_old idx /\
                        read (memory :> bytes32 (word_add (word_add (trail:int64) (word (8 * val (word idx:int64)))) (word 4))) s0 = trail_old idx /\
                        read (memory :> bytes32 (word_add (watched:int64) (word (4 * val (word_zx (key:int32):int64))))) s0 = watch_hd key`
            STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[WORD_ADD_4_MUL_8; WORD_4_MUL_ZX32] THEN NO_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (6--8) THEN
          SUBGOAL_THEN `val (word_and (key:int32) (word 0x80000000)) = 0` ASSUME_TAC THENL
          [MP_TAC (SPECL [`key:int32`; `31`] TESTL_BIT) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (9--11) THEN
          ENSURES_FINAL_STATE_TAC THEN
          UNABBREV_TAC "wi0" THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32] THEN
          SUBGOAL_THEN `read memory s11 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 111 = pc + 1046`] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun pth ->
                if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                  SAFE_MONOTONE_MAYCHANGE_TAC
                else fail()) THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]
        ];
        (* Phase 2: invoke TCALC_X86_SEP_EXT_WATCH_LOOP -> epilogue if wrc != 1, else inc r12 + IH *)
        ASM_CASES_TAC `wrc:int64 = word 1` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x3d9`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 72) /\
                read RBX s = vm /\ read RBP s = ext /\
                read R12 s = word (SUC idx) /\ read R13 s = ntrail /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                read (memory :> bytes64 ext) s = fn_deref /\
                ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                ext_pairs_mem pairs mask pk1 pgn1 s /\
                ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s /\
                P_deref s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x495`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 72) /\
                  read RBX s = vm /\ read RBP s = ext /\
                  read R12 s = word idx /\ read R13 s = ntrail /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                  read (memory :> bytes64 ext) s = fn_deref /\
                  ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  ext_pairs_mem pairs mask pk1 pgn1 s /\
                  ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                  ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                  ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                                nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s /\
                  P_deref s` THEN
            CONJ_TAC THENL [
              MP_TAC (SPECL
                [`(wsteps_fn:num->num) idx`; `pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
                 `trail:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
                 `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `ntrail:int64`;
                 `nds:int64`; `capds:int64`; `nlive:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
                 `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                 `trail_slot:num->int32`; `trail_old:num->int32`; `fr_steps:int32->num`;
                 `idx:num`; `wi0:int32`; `pairgen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                 `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                 `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
                 `stackpointer:int64`] TCALC_X86_SEP_EXT_WATCH_LOOP) THEN
              ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                REWRITE_TAC (stack_frame_rews `216`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
                UNPACK_SEP_EXT_NONOVERLAP_TAC THEN
                MAP_EVERY UNABBREV_TAC ["wrc"; "pg1"; "pk1"; "pgn1"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wr"] THEN
                ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN
                REPEAT CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
              ];
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
              ABBREV_TAC `pc_se = pc + 0x3a7` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x0ee)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 238 = pc + 1173`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
              SUBGOAL_THEN `read memory s2 = read memory s0`
                (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_se" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (fun pth ->
                    if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                      SAFE_MONOTONE_MAYCHANGE_TAC
                    else fail()) THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]
            ];
            (* Watch loop preserves WF + ws_diseq bounds -> apply outer IH *)
            SUBGOAL_THEN
              `(val (nws1:int64) <= val (capws:int64) /\ val (nwt1:int64) <= val (capwtrail:int64) /\
                ext_watch_heads_wf capbind capenv nws1 wh1 weh1) /\
               (!w:int32. val w < val nws1 ==> val ((wsd1:int32->int32) w) < val (nds:int64))`
              STRIP_ASSUME_TAC THENL
            [MP_TAC (SPECL
               [`(wsteps_fn:num->num) idx`; `deref_f:int32->int32`;
                `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                `capbind:num`; `capenv:num`; `capwork:int64`; `mask:int64`; `capws:int64`; `capwtrail:int64`; `nds:int64`;
                `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`; `fr_steps:int32->num`;
                `wi0:int32`; `pairgen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`]
               SEP_EXT_WATCH_PRESERVES_DISEQ) THEN
             ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
             DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN NO_TAC; ALL_TAC] THEN
            SIMP_HALTS_ASSUM_TAC "sep_ext_trail_halts" THEN
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
               `trail:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
               `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `ntrail:int64`;
               `nds:int64`; `capds:int64`; `nlive:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
               `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
               `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
               `trail_slot:num->int32`; `trail_old:num->int32`; `fr_steps:int32->num`; `wsteps_fn:num->num`;
               `SUC idx`; `pg1:int32`; `pk1:int64->int64`; `pgn1:int64->int32`;
               `nws1:int64`; `nwt1:int64`; `wh1:int32->int32`; `weh1:int32->int32`;
               `wsd1:int32->int32`; `wsn1:int32->int32`; `wtk1:num->int32`; `wto1:num->int32`;
               `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
            ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
            ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
          ];
          (* wrc != 1: watch loop lands at pc + 0x4a9 -> epilogue *)
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x4a9`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 72) /\
                read RAX s = wrc /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                ext_pairs_mem pairs mask pk1 pgn1 s /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws1 nwt1 wh1 weh1 wsd1 wsn1 wtk1 wto1 s` THEN
          CONJ_TAC THENL [
            MP_TAC (SPECL
              [`(wsteps_fn:num->num) idx`; `pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
               `trail:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
               `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `ntrail:int64`;
               `nds:int64`; `capds:int64`; `nlive:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
               `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
               `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
               `trail_slot:num->int32`; `trail_old:num->int32`; `fr_steps:int32->num`;
               `idx:num`; `wi0:int32`; `pairgen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
               `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
               `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
               `stackpointer:int64`] TCALC_X86_SEP_EXT_WATCH_LOOP) THEN
            ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC (stack_frame_rews `216`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
              UNPACK_SEP_EXT_NONOVERLAP_TAC THEN
              MAP_EVERY UNABBREV_TAC ["wrc"; "pg1"; "pk1"; "pgn1"; "nws1"; "nwt1"; "wh1"; "weh1"; "wsd1"; "wsn1"; "wtk1"; "wto1"; "wr"] THEN
              ASM_SIMP_TAC[LET_DEF; LET_END_DEF] THEN
              REPEAT CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
            ];
            SE_EPILOGUE_DISCHARGE_TAC
          ]
        ]
      ];
      (* trail_old idx != 0 (path compression entry): skip to inc r12 -> IH *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x3d9`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 72) /\
            read RBX s = vm /\ read RBP s = ext /\
            read R12 s = word (SUC idx) /\ read R13 s = ntrail /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
            read (memory :> bytes64 ext) s = fn_deref /\
            ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
            ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
            ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
            ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
            P_deref s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ext_trail_ro_mem`)) (concl th) then
            let d = REWRITE_RULE[ext_trail_ro_mem] th in
            STRIP_ASSUME_TAC d THEN
            STRIP_ASSUME_TAC (MP (SPEC `idx:num` (CONJUNCT2 (CONJUNCT2 d))) (ASSUME `idx < val (ntrail:int64)`))
          else fail()) THEN
        ABBREV_TAC `pc_se = pc + 0x3a7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x032)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 50 = pc + 985`]; ALL_TAC] THEN
        SUBGOAL_THEN `word_add (word_add (trail:int64) (word (8 * idx))) (word 4) = word_add trail (word (8 * idx + 4)) /\
                      read (memory :> bytes32 (word_add (trail:int64) (word (8 * val (word idx:int64) + 4)))) s0 = trail_old idx /\
                      read (memory :> bytes32 (word_add (word_add (trail:int64) (word (8 * val (word idx:int64)))) (word 4))) s0 = trail_old idx`
          STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[WORD_ADD_4_MUL_8] THEN NO_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (3--5) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (6--7) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD1; GSYM WORD_ADD] THEN
        SUBGOAL_THEN `read memory s7 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_se" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
              if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                SAFE_MONOTONE_MAYCHANGE_TAC
              else fail()) THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
        SIMP_HALTS_ASSUM_TAC "sep_ext_trail_halts" THEN
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
           `trail:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
           `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `ntrail:int64`;
           `nds:int64`; `capds:int64`; `nlive:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
           `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
           `trail_slot:num->int32`; `trail_old:num->int32`; `fr_steps:int32->num`; `wsteps_fn:num->num`;
           `SUC idx`; `pairgen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
           `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
           `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
        ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
      ]
    ]
  ]);;

(* Top-level specification and theorem for tcalc_x86_separated_ext (Slice 5, off=0x3a7, 273B). *)
let separated_ext_spec = new_definition
 `separated_ext_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
                     ntrail rc0 sep1 pg1 pk1 pgn1
                     nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old =
    if ~(rc0 = word 2) then
      (rc0, sep1, pg1, pk1, pgn1,
       nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
    else
      sep_ext_trail_spec (val ntrail - val sep1) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
        ntrail (val sep1) pg1 pk1 pgn1
        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old`;;

let TCALC_X86_SEPARATED_EXT_CORRECT = prove
 (`!pc vm ext nodes argv work pairs trail ds ws watched watched_env wtrail
    nnodes nargv capwork mask ntrail nds capds nlive capbind capenv capws capwtrail
    fn_deref fn_sep deref_f P_deref P_sep
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
    rc0 sep1 pg1 pk1 pgn1
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      ext_separated_contract fn_sep vm work pairs capwork mask rc0 pg1 pk1 pgn1 sep1 P_sep /\
      ext_deref_contract fn_deref vm nnodes deref_f P_deref /\
      (!s s'. sep_ext_write_frame stackpointer vm ext work pairs ws watched watched_env wtrail
                                  capwork mask capbind capenv capws capwtrail s s'
              ==> P_deref s ==> P_deref s') /\
      (!s s'. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word 208), 208)] ,,
               MAYCHANGE [events]) s s'
              ==> P_sep s ==> P_sep s') /\
      (rc0 = word 2
       ==> val sep1 <= val ntrail /\
           sep_ext_trail_halts (val ntrail - val sep1) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
             capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
             (val sep1) pg1 pk1 pgn1
             nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old) /\
      (!t:int32. val t < nnodes ==> val (deref_f t) < nnodes) /\
      (!u:int32. val u < nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
      (!j:int32. val j < nargv ==> val (argv_fn j) < nnodes) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 3
                 ==> val (word_zx (val_fn u):int32) < capbind /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 4
                 ==> val (word_zx (val_fn u):int32) < capenv /\ ~bit 31 (word_zx (val_fn u):int32)) /\
      (!d:int32. val d < val nds ==> val (ds_l d) < nnodes /\ val (ds_r d) < nnodes) /\
      (!w:int32. val w < val nws ==> val (ws_diseq w) < val (nds:int64)) /\
      (!j:num. j < val ntrail /\ trail_old j = word 0
               ==> (~bit 31 (trail_slot j) ==> val (trail_slot j) < capbind) /\
                   (bit 31 (trail_slot j) ==> val (word_and (trail_slot j) (word 0x7fffffff)) < capenv)) /\
      val nws <= val capws /\ val nwtrail <= val capwtrail /\
      val capws < 2 EXP 32 /\ val capwtrail < 2 EXP 63 /\
      ext_watch_heads_wf capbind capenv nws watch_hd watch_env_hd /\
      val capwork < 2 EXP 62 /\ 4 * val capwork <= 2 EXP 64 /\
      16 * (val mask + 1) <= 2 EXP 64 /\ 16 * val nds <= 2 EXP 64 /\
      8 * val ntrail <= 2 EXP 64 /\ val ntrail < 2 EXP 63 /\
      4 * capbind <= 2 EXP 64 /\ 4 * capenv <= 2 EXP 64 /\
      8 * val capws <= 2 EXP 64 /\ 8 * val capwtrail <= 2 EXP 64 /\
      nnodes < 2 EXP 32 /\ nargv < 2 EXP 32 /\ 40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\
      sep_ext_nonoverlap pc vm ext nodes argv work pairs trail ds ws watched watched_env wtrail
                         nnodes nargv capwork mask ntrail nds capbind capenv capws capwtrail stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x3a7) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RDI s = vm /\ read RSI s = ext /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes64 ext) s = fn_deref /\
                 read (memory :> bytes64 (word_add ext (word 24))) s = fn_sep /\
                 ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                 ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
                 ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
                 P_deref s /\ P_sep s)
            (\s. let res = separated_ext_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capwork mask capws capwtrail ds_l ds_r ds_live trail_slot trail_old fr_steps wsteps_fn
                             ntrail rc0 sep1 pg1 pk1 pgn1
                             nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old in
                 let rc = FST res in
                 let sep' = FST (SND res) in
                 let pg' = FST (SND (SND res)) in
                 let pk' = FST (SND (SND (SND res))) in
                 let pgn' = FST (SND (SND (SND (SND res)))) in
                 let nws' = FST (SND (SND (SND (SND (SND res))))) in
                 let nwt' = FST (SND (SND (SND (SND (SND (SND res)))))) in
                 let wh' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
                 let weh' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
                 let wsd' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
                 let wsn' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
                 let wtk' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                 let wto' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = rc /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 (rc = word 1 ==> read (memory :> bytes32 (word_add vm (word 220))) s = sep') /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pg' /\
                 ext_pairs_mem pairs mask pk' pgn' s /\
                 ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                               nws' nwt' wh' weh' wsd' wsn' wtk' wto' s)
            (sep_ext_write_frame stackpointer vm ext work pairs ws watched watched_env wtrail
                                 capwork mask capbind capenv capws capwtrail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[separated_ext_spec; sep_ext_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  (* Phase 1: prologue + trampoline call to fn_sep -> arrive at pc + 0x3c4 (+0x01d) *)
  ENSURES_SEQUENCE_TAC `pc + 0x3c4`
   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
        read RSP s = word_sub (stackpointer:int64) (word 72) /\
        read RAX s = rc0 /\
        read RBX s = vm /\ read RBP s = ext /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
        read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
        read (memory :> bytes32 (word_add vm (word 220))) s = sep1 /\
        read (memory :> bytes64 ext) s = fn_deref /\
        ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
        ext_pairs_mem pairs mask pk1 pgn1 s /\
        ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
        ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
        ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
        P_deref s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc:num`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub (stackpointer:int64) (word 80) /\
          read (memory :> bytes64 (word_sub (stackpointer:int64) (word 80))) s = word (pc + 0x3c4) /\
          read R11 s = fn_sep /\ read RDI s = vm /\
          read RBX s = vm /\ read RBP s = ext /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes64 ext) s = fn_deref /\
          ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
          ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
          ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                        nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
          P_deref s /\ P_sep s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
      UNPACK_SEP_EXT_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_se = pc + 0x3a7` THEN
      X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--11) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY_CONJS_TAC [
        PRESERVE_EXT_BYTES_TAC;
        EXPAND_TAC "pc_se" THEN WORD_PC_TAC;
        EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 29 = pc + 964`];
        ALL_TAC
      ] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (STACK_MAYCHANGE_TAC `216` THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
            if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
              MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
              STACK_MAYCHANGE_TAC `216`
            else fail()) THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun pth ->
            if can (find_term ((=) `P_sep:x86state->bool`)) (concl pth) && is_forall (concl pth) then
              MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
              STACK_MAYCHANGE_TAC `208`
            else fail()) THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
           TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
             check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
           TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
             check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (REWRITE_TAC[ext_trail_ro_mem] THEN REPEAT CONJ_TAC THEN
           TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC) THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_trail_ro_mem] o
             check (fun th -> can (find_term ((=) `ext_trail_ro_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
      TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN TRY CONJ_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
        check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      (* Trampoline -> fn_sep *)
      UNPACK_SEP_EXT_NONOVERLAP_TAC THEN
      MP_TAC (SPECL [`pc:num`; `fn_sep:int64`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x3c4):int64`]
                    EXT_TRAMPOLINE_DISPATCH) THEN
      DISCH_THEN (fun dth ->
        FIRST_ASSUM (fun cth ->
          if can (find_term ((=) `ext_separated_contract`)) (concl cth) then
            let sc = SPECL [`word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x3c4):int64`]
                           (REWRITE_RULE[ext_separated_contract] cth) in
            MP_TAC (ISPECL
              [`\s. read RDI s = vm /\ P_sep s`;
               `\s. read RIP s = word (pc + 0x3c4) /\
                    read RSP s = word_sub (stackpointer:int64) (word 72) /\
                    read RAX s = rc0 /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sep1 /\
                    ext_pairs_mem pairs mask pk1 pgn1 s`;
               `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                 MAYCHANGE SOME_FLAGS ,,
                 MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 80)) (word 128), 128);
                            memory :> bytes (word_add vm (word 144), 8);
                            memory :> bytes (word_add vm (word 172), 4);
                            memory :> bytes (word_add vm (word 220), 4);
                            memory :> bytes (work, 4 * val (capwork:int64));
                            memory :> bytes (pairs, 16 * (val (mask:int64) + 1))] ,,
                 MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
            ANTS_TAC THENL [
              REPEAT CONJ_TAC THENL [
                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `216`) THEN NONOVERLAPPING_TAC;
                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `216`) THEN NONOVERLAPPING_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [
                  PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                  FIRST_ASSUM (fun pth ->
                    if can (find_term ((=) `P_sep:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                      NORM_STACK_ASSUMS_TAC THEN STACK_MAYCHANGE_TAC `208`
                    else fail())
                ];
                BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE sc))
              ];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ]
          else fail())) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `216`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
              if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                STACK_MAYCHANGE_TAC `216`
              else fail()) THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
             TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ext_ds_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
             TRY (X_GEN_TAC `d:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_ds_mem; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `ext_ds_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ext_trail_ro_mem] THEN REPEAT CONJ_TAC THEN
             TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC) THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_trail_ro_mem] o
               check (fun th -> can (find_term ((=) `ext_trail_ro_mem`)) (concl th))) THEN
             ASM_SIMP_TAC[] THEN NO_TAC) THEN
        REWRITE_TAC[ext_watch_mem] THEN REPEAT CONJ_TAC THEN
        TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC) THEN TRY (X_GEN_TAC `j:num` THEN DISCH_TAC) THEN TRY CONJ_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `216`)) THEN REWRITE_TAC (stack_frame_rews `216`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_watch_mem] o
          check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
        ASM_SIMP_TAC[]
      ]
    ];
    (* Phase 2: branch on rc0 = 2 *)
    ASM_CASES_TAC `rc0:int64 = word 2` THENL [
      FIRST_X_ASSUM (fun th ->
        if is_imp (concl th) && lhand (concl th) = `rc0:int64 = word 2` then
          STRIP_ASSUME_TAC (MP th (ASSUME `rc0:int64 = word 2`))
        else fail()) THEN
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x3d9`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 72) /\
            read RBX s = vm /\ read RBP s = ext /\
            read R12 s = word (val (sep1:int32)) /\ read R13 s = ntrail /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
            read (memory :> bytes64 ext) s = fn_deref /\
            ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            ext_pairs_mem pairs mask pk1 pgn1 s /\
            ext_ds_mem ext ds nds capds nlive ds_l ds_r ds_live s /\
            ext_trail_ro_mem vm trail ntrail trail_slot trail_old s /\
            ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s /\
            P_deref s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_trail_ro_mem] o
          check (fun th -> can (find_term ((=) `ext_trail_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_se = pc + 0x3a7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x01d)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 29 = pc + 964`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (3--4) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD] THEN
        SUBGOAL_THEN `read memory s4 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 50 = pc + 985`] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
              if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS] THEN
                SAFE_MONOTONE_MAYCHANGE_TAC
              else fail()) THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_DS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_TRAIL_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
        (* Invoke TCALC_X86_SEP_EXT_TRAIL_LOOP *)
        MP_TAC (SPECL
          [`val (ntrail:int64) - val (sep1:int32)`; `pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
           `trail:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `wtrail:int64`;
           `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`; `ntrail:int64`;
           `nds:int64`; `capds:int64`; `nlive:int64`; `capbind:num`; `capenv:num`; `capws:int64`; `capwtrail:int64`;
           `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
           `trail_slot:num->int32`; `trail_old:num->int32`; `fr_steps:int32->num`; `wsteps_fn:num->num`;
           `val (sep1:int32)`; `pg1:int32`; `pk1:int64->int64`; `pgn1:int64->int32`;
           `nws:int64`; `nwtrail:int64`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
           `ws_diseq:int32->int32`; `ws_next:int32->int32`; `wt_key:num->int32`; `wt_old:num->int32`;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
          TCALC_X86_SEP_EXT_TRAIL_LOOP) THEN
        ASM_REWRITE_TAC[sep_ext_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        ANTS_TAC THENL [SAFE_ARITH_TAC; IH_ENSURES_TAC]
      ];
      (* rc0 != 2: direct epilogue *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x4a9`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub (stackpointer:int64) (word 72) /\
            read RAX s = rc0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sep1 /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pg1 /\
            ext_pairs_mem pairs mask pk1 pgn1 s /\
            ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_SEPARATED) THEN
        ABBREV_TAC `pc_se = pc + 0x3a7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_se + 0x01d)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 29 = pc + 964`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXT_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s2 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_se" THEN REWRITE_TAC[ARITH_RULE `(pc + 935) + 258 = pc + 1193`] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[];
        MP_TAC (SPECL [`pc + 0x3a7`; `stackpointer:int64`; `returnaddress:int64`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`;
                       `rc0:int64`] TCALC_X86_SEP_EXT_EPILOGUE) THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
          ASM_REWRITE_TAC[ARITH_RULE `(pc + 935) + 258 = pc + 1193`] THEN
          MATCH_MP_TAC BYTES_LOADED_EXT_SEPARATED THEN ASM_REWRITE_TAC[];
          SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `read memory s1 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]
        ]
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_SEPARATED_EXT_CORRECT (off=0x3a7, 273B) + TCALC_X86_ACTIVATE_APART_CORRECT (off=0x4b8, 238B)\n%!";;
