(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_decide_step              *)
(* Target: build/tcalc_x86_core.o, section .text slice [0x1080 .. 0x1080+569)*)
(* Verifies the complete batched Phase-5 firing decision over real 64-byte   *)
(* tr_x86_step descriptors, 32-byte tr_x86_guard arrays, 40-byte DAG nodes,  *)
(* 40-byte slots, 16-byte buckets, watched dif/2 separation with incremental *)
(* sep_mark, both AskAfterTells (0) and AskBeforeTells (1), compositional    *)
(* CALLs to unify / separated / decide_guards / undo, exact transactional    *)
(* rollback on retry/host-fallback codes, and host-handoff soundness on -7.  *)
(* ========================================================================= *)

let tcalc_x86_decide_step_mc =
  assert_elf_slice "tcalc_x86_decide_step_mc" tcalc_x86_core_object 0x1080
[
  0x53;                                        (* 1080 (+  0x0): push   %rbx *)
  0x55;                                        (* 1081 (+  0x1): push   %rbp *)
  0x41; 0x54;                                        (* 1082 (+  0x2): push   %r12 *)
  0x41; 0x55;                                        (* 1084 (+  0x4): push   %r13 *)
  0x41; 0x56;                                        (* 1086 (+  0x6): push   %r14 *)
  0x41; 0x57;                                        (* 1088 (+  0x8): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                                        (* 108a (+  0xa): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                                        (* 108e (+  0xe): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                                        (* 1091 (+ 0x11): mov    %rsi,%rbp *)
  0x49; 0x89; 0xd4;                                        (* 1094 (+ 0x14): mov    %rdx,%r12 *)
  0x4c; 0x8b; 0x6b; 0x70;                                        (* 1097 (+ 0x17): mov    0x70(%rbx),%r13 *)
  0x4c; 0x8b; 0xb3; 0x90; 0x00; 0x00; 0x00;                                        (* 109b (+ 0x1b): mov    0x90(%rbx),%r14 *)
  0x4c; 0x8b; 0xbb; 0x88; 0x00; 0x00; 0x00;                                        (* 10a2 (+ 0x22): mov    0x88(%rbx),%r15 *)
  0x48; 0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00;                                        (* 10a9 (+ 0x29): movq   $0x0,(%rsp) *)
  0x48; 0x8b; 0x45; 0x20;                                        (* 10b1 (+ 0x31): mov    0x20(%rbp),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x08;                                        (* 10b5 (+ 0x35): mov    %rax,0x8(%rsp) *)
  0x48; 0x8b; 0x0c; 0x24;                                        (* 10ba (+ 0x3a): mov    (%rsp),%rcx *)
  0x48; 0x3b; 0x4c; 0x24; 0x08;                                        (* 10be (+ 0x3e): cmp    0x8(%rsp),%rcx *)
  0x73; 0x26;                                        (* 10c3 (+ 0x43): jae    10eb <tcalc_x86_decide_step+0x6b> *)
  0x48; 0x8b; 0x45; 0x00;                                        (* 10c5 (+ 0x45): mov    0x0(%rbp),%rax *)
  0x8b; 0x34; 0x88;                                        (* 10c9 (+ 0x49): mov    (%rax,%rcx,4),%esi *)
  0x48; 0x8b; 0x45; 0x08;                                        (* 10cc (+ 0x4c): mov    0x8(%rbp),%rax *)
  0x8b; 0x14; 0x88;                                        (* 10d0 (+ 0x50): mov    (%rax,%rcx,4),%edx *)
  0x48; 0x89; 0xdf;                                        (* 10d3 (+ 0x53): mov    %rbx,%rdi *)
  0xe8; 0x16; 0xf5; 0xff; 0xff;                                        (* 10d6 (+ 0x56): call   5f1 <tcalc_x86_unify> *)
  0x48; 0x83; 0xf8; 0x01;                                        (* 10db (+ 0x5b): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x53; 0x01; 0x00; 0x00;                                        (* 10df (+ 0x5f): jne    1238 <tcalc_x86_decide_step+0x1b8> *)
  0x48; 0xff; 0x04; 0x24;                                        (* 10e5 (+ 0x65): incq   (%rsp) *)
  0xeb; 0xcf;                                        (* 10e9 (+ 0x69): jmp    10ba <tcalc_x86_decide_step+0x3a> *)
  0x83; 0x7d; 0x38; 0x00;                                        (* 10eb (+ 0x6b): cmpl   $0x0,0x38(%rbp) *)
  0x0f; 0x85; 0x98; 0x00; 0x00; 0x00;                                        (* 10ef (+ 0x6f): jne    118d <tcalc_x86_decide_step+0x10d> *)
  0x48; 0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00;                                        (* 10f5 (+ 0x75): movq   $0x0,(%rsp) *)
  0x48; 0x8b; 0x45; 0x28;                                        (* 10fd (+ 0x7d): mov    0x28(%rbp),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x08;                                        (* 1101 (+ 0x81): mov    %rax,0x8(%rsp) *)
  0x48; 0x8b; 0x0c; 0x24;                                        (* 1106 (+ 0x86): mov    (%rsp),%rcx *)
  0x48; 0x3b; 0x4c; 0x24; 0x08;                                        (* 110a (+ 0x8a): cmp    0x8(%rsp),%rcx *)
  0x73; 0x23;                                        (* 110f (+ 0x8f): jae    1134 <tcalc_x86_decide_step+0xb4> *)
  0x48; 0x8b; 0x45; 0x10;                                        (* 1111 (+ 0x91): mov    0x10(%rbp),%rax *)
  0x8b; 0x34; 0xc8;                                        (* 1115 (+ 0x95): mov    (%rax,%rcx,8),%esi *)
  0x8b; 0x54; 0xc8; 0x04;                                        (* 1118 (+ 0x98): mov    0x4(%rax,%rcx,8),%edx *)
  0x48; 0x89; 0xdf;                                        (* 111c (+ 0x9c): mov    %rbx,%rdi *)
  0xe8; 0xcd; 0xf4; 0xff; 0xff;                                        (* 111f (+ 0x9f): call   5f1 <tcalc_x86_unify> *)
  0x48; 0x83; 0xf8; 0x01;                                        (* 1124 (+ 0xa4): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x0a; 0x01; 0x00; 0x00;                                        (* 1128 (+ 0xa8): jne    1238 <tcalc_x86_decide_step+0x1b8> *)
  0x48; 0xff; 0x04; 0x24;                                        (* 112e (+ 0xae): incq   (%rsp) *)
  0xeb; 0xd2;                                        (* 1132 (+ 0xb2): jmp    1106 <tcalc_x86_decide_step+0x86> *)
  0x48; 0x89; 0xdf;                                        (* 1134 (+ 0xb4): mov    %rbx,%rdi *)
  0xe8; 0x9b; 0xf7; 0xff; 0xff;                                        (* 1137 (+ 0xb7): call   8d7 <tcalc_x86_separated> *)
  0x48; 0x85; 0xc0;                                        (* 113c (+ 0xbc): test   %rax,%rax *)
  0x0f; 0x8e; 0xf3; 0x00; 0x00; 0x00;                                        (* 113f (+ 0xbf): jle    1238 <tcalc_x86_decide_step+0x1b8> *)
  0x48; 0x8b; 0x55; 0x30;                                        (* 1145 (+ 0xc5): mov    0x30(%rbp),%rdx *)
  0x48; 0x85; 0xd2;                                        (* 1149 (+ 0xc9): test   %rdx,%rdx *)
  0x0f; 0x84; 0xfc; 0x00; 0x00; 0x00;                                        (* 114c (+ 0xcc): je     124e <tcalc_x86_decide_step+0x1ce> *)
  0x48; 0x83; 0xf8; 0x01;                                        (* 1152 (+ 0xd2): cmp    $0x1,%rax *)
  0x0f; 0x85; 0xe9; 0x00; 0x00; 0x00;                                        (* 1156 (+ 0xd6): jne    1245 <tcalc_x86_decide_step+0x1c5> *)
  0x48; 0x89; 0xdf;                                        (* 115c (+ 0xdc): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x75; 0x18;                                        (* 115f (+ 0xdf): mov    0x18(%rbp),%rsi *)
  0x4c; 0x89; 0xe1;                                        (* 1163 (+ 0xe3): mov    %r12,%rcx *)
  0xe8; 0x5c; 0xfb; 0xff; 0xff;                                        (* 1166 (+ 0xe6): call   cc7 <tcalc_x86_decide_guards> *)
  0x48; 0x83; 0xf8; 0x01;                                        (* 116b (+ 0xeb): cmp    $0x1,%rax *)
  0x0f; 0x84; 0xd9; 0x00; 0x00; 0x00;                                        (* 116f (+ 0xef): je     124e <tcalc_x86_decide_step+0x1ce> *)
  0x48; 0x85; 0xc0;                                        (* 1175 (+ 0xf5): test   %rax,%rax *)
  0x0f; 0x84; 0xe9; 0x00; 0x00; 0x00;                                        (* 1178 (+ 0xf8): je     1267 <tcalc_x86_decide_step+0x1e7> *)
  0x48; 0x83; 0xf8; 0xfe;                                        (* 117e (+ 0xfe): cmp    $0xfffffffffffffffe,%rax *)
  0x0f; 0x84; 0xef; 0x00; 0x00; 0x00;                                        (* 1182 (+0x102): je     1277 <tcalc_x86_decide_step+0x1f7> *)
  0xe9; 0xfa; 0x00; 0x00; 0x00;                                        (* 1188 (+0x108): jmp    1287 <tcalc_x86_decide_step+0x207> *)
  0x48; 0xc7; 0x83; 0x88; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00; 0x00;                                        (* 118d (+0x10d): movq   $0x0,0x88(%rbx) *)
  0x48; 0x89; 0xdf;                                        (* 1198 (+0x118): mov    %rbx,%rdi *)
  0xe8; 0x37; 0xf7; 0xff; 0xff;                                        (* 119b (+0x11b): call   8d7 <tcalc_x86_separated> *)
  0x48; 0x85; 0xc0;                                        (* 11a0 (+0x120): test   %rax,%rax *)
  0x0f; 0x8e; 0x8f; 0x00; 0x00; 0x00;                                        (* 11a3 (+0x123): jle    1238 <tcalc_x86_decide_step+0x1b8> *)
  0x48; 0x83; 0xf8; 0x01;                                        (* 11a9 (+0x129): cmp    $0x1,%rax *)
  0x0f; 0x85; 0x92; 0x00; 0x00; 0x00;                                        (* 11ad (+0x12d): jne    1245 <tcalc_x86_decide_step+0x1c5> *)
  0x48; 0x8b; 0x55; 0x30;                                        (* 11b3 (+0x133): mov    0x30(%rbp),%rdx *)
  0x48; 0x85; 0xd2;                                        (* 11b7 (+0x137): test   %rdx,%rdx *)
  0x74; 0x2d;                                        (* 11ba (+0x13a): je     11e9 <tcalc_x86_decide_step+0x169> *)
  0x48; 0x89; 0xdf;                                        (* 11bc (+0x13c): mov    %rbx,%rdi *)
  0x48; 0x8b; 0x75; 0x18;                                        (* 11bf (+0x13f): mov    0x18(%rbp),%rsi *)
  0x4c; 0x89; 0xe1;                                        (* 11c3 (+0x143): mov    %r12,%rcx *)
  0xe8; 0xfc; 0xfa; 0xff; 0xff;                                        (* 11c6 (+0x146): call   cc7 <tcalc_x86_decide_guards> *)
  0x48; 0x83; 0xf8; 0x01;                                        (* 11cb (+0x14b): cmp    $0x1,%rax *)
  0x74; 0x18;                                        (* 11cf (+0x14f): je     11e9 <tcalc_x86_decide_step+0x169> *)
  0x48; 0x85; 0xc0;                                        (* 11d1 (+0x151): test   %rax,%rax *)
  0x0f; 0x84; 0x8d; 0x00; 0x00; 0x00;                                        (* 11d4 (+0x154): je     1267 <tcalc_x86_decide_step+0x1e7> *)
  0x48; 0x83; 0xf8; 0xfe;                                        (* 11da (+0x15a): cmp    $0xfffffffffffffffe,%rax *)
  0x0f; 0x84; 0x93; 0x00; 0x00; 0x00;                                        (* 11de (+0x15e): je     1277 <tcalc_x86_decide_step+0x1f7> *)
  0xe9; 0x9e; 0x00; 0x00; 0x00;                                        (* 11e4 (+0x164): jmp    1287 <tcalc_x86_decide_step+0x207> *)
  0x4c; 0x89; 0xbb; 0x88; 0x00; 0x00; 0x00;                                        (* 11e9 (+0x169): mov    %r15,0x88(%rbx) *)
  0x48; 0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00;                                        (* 11f0 (+0x170): movq   $0x0,(%rsp) *)
  0x48; 0x8b; 0x45; 0x28;                                        (* 11f8 (+0x178): mov    0x28(%rbp),%rax *)
  0x48; 0x89; 0x44; 0x24; 0x08;                                        (* 11fc (+0x17c): mov    %rax,0x8(%rsp) *)
  0x48; 0x8b; 0x0c; 0x24;                                        (* 1201 (+0x181): mov    (%rsp),%rcx *)
  0x48; 0x3b; 0x4c; 0x24; 0x08;                                        (* 1205 (+0x185): cmp    0x8(%rsp),%rcx *)
  0x73; 0x1f;                                        (* 120a (+0x18a): jae    122b <tcalc_x86_decide_step+0x1ab> *)
  0x48; 0x8b; 0x45; 0x10;                                        (* 120c (+0x18c): mov    0x10(%rbp),%rax *)
  0x8b; 0x34; 0xc8;                                        (* 1210 (+0x190): mov    (%rax,%rcx,8),%esi *)
  0x8b; 0x54; 0xc8; 0x04;                                        (* 1213 (+0x193): mov    0x4(%rax,%rcx,8),%edx *)
  0x48; 0x89; 0xdf;                                        (* 1217 (+0x197): mov    %rbx,%rdi *)
  0xe8; 0xd2; 0xf3; 0xff; 0xff;                                        (* 121a (+0x19a): call   5f1 <tcalc_x86_unify> *)
  0x48; 0x83; 0xf8; 0x01;                                        (* 121f (+0x19f): cmp    $0x1,%rax *)
  0x75; 0x13;                                        (* 1223 (+0x1a3): jne    1238 <tcalc_x86_decide_step+0x1b8> *)
  0x48; 0xff; 0x04; 0x24;                                        (* 1225 (+0x1a5): incq   (%rsp) *)
  0xeb; 0xd6;                                        (* 1229 (+0x1a9): jmp    1201 <tcalc_x86_decide_step+0x181> *)
  0x48; 0x89; 0xdf;                                        (* 122b (+0x1ab): mov    %rbx,%rdi *)
  0xe8; 0xa4; 0xf6; 0xff; 0xff;                                        (* 122e (+0x1ae): call   8d7 <tcalc_x86_separated> *)
  0x48; 0x85; 0xc0;                                        (* 1233 (+0x1b3): test   %rax,%rax *)
  0x7f; 0x16;                                        (* 1236 (+0x1b6): jg     124e <tcalc_x86_decide_step+0x1ce> *)
  0x48; 0x85; 0xc0;                                        (* 1238 (+0x1b8): test   %rax,%rax *)
  0x74; 0x1f;                                        (* 123b (+0x1bb): je     125c <tcalc_x86_decide_step+0x1dc> *)
  0x48; 0x83; 0xf8; 0xfe;                                        (* 123d (+0x1bd): cmp    $0xfffffffffffffffe,%rax *)
  0x74; 0x34;                                        (* 1241 (+0x1c1): je     1277 <tcalc_x86_decide_step+0x1f7> *)
  0xeb; 0x42;                                        (* 1243 (+0x1c3): jmp    1287 <tcalc_x86_decide_step+0x207> *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;                                        (* 1245 (+0x1c5): mov    $0xfffffffffffffff9,%rax *)
  0xeb; 0x39;                                        (* 124c (+0x1cc): jmp    1287 <tcalc_x86_decide_step+0x207> *)
  0x4c; 0x89; 0xbb; 0x88; 0x00; 0x00; 0x00;                                        (* 124e (+0x1ce): mov    %r15,0x88(%rbx) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;                                        (* 1255 (+0x1d5): mov    $0x1,%eax *)
  0xeb; 0x4e;                                        (* 125a (+0x1da): jmp    12aa <tcalc_x86_decide_step+0x22a> *)
  0x4c; 0x89; 0xbb; 0x88; 0x00; 0x00; 0x00;                                        (* 125c (+0x1dc): mov    %r15,0x88(%rbx) *)
  0x31; 0xc0;                                        (* 1263 (+0x1e3): xor    %eax,%eax *)
  0xeb; 0x43;                                        (* 1265 (+0x1e5): jmp    12aa <tcalc_x86_decide_step+0x22a> *)
  0x4c; 0x89; 0xbb; 0x88; 0x00; 0x00; 0x00;                                        (* 1267 (+0x1e7): mov    %r15,0x88(%rbx) *)
  0x48; 0xc7; 0xc0; 0xf8; 0xff; 0xff; 0xff;                                        (* 126e (+0x1ee): mov    $0xfffffffffffffff8,%rax *)
  0xeb; 0x33;                                        (* 1275 (+0x1f5): jmp    12aa <tcalc_x86_decide_step+0x22a> *)
  0x4c; 0x89; 0xbb; 0x88; 0x00; 0x00; 0x00;                                        (* 1277 (+0x1f7): mov    %r15,0x88(%rbx) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff;                                        (* 127e (+0x1fe): mov    $0xfffffffffffffffe,%rax *)
  0xeb; 0x23;                                        (* 1285 (+0x205): jmp    12aa <tcalc_x86_decide_step+0x22a> *)
  0x48; 0x89; 0x44; 0x24; 0x10;                                        (* 1287 (+0x207): mov    %rax,0x10(%rsp) *)
  0x4c; 0x89; 0xbb; 0x88; 0x00; 0x00; 0x00;                                        (* 128c (+0x20c): mov    %r15,0x88(%rbx) *)
  0x4c; 0x89; 0xb3; 0x90; 0x00; 0x00; 0x00;                                        (* 1293 (+0x213): mov    %r14,0x90(%rbx) *)
  0x48; 0x89; 0xdf;                                        (* 129a (+0x21a): mov    %rbx,%rdi *)
  0x4c; 0x89; 0xee;                                        (* 129d (+0x21d): mov    %r13,%rsi *)
  0xe8; 0xbc; 0xed; 0xff; 0xff;                                        (* 12a0 (+0x220): call   61 <tcalc_x86_undo> *)
  0x48; 0x8b; 0x44; 0x24; 0x10;                                        (* 12a5 (+0x225): mov    0x10(%rsp),%rax *)
  0x48; 0x83; 0xc4; 0x28;                                        (* 12aa (+0x22a): add    $0x28,%rsp *)
  0x41; 0x5f;                                        (* 12ae (+0x22e): pop    %r15 *)
  0x41; 0x5e;                                        (* 12b0 (+0x230): pop    %r14 *)
  0x41; 0x5d;                                        (* 12b2 (+0x232): pop    %r13 *)
  0x41; 0x5c;                                        (* 12b4 (+0x234): pop    %r12 *)
  0x5d;                                        (* 12b6 (+0x236): pop    %rbp *)
  0x5b;                                        (* 12b7 (+0x237): pop    %rbx *)
  0xc3                                         (* 12b8 (+0x238): ret *)
];;

let TCALC_X86_DECIDE_STEP_EXEC = X86_MK_EXEC_RULE tcalc_x86_decide_step_mc;;
let BYTES_LOADED_CORE_DECIDE_STEP =
  prove_core_slice_loaded 0x1080 tcalc_x86_decide_step_mc;;

(* Real 64-byte tr_x86_step descriptor + pat/lab/tells arrays. *)
let step_mem = new_definition
 `step_mem (step:int64) (pat:int64) (lab:int64) (tells:int64) (guards:int64)
           (nuse:int64) (ntells:int64) (nguards:int64) (ask_cut:int32)
           (pat_fn:num->int32) (lab_fn:num->int32)
           (tell_l:num->int32) (tell_r:num->int32) (s:x86state) <=>
    read (memory :> bytes64 step) s = pat /\
    read (memory :> bytes64 (word_add step (word 8))) s = lab /\
    read (memory :> bytes64 (word_add step (word 16))) s = tells /\
    read (memory :> bytes64 (word_add step (word 24))) s = guards /\
    read (memory :> bytes64 (word_add step (word 32))) s = nuse /\
    read (memory :> bytes64 (word_add step (word 40))) s = ntells /\
    read (memory :> bytes64 (word_add step (word 48))) s = nguards /\
    read (memory :> bytes32 (word_add step (word 56))) s = ask_cut /\
    (!i. i < val nuse
      ==> read (memory :> bytes32 (word_add pat (word (4 * i)))) s = pat_fn i /\
          read (memory :> bytes32 (word_add lab (word (4 * i)))) s = lab_fn i) /\
    (!i. i < val ntells
      ==> read (memory :> bytes32 (word_add tells (word (8 * i)))) s = tell_l i /\
          read (memory :> bytes32 (word_add (word_add tells (word (8 * i))) (word 4))) s = tell_r i)`;;

let STEP_MEM_EQ_MEM = prove
 (`!step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s s'.
     read memory s' = read memory s /\
     step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s
     ==> step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s'`,
  REWRITE_TAC[step_mem; READ_COMPONENT_COMPOSE] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let STEP_MEM_PRESERVED = prove
 (`!step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s s'.
     step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s /\
     read (memory :> bytes64 step) s' = read (memory :> bytes64 step) s /\
     read (memory :> bytes64 (word_add step (word 8))) s' = read (memory :> bytes64 (word_add step (word 8))) s /\
     read (memory :> bytes64 (word_add step (word 16))) s' = read (memory :> bytes64 (word_add step (word 16))) s /\
     read (memory :> bytes64 (word_add step (word 24))) s' = read (memory :> bytes64 (word_add step (word 24))) s /\
     read (memory :> bytes64 (word_add step (word 32))) s' = read (memory :> bytes64 (word_add step (word 32))) s /\
     read (memory :> bytes64 (word_add step (word 40))) s' = read (memory :> bytes64 (word_add step (word 40))) s /\
     read (memory :> bytes64 (word_add step (word 48))) s' = read (memory :> bytes64 (word_add step (word 48))) s /\
     read (memory :> bytes32 (word_add step (word 56))) s' = read (memory :> bytes32 (word_add step (word 56))) s /\
     (!i. i < val nuse
       ==> read (memory :> bytes32 (word_add pat (word (4 * i)))) s' =
             read (memory :> bytes32 (word_add pat (word (4 * i)))) s /\
           read (memory :> bytes32 (word_add lab (word (4 * i)))) s' =
             read (memory :> bytes32 (word_add lab (word (4 * i)))) s) /\
     (!i. i < val ntells
       ==> read (memory :> bytes32 (word_add tells (word (8 * i)))) s' =
             read (memory :> bytes32 (word_add tells (word (8 * i)))) s /\
           read (memory :> bytes32 (word_add (word_add tells (word (8 * i))) (word 4))) s' =
             read (memory :> bytes32 (word_add (word_add tells (word (8 * i))) (word 4))) s)
     ==> step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s'`,
  REWRITE_TAC[step_mem] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let WORD_4_SHL_DS = prove
 (`!i. word_shl (word i:int64) 2 = word (4 * i)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64;
                           ARITH_RULE `2 EXP 2 = 4`; ARITH_RULE `a * 4 = 4 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

let WORD_8_SHL_DS = prove
 (`!i. word_shl (word i:int64) 3 = word (8 * i)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SHL; VAL_WORD; DIMINDEX_64;
                           ARITH_RULE `2 EXP 3 = 8`; ARITH_RULE `a * 8 = 8 * a`] THEN
  CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

(* V2 helper lemmas for tcalc_x86_decide_step:
   - UNDO_BIND_REC_ADD, UNDO_ENV_REC_ADD, TRAIL_RESTORES_TRANS (8-byte value trail)
   - UNDO_SEP_MARK_LE, UNDO_SEP_MARK_EQ
   - TEST64_JG_EQ *)

let UNDO_BIND_REC_ADD = prove
 (`!k2 k1 ts to m b v.
     undo_bind_rec ts to m (k1 + k2) b v =
     undo_bind_rec ts to m k1 (undo_bind_rec ts to (m + k1) k2 b) v`,
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; undo_bind_rec; LET_DEF; LET_END_DEF] THENL [
    REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; undo_bind_rec];
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `undo_bind_rec ts to (m + k1) (SUC k2) b =
                  undo_bind_rec ts to (m + k1) k2
                    (if ~bit 31 (ts ((m + k1) + k2))
                     then (\u. if u = val (ts ((m + k1) + k2)) then to ((m + k1) + k2) else b u)
                     else b)`
      SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; undo_bind_rec; LET_DEF; LET_END_DEF];
     ASM_REWRITE_TAC[GSYM ADD_ASSOC]]
  ]);;

let UNDO_ENV_REC_ADD = prove
 (`!k2 k1 ts to m b v.
     undo_env_rec ts to m (k1 + k2) b v =
     undo_env_rec ts to m k1 (undo_env_rec ts to (m + k1) k2 b) v`,
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; undo_env_rec; LET_DEF; LET_END_DEF] THENL [
    REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; undo_env_rec];
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN `undo_env_rec ts to (m + k1) (SUC k2) b =
                  undo_env_rec ts to (m + k1) k2
                    (if bit 31 (ts ((m + k1) + k2))
                     then (\u. if u = val (word_and (ts ((m + k1) + k2)) (word 0x7fffffff))
                               then to ((m + k1) + k2) else b u)
                     else b)`
      SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; undo_env_rec; LET_DEF; LET_END_DEF];
     ASM_REWRITE_TAC[GSYM ADD_ASSOC]]
  ]);;

let TRAIL_RESTORES_TRANS = prove
 (`!capbind capenv m0 m1 m2 ts1 to1 ts2 to2 bind0 env0 bind1 env1 bind2 env2.
     trail_restores capbind capenv m0 m1 ts1 to1 bind0 env0 bind1 env1 /\
     trail_restores capbind capenv m1 m2 ts2 to2 bind1 env1 bind2 env2 /\
     (!j. j < m1 ==> ts2 j = ts1 j /\ to2 j = to1 j)
     ==> trail_restores capbind capenv m0 m2 ts2 to2 bind0 env0 bind2 env2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[trail_restores] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [
    ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `i:num < m1` THENL [
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `m1:num <= i` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]
    ];
    X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
    REWRITE_TAC[undo_bind_spec] THEN
    SUBGOAL_THEN `m2 - m0 = (m1 - m0) + (m2 - m1)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[UNDO_BIND_REC_ADD] THEN
    SUBGOAL_THEN `m0 + (m1 - m0) = m1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `undo_bind_rec ts1 to1 m0 (m1 - m0) (\v. (bind1:int64->int32) (word v)) (val (k:int64))` THEN
    CONJ_TAC THENL [
      MATCH_MP_TAC UNDO_BIND_REC_EXT THEN CONJ_TAC THENL [
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `i < m1` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
        BETA_TAC THEN REWRITE_TAC[WORD_VAL] THEN
        FIRST_X_ASSUM (MP_TAC o SPEC `k:int64` o check (fun th ->
          is_forall (concl th) && can (find_term ((=) `undo_bind_spec`)) (concl th) &&
          can (find_term ((=) `bind2:int64->int32`)) (concl th))) THEN
        ASM_SIMP_TAC[undo_bind_spec]
      ];
      FIRST_X_ASSUM (MP_TAC o SPEC `k:int64` o check (fun th ->
        is_forall (concl th) && can (find_term ((=) `undo_bind_spec`)) (concl th) &&
        can (find_term ((=) `bind0:int64->int32`)) (concl th))) THEN
      ASM_SIMP_TAC[undo_bind_spec]
    ];
    X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
    REWRITE_TAC[undo_env_spec] THEN
    SUBGOAL_THEN `m2 - m0 = (m1 - m0) + (m2 - m1)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[UNDO_ENV_REC_ADD] THEN
    SUBGOAL_THEN `m0 + (m1 - m0) = m1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `undo_env_rec ts1 to1 m0 (m1 - m0) (\v. (env1:int64->int32) (word v)) (val (k:int64))` THEN
    CONJ_TAC THENL [
      MATCH_MP_TAC UNDO_ENV_REC_EXT THEN CONJ_TAC THENL [
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `i < m1` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
        BETA_TAC THEN REWRITE_TAC[WORD_VAL] THEN
        FIRST_X_ASSUM (MP_TAC o SPEC `k:int64` o check (fun th ->
          is_forall (concl th) && can (find_term ((=) `undo_env_spec`)) (concl th) &&
          can (find_term ((=) `env2:int64->int32`)) (concl th))) THEN
        ASM_SIMP_TAC[undo_env_spec]
      ];
      FIRST_X_ASSUM (MP_TAC o SPEC `k:int64` o check (fun th ->
        is_forall (concl th) && can (find_term ((=) `undo_env_spec`)) (concl th) &&
        can (find_term ((=) `env0:int64->int32`)) (concl th))) THEN
      ASM_SIMP_TAC[undo_env_spec]
    ]
  ]);;

let UNDO_SEP_MARK_LE = prove
 (`!(sm:int32) m.
     m < 2 EXP 32
     ==> val (undo_sep_mark sm m) <= m /\
         (val sm <= m ==> undo_sep_mark sm m = sm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[undo_sep_mark] THEN CONJ_TAC THENL [
    COND_CASES_TAC THEN ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `m MOD 2 EXP 32 = m` (fun h -> REWRITE_TAC[h; LE_REFL]) THEN
    MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[]
  ]);;

let TEST64_JG_EQ = prove
 (`!x:int64. ((~(val x = 0) /\ ~(ival x < &0)) <=> ~(ival x <= &0)) /\
             ((~(ival x < &0) /\ ~(val x = 0)) <=> ~(ival x <= &0))`,
  GEN_TAC THEN
  SUBGOAL_THEN `(val (x:int64) = 0) <=> (ival x = &0)` SUBST1_TAC THENL
  [REWRITE_TAC[VAL_EQ_0; GSYM IVAL_EQ_0]; INT_ARITH_TAC]);;

let WORD_1_NOT_IVAL_LE_0 = prove
 (`~(ival (word 1:int64) <= &0)`,
  REWRITE_TAC[IVAL_WORD_1; DIMINDEX_64; ARITH_RULE `~(64 = 1)`] THEN INT_ARITH_TAC);;

let WORD_ZX_WORD_64_32_VAL = prove
 (`!n. n < 2 EXP 32 ==> val (word_zx (word n:int64):int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_ZX_WORD_64_32; VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]);;

let SEPARATED_SPEC_SEP_MARK_PROPS = prove
 (`!kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    capbind capenv deref_d fuel_en capwork mask
    ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
    ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
    pairgen pkey_fn pgen_fn fuel.
     let r = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                            capbind capenv deref_d fuel_en capwork mask
                            ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                            ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                            pairgen pkey_fn pgen_fn fuel in
     (FST (SND r) = sep_mark \/ FST (SND r) = word_zx ntrail) /\
     (FST r = word 1 ==> FST (SND r) = word_zx ntrail)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[separated_spec; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL [
    MATCH_ACCEPT_TAC SEPARATED_SEP_MARK_CASES;
    MATCH_ACCEPT_TAC SEPARATED_RC_1_SEP_MARK
  ]);;

let SEPARATED_SPEC_SEP_MARK_LE = prove
 (`!kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    capbind capenv deref_d fuel_en capwork mask
    (ntrail:num) (sep_mark:int32) trail_slot trail_old watch_hd watch_env_hd
    ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
    pairgen pkey_fn pgen_fn fuel.
     val sep_mark <= ntrail /\ ntrail < 2 EXP 32
     ==> let r = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                capbind capenv deref_d fuel_en capwork mask
                                (word ntrail) sep_mark trail_slot trail_old watch_hd watch_env_hd
                                ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                                pairgen pkey_fn pgen_fn fuel in
         val (FST (SND r)) <= ntrail /\
         (FST r = word 1 ==> val (FST (SND r)) = ntrail)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC (SPECL [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `bind_fn:int64->int32`;
                 `env_fn:int64->int32`; `argv_fn:int32->int32`; `capbind:int32`; `capenv:int32`;
                 `deref_d:int32->num`; `fuel_en:int32`; `capwork:int64`; `mask:int64`;
                 `word ntrail:int64`; `sep_mark:int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
                 `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                 `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                 `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                 `same_d:int32->int32->num`; `watch_d:num->num`;
                 `pairgen:int32`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`]
                SEPARATED_SPEC_SEP_MARK_PROPS) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) THEN
  CONJ_TAC THENL [
    FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[WORD_ZX_WORD_64_32_VAL; LE_REFL];
    DISCH_TAC THEN ASM_SIMP_TAC[WORD_ZX_WORD_64_32_VAL]
  ]);;

(* Pure sequential unification specification used by use_loop, after_tells_loop, and bt_tells_loop.
   Returns 12-tuple: (rc, bind', env', ntrail', tslot', told', seengen', seen', pairgen', pkey', pgen', fuel'). *)
let unify_seq_aux = new_recursive_definition num_RECURSION
 `(unify_seq_aux 0
     (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32)
     (val_fn:int32->int64) (argv_fn:int32->int32)
     (capbind:int32) (capenv:int32) (captrail:int64)
     (deref_d:(int64->int32)->(int64->int32)->int32->num)
     (acyc_d:(int64->int32)->(int64->int32)->num->num)
     (fuel_en:int32) (capwork:int64) (mask:int64)
     (usteps:int32->int32->num)
     (a_fn:num->int32) (b_fn:num->int32) (i:num)
     (bind_fn:int64->int32) (env_fn:int64->int32)
     (ntrail:num) (tslot:num->int32) (told:num->int32)
     (seengen:int32) (seen_fn:int32->int32)
     (pairgen:int32) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
     (fuel:int64) =
     (word 1:int64, bind_fn, env_fn, ntrail, tslot, told,
      seengen, seen_fn, pairgen, pkey_fn, pgen_fn, fuel)) /\
  (unify_seq_aux (SUC cnt)
     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
     capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
     a_fn b_fn i bind_fn env_fn ntrail tslot told
     seengen seen_fn pairgen pkey_fn pgen_fn fuel =
     let r = unify_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                        capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                        (usteps (a_fn i) (b_fn i)) (a_fn i) (b_fn i)
                        bind_fn env_fn ntrail tslot told
                        seengen seen_fn pairgen pkey_fn pgen_fn fuel in
     let rc = FST r in
     let bind1 = FST (SND r) in
     let env1 = FST (SND (SND r)) in
     let ntrail1 = FST (SND (SND (SND r))) in
     let tslot1 = FST (SND (SND (SND (SND r)))) in
     let told1 = FST (SND (SND (SND (SND (SND r))))) in
     let seengen1 = FST (SND (SND (SND (SND (SND (SND r)))))) in
     let seen1 = FST (SND (SND (SND (SND (SND (SND (SND r))))))) in
     let pairgen1 = FST (SND (SND (SND (SND (SND (SND (SND (SND r)))))))) in
     let pkey1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND r))))))))) in
     let pgen1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND r)))))))))) in
     let fuel1 = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND r)))))))))) in
     if rc = word 1 then
       unify_seq_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                     a_fn b_fn (i + 1) bind1 env1 ntrail1 tslot1 told1
                     seengen1 seen1 pairgen1 pkey1 pgen1 fuel1
     else r)`;;

let unify_seq_halts = new_recursive_definition num_RECURSION
 `(unify_seq_halts 0
     (nnodes:num) (nargv:num)
     (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32)
     (val_fn:int32->int64) (argv_fn:int32->int32)
     (capbind:int32) (capenv:int32) (captrail:int64)
     (deref_d:(int64->int32)->(int64->int32)->int32->num)
     (acyc_d:(int64->int32)->(int64->int32)->num->num)
     (fuel_en:int32) (capwork:int64) (mask:int64)
     (usteps:int32->int32->num)
     (a_fn:num->int32) (b_fn:num->int32) (i:num)
     (bind_fn:int64->int32) (env_fn:int64->int32)
     (ntrail:num) (tslot:num->int32) (told:num->int32)
     (seengen:int32) (seen_fn:int32->int32)
     (pairgen:int32) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
     (fuel:int64) <=> T) /\
  (unify_seq_halts (SUC cnt)
     nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
     capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
     a_fn b_fn i bind_fn env_fn ntrail tslot told
     seengen seen_fn pairgen pkey_fn pgen_fn fuel <=>
     val (a_fn i) < nnodes /\ val (b_fn i) < nnodes /\
     unify_halts kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                 (usteps (a_fn i) (b_fn i)) (a_fn i) (b_fn i)
                 bind_fn env_fn ntrail tslot told
                 seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
     (let r = unify_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                         capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                         (usteps (a_fn i) (b_fn i)) (a_fn i) (b_fn i)
                         bind_fn env_fn ntrail tslot told
                         seengen seen_fn pairgen pkey_fn pgen_fn fuel in
      let rc = FST r in
      let bind1 = FST (SND r) in
      let env1 = FST (SND (SND r)) in
      let ntrail1 = FST (SND (SND (SND r))) in
      let tslot1 = FST (SND (SND (SND (SND r)))) in
      let told1 = FST (SND (SND (SND (SND (SND r))))) in
      let seengen1 = FST (SND (SND (SND (SND (SND (SND r)))))) in
      let seen1 = FST (SND (SND (SND (SND (SND (SND (SND r))))))) in
      let pairgen1 = FST (SND (SND (SND (SND (SND (SND (SND (SND r)))))))) in
      let pkey1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND r))))))))) in
      let pgen1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND r)))))))))) in
      let fuel1 = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND r)))))))))) in
      (rc = word 1
       ==> unify_seq_halts cnt nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                           a_fn b_fn (i + 1) bind1 env1 ntrail1 tslot1 told1
                           seengen1 seen1 pairgen1 pkey1 pgen1 fuel1)))`;;

(* Shared exit-state transformations returning 14-tuple:
   (rc', bind', env', ntrail', tslot', told', sepm', fail',
    seengen', seen', pairgen', pkey', pgen', fuel'). *)
let ds_check_rc_result = new_definition
 `ds_check_rc_result (rc:int64)
    (bind0:int64->int32) (env0:int64->int32) (entry_mark:num)
    (tslot0:num->int32) (told0:num->int32) (entry_fuel:int64)
    (bind_c:int64->int32) (env_c:int64->int32) (ntrail_c:num)
    (tslot_c:num->int32) (told_c:num->int32) (sepm_c:int32)
    (fail_c:int64) (seengen_c:int32) (seen_c:int32->int32)
    (pairgen_c:int32) (pkey_c:int64->int64) (pgen_c:int64->int32) (fuel_c:int64) =
    if rc = word 0 then
      (word 0:int64, bind_c, env_c, ntrail_c, tslot_c, told_c, sepm_c, fail_c,
       seengen_c, seen_c, pairgen_c, pkey_c, pgen_c, fuel_c)
    else if rc = word 0xfffffffffffffffe then
      (word 0xfffffffffffffffe:int64, bind_c, env_c, ntrail_c, tslot_c, told_c, sepm_c, fail_c,
       seengen_c, seen_c, pairgen_c, pkey_c, pgen_c, fuel_c)
    else
      (rc, bind0, env0, entry_mark, tslot0, told0, undo_sep_mark sepm_c entry_mark, fail_c,
       seengen_c, seen_c, pairgen_c, pkey_c, pgen_c, entry_fuel)`;;

let ds_guards_exit_result = new_definition
 `ds_guards_exit_result (rc:int64)
    (bind0:int64->int32) (env0:int64->int32) (entry_mark:num)
    (tslot0:num->int32) (told0:num->int32) (entry_fuel:int64)
    (bind_c:int64->int32) (env_c:int64->int32) (ntrail_c:num)
    (tslot_c:num->int32) (told_c:num->int32) (sepm_c:int32)
    (fail_c:int64) (seengen_c:int32) (seen_c:int32->int32)
    (pairgen_c:int32) (pkey_c:int64->int64) (pgen_c:int64->int32) (fuel_c:int64) =
    if rc = word 0 then
      (word 0xfffffffffffffff8:int64, bind_c, env_c, ntrail_c, tslot_c, told_c, sepm_c, fail_c,
       seengen_c, seen_c, pairgen_c, pkey_c, pgen_c, fuel_c)
    else if rc = word 0xfffffffffffffffe then
      (word 0xfffffffffffffffe:int64, bind_c, env_c, ntrail_c, tslot_c, told_c, sepm_c, fail_c,
       seengen_c, seen_c, pairgen_c, pkey_c, pgen_c, fuel_c)
    else
      (rc, bind0, env0, entry_mark, tslot0, told0, undo_sep_mark sepm_c entry_mark, fail_c,
       seengen_c, seen_c, pairgen_c, pkey_c, pgen_c, entry_fuel)`;;

let decide_step_after_tells_spec = new_definition
 `decide_step_after_tells_spec
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (ntells:int64) tell_l tell_r (nguards:int64) g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 (sep_mark0:int32) entry_fuel
    bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA =
    let rT = unify_seq_aux (val ntells) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                           tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                           seengenA seenA pairgenA pkeyA pgenA fuelA in
    let rcT = FST rT in
    let bindT = FST (SND rT) in
    let envT = FST (SND (SND rT)) in
    let ntrailT = FST (SND (SND (SND rT))) in
    let tslotT = FST (SND (SND (SND (SND rT)))) in
    let toldT = FST (SND (SND (SND (SND (SND rT))))) in
    let seengenT = FST (SND (SND (SND (SND (SND (SND rT)))))) in
    let seenT = FST (SND (SND (SND (SND (SND (SND (SND rT))))))) in
    let pairgenT = FST (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))) in
    let pkeyT = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND rT))))))))) in
    let pgenT = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))))) in
    let fuelT = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))))) in
    if ~(rcT = word 1) then
      ds_check_rc_result rcT bind0 env0 entry_mark tslot0 told0 entry_fuel
                         bindT envT ntrailT tslotT toldT sep_mark0 fail0
                         seengenT seenT pairgenT pkeyT pgenT fuelT
    else
      let rS = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn
                              capbind capenv (deref_d bindT envT) fuel_en capwork mask
                              (word ntrailT) sep_mark0 tslotT toldT watch_hd watch_env_hd
                              ws_diseq ws_next ds_l ds_r ds_live
                              (same_d bindT envT) (watch_d bindT envT)
                              pairgenT pkeyT pgenT fuelT in
      let rcS = FST rS in
      let sepmS = FST (SND rS) in
      let pairgenS = FST (SND (SND rS)) in
      let pkeyS = FST (SND (SND (SND rS))) in
      let pgenS = FST (SND (SND (SND (SND rS)))) in
      let fuelS = SND (SND (SND (SND (SND rS)))) in
      if ival rcS <= &0 then
        ds_check_rc_result rcS bind0 env0 entry_mark tslot0 told0 entry_fuel
                           bindT envT ntrailT tslotT toldT sepmS fail0
                           seengenT seenT pairgenS pkeyS pgenS fuelS
      else if nguards = word 0 then
        (word 1:int64, bindT, envT, ntrailT, tslotT, toldT, sepmS, fail0,
         seengenT, seenT, pairgenS, pkeyS, pgenS, fuelS)
      else if ~(rcS = word 1) then
        (word 0xfffffffffffffff9:int64, bind0, env0, entry_mark, tslot0, told0,
         undo_sep_mark sepmS entry_mark, fail0,
         seengenT, seenT, pairgenS, pkeyS, pgenS, entry_fuel)
      else
        let rG = decide_guards_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                                    deref_d acyc_d same_d watch_d hb_dm
                                    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                                    fuel_en capwork mask usteps same_steps gc_steps
                                    nguards g_kind g_space g_a g_b g_num g_bk g_ho
                                    bindT envT (word ntrailT) sepmS tslotT toldT
                                    fail0 seengenT seenT pairgenS pkeyS pgenS fuelS in
        let rcG = FST rG in
        let failG = FST (SND rG) in
        let seengenG = FST (SND (SND rG)) in
        let seenG = FST (SND (SND (SND rG))) in
        let pairgenG = FST (SND (SND (SND (SND rG)))) in
        let pkeyG = FST (SND (SND (SND (SND (SND rG))))) in
        let pgenG = FST (SND (SND (SND (SND (SND (SND rG)))))) in
        let fuelG = SND (SND (SND (SND (SND (SND (SND rG)))))) in
        if rcG = word 1 then
          (word 1:int64, bindT, envT, ntrailT, tslotT, toldT, sepmS, failG,
           seengenG, seenG, pairgenG, pkeyG, pgenG, fuelG)
        else
          ds_guards_exit_result rcG bind0 env0 entry_mark tslot0 told0 entry_fuel
                                bindT envT ntrailT tslotT toldT sepmS failG
                                seengenG seenG pairgenG pkeyG pgenG fuelG`;;

let decide_step_before_tells_spec = new_definition
 `decide_step_before_tells_spec
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (ntells:int64) tell_l tell_r (nguards:int64) g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 (sep_mark0:int32) entry_fuel
    bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA =
    let rS0 = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn
                             capbind capenv (deref_d bindA envA) fuel_en capwork mask
                             (word ntrailA) sep_mark0 tslotA toldA watch_hd watch_env_hd
                             ws_diseq ws_next ds_l ds_r ds_live
                             (same_d bindA envA) (watch_d bindA envA)
                             pairgenA pkeyA pgenA fuelA in
    let rcS0 = FST rS0 in
    let sepmS0 = FST (SND rS0) in
    let pairgenS0 = FST (SND (SND rS0)) in
    let pkeyS0 = FST (SND (SND (SND rS0))) in
    let pgenS0 = FST (SND (SND (SND (SND rS0)))) in
    let fuelS0 = SND (SND (SND (SND (SND rS0)))) in
    if ival rcS0 <= &0 then
      ds_check_rc_result rcS0 bind0 env0 entry_mark tslot0 told0 entry_fuel
                         bindA envA ntrailA tslotA toldA sepmS0 fail0
                         seengenA seenA pairgenS0 pkeyS0 pgenS0 fuelS0
    else if ~(rcS0 = word 1) then
      (word 0xfffffffffffffff9:int64, bind0, env0, entry_mark, tslot0, told0,
       undo_sep_mark sepmS0 entry_mark, fail0,
       seengenA, seenA, pairgenS0, pkeyS0, pgenS0, entry_fuel)
    else
      let g_cont =
        if nguards = word 0 then
          (word 1:int64, fail0, seengenA, seenA, pairgenS0, pkeyS0, pgenS0, fuelS0)
        else
          decide_guards_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                             deref_d acyc_d same_d watch_d hb_dm
                             watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                             sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                             fuel_en capwork mask usteps same_steps gc_steps
                             nguards g_kind g_space g_a g_b g_num g_bk g_ho
                             bindA envA (word ntrailA) sepmS0 tslotA toldA
                             fail0 seengenA seenA pairgenS0 pkeyS0 pgenS0 fuelS0 in
      let rcG = FST g_cont in
      let failG = FST (SND g_cont) in
      let seengenG = FST (SND (SND g_cont)) in
      let seenG = FST (SND (SND (SND g_cont))) in
      let pairgenG = FST (SND (SND (SND (SND g_cont)))) in
      let pkeyG = FST (SND (SND (SND (SND (SND g_cont))))) in
      let pgenG = FST (SND (SND (SND (SND (SND (SND g_cont)))))) in
      let fuelG = SND (SND (SND (SND (SND (SND (SND g_cont)))))) in
      if ~(rcG = word 1) then
        ds_guards_exit_result rcG bind0 env0 entry_mark tslot0 told0 entry_fuel
                              bindA envA ntrailA tslotA toldA sepmS0 failG
                              seengenG seenG pairgenG pkeyG pgenG fuelG
      else
        let rT = unify_seq_aux (val ntells) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                               capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                               tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                               seengenG seenG pairgenG pkeyG pgenG fuelG in
        let rcT = FST rT in
        let bindT = FST (SND rT) in
        let envT = FST (SND (SND rT)) in
        let ntrailT = FST (SND (SND (SND rT))) in
        let tslotT = FST (SND (SND (SND (SND rT)))) in
        let toldT = FST (SND (SND (SND (SND (SND rT))))) in
        let seengenT = FST (SND (SND (SND (SND (SND (SND rT)))))) in
        let seenT = FST (SND (SND (SND (SND (SND (SND (SND rT))))))) in
        let pairgenT = FST (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))) in
        let pkeyT = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND rT))))))))) in
        let pgenT = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))))) in
        let fuelT = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))))) in
        if ~(rcT = word 1) then
          ds_check_rc_result rcT bind0 env0 entry_mark tslot0 told0 entry_fuel
                             bindT envT ntrailT tslotT toldT sepmS0 failG
                             seengenT seenT pairgenT pkeyT pgenT fuelT
        else
          let rS1 = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn
                                   capbind capenv (deref_d bindT envT) fuel_en capwork mask
                                   (word ntrailT) sepmS0 tslotT toldT watch_hd watch_env_hd
                                   ws_diseq ws_next ds_l ds_r ds_live
                                   (same_d bindT envT) (watch_d bindT envT)
                                   pairgenT pkeyT pgenT fuelT in
          let rcS1 = FST rS1 in
          let sepmS1 = FST (SND rS1) in
          let pairgenS1 = FST (SND (SND rS1)) in
          let pkeyS1 = FST (SND (SND (SND rS1))) in
          let pgenS1 = FST (SND (SND (SND (SND rS1)))) in
          let fuelS1 = SND (SND (SND (SND (SND rS1)))) in
          if ~(ival rcS1 <= &0) then
            (word 1:int64, bindT, envT, ntrailT, tslotT, toldT, sepmS1, failG,
             seengenT, seenT, pairgenS1, pkeyS1, pgenS1, fuelS1)
          else
            ds_check_rc_result rcS1 bind0 env0 entry_mark tslot0 told0 entry_fuel
                               bindT envT ntrailT tslotT toldT sepmS1 failG
                               seengenT seenT pairgenS1 pkeyS1 pgenS1 fuelS1`;;

let decide_step_spec = new_definition
 `decide_step_spec
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (nuse:int64) pat_fn lab_fn (ntells:int64) tell_l tell_r
    (nguards:int64) g_kind g_space g_a g_b g_num g_bk g_ho (ask_cut:int32)
    bind0 env0 entry_mark tslot0 told0 (sep_mark0:int32) fail0
    seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel =
    let rA = unify_seq_aux (val nuse) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                           pat_fn lab_fn 0 bind0 env0 entry_mark tslot0 told0
                           seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel in
    let rcA = FST rA in
    let bindA = FST (SND rA) in
    let envA = FST (SND (SND rA)) in
    let ntrailA = FST (SND (SND (SND rA))) in
    let tslotA = FST (SND (SND (SND (SND rA)))) in
    let toldA = FST (SND (SND (SND (SND (SND rA))))) in
    let seengenA = FST (SND (SND (SND (SND (SND (SND rA)))))) in
    let seenA = FST (SND (SND (SND (SND (SND (SND (SND rA))))))) in
    let pairgenA = FST (SND (SND (SND (SND (SND (SND (SND (SND rA)))))))) in
    let pkeyA = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND rA))))))))) in
    let pgenA = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rA)))))))))) in
    let fuelA = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rA)))))))))) in
    if ~(rcA = word 1) then
      ds_check_rc_result rcA bind0 env0 entry_mark tslot0 told0 entry_fuel
                         bindA envA ntrailA tslotA toldA sep_mark0 fail0
                         seengenA seenA pairgenA pkeyA pgenA fuelA
    else if (ask_cut:int32) = word 0 then
      decide_step_after_tells_spec
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
        deref_d acyc_d same_d watch_d hb_dm
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
        fuel_en capwork mask usteps same_steps gc_steps
        ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
        bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
        bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA
    else
      decide_step_before_tells_spec
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
        deref_d acyc_d same_d watch_d hb_dm
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
        fuel_en capwork mask usteps same_steps gc_steps
        ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
        bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
        bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA`;;

(* Halting / DAG well-formedness witnesses along the executed path of decide_step. *)
let decide_step_after_tells_halts = new_definition
 `decide_step_after_tells_halts
    nnodes nargv nds nws nslots nbuckets
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (ntells:int64) tell_l tell_r (nguards:int64) g_kind g_space g_a g_b g_num g_bk g_ho
    bindA envA ntrailA tslotA toldA (sep_mark0:int32) seengenA seenA pairgenA pkeyA pgenA fuelA <=>
    unify_seq_halts (val ntells) nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                    tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                    seengenA seenA pairgenA pkeyA pgenA fuelA /\
    (let rT = unify_seq_aux (val ntells) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                            tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                            seengenA seenA pairgenA pkeyA pgenA fuelA in
     let rcT = FST rT in
     let bindT = FST (SND rT) in
     let envT = FST (SND (SND rT)) in
     let ntrailT = FST (SND (SND (SND rT))) in
     let tslotT = FST (SND (SND (SND (SND rT)))) in
     let toldT = FST (SND (SND (SND (SND (SND rT))))) in
     let seengenT = FST (SND (SND (SND (SND (SND (SND rT)))))) in
     let seenT = FST (SND (SND (SND (SND (SND (SND (SND rT))))))) in
     let pairgenT = FST (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))) in
     let pkeyT = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND rT))))))))) in
     let pgenT = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))))) in
     let fuelT = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))))) in
     (rcT = word 1
      ==> vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                    bindT envT argv_fn (deref_d bindT envT) /\
          separated_halts kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn
                          capbind capenv (deref_d bindT envT) fuel_en capwork mask nnodes nds nws
                          (word ntrailT) sep_mark0 tslotT toldT watch_hd watch_env_hd
                          ws_diseq ws_next ds_l ds_r ds_live
                          (same_d bindT envT) (watch_d bindT envT)
                          pairgenT pkeyT pgenT fuelT /\
          (let rS = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn
                                   capbind capenv (deref_d bindT envT) fuel_en capwork mask
                                   (word ntrailT) sep_mark0 tslotT toldT watch_hd watch_env_hd
                                   ws_diseq ws_next ds_l ds_r ds_live
                                   (same_d bindT envT) (watch_d bindT envT)
                                   pairgenT pkeyT pgenT fuelT in
           let rcS = FST rS in
           let sepmS = FST (SND rS) in
           let pairgenS = FST (SND (SND rS)) in
           let pkeyS = FST (SND (SND (SND rS))) in
           let pgenS = FST (SND (SND (SND (SND rS)))) in
           let fuelS = SND (SND (SND (SND (SND rS)))) in
           (rcS = word 1 /\ ~(nguards = word 0)
            ==> decide_guards_halts nnodes nargv nds nws nslots nbuckets
                                    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                                    deref_d acyc_d same_d watch_d hb_dm
                                    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                                    fuel_en capwork mask usteps same_steps gc_steps
                                    nguards g_kind g_space g_a g_b g_num g_bk g_ho
                                    bindT envT (word ntrailT) sepmS tslotT toldT
                                    seengenT seenT pairgenS pkeyS pgenS fuelS))))`;;

let decide_step_before_tells_halts = new_definition
 `decide_step_before_tells_halts
    nnodes nargv nds nws nslots nbuckets
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (ntells:int64) tell_l tell_r (nguards:int64) g_kind g_space g_a g_b g_num g_bk g_ho
    bindA envA ntrailA tslotA toldA (sep_mark0:int32) fail0 seengenA seenA pairgenA pkeyA pgenA fuelA <=>
    vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
              bindA envA argv_fn (deref_d bindA envA) /\
    separated_halts kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn
                    capbind capenv (deref_d bindA envA) fuel_en capwork mask nnodes nds nws
                    (word ntrailA) sep_mark0 tslotA toldA watch_hd watch_env_hd
                    ws_diseq ws_next ds_l ds_r ds_live
                    (same_d bindA envA) (watch_d bindA envA)
                    pairgenA pkeyA pgenA fuelA /\
    (let rS0 = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn
                              capbind capenv (deref_d bindA envA) fuel_en capwork mask
                              (word ntrailA) sep_mark0 tslotA toldA watch_hd watch_env_hd
                              ws_diseq ws_next ds_l ds_r ds_live
                              (same_d bindA envA) (watch_d bindA envA)
                              pairgenA pkeyA pgenA fuelA in
     let rcS0 = FST rS0 in
     let sepmS0 = FST (SND rS0) in
     let pairgenS0 = FST (SND (SND rS0)) in
     let pkeyS0 = FST (SND (SND (SND rS0))) in
     let pgenS0 = FST (SND (SND (SND (SND rS0)))) in
     let fuelS0 = SND (SND (SND (SND (SND rS0)))) in
     (rcS0 = word 1
      ==> (~(nguards = word 0)
           ==> decide_guards_halts nnodes nargv nds nws nslots nbuckets
                                   kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                   capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                                   deref_d acyc_d same_d watch_d hb_dm
                                   watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                   sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                                   fuel_en capwork mask usteps same_steps gc_steps
                                   nguards g_kind g_space g_a g_b g_num g_bk g_ho
                                   bindA envA (word ntrailA) sepmS0 tslotA toldA
                                   seengenA seenA pairgenS0 pkeyS0 pgenS0 fuelS0) /\
          (let g_cont =
             if nguards = word 0 then
               (word 1:int64, fail0, seengenA, seenA, pairgenS0, pkeyS0, pgenS0, fuelS0)
             else
               decide_guards_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                  capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                                  deref_d acyc_d same_d watch_d hb_dm
                                  watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                  sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                                  fuel_en capwork mask usteps same_steps gc_steps
                                  nguards g_kind g_space g_a g_b g_num g_bk g_ho
                                  bindA envA (word ntrailA) sepmS0 tslotA toldA
                                  fail0 seengenA seenA pairgenS0 pkeyS0 pgenS0 fuelS0 in
           let rcG = FST g_cont in
           let seengenG = FST (SND (SND g_cont)) in
           let seenG = FST (SND (SND (SND g_cont))) in
           let pairgenG = FST (SND (SND (SND (SND g_cont)))) in
           let pkeyG = FST (SND (SND (SND (SND (SND g_cont))))) in
           let pgenG = FST (SND (SND (SND (SND (SND (SND g_cont)))))) in
           let fuelG = SND (SND (SND (SND (SND (SND (SND g_cont)))))) in
           (rcG = word 1
            ==> unify_seq_halts (val ntells) nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                                tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                                seengenG seenG pairgenG pkeyG pgenG fuelG /\
                (let rT = unify_seq_aux (val ntells) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                        capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                                        tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                                        seengenG seenG pairgenG pkeyG pgenG fuelG in
                 let rcT = FST rT in
                 let bindT = FST (SND rT) in
                 let envT = FST (SND (SND rT)) in
                 let ntrailT = FST (SND (SND (SND rT))) in
                 let tslotT = FST (SND (SND (SND (SND rT)))) in
                 let toldT = FST (SND (SND (SND (SND (SND rT))))) in
                 let pairgenT = FST (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))) in
                 let pkeyT = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND rT))))))))) in
                 let pgenT = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))))) in
                 let fuelT = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rT)))))))))) in
                 (rcT = word 1
                  ==> vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                                bindT envT argv_fn (deref_d bindT envT) /\
                      separated_halts kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn
                                      capbind capenv (deref_d bindT envT) fuel_en capwork mask nnodes nds nws
                                      (word ntrailT) sepmS0 tslotT toldT watch_hd watch_env_hd
                                      ws_diseq ws_next ds_l ds_r ds_live
                                      (same_d bindT envT) (watch_d bindT envT)
                                      pairgenT pkeyT pgenT fuelT))))))`;;

let decide_step_halts = new_definition
 `decide_step_halts
    nnodes nargv nds nws nslots nbuckets
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    (nuse:int64) pat_fn lab_fn (ntells:int64) tell_l tell_r
    (nguards:int64) g_kind g_space g_a g_b g_num g_bk g_ho (ask_cut:int32)
    bind0 env0 entry_mark tslot0 told0 (sep_mark0:int32) fail0
    seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel <=>
    unify_seq_halts (val nuse) nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                    pat_fn lab_fn 0 bind0 env0 entry_mark tslot0 told0
                    seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel /\
    (let rA = unify_seq_aux (val nuse) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                            capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                            pat_fn lab_fn 0 bind0 env0 entry_mark tslot0 told0
                            seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel in
     let rcA = FST rA in
     let bindA = FST (SND rA) in
     let envA = FST (SND (SND rA)) in
     let ntrailA = FST (SND (SND (SND rA))) in
     let tslotA = FST (SND (SND (SND (SND rA)))) in
     let toldA = FST (SND (SND (SND (SND (SND rA))))) in
     let seengenA = FST (SND (SND (SND (SND (SND (SND rA)))))) in
     let seenA = FST (SND (SND (SND (SND (SND (SND (SND rA))))))) in
     let pairgenA = FST (SND (SND (SND (SND (SND (SND (SND (SND rA)))))))) in
     let pkeyA = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND rA))))))))) in
     let pgenA = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rA)))))))))) in
     let fuelA = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND rA)))))))))) in
     (rcA = word 1
      ==> (if ask_cut = word 0 then
             decide_step_after_tells_halts
               nnodes nargv nds nws nslots nbuckets
               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
               capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
               deref_d acyc_d same_d watch_d hb_dm
               watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
               sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
               fuel_en capwork mask usteps same_steps gc_steps
               ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
               bindA envA ntrailA tslotA toldA sep_mark0 seengenA seenA pairgenA pkeyA pgenA fuelA
           else
             decide_step_before_tells_halts
               nnodes nargv nds nws nslots nbuckets
               kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
               capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
               deref_d acyc_d same_d watch_d hb_dm
               watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
               sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
               fuel_en capwork mask usteps same_steps gc_steps
               ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
               bindA envA ntrailA tslotA toldA sep_mark0 fail0 seengenA seenA pairgenA pkeyA pgenA fuelA)))`;;

(* Nonoverlap bundle for tcalc_x86_decide_step:
   stack frame below stackpointer is 464 bytes (88 local + 8 call + 368 decide_guards),
   plus 8 bytes for returnaddress (sp_all = 472 bytes). *)
let ds_nonoverlap = new_definition
 `ds_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                (bind_p:int64) (env_p:int64) (trail:int64)
                (seen:int64) (work:int64) (pairs:int64)
                (ds:int64) (ws:int64) (watched:int64) (watched_env:int64)
                (sl:int64) (bk:int64)
                (heads_key:int64) (heads_val:int64) (heads_cap:int64)
                (step:int64) (pat:int64) (lab:int64) (tells:int64) (guards:int64)
                (nuse:int64) (ntells:int64) (nguards:int64) (out_fail:int64)
                (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
                (captrail:int64) (capwork:int64) (mask:int64)
                (nds:num) (nws:num) (nslots:num) (nbuckets:num)
                (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 464), 464) in
    let sp_all = (word_sub stackpointer (word 464), 472) in
    let ntrail_slot = (word_add vm (word 112), 8) in
    let ntold_slot = (word_add vm (word 136), 8) in
    let fuel_slot = (word_add vm (word 144), 8) in
    let sgen_slot = (word_add vm (word 168), 4) in
    let pgen_slot = (word_add vm (word 172), 4) in
    let sepm_slot = (word_add vm (word 220), 4) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let trail_r = (trail, 8 * val captrail) in
    let seen_r = (seen, 4 * nnodes) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let ds_r = (ds, 16 * nds) in
    let ws_r = (ws, 8 * nws) in
    let watched_r = (watched, 4 * val capbind) in
    let watched_env_r = (watched_env, 4 * val capenv) in
    let sl_r = (sl, 40 * nslots) in
    let bk_r = (bk, 16 * nbuckets) in
    let hk_r = (heads_key, 8 * val heads_cap) in
    let hv_r = (heads_val, 4 * val heads_cap) in
    let guards_r = (guards, 32 * val nguards) in
    let step_r = (step, 64) in
    let pat_r = (pat, 4 * val nuse) in
    let lab_r = (lab, 4 * val nuse) in
    let tells_r = (tells, 8 * val ntells) in
    let code_r = (word pc, 4793) in
    let vm_r = (vm, 232) in
    unify_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                     nnodes nargv capbind capenv captrail capwork mask
                     (word_sub stackpointer (word 96)) /\
    (!nt:int64. val nt <= val captrail
      ==> sep_nonoverlap pc vm nodes argv bind_p env_p work pairs ds ws watched watched_env trail
                         nnodes nargv capbind capenv capwork mask nt nds nws
                         (word_sub stackpointer (word 96))) /\
    dg_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                  ds ws watched watched_env sl bk
                  heads_key heads_val heads_cap guards nguards out_fail
                  nnodes nargv capbind capenv captrail capwork mask
                  nds nws nslots nbuckets
                  (word_sub stackpointer (word 96)) /\
    nonoverlapping code_r sp_frame /\ nonoverlapping vm_r sp_frame /\
    nonoverlapping sp_all ntrail_slot /\ nonoverlapping sp_all ntold_slot /\
    nonoverlapping sp_all fuel_slot /\ nonoverlapping sp_all sgen_slot /\
    nonoverlapping sp_all pgen_slot /\ nonoverlapping sp_all sepm_slot /\
    nonoverlapping sp_all bind_r /\ nonoverlapping sp_all env_r /\
    nonoverlapping sp_all trail_r /\ nonoverlapping sp_all seen_r /\
    nonoverlapping sp_all work_r /\ nonoverlapping sp_all pairs_r /\
    nonoverlapping sp_all (nodes, 40 * nnodes) /\ nonoverlapping sp_all (argv, 4 * nargv) /\
    nonoverlapping sp_all ds_r /\
    nonoverlapping sp_all ws_r /\ nonoverlapping sp_all watched_r /\
    nonoverlapping sp_all watched_env_r /\
    nonoverlapping sp_all sl_r /\ nonoverlapping sp_all bk_r /\
    nonoverlapping sp_all hk_r /\ nonoverlapping sp_all hv_r /\
    nonoverlapping sp_all guards_r /\
    nonoverlapping code_r ntold_slot /\
    nonoverlapping (nodes, 40 * nnodes) ntold_slot /\ nonoverlapping (argv, 4 * nargv) ntold_slot /\
    nonoverlapping bind_r ntold_slot /\ nonoverlapping env_r ntold_slot /\
    nonoverlapping trail_r ntold_slot /\ nonoverlapping seen_r ntold_slot /\
    nonoverlapping work_r ntold_slot /\ nonoverlapping pairs_r ntold_slot /\
    nonoverlapping ds_r ntold_slot /\
    nonoverlapping ws_r ntold_slot /\ nonoverlapping watched_r ntold_slot /\
    nonoverlapping watched_env_r ntold_slot /\
    nonoverlapping sl_r ntold_slot /\ nonoverlapping bk_r ntold_slot /\
    nonoverlapping hk_r ntold_slot /\ nonoverlapping hv_r ntold_slot /\
    nonoverlapping guards_r ntold_slot /\
    nonoverlapping step_r sp_all /\ nonoverlapping step_r ntrail_slot /\
    nonoverlapping step_r ntold_slot /\ nonoverlapping step_r fuel_slot /\
    nonoverlapping step_r sgen_slot /\ nonoverlapping step_r pgen_slot /\
    nonoverlapping step_r sepm_slot /\
    nonoverlapping step_r bind_r /\ nonoverlapping step_r env_r /\
    nonoverlapping step_r trail_r /\ nonoverlapping step_r seen_r /\
    nonoverlapping step_r work_r /\ nonoverlapping step_r pairs_r /\
    nonoverlapping pat_r sp_all /\ nonoverlapping pat_r ntrail_slot /\
    nonoverlapping pat_r ntold_slot /\ nonoverlapping pat_r fuel_slot /\
    nonoverlapping pat_r sgen_slot /\ nonoverlapping pat_r pgen_slot /\
    nonoverlapping pat_r sepm_slot /\
    nonoverlapping pat_r bind_r /\ nonoverlapping pat_r env_r /\
    nonoverlapping pat_r trail_r /\ nonoverlapping pat_r seen_r /\
    nonoverlapping pat_r work_r /\ nonoverlapping pat_r pairs_r /\
    nonoverlapping lab_r sp_all /\ nonoverlapping lab_r ntrail_slot /\
    nonoverlapping lab_r ntold_slot /\ nonoverlapping lab_r fuel_slot /\
    nonoverlapping lab_r sgen_slot /\ nonoverlapping lab_r pgen_slot /\
    nonoverlapping lab_r sepm_slot /\
    nonoverlapping lab_r bind_r /\ nonoverlapping lab_r env_r /\
    nonoverlapping lab_r trail_r /\ nonoverlapping lab_r seen_r /\
    nonoverlapping lab_r work_r /\ nonoverlapping lab_r pairs_r /\
    nonoverlapping tells_r sp_all /\ nonoverlapping tells_r ntrail_slot /\
    nonoverlapping tells_r ntold_slot /\ nonoverlapping tells_r fuel_slot /\
    nonoverlapping tells_r sgen_slot /\ nonoverlapping tells_r pgen_slot /\
    nonoverlapping tells_r sepm_slot /\
    nonoverlapping tells_r bind_r /\ nonoverlapping tells_r env_r /\
    nonoverlapping tells_r trail_r /\ nonoverlapping tells_r seen_r /\
    nonoverlapping tells_r work_r /\ nonoverlapping tells_r pairs_r /\
    (~(out_fail = word 0)
     ==> nonoverlapping (out_fail, 8) sp_all /\
         nonoverlapping (out_fail, 8) ntold_slot /\
         nonoverlapping (out_fail, 8) sepm_slot /\
         nonoverlapping (out_fail, 8) step_r /\
         nonoverlapping (out_fail, 8) pat_r /\
         nonoverlapping (out_fail, 8) lab_r /\
         nonoverlapping (out_fail, 8) tells_r)`;;

let DS_NONOVERLAP_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0x1080):int64, 569) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let DS_NONOVERLAP_UNDO_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0x61):int64, 80) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let DEDUP_ASSUMS_TAC : tactic =
  fun (asl, w as gl) ->
    let seen = Hashtbl.create 256 in
    let keep_rev = List.fold_left (fun acc (lbl, th) ->
      let c = concl th in
      if Hashtbl.mem seen c then acc
      else (Hashtbl.add seen c (); (lbl, th) :: acc)) [] asl in
    (POP_ASSUM_LIST (K ALL_TAC) THEN
     MAP_EVERY (fun (lbl, th) -> LABEL_TAC lbl th) keep_rev) gl;;

let UNPACK_DS_NONOVERLAP_TAC : tactic =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ds_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `ds_nonoverlap`)) (concl th))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[dg_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `dg_nonoverlap`)) (concl th) &&
                     not (is_forall (concl th)))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[unify_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `unify_nonoverlap`)) (concl th))) THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[gc_nonoverlap; possible_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `gc_nonoverlap`)) (concl th) && not (is_forall (concl th)))) THEN
  TRY (FIRST_ASSUM (fun hnf ->
    if concl hnf = `~(out_fail:int64 = word 0)` then
      EVERY_ASSUM (fun th ->
        if is_imp (concl th) && lhand (concl th) = `~(out_fail:int64 = word 0)`
        then STRIP_ASSUME_TAC (MP th hnf)
        else ALL_TAC)
    else fail())) THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP DS_NONOVERLAP_SLICE) th
    then ASSUME_TAC (MATCH_MP DS_NONOVERLAP_SLICE th)
    else ALL_TAC) THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP DS_NONOVERLAP_UNDO_SLICE) th
    then ASSUME_TAC (MATCH_MP DS_NONOVERLAP_UNDO_SLICE th)
    else ALL_TAC) THEN
  DEDUP_ASSUMS_TAC;;

let DS_PRESERVE_MEM_EQ_TAC : tactic =
  fun (asl, w as gl) ->
    if is_eq w || is_imp w then failwith "DS_PRESERVE_MEM_EQ_TAC: not mem pred" else
    let sN = rand w in
    let mc_th = tryfind (fun (_, th) ->
      let c = concl th in
      if is_comb c && rand c = sN &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "MAYCHANGE")) c
      then th else fail()) asl in
    if can (find_term (fun t -> is_const t && fst (dest_const t) = "memory")) (concl mc_th)
    then failwith "DS_PRESERVE_MEM_EQ_TAC: memory modified" else
    let s0 = rand (rator (concl mc_th)) in
    (SUBGOAL_THEN (mk_eq (mk_comb (`read (memory:(x86state,int64->byte)component)`, sN),
                          mk_comb (`read (memory:(x86state,int64->byte)component)`, s0)))
       ASSUME_TAC THENL
     [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
             MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
             MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM; MATCH_MP_TAC SLOT_MEM_EQ_MEM;
             MATCH_MP_TAC BUCKET_MEM_EQ_MEM; MATCH_MP_TAC GUARDS_MEM_EQ_MEM;
             MATCH_MP_TAC HEADS_MAP_MEM_EQ_MEM; MATCH_MP_TAC STEP_MEM_EQ_MEM] THEN
      EXISTS_TAC s0 THEN ASM_REWRITE_TAC[]]) gl;;

let PREP_DS_LOCAL_SLOTS_TAC : tactic =
  SUBGOAL_THEN
    `word_sub (stackpointer:int64) (word 80) = word_add (word_sub stackpointer (word 88)) (word 8) /\
     word_sub (stackpointer:int64) (word 72) = word_add (word_sub stackpointer (word 88)) (word 16)`
    (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
  [CONJ_TAC THEN CONV_TAC WORD_RULE; ALL_TAC];;

let DS_PRESERVE_ONE_TAC : tactic =
  fun (asl, w as gl) ->
    let hd =
      try fst (dest_const (fst (strip_comb w)))
      with _ -> "" in
    match hd with
    | "bytes_loaded" ->
        (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) gl
    | "=" ->
        (TRY (W (fun (_, w) ->
                if can (find_term (fun t -> is_var t && fst (dest_var t) = "pc_ds")) w
                then EXPAND_TAC "pc_ds" THEN WORD_PC_TAC THEN NO_TAC
                else failwith "not pc_ds")) THEN
         TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (W (fun (_, w) ->
                if is_comb (lhs w) && is_const (fst (strip_comb (lhs w))) &&
                   fst (dest_const (fst (strip_comb (lhs w)))) = "read"
                then PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC
                else failwith "not read")) THEN
         TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> not (is_forall (concl th)) && can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC)) gl
    | "==>" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (W (fun (_, w) ->
                if lhand w = `~(out_fail:int64 = word 0)`
                then DISCH_THEN (fun hnf ->
                       ASSUME_TAC hnf THEN
                       EVERY_ASSUM (fun th ->
                         if is_imp (concl th) && lhand (concl th) = concl hnf
                         then STRIP_ASSUME_TAC (MP th hnf)
                         else ALL_TAC)) THEN
                     REWRITE_TAC [GSYM READ_COMPONENT_COMPOSE] THEN
                     RULE_ASSUM_TAC (REWRITE_RULE [GSYM READ_COMPONENT_COMPOSE]) THEN
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
                else failwith "not out_fail imp"))) gl
    | "vm_dag_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> not (is_forall (concl th)) && can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
         REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
         REPEAT CONJ_TAC THEN
         TRY (ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
         TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         W (fun (_, w) ->
           if is_forall w && can (find_term ((=) `nnodes:num`)) w then
             X_GEN_TAC `w_ds:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `40 * val (w_ds:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
           else if is_forall w && can (find_term ((=) `capbind:int32`)) w then
             X_GEN_TAC `k_ds:int64` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (k_ds:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
           else if is_forall w && can (find_term ((=) `capenv:int32`)) w then
             X_GEN_TAC `k_ds:int64` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (k_ds:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
           else if is_forall w && can (find_term ((=) `nargv:num`)) w then
             X_GEN_TAC `j_ds:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (j_ds:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
           else ALL_TAC)) gl
    | "trail_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC TRAIL_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[trail_mem] o
           check (fun th -> not (is_forall (concl th)) && can (find_term ((=) `trail_mem`)) (concl th))) THEN
         REWRITE_TAC[trail_mem] THEN X_GEN_TAC `j_ds:num` THEN DISCH_TAC THEN
         SUBGOAL_THEN `8 * j_ds + 4 <= 8 * val (captrail:int64) /\ (8 * j_ds + 4) + 4 <= 8 * val (captrail:int64)`
           STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) gl
    | "seen_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC SEEN_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
           check (fun th -> not (is_forall (concl th)) && can (find_term ((=) `seen_mem`)) (concl th))) THEN
         REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w_ds:int32` THEN DISCH_TAC THEN
         SUBGOAL_THEN `4 * val (w_ds:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) gl
    | "pairs_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         X_GEN_TAC `sl_ds:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
         SUBGOAL_THEN `16 * val (sl_ds:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
         [UNDISCH_TAC `val (sl_ds:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
         CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) gl
    | "sep_arrays_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (REWRITE_TAC[sep_arrays_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> not (is_forall (concl th)) && can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
         TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[trail_mem] o
                check (fun th -> not (is_forall (concl th)) && can (find_term ((=) `trail_mem`)) (concl th)))) THEN
         REWRITE_TAC[sep_arrays_mem; LET_DEF; LET_END_DEF] THEN
         REPEAT CONJ_TAC THEN
         TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
         TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         W (fun (_, w) ->
           if is_forall w && can (find_term ((=) `trail:int64`)) w then
             X_GEN_TAC `j_ds:num` THEN DISCH_TAC THEN
             TRY (FIRST_ASSUM (fun th ->
               let tm = concl th in
               if is_binary "<" tm && lhand tm = `j_ds:num` &&
                  is_comb (rand tm) && rator (rand tm) = `val:int64->num` &&
                  is_comb (rand (rand tm)) && rator (rand (rand tm)) = `word:num->int64`
               then let n = rand (rand (rand tm)) in
                    ASSUME_TAC (MP (SPECL [n; n] (INST_TYPE [`:64`, `:N`] VAL_WORD_LE)) (SPEC n LE_REFL))
               else fail())) THEN
             SUBGOAL_THEN `8 * j_ds + 4 <= 8 * val (captrail:int64) /\ (8 * j_ds + 4) + 4 <= 8 * val (captrail:int64)`
               STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
           else if is_forall w && can (find_term ((=) `watched:int64`)) w then
             X_GEN_TAC `v_ds:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (v_ds:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
           else if is_forall w && can (find_term ((=) `watched_env:int64`)) w then
             X_GEN_TAC `v_ds:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (v_ds:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
           else if is_forall w && can (find_term ((=) `ws:int64`)) w then
             X_GEN_TAC `wi_ds:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `8 * val (wi_ds:int32) + 4 <= 8 * nws /\ (8 * val wi_ds + 4) + 4 <= 8 * nws`
               STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
           else if is_forall w && can (find_term ((=) `ds:int64`)) w then
             X_GEN_TAC `didx_ds:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
             SUBGOAL_THEN `16 * val (didx_ds:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC
           else ALL_TAC)) gl
    | "slot_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC SLOT_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (REWRITE_TAC[slot_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         MATCH_MP_TAC SLOT_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         X_GEN_TAC `sidx_ds:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
         SUBGOAL_THEN `40 * val (sidx_ds:int32) + 40 <= 40 * nslots` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) gl
    | "bucket_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC BUCKET_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (REWRITE_TAC[bucket_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         MATCH_MP_TAC BUCKET_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         X_GEN_TAC `bi_ds:int32` THEN DISCH_TAC THEN
         SUBGOAL_THEN `16 * val (bi_ds:int32) + 16 <= 16 * nbuckets` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) gl
    | "guards_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (REWRITE_TAC[guards_mem; VAL_WORD_0; LT] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC GUARDS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (REWRITE_TAC[guards_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         MATCH_MP_TAC GUARDS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         X_GEN_TAC `gi_ds:num` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
         SUBGOAL_THEN `32 * gi_ds + 32 <= 32 * val (nguards:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) gl
    | "heads_map_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC HEADS_MAP_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         MATCH_MP_TAC HEADS_MAP_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN
         REPEAT CONJ_TAC THEN
         TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
         X_GEN_TAC `hslot_ds:int64` THEN DISCH_TAC THEN
         SUBGOAL_THEN `8 * val (hslot_ds:int64) + 8 <= 8 * val (heads_cap:int64) /\
                       4 * val (hslot_ds:int64) + 4 <= 4 * val (heads_cap:int64)` STRIP_ASSUME_TAC THENL
         [SAFE_ARITH_TAC; ALL_TAC] THEN
         CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) gl
    | "step_mem" ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (DS_PRESERVE_MEM_EQ_TAC THEN NO_TAC) THEN
         TRY (MATCH_MP_TAC STEP_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN
              CONJ_TAC THENL
              [FIRST_X_ASSUM (fun th ->
                 if not (is_forall (concl th)) && can (find_term ((=) `step_mem`)) (concl th)
                 then MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC else fail());
               ASM_REWRITE_TAC[] THEN NO_TAC]) THEN
         TRY (REWRITE_TAC[step_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         MATCH_MP_TAC STEP_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN
         REPEAT CONJ_TAC THEN
         TRY (FIRST_X_ASSUM (fun th ->
                if not (is_forall (concl th)) && can (find_term ((=) `step_mem`)) (concl th)
                then MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC else fail())) THEN
         TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
         W (fun (_, w) ->
           if is_forall w && can (find_term ((=) `pat:int64`)) w then
             X_GEN_TAC `ui_ds:num` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * ui_ds + 4 <= 4 * val (nuse:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC
           else if is_forall w && can (find_term ((=) `tells:int64`)) w then
             X_GEN_TAC `ti_ds:num` THEN DISCH_TAC THEN
             SUBGOAL_THEN `8 * ti_ds + 8 <= 8 * val (ntells:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC
           else ALL_TAC)) gl
    | _ ->
        (TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC) THEN
         TRY (STACK_MAYCHANGE_TAC `464` THEN NO_TAC)) gl;;

let DS_PRESERVE_ALL_TAC : tactic =
  REWRITE_TAC (stack_frame_rews `464`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `464`)) THEN
  REPEAT CONJ_TAC THEN DS_PRESERVE_ONE_TAC;;

let DS_SUBCALL_POST_TAC (sub_sp_nonov_tm:term) : tactic =
  SUBGOAL_THEN sub_sp_nonov_tm ASSUME_TAC THENL
  [STACK_NONOVERLAPPING_TAC `464`; ALL_TAC] THEN
  REWRITE_TAC (stack_frame_rews `464`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `464`)) THEN
  REPEAT CONJ_TAC THEN
  TRY (W (fun (_, w) ->
         if is_eq w && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "read")) w)
         then CONV_TAC WORD_RULE THEN NO_TAC
         else failwith "not word eq")) THEN
  DS_PRESERVE_ONE_TAC;;

let DS_PRESERVE_CORE_BYTES_TAC : tactic =
  UNPACK_DS_NONOVERLAP_TAC THEN
  (PRESERVE_CORE_BYTES_TAC ORELSE
   (ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
      RULE_ASSUM_TAC (fun th ->
        if concl th = `out_fail:int64 = word 0` then th
        else REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; MAYCHANGE_DROP_BYTES_0; MAYCHANGE_BYTES_0; SEQ_ID] th) THEN
      PRESERVE_CORE_BYTES_TAC;
      EVERY_ASSUM (fun th ->
        if is_imp (concl th) && lhand (concl th) = `~(out_fail:int64 = word 0)`
        then STRIP_ASSUME_TAC (MP th (ASSUME `~(out_fail:int64 = word 0)`))
        else ALL_TAC) THEN
      RULE_ASSUM_TAC (fun th ->
        if concl th = `~(out_fail:int64 = word 0)` then th
        else REWRITE_RULE[ASSUME `~(out_fail:int64 = word 0)`] th) THEN
      PRESERVE_CORE_BYTES_TAC
    ]));;

let DS_WITH_OUT_FAIL_TAC (step_tac:tactic) : tactic =
  fun (asl, w as gl) ->
    match filter (fun (_, th) ->
      is_imp (concl th) && lhand (concl th) = `~(out_fail:int64 = word 0)` &&
      can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes64")) (concl th)) asl with
    | (_, h_fail) :: _ ->
        (step_tac THEN
         W (fun (asl', _) ->
           if exists (fun (_, th) -> concl th = concl h_fail) asl'
           then ALL_TAC
           else ASSUME_TAC h_fail)) gl
    | [] -> step_tac gl;;

let X86_STEPS_TAC exec ns = DS_WITH_OUT_FAIL_TAC (X86_STEPS_TAC exec ns);;
let X86_STEP_NORM_TAC exec n = DS_WITH_OUT_FAIL_TAC (X86_STEP_NORM_TAC exec n);;
let X86_STEPS_NORM_TAC exec ns = DS_WITH_OUT_FAIL_TAC (X86_STEPS_NORM_TAC exec ns);;

let rec is_small_let_rhs tm =
  is_var tm ||
  (is_comb tm && is_const (rator tm) &&
   let nm = fst (dest_const (rator tm)) in
   (nm = "FST" || nm = "SND") && is_small_let_rhs (rand tm));;

let has_let_const tm =
  can (find_term (fun t -> is_const t && fst (dest_const t) = "LET")) tm;;

let rec PEEL_SMALL_LETS_CONV tm =
  if not (has_let_const tm) then REFL tm
  else if is_comb tm && is_comb (rator tm) &&
          is_const (rator (rator tm)) && fst (dest_const (rator (rator tm))) = "LET" then
    if is_small_let_rhs (rand tm) then
      (REWR_CONV LET_DEF THENC BETA_CONV THENC TRY_CONV (REWR_CONV LET_END_DEF) THENC
       PEEL_SMALL_LETS_CONV) tm
    else
      RAND_CONV PEEL_SMALL_LETS_CONV tm
  else
    SUB_CONV PEEL_SMALL_LETS_CONV tm;;

let PEEL_SMALL_LETS_TAC : tactic =
  CONV_TAC PEEL_SMALL_LETS_CONV THEN
  RULE_ASSUM_TAC (fun th ->
    if has_let_const (concl th) then CONV_RULE PEEL_SMALL_LETS_CONV th else th);;

(* Shared transactional rollback exit: .Lds_rollback_retry (pc + 0x1287) -> .Lds_ret (pc + 0x12aa).
   Saves rc in [rsp+16], restores vm->ntold = entry_ntold, vm->fuel = entry_fuel,
   invokes tcalc_x86_undo(vm, entry_mark) via TCALC_X86_UNDO_CORRECT, and reloads rc.
   Proves EXACT restoration of entry bind0, env0, entry_mark, tslot0, told0, entry_fuel,
   entry_ntold, and sep_mark clamp undo_sep_mark sepm_c entry_mark. *)
let TCALC_X86_DECIDE_STEP_ROLLBACK_RETRY = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap step pat lab tells guards
    nuse ntells nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask
    entry_ntold nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ fuel_en
    ask_cut pat_fn lab_fn tell_l tell_r
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 entry_fuel
    bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
    seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c
    rc rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 returnaddress stackpointer.
     trail_restores capbind capenv entry_mark ntrail_c tslot_c told_c bind0 env0 bind_c env_c /\
     (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
     (!j. j < entry_mark ==> tslot_c j = tslot0 j /\ told_c j = told0 j) /\
     ntrail_c <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\ 32 * val nguards <= 2 EXP 64 /\
     4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
     ds_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap step pat lab tells guards
                   nuse ntells nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x1287) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RAX s = rc /\
               read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
               read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel_c /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
               trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
               seen_mem seen nnodes (seen_c) s /\
               pairs_mem pairs mask (pkey_c) (pgen_c) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                              (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (\s. read RIP s = word (pc + 0x12aa) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RAX s = rc /\
               trail_restores capbind capenv entry_mark (entry_mark) (tslot0) (told0) bind0 env0 (bind0) (env0) /\
               (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
               (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
               (entry_mark) <= val captrail /\
               val (undo_sep_mark sepm_c entry_mark:int32) <= (entry_mark) /\
               (!j. j < entry_mark ==> (tslot0) j = tslot0 j /\ (told0) j = told0 j) /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (entry_mark) /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = entry_fuel /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
               read (memory :> bytes32 (word_add vm (word 220))) s = undo_sep_mark sepm_c entry_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
               trail_mem trail (entry_mark) (tslot0) (told0) s /\
               seen_mem seen nnodes (seen_c) s /\
               pairs_mem pairs mask (pkey_c) (pgen_c) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (entry_mark)) nds nws capbind capenv
                              (tslot0) (told0) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 464), 416);
                       memory :> bytes (word_add vm (word 112), 8);
                       memory :> bytes (word_add vm (word 136), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (word_add vm (word 220), 4);
                       memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[trail_restores] o
    check (fun th -> can (find_term ((=) `trail_restores`)) (concl th))) THEN
  SUBGOAL_THEN `val (undo_sep_mark (sepm_c:int32) entry_mark) <= entry_mark` ASSUME_TAC THENL
  [MP_TAC (SPECL [`sepm_c:int32`; `entry_mark:num`] UNDO_SEP_MARK_LE) THEN
   ANTS_TAC THENL [SAFE_ARITH_TAC; SIMP_TAC[]]; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x12a5`
   `\s. read RSP s = word_sub stackpointer (word 88) /\
        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = rc /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word (entry_mark) /\
        read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
        read (memory :> bytes64 (word_add vm (word 144))) s = entry_fuel /\
        read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
        read (memory :> bytes32 (word_add vm (word 220))) s = undo_sep_mark sepm_c entry_mark /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
        trail_mem trail (entry_mark) (tslot0) (told0) s /\
        seen_mem seen nnodes (seen_c) s /\
        pairs_mem pairs mask (pkey_c) (pgen_c) s /\
        sep_arrays_mem vm ds ws watched watched_env trail (word (entry_mark)) nds nws capbind capenv
                       (tslot0) (told0) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
        bucket_mem bk nbuckets bk_first s /\
        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
        step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x61`
     `\s. read RSP s = word_sub stackpointer (word 96) /\
          read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x12a5) /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = rc /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = vm /\ read RSI s = word entry_mark /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
          read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
          read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
          read (memory :> bytes64 (word_add vm (word 144))) s = entry_fuel /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
          trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
          seen_mem seen nnodes (seen_c) s /\
          pairs_mem pairs mask (pkey_c) (pgen_c) s /\
          sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                         (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
          slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
          bucket_mem bk nbuckets bk_first s /\
          guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
          heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
          step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
      UNPACK_DS_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_ds = pc + 0x1080` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x207)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 519 = pc + 4743`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (1--6) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DS_PRESERVE_ALL_TAC;
      (* Compositional CALL to TCALC_X86_UNDO_CORRECT at pc + 0x61 *)
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[trail_restores] o
        check (fun th -> can (find_term ((=) `trail_restores`)) (concl th))) THEN
      UNPACK_DS_NONOVERLAP_TAC THEN
      MP_TAC (SPECL [`pc + 0x61`; `vm:int64`; `trail:int64`; `bind_p:int64`; `env_p:int64`;
                     `entry_mark:num`; `ntrail_c:num`; `val (capbind:int32)`; `val (capenv:int32)`;
                     `tslot_c:num->int32`; `told_c:num->int32`;
                     `\v:num. (bind_c:int64->int32) (word v)`;
                     `\v:num. (env_c:int64->int32) (word v)`; `sepm_c:int32`;
                     `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x12a5):int64`]
                    TCALC_X86_UNDO_CORRECT) THEN
      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        SUBGOAL_THEN `8 * ntrail_c <= 8 * val (captrail:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN TRY SAFE_ARITH_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
        STACK_NONOVERLAPPING_TAC `464`;
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
          FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[trail_mem] o
            check (fun th -> can (find_term ((=) `trail_mem`)) (concl th))) THEN
          REPEAT CONJ_TAC THEN
          TRY (FIRST_ASSUM (ACCEPT_TAC o MATCH_MP BYTES_LOADED_CORE_UNDO)) THEN
          TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
               SUBGOAL_THEN `val (word v:int64) = v` (fun h ->
                 FIRST_ASSUM (fun th ->
                   if is_forall (concl th) && can (find_term ((=) `s:x86state`)) (concl th)
                   then MATCH_MP_TAC (REWRITE_RULE[h] (SPEC `word v:int64` th))
                   else fail()) THEN ASM_REWRITE_TAC[]) THEN
               REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC THEN NO_TAC);
          REWRITE_TAC (stack_frame_rews `464`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `MIN entry_mark ntrail_c = entry_mark` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `val (word entry_mark:int64) = entry_mark` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          REWRITE_TAC (stack_frame_rews `464`) THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `464`)) THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
          TRY (W (fun (_, w) ->
                 if is_eq w && not (can (find_term (fun t -> is_const t && fst (dest_const t) = "read")) w)
                 then CONV_TAC WORD_RULE THEN NO_TAC
                 else failwith "not word eq")) THEN
          TRY (DISCH_THEN (fun hnf ->
               ASSUME_TAC hnf THEN
               EVERY_ASSUM (fun th ->
                 if is_imp (concl th) && lhand (concl th) = concl hnf
                 then STRIP_ASSUME_TAC (MP th hnf)
                 else ALL_TAC)) THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                 check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
               REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT CONJ_TAC THEN
               TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `40 * val (w:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
                    FIRST_X_ASSUM (fun th ->
                      if is_forall (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th) &&
                         can (find_term ((=) `s1:x86state`)) (concl th)
                      then MP_TAC (SPEC `val (k:int64)` th) else fail()) THEN ANTS_TAC THENL
                    [ASM_REWRITE_TAC[]; REWRITE_TAC[WORD_VAL] THEN ASM_SIMP_TAC[]] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
                    FIRST_X_ASSUM (fun th ->
                      if is_forall (concl th) && can (find_term ((=) `env_p:int64`)) (concl th) &&
                         can (find_term ((=) `s1:x86state`)) (concl th)
                      then MP_TAC (SPEC `val (k:int64)` th) else fail()) THEN ANTS_TAC THENL
                    [ASM_REWRITE_TAC[]; REWRITE_TAC[WORD_VAL] THEN ASM_SIMP_TAC[]] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN NO_TAC) THEN
          TRY (REWRITE_TAC[trail_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
               SUBGOAL_THEN `j < ntrail_c /\ 8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val (captrail:int64)`
                 STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
               FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[trail_mem] o
                 check (fun th -> can (find_term ((=) `trail_mem`)) (concl th))) THEN
               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
                 check (fun th -> can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
               FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[trail_mem] o
                 check (fun th -> can (find_term ((=) `trail_mem`)) (concl th))) THEN
               REWRITE_TAC[sep_arrays_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT CONJ_TAC THEN
               TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
               TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `j < entry_mark /\ j < ntrail_c /\ 8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val (captrail:int64)`
                      STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `wi:int32` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `8 * val (wi:int32) + 4 <= 8 * nws /\ (8 * val wi + 4) + 4 <= 8 * nws`
                      STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `didx:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                    SUBGOAL_THEN `16 * val (didx:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN NO_TAC) THEN
          DS_PRESERVE_ALL_TAC
        ]
      ]
    ];
    (* 0x12a5 -> 0x12aa: mov 0x10(%rsp), %rax *)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
    ABBREV_TAC `pc_ds = pc + 0x1080` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x225)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 549 = pc + 4773`]; ALL_TAC] THEN
    PREP_DS_LOCAL_SLOTS_TAC THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[TRAIL_RESTORES_REFL] THEN
    REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
    DS_PRESERVE_ALL_TAC
  ]);;

(* Shared host-handoff exit: .Lds_needs_host (pc + 0x1245) -> .Lds_ret (pc + 0x12aa).
   Sets RAX = -7 (TC_NEEDS_HOST) and jumps to .Lds_rollback_retry (0x1287). *)
let TCALC_X86_DECIDE_STEP_NEEDS_HOST = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap step pat lab tells guards
    nuse ntells nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask
    entry_ntold nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ fuel_en
    ask_cut pat_fn lab_fn tell_l tell_r
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 entry_fuel
    bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
    seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c
    rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 returnaddress stackpointer.
     trail_restores capbind capenv entry_mark ntrail_c tslot_c told_c bind0 env0 bind_c env_c /\
     (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
     (!j. j < entry_mark ==> tslot_c j = tslot0 j /\ told_c j = told0 j) /\
     ntrail_c <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\ 32 * val nguards <= 2 EXP 64 /\
     4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
     ds_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap step pat lab tells guards
                   nuse ntells nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x1245) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
               read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel_c /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
               trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
               seen_mem seen nnodes (seen_c) s /\
               pairs_mem pairs mask (pkey_c) (pgen_c) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                              (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (\s. read RIP s = word (pc + 0x12aa) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RAX s = word 0xfffffffffffffff9 /\
               trail_restores capbind capenv entry_mark (entry_mark) (tslot0) (told0) bind0 env0 (bind0) (env0) /\
               (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
               (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
               (entry_mark) <= val captrail /\
               val (undo_sep_mark sepm_c entry_mark:int32) <= (entry_mark) /\
               (!j. j < entry_mark ==> (tslot0) j = tslot0 j /\ (told0) j = told0 j) /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (entry_mark) /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = entry_fuel /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
               read (memory :> bytes32 (word_add vm (word 220))) s = undo_sep_mark sepm_c entry_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
               trail_mem trail (entry_mark) (tslot0) (told0) s /\
               seen_mem seen nnodes (seen_c) s /\
               pairs_mem pairs mask (pkey_c) (pgen_c) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (entry_mark)) nds nws capbind capenv
                              (tslot0) (told0) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 464), 416);
                       memory :> bytes (word_add vm (word 112), 8);
                       memory :> bytes (word_add vm (word 136), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (word_add vm (word 220), 4);
                       memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x1287`
   `\s. read RSP s = word_sub stackpointer (word 88) /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RAX s = word 0xfffffffffffffff9 /\
        read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
        read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
        read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
        read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
        read (memory :> bytes64 (word_add vm (word 144))) s = fuel_c /\
        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
        read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
        read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
        read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
        read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
        trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
        seen_mem seen nnodes (seen_c) s /\
        pairs_mem pairs mask (pkey_c) (pgen_c) s /\
        sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                       (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
        bucket_mem bk nbuckets bk_first s /\
        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
        step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
    ABBREV_TAC `pc_ds = pc + 0x1080` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1c5)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 453 = pc + 4677`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DS_PRESERVE_ALL_TAC;
    MP_TAC (SPECL
      [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
       `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
       `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
       `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
       `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
       `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
       `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
       `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
       `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
       `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
       `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
       `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
       `ws_diseq:int32->int32`; `ws_next:int32->int32`;
       `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
       `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
       `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
       `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
       `tell_l:num->int32`; `tell_r:num->int32`;
       `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
       `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
       `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
       `bind_c:int64->int32`; `env_c:int64->int32`; `ntrail_c:num`; `tslot_c:num->int32`; `told_c:num->int32`; `sepm_c:int32`;
       `fail_c:int64`; `seengen_c:int32`; `seen_c:int32->int32`;
       `pairgen_c:int32`; `pkey_c:int64->int64`; `pgen_c:int64->int32`; `fuel_c:int64`;
       `word 0xfffffffffffffff9:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
       `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
      TCALC_X86_DECIDE_STEP_ROLLBACK_RETRY) THEN
    ASM_REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN ACCEPT_TAC
  ]);;

(* Shared .Lds_check_rc (pc + 0x1238) -> .Lds_ret (pc + 0x12aa).
   Dispatches rc = 0 -> .Lds_unsolvable, rc = -2 -> .Lds_budget, else -> .Lds_rollback_retry. *)
let TCALC_X86_DECIDE_STEP_CHECK_RC = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap step pat lab tells guards
    nuse ntells nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask
    entry_ntold nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ fuel_en
    ask_cut pat_fn lab_fn tell_l tell_r
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 entry_fuel
    bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
    seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c
    rc rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 returnaddress stackpointer.
     trail_restores capbind capenv entry_mark ntrail_c tslot_c told_c bind0 env0 bind_c env_c /\
     (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
     (!k:int64. val k < val capbind /\ ~(bind_c k = word 0) ==> val (bind_c k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_c k = word 0) ==> val (env_c k) < nnodes) /\
     (!j. j < entry_mark ==> tslot_c j = tslot0 j /\ told_c j = told0 j) /\
     ntrail_c <= val (captrail:int64) /\
     val (sepm_c:int32) <= ntrail_c /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\ 32 * val nguards <= 2 EXP 64 /\
     4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
     ds_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap step pat lab tells guards
                   nuse ntells nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x1238) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RAX s = rc /\
               read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
               read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel_c /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
               trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
               seen_mem seen nnodes (seen_c) s /\
               pairs_mem pairs mask (pkey_c) (pgen_c) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                              (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (\s. let res = ds_check_rc_result rc bind0 env0 entry_mark tslot0 told0 entry_fuel
                           bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
                           seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c in
               let rc' = FST res in
               let bind' = FST (SND res) in
               let env' = FST (SND (SND res)) in
               let ntrail' = FST (SND (SND (SND res))) in
               let tslot' = FST (SND (SND (SND (SND res)))) in
               let told' = FST (SND (SND (SND (SND (SND res))))) in
               let sepm' = FST (SND (SND (SND (SND (SND (SND res)))))) in
               let fail' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
               let seengen' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
               let seen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
               let pairgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
               let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
               let pgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               read RIP s = word (pc + 0x12aa) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RAX s = rc' /\
               trail_restores capbind capenv entry_mark (ntrail') (tslot') (told') bind0 env0 (bind') (env') /\
               (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
               (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
               (ntrail') <= val captrail /\
               val (sepm':int32) <= (ntrail') /\
               (!j. j < entry_mark ==> (tslot') j = tslot0 j /\ (told') j = told0 j) /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail') /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail') /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen' /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sepm' /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind' env' argv_fn s /\
               trail_mem trail (ntrail') (tslot') (told') s /\
               seen_mem seen nnodes (seen') s /\
               pairs_mem pairs mask (pkey') (pgen') s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail')) nds nws capbind capenv
                              (tslot') (told') watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 464), 416);
                       memory :> bytes (word_add vm (word 112), 8);
                       memory :> bytes (word_add vm (word 136), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (word_add vm (word 220), 4);
                       memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; ds_check_rc_result; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_CASES_TAC `rc:int64 = word 0` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
    UNPACK_DS_NONOVERLAP_TAC THEN
    ABBREV_TAC `pc_ds = pc + 0x1080` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1b8)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 440 = pc + 4664`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
    X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL; WORD_ZX_0] THEN
    DS_PRESERVE_ALL_TAC;
    ASM_CASES_TAC `rc:int64 = word 0xfffffffffffffffe` THENL [
      SUBGOAL_THEN `~(word 0xfffffffffffffffe:int64 = word 0)` ASSUME_TAC THENL
      [CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
      UNPACK_DS_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_ds = pc + 0x1080` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1b8)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 440 = pc + 4664`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--4) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (5--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DS_PRESERVE_ALL_TAC;
      (* Rollback and retry: 0x1238 -> 0x1287 -> TCALC_X86_DECIDE_STEP_ROLLBACK_RETRY *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x1287`
       `\s. read RSP s = word_sub stackpointer (word 88) /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RAX s = rc /\
            read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
            read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
            read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
            read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel_c /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
            read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
            trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
            seen_mem seen nnodes (seen_c) s /\
            pairs_mem pairs mask (pkey_c) (pgen_c) s /\
            sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                           (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
            slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
            bucket_mem bk nbuckets bk_first s /\
            guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
            heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
            step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0x1080` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1b8)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 440 = pc + 4664`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC [5] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        DS_PRESERVE_ALL_TAC;
        MP_TAC (SPECL
          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
           `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
           `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
           `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
           `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
           `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
           `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
           `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
           `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
           `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
           `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
           `tell_l:num->int32`; `tell_r:num->int32`;
           `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
           `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
           `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
           `bind_c:int64->int32`; `env_c:int64->int32`; `ntrail_c:num`; `tslot_c:num->int32`; `told_c:num->int32`; `sepm_c:int32`;
           `fail_c:int64`; `seengen_c:int32`; `seen_c:int32->int32`;
           `pairgen_c:int32`; `pkey_c:int64->int64`; `pgen_c:int64->int32`; `fuel_c:int64`;
           `rc:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
           `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
          TCALC_X86_DECIDE_STEP_ROLLBACK_RETRY) THEN
        ASM_REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN ACCEPT_TAC
      ]
    ]
  ]);;

(* Shared guard-failure / budget / rollback-retry tail from .Lds_guard_fail (0x1267) /
   .Lds_budget (0x1277) / .Lds_rollback_retry (0x1287) -> .Lds_ret (0x12aa),
   starting at either 0x1175 (AskAfterTells) or 0x11d1 (AskBeforeTells) when rcG <> 1. *)
let mk_guards_exit_thm off_hex off_dec =
  let goal = subst [mk_small_numeral off_dec, `off__:num`]
   `!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap step pat lab tells guards
    nuse ntells nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask
    entry_ntold nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ fuel_en
    ask_cut pat_fn lab_fn tell_l tell_r
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 entry_fuel
    bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
    seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c
    rc rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 returnaddress stackpointer.
       trail_restores capbind capenv entry_mark ntrail_c tslot_c told_c bind0 env0 bind_c env_c /\
       (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
       (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
       (!k:int64. val k < val capbind /\ ~(bind_c k = word 0) ==> val (bind_c k) < nnodes) /\
       (!k:int64. val k < val capenv /\ ~(env_c k = word 0) ==> val (env_c k) < nnodes) /\
       (!j. j < entry_mark ==> tslot_c j = tslot0 j /\ told_c j = told0 j) /\
       ntrail_c <= val (captrail:int64) /\
       val (sepm_c:int32) <= ntrail_c /\
       val (captrail:int64) < 2 EXP 32 /\
       val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
       nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
       nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
       4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
       8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
       16 * (val mask + 1) <= 2 EXP 64 /\
       16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
       40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
       8 * val heads_cap <= 2 EXP 64 /\ 32 * val nguards <= 2 EXP 64 /\
       4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
       ds_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                     ds ws watched watched_env sl bk
                     heads_key heads_val heads_cap step pat lab tells guards
                     nuse ntells nguards out_fail
                     nnodes nargv capbind capenv captrail capwork mask
                     nds nws nslots nbuckets stackpointer
       ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                 read RIP s = word (pc + off__) /\
                 read RSP s = word_sub stackpointer (word 88) /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RAX s = rc /\
                 read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                 read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
                 read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                 read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                 read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
                 read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 144))) s = fuel_c /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
                 read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                 read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                 read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                 read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
                 vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                            kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
                 trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
                 seen_mem seen nnodes (seen_c) s /\
                 pairs_mem pairs mask (pkey_c) (pgen_c) s /\
                 sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                                (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                 slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                 bucket_mem bk nbuckets bk_first s /\
                 guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                 heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                 step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
            (\s. let res = ds_guards_exit_result rc bind0 env0 entry_mark tslot0 told0 entry_fuel
                             bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
                             seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c in
                 let rc' = FST res in
                 let bind' = FST (SND res) in
                 let env' = FST (SND (SND res)) in
                 let ntrail' = FST (SND (SND (SND res))) in
                 let tslot' = FST (SND (SND (SND (SND res)))) in
                 let told' = FST (SND (SND (SND (SND (SND res))))) in
                 let sepm' = FST (SND (SND (SND (SND (SND (SND res)))))) in
                 let fail' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
                 let seengen' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
                 let seen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
                 let pairgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
                 let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
                 let pgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                 let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
                 read RIP s = word (pc + 0x12aa) /\
                 read RSP s = word_sub stackpointer (word 88) /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RAX s = rc' /\
                 trail_restores capbind capenv entry_mark (ntrail') (tslot') (told') bind0 env0 (bind') (env') /\
                 (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
                 (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
                 (ntrail') <= val captrail /\
                 val (sepm':int32) <= (ntrail') /\
                 (!j. j < entry_mark ==> (tslot') j = tslot0 j /\ (told') j = told0 j) /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail') /\
                 read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail') /\
                 read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                 read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                 read (memory :> bytes32 (word_add vm (word 168))) s = seengen' /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
                 read (memory :> bytes32 (word_add vm (word 220))) s = sepm' /\
                 vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                            kind_fn flags_fn nargs_fn args_fn val_fn bind' env' argv_fn s /\
                 trail_mem trail (ntrail') (tslot') (told') s /\
                 seen_mem seen nnodes (seen') s /\
                 pairs_mem pairs mask (pkey') (pgen') s /\
                 sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail')) nds nws capbind capenv
                                (tslot') (told') watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                 slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                 bucket_mem bk nbuckets bk_first s /\
                 guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                 heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                 step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 464), 416);
                       memory :> bytes (word_add vm (word 112), 8);
                       memory :> bytes (word_add vm (word 136), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (word_add vm (word 220), 4);
                       memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv)] ,,
            MAYCHANGE [events])` in
  let rel = off_dec - 0x1080 in
  let rip_eq_th = ARITH_RULE
    (mk_eq (mk_binop `(+):num->num->num`
              (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral 0x1080))
              (mk_small_numeral rel),
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off_dec))) in
  let set_rip_tac =
    SUBGOAL_THEN (mk_eq (`read RIP s0`,
                         mk_comb (`word:num->int64`,
                                  mk_binop `(+):num->num->num` `pc_ds:num` (mk_small_numeral rel))))
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[rip_eq_th]; ALL_TAC] in
  prove(goal,
    REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; ds_guards_exit_result; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
    ASM_CASES_TAC `rc:int64 = word 0` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
      UNPACK_DS_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_ds = pc + 0x1080` THEN set_rip_tac THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--5) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DS_PRESERVE_ALL_TAC;
      ASM_CASES_TAC `rc:int64 = word 0xfffffffffffffffe` THENL [
        SUBGOAL_THEN `~(word 0xfffffffffffffffe:int64 = word 0)` ASSUME_TAC THENL
        [CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
        UNPACK_DS_NONOVERLAP_TAC THEN
        ABBREV_TAC `pc_ds = pc + 0x1080` THEN set_rip_tac THEN
        X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (5--7) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        DS_PRESERVE_ALL_TAC;
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x1287`
         `\s. read RSP s = word_sub stackpointer (word 88) /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RAX s = rc /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel_c /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
              read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
              trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
              seen_mem seen nnodes (seen_c) s /\
              pairs_mem pairs mask (pkey_c) (pgen_c) s /\
              sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                             (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s /\
              guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
              heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
              step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
          ABBREV_TAC `pc_ds = pc + 0x1080` THEN set_rip_tac THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC [5] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          DS_PRESERVE_ALL_TAC;
          MP_TAC (SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
             `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
             `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
             `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
             `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
             `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
             `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
             `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
             `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
             `ws_diseq:int32->int32`; `ws_next:int32->int32`;
             `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
             `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
             `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
             `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
             `tell_l:num->int32`; `tell_r:num->int32`;
             `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
             `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
             `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
             `bind_c:int64->int32`; `env_c:int64->int32`; `ntrail_c:num`; `tslot_c:num->int32`; `told_c:num->int32`; `sepm_c:int32`;
             `fail_c:int64`; `seengen_c:int32`; `seen_c:int32->int32`;
             `pairgen_c:int32`; `pkey_c:int64->int64`; `pgen_c:int64->int32`; `fuel_c:int64`;
             `rc:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
             `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
            TCALC_X86_DECIDE_STEP_ROLLBACK_RETRY) THEN
          ASM_REWRITE_TAC[SOME_FLAGS] THEN DISCH_THEN ACCEPT_TAC
        ]
      ]
    ]);;

let TCALC_X86_DECIDE_STEP_GUARDS_EXIT_AFTER = mk_guards_exit_thm "0x1175" 0x1175;;
let TCALC_X86_DECIDE_STEP_GUARDS_EXIT_BT = mk_guards_exit_thm "0x11d1" 0x11d1;;

(* Parameterized sequential unification loop verifier covering all 3 loops:
   - .Lds_use_loop         (is_use=true,  0x10ba, ret=0x10db, exit=0x10eb)
   - .Lds_after_tells_loop (is_use=false, 0x1106, ret=0x1124, exit=0x1134)
   - .Lds_bt_tells_loop    (is_use=false, 0x1201, ret=0x121f, exit=0x122b)
   Composes TCALC_X86_UNIFY_CORRECT, TRAIL_RESTORES_TRANS, and TCALC_X86_DECIDE_STEP_CHECK_RC. *)
let DROP_ENSURES_IH_TAC : tactic =
  REPEAT (FIRST_X_ASSUM (fun th ->
    if is_forall (concl th) &&
       can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)
    then ALL_TAC else fail()));;

let mk_unify_loop_thm is_use loop_off ret_off exit_off =
  let a_tm = if is_use then `pat_fn:num->int32` else `tell_l:num->int32` in
  let b_tm = if is_use then `lab_fn:num->int32` else `tell_r:num->int32` in
  let n_tm = if is_use then `nuse:int64` else `ntells:int64` in
  let loop_rel = loop_off - 0x1080 in
  let ret_rel = ret_off - 0x1080 in
  let gvars, gbody = strip_forall
   `!cnt pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
      heads_key heads_val heads_cap step pat lab tells guards
      nuse ntells nguards out_fail
      nnodes nargv capbind capenv captrail capwork mask
      entry_ntold nds nws nslots nbuckets
      plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ fuel_en
      deref_d acyc_d usteps
      ask_cut pat_fn lab_fn tell_l tell_r
      g_kind g_space g_a g_b g_num g_bk g_ho
      bind0 env0 entry_mark tslot0 told0 entry_fuel
      i bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
      seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c
      rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 returnaddress stackpointer.
       i + cnt = val nbnd__ /\
       unify_seq_halts cnt nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                       capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                       afn__ bfn__ i bind_c env_c ntrail_c tslot_c told_c
                       seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c /\
       trail_restores capbind capenv entry_mark ntrail_c tslot_c told_c bind0 env0 bind_c env_c /\
       (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
       (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
       (!k:int64. val k < val capbind /\ ~(bind_c k = word 0) ==> val (bind_c k) < nnodes) /\
       (!k:int64. val k < val capenv /\ ~(env_c k = word 0) ==> val (env_c k) < nnodes) /\
       (!j. j < entry_mark ==> tslot_c j = tslot0 j /\ told_c j = told0 j) /\
       ntrail_c <= val (captrail:int64) /\
       val (sepm_c:int32) <= ntrail_c /\
       val (captrail:int64) < 2 EXP 32 /\
       val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
       nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
       nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
       4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
       8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
       16 * (val mask + 1) <= 2 EXP 64 /\
       16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
       40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
       8 * val heads_cap <= 2 EXP 64 /\ 32 * val nguards <= 2 EXP 64 /\
       4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
       ds_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                     ds ws watched watched_env sl bk
                     heads_key heads_val heads_cap step pat lab tells guards
                     nuse ntells nguards out_fail
                     nnodes nargv capbind capenv captrail capwork mask
                     nds nws nslots nbuckets stackpointer
       ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                 read RIP s = word (pc + loop_off__) /\
                 read RSP s = word_sub stackpointer (word 88) /\
                 read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word i /\
                 read (memory :> bytes64 (word_sub stackpointer (word 80))) s = nbnd__ /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                 read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
                 read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                 read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                 read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
                 read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                 read (memory :> bytes64 (word_add vm (word 144))) s = fuel_c /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
                 read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                 read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                 read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                 read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
                 vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                            kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
                 trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
                 seen_mem seen nnodes (seen_c) s /\
                 pairs_mem pairs mask (pkey_c) (pgen_c) s /\
                 sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                                (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                 slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                 bucket_mem bk nbuckets bk_first s /\
                 guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                 heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                 step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
            (\s. let seq = unify_seq_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                         capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                                         afn__ bfn__ i bind_c env_c ntrail_c tslot_c told_c
                                         seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c in
                 let rc_s = FST seq in
                 let bind_s = FST (SND seq) in
                 let env_s = FST (SND (SND seq)) in
                 let ntrail_s = FST (SND (SND (SND seq))) in
                 let tslot_s = FST (SND (SND (SND (SND seq)))) in
                 let told_s = FST (SND (SND (SND (SND (SND seq))))) in
                 let seengen_s = FST (SND (SND (SND (SND (SND (SND seq)))))) in
                 let seen_s = FST (SND (SND (SND (SND (SND (SND (SND seq))))))) in
                 let pairgen_s = FST (SND (SND (SND (SND (SND (SND (SND (SND seq)))))))) in
                 let pkey_s = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND seq))))))))) in
                 let pgen_s = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND seq)))))))))) in
                 let fuel_s = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND seq)))))))))) in
                 let out = if rc_s = word 1 then
                             (word 1:int64, bind_s, env_s, ntrail_s, tslot_s, told_s, sepm_c, fail_c,
                              seengen_s, seen_s, pairgen_s, pkey_s, pgen_s, fuel_s)
                           else
                             ds_check_rc_result rc_s bind0 env0 entry_mark tslot0 told0 entry_fuel
                                                bind_s env_s ntrail_s tslot_s told_s sepm_c fail_c
                                                seengen_s seen_s pairgen_s pkey_s pgen_s fuel_s in
                 let rc' = FST out in
                 let bind' = FST (SND out) in
                 let env' = FST (SND (SND out)) in
                 let ntrail' = FST (SND (SND (SND out))) in
                 let tslot' = FST (SND (SND (SND (SND out)))) in
                 let told' = FST (SND (SND (SND (SND (SND out))))) in
                 let sepm' = FST (SND (SND (SND (SND (SND (SND out)))))) in
                 let fail' = FST (SND (SND (SND (SND (SND (SND (SND out))))))) in
                 let seengen' = FST (SND (SND (SND (SND (SND (SND (SND (SND out)))))))) in
                 let seen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND out))))))))) in
                 let pairgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND out)))))))))) in
                 let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND out))))))))))) in
                 let pgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND out)))))))))))) in
                 let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND out)))))))))))) in
                 read RIP s = word (if rc_s = word 1 then pc + exit_off__ else pc + 0x12aa) /\
                 read RSP s = word_sub stackpointer (word 88) /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 (rc_s = word 1 ==> read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                                    read R13 s = word entry_mark /\ read R14 s = entry_fuel /\
                                    read R15 s = entry_ntold /\
                                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                                    read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                    read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                                    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ) /\
                 (~(rc_s = word 1) ==> read RAX s = rc') /\
                 trail_restores capbind capenv entry_mark (ntrail') (tslot') (told') bind0 env0 (bind') (env') /\
                 (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
                 (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
                 (ntrail') <= val captrail /\
                 val (sepm':int32) <= (ntrail') /\
                 (!j. j < entry_mark ==> (tslot') j = tslot0 j /\ (told') j = told0 j) /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail') /\
                 read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail') /\
                 read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                 read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                 read (memory :> bytes32 (word_add vm (word 168))) s = seengen' /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
                 read (memory :> bytes32 (word_add vm (word 220))) s = sepm' /\
                 vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                            kind_fn flags_fn nargs_fn args_fn val_fn bind' env' argv_fn s /\
                 trail_mem trail (ntrail') (tslot') (told') s /\
                 seen_mem seen nnodes (seen') s /\
                 pairs_mem pairs mask (pkey') (pgen') s /\
                 sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail')) nds nws capbind capenv
                                (tslot') (told') watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                 slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                 bucket_mem bk nbuckets bk_first s /\
                 guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                 heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                 step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (word_sub stackpointer (word 464), 416);
                        memory :> bytes (word_add vm (word 112), 8);
                        memory :> bytes (word_add vm (word 136), 8);
                        memory :> bytes (word_add vm (word 144), 8);
                        memory :> bytes (word_add vm (word 168), 4);
                        memory :> bytes (word_add vm (word 172), 4);
                        memory :> bytes (word_add vm (word 220), 4);
                        memory :> bytes (bind_p, 4 * val capbind);
                        memory :> bytes (env_p, 4 * val capenv);
                        memory :> bytes (trail, 8 * val captrail);
                        memory :> bytes (seen, 4 * nnodes);
                        memory :> bytes (work, 4 * val capwork);
                        memory :> bytes (pairs, 16 * (val mask + 1))] ,,
             MAYCHANGE [events])` in
  let goal = list_mk_forall (gvars, subst
    [mk_small_numeral loop_off, `loop_off__:num`;
     mk_small_numeral exit_off, `exit_off__:num`;
     a_tm, `afn__:num->int32`;
     b_tm, `bfn__:num->int32`;
     n_tm, `nbnd__:int64`] gbody) in
  let loop_rip_th = ARITH_RULE
    (mk_eq (mk_binop `(+):num->num->num`
              (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral 0x1080))
              (mk_small_numeral loop_rel),
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral loop_off))) in
  let ret_rip_th = ARITH_RULE
    (mk_eq (mk_binop `(+):num->num->num`
              (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral 0x1080))
              (mk_small_numeral ret_rel),
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_off))) in
  let set_loop_rip_tac =
    SUBGOAL_THEN (mk_eq (`read RIP s0`,
                         mk_comb (`word:num->int64`,
                                  mk_binop `(+):num->num->num` `pc_ds:num` (mk_small_numeral loop_rel))))
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[loop_rip_th]; ALL_TAC] in
  let set_ret_rip_tac =
    SUBGOAL_THEN (mk_eq (`read RIP s0`,
                         mk_comb (`word:num->int64`,
                                  mk_binop `(+):num->num->num` `pc_ds:num` (mk_small_numeral ret_rel))))
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ret_rip_th]; ALL_TAC] in
  let ret_pc_tm = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral ret_off) in
  let loop_pc_tm = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral loop_off) in
  let step_setup_tac =
    if is_use then
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--3) THEN
      NORM_STACK_ASSUMS_TAC THEN
      RESOLVE_RIP_TAC[WORD_VAL; CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP; GSYM NOT_LT; NOT_LE] THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (4--8) THEN
      X86_STEP_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC 9
    else
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--3) THEN
      NORM_STACK_ASSUMS_TAC THEN
      RESOLVE_RIP_TAC[WORD_VAL; CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP; GSYM NOT_LT; NOT_LE] THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (4--7) THEN
      X86_STEP_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC 8 in
  prove(goal,
    (INDUCT_TAC THEN REPEAT GEN_TAC THEN
     REWRITE_TAC[SOME_FLAGS; unify_seq_aux; unify_seq_halts; LET_DEF; LET_END_DEF; FST; SND] THEN
     STRIP_TAC) THENL [
      (* Base case rem = 0: i = val nbnd -> jae taken -> jump to exit_off *)
      SUBGOAL_THEN (mk_eq (mk_comb (`word:num->int64`, `i:num`), n_tm)) ASSUME_TAC THENL
      [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `i < 2 EXP 64` (fun h -> SIMP_TAC[MOD_LT; h] THEN SAFE_ARITH_TAC) THEN
       MP_TAC (SPEC n_tm VAL_BOUND_64) THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
      UNPACK_DS_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_ds = pc + 0x1080` THEN set_loop_rip_tac THEN
      PREP_DS_LOCAL_SLOTS_TAC THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--3) THEN
      NORM_STACK_ASSUMS_TAC THEN
      RESOLVE_RIP_TAC[WORD_VAL; CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP; GSYM NOT_LT; NOT_LE; LE_REFL] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s3 = read memory s0` ASSUME_TAC THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
      DS_PRESERVE_ALL_TAC;
      (* Step case SUC rem: i < val nbnd -> CALL unify -> branch on rc1 = 1 *)
      ABBREV_TAC (subst [a_tm, `afn__:num->int32`; b_tm, `bfn__:num->int32`]
        `r1 = unify_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                         capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                         (usteps ((afn__:num->int32) (i:num)) ((bfn__:num->int32) i)) (afn__ i) (bfn__ i)
                         bind_c env_c ntrail_c tslot_c told_c
                         seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c`) THEN
      ABBREV_TUPLE_TAC "r1" ["rc1"; "bind1"; "env1"; "ntrail1"; "tslot1"; "told1";
                             "seengen1"; "seen1"; "pairgen1"; "pkey1"; "pgen1"; "fuel1"] THEN
      SUBGOAL_THEN (mk_binop `(<):num->num->bool` `i:num` (mk_comb (`val:int64->num`, n_tm))) ASSUME_TAC THENL
      [SAFE_ARITH_TAC; ALL_TAC] THEN
      ENSURES_SEQUENCE_TAC ret_pc_tm
       (subst [n_tm, `nbnd__:int64`] `\s. read RSP s = word_sub stackpointer (word 88) /\
             read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word i /\
             read (memory :> bytes64 (word_sub stackpointer (word 80))) s = nbnd__ /\
             read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
             read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
             read (memory :> bytes64 stackpointer) s = returnaddress /\
             read RAX s = rc1 /\
             read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
             read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
             trail_restores capbind capenv entry_mark (ntrail1) (tslot1) (told1) bind0 env0 (bind1) (env1) /\
             (!k:int64. val k < val capbind /\ ~(bind1 k = word 0) ==> val (bind1 k) < nnodes) /\
             (!k:int64. val k < val capenv /\ ~(env1 k = word 0) ==> val (env1 k) < nnodes) /\
             (ntrail1) <= val captrail /\
             val (sepm_c:int32) <= (ntrail1) /\
             (!j. j < entry_mark ==> (tslot1) j = tslot0 j /\ (told1) j = told0 j) /\
             (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
             read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
             read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
             read (memory :> bytes64 (word_add vm (word 48))) s = work /\
             read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
             read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
             read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
             read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail1) /\
             read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
             read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
             read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
             read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
             read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
             read (memory :> bytes32 (word_add vm (word 168))) s = seengen1 /\
             read (memory :> bytes32 (word_add vm (word 172))) s = pairgen1 /\
             read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
             read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
             read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
             read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
             vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                        kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
             trail_mem trail (ntrail1) (tslot1) (told1) s /\
             seen_mem seen nnodes (seen1) s /\
             pairs_mem pairs mask (pkey1) (pgen1) s /\
             sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail1)) nds nws capbind capenv
                            (tslot1) (told1) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
             slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
             bucket_mem bk nbuckets bk_first s /\
             guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
             heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
             step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s`) THEN
      CONJ_TAC THENL [
        (* Phase 1: setup args & CALL tcalc_x86_unify at pc + 0x5f1 *)
        ENSURES_SEQUENCE_TAC `pc + 0x5f1`
         (subst [n_tm, `nbnd__:int64`; a_tm, `afn__:num->int32`; b_tm, `bfn__:num->int32`;
                 ret_pc_tm, `ret_pc__:num`] `\s. read RSP s = word_sub stackpointer (word 96) /\
               read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word ret_pc__ /\
               read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word i /\
               read (memory :> bytes64 (word_sub stackpointer (word 80))) s = nbnd__ /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = vm /\ read ESI s = (afn__:num->int32) (i:num) /\ read EDX s = (bfn__:num->int32) i /\
               read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
               read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail_c) /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel_c /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen_c /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen_c /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_c env_c argv_fn s /\
               trail_mem trail (ntrail_c) (tslot_c) (told_c) s /\
               seen_mem seen nnodes (seen_c) s /\
               pairs_mem pairs mask (pkey_c) (pgen_c) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail_c)) nds nws capbind capenv
                              (tslot_c) (told_c) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s`) THEN
        CONJ_TAC THENL [
          DROP_ENSURES_IH_TAC THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
          UNPACK_DS_NONOVERLAP_TAC THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
            check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
          SUBGOAL_THEN `val (word i:int64) = i` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
           MP_TAC (SPEC n_tm VAL_BOUND_64) THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          FIRST_ASSUM (fun th ->
            if is_forall (concl th) && can (find_term ((=) a_tm)) (concl th) &&
               can (find_term ((=) `s0:x86state`)) (concl th)
            then FIRST_ASSUM (fun hi ->
                   if concl hi = mk_binop `(<):num->num->bool` `i:num` (mk_comb (`val:int64->num`, n_tm))
                   then STRIP_ASSUME_TAC (MP (SPEC `i:num` th) hi)
                   else fail())
            else fail()) THEN
          (if is_use then
             SUBGOAL_THEN `read (memory :> bytes32 (word_add pat (word (4 * val (word i:int64))))) s0 = (pat_fn:num->int32) i /\
                           read (memory :> bytes32 (word_add lab (word (4 * val (word i:int64))))) s0 = (lab_fn:num->int32) i`
               STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]
           else
             SUBGOAL_THEN `read (memory :> bytes32 (word_add tells (word (8 * val (word i:int64))))) s0 = (tell_l:num->int32) i /\
                           read (memory :> bytes32 (word_add tells (word (8 * val (word i:int64) + 4)))) s0 = (tell_r:num->int32) i /\
                           read (memory :> bytes32 (word_add tells (word (8 * i + 4)))) s0 = (tell_r:num->int32) i`
               STRIP_ASSUME_TAC THENL
             [SUBGOAL_THEN `word_add (tells:int64) (word (8 * i + 4)) = word_add (word_add tells (word (8 * i))) (word 4)`
                (fun h -> ASM_REWRITE_TAC[h]) THEN CONV_TAC WORD_RULE; ALL_TAC]) THEN
          ABBREV_TAC `pc_ds = pc + 0x1080` THEN set_loop_rip_tac THEN
          PREP_DS_LOCAL_SLOTS_TAC THEN
          step_setup_tac THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[ESI; EDX; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX; bottom_32; bottomhalf; READ_SUBWORD;
                          WORD_SUBWORD_ZX32; WORD_SUBWORD_0_32; WORD_ZX_32_64_32; WORD_4_SHL_DS; WORD_8_SHL_DS;
                          WORD_ADD_ASSOC] THEN
          DS_PRESERVE_ALL_TAC;
          (* Compositional CALL to TCALC_X86_UNIFY_CORRECT *)
          DROP_ENSURES_IH_TAC THEN
          UNPACK_DS_NONOVERLAP_TAC THEN
          MP_TAC (SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
             `capwork:int64`; `mask:int64`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `deref_d:(int64->int32)->(int64->int32)->int32->num`;
             `acyc_d:(int64->int32)->(int64->int32)->num->num`;
             `fuel_en:int32`; `sepm_c:int32`;
             mk_comb (mk_comb (`usteps:int32->int32->num`, mk_comb (a_tm, `i:num`)), mk_comb (b_tm, `i:num`));
             mk_comb (a_tm, `i:num`); mk_comb (b_tm, `i:num`);
             `bind_c:int64->int32`; `env_c:int64->int32`; `ntrail_c:num`;
             `tslot_c:num->int32`; `told_c:num->int32`;
             `seengen_c:int32`; `seen_c:int32->int32`; `pairgen_c:int32`;
             `pkey_c:int64->int64`; `pgen_c:int64->int32`; `fuel_c:int64`;
             `word_sub (stackpointer:int64) (word 96)`; mk_comb (`word:num->int64`, ret_pc_tm)]
            TCALC_X86_UNIFY_CORRECT) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 144) =
                          word_sub stackpointer (word 240)` SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
            REWRITE_TAC (stack_frame_rews `464`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 144) =
                          word_sub stackpointer (word 240)` SUBST_ALL_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
            SUBGOAL_THEN `trail_restores capbind capenv entry_mark ntrail1 tslot1 told1 bind0 env0 bind1 env1 /\
                          val (sepm_c:int32) <= ntrail1 /\
                          (!j. j < entry_mark ==> tslot1 j = tslot0 j /\ told1 j = told0 j)` STRIP_ASSUME_TAC THENL [
              REPEAT CONJ_TAC THENL [
                MATCH_MP_TAC TRAIL_RESTORES_TRANS THEN
                MAP_EVERY EXISTS_TAC [`ntrail_c:num`; `tslot_c:num->int32`; `told_c:num->int32`;
                                      `bind_c:int64->int32`; `env_c:int64->int32`] THEN
                ASM_REWRITE_TAC[];
                EVERY_ASSUM (fun th ->
                  if can (find_term ((=) `trail_restores`)) (concl th)
                  then STRIP_ASSUME_TAC (REWRITE_RULE[trail_restores] th)
                  else ALL_TAC) THEN SAFE_ARITH_TAC;
                X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                EVERY_ASSUM (fun th ->
                  if can (find_term ((=) `trail_restores`)) (concl th)
                  then STRIP_ASSUME_TAC (REWRITE_RULE[trail_restores] th)
                  else ALL_TAC) THEN
                SUBGOAL_THEN `j:num < ntrail_c` ASSUME_TAC THENL [SAFE_ARITH_TAC; ASM_SIMP_TAC[]]
              ];
              ALL_TAC
            ] THEN
            SUBGOAL_THEN `val (word ntrail1:int64) = ntrail1` ASSUME_TAC THENL
            [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            DS_SUBCALL_POST_TAC
              `nonoverlapping (word_sub (stackpointer:int64) (word 88), 96)
                              (word_sub stackpointer (word 240), 144)`
          ]
        ];
        (* Phase 2: at ret_off, branch on rc1 = word 1 *)
        ASM_CASES_TAC `rc1:int64 = word 1` THENL [
          (* rc1 = 1 -> incq (%rsp); jmp loop_off -> IH at rem, i + 1 *)
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC loop_pc_tm
           (subst [n_tm, `nbnd__:int64`] `\s. read RSP s = word_sub stackpointer (word 88) /\
                 read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word (i + 1) /\
                 read (memory :> bytes64 (word_sub stackpointer (word 80))) s = nbnd__ /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                 read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                 trail_restores capbind capenv entry_mark (ntrail1) (tslot1) (told1) bind0 env0 (bind1) (env1) /\
                 (!k:int64. val k < val capbind /\ ~(bind1 k = word 0) ==> val (bind1 k) < nnodes) /\
                 (!k:int64. val k < val capenv /\ ~(env1 k = word 0) ==> val (env1 k) < nnodes) /\
                 (ntrail1) <= val captrail /\
                 val (sepm_c:int32) <= (ntrail1) /\
                 (!j. j < entry_mark ==> (tslot1) j = tslot0 j /\ (told1) j = told0 j) /\
                 (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
                 read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                 read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                 read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail1) /\
                 read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                 read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 168))) s = seengen1 /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen1 /\
                 read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                 read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                 read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                 read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
                 vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                            kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
                 trail_mem trail (ntrail1) (tslot1) (told1) s /\
                 seen_mem seen nnodes (seen1) s /\
                 pairs_mem pairs mask (pkey1) (pgen1) s /\
                 sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail1)) nds nws capbind capenv
                                (tslot1) (told1) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                 slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                 bucket_mem bk nbuckets bk_first s /\
                 guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                 heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                 step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s`) THEN
          CONJ_TAC THENL [
            DROP_ENSURES_IH_TAC THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
            UNPACK_DS_NONOVERLAP_TAC THEN
            ABBREV_TAC `pc_ds = pc + 0x1080` THEN set_ret_rip_tac THEN
            X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (3--4) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ADD] THEN
            DS_PRESERVE_ALL_TAC;
            HOIST_PURE_PRE_MATCH_TAC THEN
            CONJ_TAC THENL [
              DISCH_THEN STRIP_ASSUME_TAC THEN
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                 `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                 `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                 `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                 `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                 `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                 `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                 `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                 `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                 `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                 `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                 `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                 `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
                 `fuel_en:int32`;
                 `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                 `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                 `usteps:int32->int32->num`;
                 `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                 `tell_l:num->int32`; `tell_r:num->int32`;
                 `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                 `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                 `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
                 `i + 1`; `bind1:int64->int32`; `env1:int64->int32`; `ntrail1:num`; `tslot1:num->int32`; `told1:num->int32`; `sepm_c:int32`;
                 `fail_c:int64`; `seengen1:int32`; `seen1:int32->int32`;
                 `pairgen1:int32`; `pkey1:int64->int64`; `pgen1:int64->int32`; `fuel1:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                 `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]) THEN
              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY SAFE_ARITH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
              ];
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
            ]
          ];
          (* rc1 <> 1 -> jne 0x1238 -> TCALC_X86_DECIDE_STEP_CHECK_RC -> 0x12aa *)
          DROP_ENSURES_IH_TAC THEN
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x1238`
           `\s. read RSP s = word_sub stackpointer (word 88) /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RAX s = rc1 /\
                read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                trail_restores capbind capenv entry_mark (ntrail1) (tslot1) (told1) bind0 env0 (bind1) (env1) /\
                (!k:int64. val k < val capbind /\ ~(bind1 k = word 0) ==> val (bind1 k) < nnodes) /\
                (!k:int64. val k < val capenv /\ ~(env1 k = word 0) ==> val (env1 k) < nnodes) /\
                (ntrail1) <= val captrail /\
                val (sepm_c:int32) <= (ntrail1) /\
                (!j. j < entry_mark ==> (tslot1) j = tslot0 j /\ (told1) j = told0 j) /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail_c) /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail1) /\
                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen1 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pairgen1 /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sepm_c /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
                trail_mem trail (ntrail1) (tslot1) (told1) s /\
                seen_mem seen nnodes (seen1) s /\
                pairs_mem pairs mask (pkey1) (pgen1) s /\
                sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail1)) nds nws capbind capenv
                               (tslot1) (told1) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                bucket_mem bk nbuckets bk_first s /\
                guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
          CONJ_TAC THENL [
            DROP_ENSURES_IH_TAC THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
            ABBREV_TAC `pc_ds = pc + 0x1080` THEN set_ret_rip_tac THEN
            X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            DS_PRESERVE_ALL_TAC;
            HOIST_PURE_PRE_MATCH_TAC THEN
            CONJ_TAC THENL [
              DISCH_THEN STRIP_ASSUME_TAC THEN
              MP_TAC (SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                 `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                 `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                 `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                 `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                 `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                 `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                 `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                 `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                 `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                 `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                 `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                 `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
                 `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                 `tell_l:num->int32`; `tell_r:num->int32`;
                 `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                 `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                 `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
                 `bind1:int64->int32`; `env1:int64->int32`; `ntrail1:num`; `tslot1:num->int32`; `told1:num->int32`; `sepm_c:int32`;
                 `fail_c:int64`; `seengen1:int32`; `seen1:int32->int32`;
                 `pairgen1:int32`; `pkey1:int64->int64`; `pgen1:int64->int32`; `fuel1:int64`;
                 `rc1:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                 `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                TCALC_X86_DECIDE_STEP_CHECK_RC) THEN
              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
              ];
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
            ]
          ]
        ]
      ]
    ]);;

let TCALC_X86_DECIDE_STEP_USE_LOOP = mk_unify_loop_thm true 0x10ba 0x10db 0x10eb;;
let TCALC_X86_DECIDE_STEP_TELLS_LOOP_AFTER = mk_unify_loop_thm false 0x1106 0x1124 0x1134;;
let TCALC_X86_DECIDE_STEP_TELLS_LOOP_BT = mk_unify_loop_thm false 0x1201 0x121f 0x122b;;

(* Phase B1: AskAfterTells (pc + 0x10f5 -> pc + 0x12aa):
   tells_loop -> separated -> (rcS <= 0 ? check_rc : nguards = 0 ? admitted :
   rcS <> 1 ? needs_host : decide_guards -> admitted / guard_fail / budget / rollback). *)
let TCALC_X86_DECIDE_STEP_ASK_AFTER_TELLS = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap step pat lab tells guards
    nuse ntells nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask
    entry_ntold nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ fuel_en
    deref_d acyc_d same_d watch_d hb_dm usteps same_steps gc_steps
    ask_cut pat_fn lab_fn tell_l tell_r
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
    bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA
    rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 returnaddress stackpointer.
     decide_step_after_tells_halts
       nnodes nargv nds nws nslots nbuckets
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
       deref_d acyc_d same_d watch_d hb_dm
       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
       sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
       fuel_en capwork mask usteps same_steps gc_steps
       ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
       bindA envA ntrailA tslotA toldA sep_mark0 seengenA seenA pairgenA pkeyA pgenA fuelA /\
     trail_restores capbind capenv entry_mark ntrailA tslotA toldA bind0 env0 bindA envA /\
     (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
     (!k:int64. val k < val capbind /\ ~(bindA k = word 0) ==> val (bindA k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(envA k = word 0) ==> val (envA k) < nnodes) /\
     (!j. j < entry_mark ==> tslotA j = tslot0 j /\ toldA j = told0 j) /\
     ntrailA <= val (captrail:int64) /\
     val (sep_mark0:int32) <= ntrailA /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\ 32 * val nguards <= 2 EXP 64 /\
     4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
     ~(word_sub stackpointer (word 152) = word 0) /\
     ds_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap step pat lab tells guards
                   nuse ntells nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x10f5) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
               read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuelA /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgenA /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
               trail_mem trail (ntrailA) (tslotA) (toldA) s /\
               seen_mem seen nnodes (seenA) s /\
               pairs_mem pairs mask (pkeyA) (pgenA) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                              (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (\s. let res = decide_step_after_tells_spec
                           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                           deref_d acyc_d same_d watch_d hb_dm
                           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                           sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                           fuel_en capwork mask usteps same_steps gc_steps
                           ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
                           bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
                           bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA in
               let rc' = FST res in
               let bind' = FST (SND res) in
               let env' = FST (SND (SND res)) in
               let ntrail' = FST (SND (SND (SND res))) in
               let tslot' = FST (SND (SND (SND (SND res)))) in
               let told' = FST (SND (SND (SND (SND (SND res))))) in
               let sepm' = FST (SND (SND (SND (SND (SND (SND res)))))) in
               let fail' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
               let seengen' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
               let seen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
               let pairgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
               let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
               let pgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               read RIP s = word (pc + 0x12aa) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RAX s = rc' /\
               trail_restores capbind capenv entry_mark (ntrail') (tslot') (told') bind0 env0 (bind') (env') /\
               (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
               (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
               (ntrail') <= val captrail /\
               val (sepm':int32) <= (ntrail') /\
               (!j. j < entry_mark ==> (tslot') j = tslot0 j /\ (told') j = told0 j) /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail') /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail') /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen' /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sepm' /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind' env' argv_fn s /\
               trail_mem trail (ntrail') (tslot') (told') s /\
               seen_mem seen nnodes (seen') s /\
               pairs_mem pairs mask (pkey') (pgen') s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail')) nds nws capbind capenv
                              (tslot') (told') watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 464), 416);
                       memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8);
                       memory :> bytes (word_add vm (word 112), 8);
                       memory :> bytes (word_add vm (word 136), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (word_add vm (word 168), 4);
                       memory :> bytes (word_add vm (word 172), 4);
                       memory :> bytes (word_add vm (word 220), 4);
                       memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv);
                       memory :> bytes (trail, 8 * val captrail);
                       memory :> bytes (seen, 4 * nnodes);
                       memory :> bytes (work, 4 * val capwork);
                       memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOME_FLAGS; decide_step_after_tells_spec; decide_step_after_tells_halts] THEN
  STRIP_TAC THEN
  ABBREV_TAC `rT = unify_seq_aux (val (ntells:int64)) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                 capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                                 tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                                 seengenA seenA pairgenA pkeyA pgenA fuelA` THEN
  PEEL_SMALL_LETS_TAC THEN
  ABBREV_TUPLE_TAC "rT" ["rcT"; "bindT"; "envT"; "ntrailT"; "tslotT"; "toldT";
                         "seengenT"; "seenT"; "pairgenT"; "pkeyT"; "pgenT"; "fuelT"] THEN
  (* Step 1: 0x10f5 -> 0x1106 (init i=0, n=ntells) *)
  ENSURES_SEQUENCE_TAC `pc + 0x1106`
   `\s. read RSP s = word_sub stackpointer (word 88) /\
        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word 0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = ntells /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
        read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
        read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
        read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
        read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
        read (memory :> bytes64 (word_add vm (word 144))) s = fuelA /\
        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
        read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
        read (memory :> bytes32 (word_add vm (word 172))) s = pairgenA /\
        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
        read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
        read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
        trail_mem trail (ntrailA) (tslotA) (toldA) s /\
        seen_mem seen nnodes (seenA) s /\
        pairs_mem pairs mask (pkeyA) (pgenA) s /\
        sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                       (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
        bucket_mem bk nbuckets bk_first s /\
        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
        step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
    UNPACK_DS_NONOVERLAP_TAC THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
      check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
    ABBREV_TAC `pc_ds = pc + 0x1080` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x75)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 117 = pc + 4341`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DS_PRESERVE_ALL_TAC;
    (* Step 2: branch on rcT = word 1 *)
    ASM_CASES_TAC `rcT:int64 = word 1` THENL [
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM (fun th ->
        if is_imp (concl th) && lhand (concl th) = `rcT:int64 = word 1`
        then STRIP_ASSUME_TAC (MP th (ASSUME `rcT:int64 = word 1`))
        else fail()) THEN
      ENSURES_SEQUENCE_TAC `pc + 0x1134`
       `\s. read RSP s = word_sub stackpointer (word 88) /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
            read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
            trail_restores capbind capenv entry_mark (ntrailT) (tslotT) (toldT) bind0 env0 (bindT) (envT) /\
            (!k:int64. val k < val capbind /\ ~(bindT k = word 0) ==> val (bindT k) < nnodes) /\
            (!k:int64. val k < val capenv /\ ~(envT k = word 0) ==> val (envT k) < nnodes) /\
            (ntrailT) <= val captrail /\
            val (sep_mark0:int32) <= (ntrailT) /\
            (!j. j < entry_mark ==> (tslotT) j = tslot0 j /\ (toldT) j = told0 j) /\
            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
            read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
            read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuelT /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pairgenT /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
            read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
            trail_mem trail (ntrailT) (tslotT) (toldT) s /\
            seen_mem seen nnodes (seenT) s /\
            pairs_mem pairs mask (pkeyT) (pgenT) s /\
            sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                           (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
            slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
            bucket_mem bk nbuckets bk_first s /\
            guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
            heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
            step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
      CONJ_TAC THENL [
        MP_TAC (SPECL
          [`val (ntells:int64)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
           `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
           `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
           `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
           `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
           `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
           `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
           `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
           `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
           `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
           `deref_d:(int64->int32)->(int64->int32)->int32->num`;
           `acyc_d:(int64->int32)->(int64->int32)->num->num`;
           `usteps:int32->int32->num`;
           `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
           `tell_l:num->int32`; `tell_r:num->int32`;
           `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
           `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
           `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
           `0`; `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`; `tslotA:num->int32`; `toldA:num->int32`; `sep_mark0:int32`;
           `fail0:int64`; `seengenA:int32`; `seenA:int32->int32`;
           `pairgenA:int32`; `pkeyA:int64->int64`; `pgenA:int64->int32`; `fuelA:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
           `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
          TCALC_X86_DECIDE_STEP_TELLS_LOOP_AFTER) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES; FST; SND] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
        ];
        (* Now at 0x1134 (.Lds_after_sep): lift pure facts & call separated *)
        HOIST_PURE_PRE_MATCH_TAC THEN
        CONJ_TAC THENL [
          DISCH_THEN STRIP_ASSUME_TAC THEN
          SUBGOAL_THEN `val (word ntrailT:int64) = ntrailT` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          ABBREV_TAC `rS = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn
                                          capbind capenv (deref_d bindT envT) fuel_en capwork mask
                                          (word ntrailT) sep_mark0 tslotT toldT watch_hd watch_env_hd
                                          ws_diseq ws_next ds_l ds_r ds_live
                                          (same_d bindT envT) (watch_d bindT envT)
                                          pairgenT pkeyT pgenT fuelT` THEN
          PEEL_SMALL_LETS_TAC THEN
          ABBREV_TUPLE_TAC "rS" ["rcS"; "sepmS"; "pairgenS"; "pkeyS"; "pgenS"; "fuelS"] THEN
          SUBGOAL_THEN `val (sepmS:int32) <= ntrailT /\ (rcS:int64 = word 1 ==> val sepmS = ntrailT)` STRIP_ASSUME_TAC THENL
          [MP_TAC (SPECL [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                          `args_fn:int32->int32`; `val_fn:int32->int64`; `bindT:int64->int32`;
                          `envT:int64->int32`; `argv_fn:int32->int32`; `capbind:int32`; `capenv:int32`;
                          `(deref_d:(int64->int32)->(int64->int32)->int32->num) bindT envT`;
                          `fuel_en:int32`; `capwork:int64`; `mask:int64`;
                          `ntrailT:num`; `sep_mark0:int32`; `tslotT:num->int32`; `toldT:num->int32`;
                          `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                          `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                          `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                          `(same_d:(int64->int32)->(int64->int32)->int32->int32->num) bindT envT`;
                          `(watch_d:(int64->int32)->(int64->int32)->num->num) bindT envT`;
                          `pairgenT:int32`; `pkeyT:int64->int64`; `pgenT:int64->int32`; `fuelT:int64`]
                         SEPARATED_SPEC_SEP_MARK_LE) THEN
           ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
           ANTS_TAC THENL [SAFE_ARITH_TAC; SIMP_TAC[]]; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x113c`
           `\s. read RSP s = word_sub stackpointer (word 88) /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RAX s = rcS /\
                read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuelS /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sepmS /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                seen_mem seen nnodes (seenT) s /\
                pairs_mem pairs mask (pkeyS) (pgenS) s /\
                sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                               (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                bucket_mem bk nbuckets bk_first s /\
                guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x8d7`
             `\s. read RSP s = word_sub stackpointer (word 96) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x113c) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RDI s = vm /\
                  read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                  read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                  read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuelT /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pairgenT /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                  read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                  read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                  trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                  seen_mem seen nnodes (seenT) s /\
                  pairs_mem pairs mask (pkeyT) (pgenT) s /\
                  sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                                 (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                  slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                  bucket_mem bk nbuckets bk_first s /\
                  guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                  heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                  step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
              UNPACK_DS_NONOVERLAP_TAC THEN
              ABBREV_TAC `pc_ds = pc + 0x1080` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0xb4)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 180 = pc + 4404`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              DS_PRESERVE_ALL_TAC;
              UNPACK_DS_NONOVERLAP_TAC THEN
              MP_TAC (SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
                 `word ntrailT:int64`; `nds:num`; `nws:num`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `bindT:int64->int32`; `envT:int64->int32`;
                 `argv_fn:int32->int32`; `(deref_d:(int64->int32)->(int64->int32)->int32->num) bindT envT`;
                 `tslotT:num->int32`; `toldT:num->int32`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                 `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                 `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                 `(same_d:(int64->int32)->(int64->int32)->int32->int32->num) bindT envT`;
                 `(watch_d:(int64->int32)->(int64->int32)->num->num) bindT envT`;
                 `fuel_en:int32`; `sep_mark0:int32`; `pairgenT:int32`; `pkeyT:int64->int64`; `pgenT:int64->int32`; `fuelT:int64`;
                 `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x113c):int64`]
                TCALC_X86_SEPARATED_CORRECT) THEN
              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              ANTS_TAC THENL [
                REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
                FIRST_ASSUM (fun th ->
                  if is_forall (concl th) && can (find_term ((=) `sep_nonoverlap`)) (concl th) &&
                     rand (rand (snd (dest_forall (concl th)))) = `word_sub (stackpointer:int64) (word 96)`
                  then MP_TAC (SPEC `word ntrailT:int64` th)
                  else fail()) THEN ANTS_TAC THENL
                [ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; SIMP_TAC[]];
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 128) =
                                word_sub stackpointer (word 224)` SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
                  REWRITE_TAC (stack_frame_rews `464`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 128) =
                                word_sub stackpointer (word 224)` SUBST_ALL_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
                  ASM_REWRITE_TAC[] THEN
                  DS_SUBCALL_POST_TAC
                    `nonoverlapping (word_sub (stackpointer:int64) (word 88), 96)
                                    (word_sub stackpointer (word 224), 128)`
                ]
              ]
            ];
            (* At 0x113c: test %rax,%rax; jle 0x1238; check nguards=0 -> admitted; cmp $1 -> needs_host; call decide_guards *)
            ASM_CASES_TAC `ival (rcS:int64) <= &0` THENL [
              (* rcS <= 0 -> jle 0x1238 -> TCALC_X86_DECIDE_STEP_CHECK_RC *)
              ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x1238`
               `\s. read RSP s = word_sub stackpointer (word 88) /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RAX s = rcS /\
                read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuelS /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sepmS /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                seen_mem seen nnodes (seenT) s /\
                pairs_mem pairs mask (pkeyS) (pgenS) s /\
                sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                               (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                bucket_mem bk nbuckets bk_first s /\
                guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0xbc)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 188 = pc + 4412`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                DS_PRESERVE_ALL_TAC;
                MP_TAC (SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                   `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                   `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                   `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                   `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                   `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                   `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                   `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                   `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                   `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                   `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                   `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                   `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                   `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
                   `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                   `tell_l:num->int32`; `tell_r:num->int32`;
                   `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                   `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                   `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
                   `bindT:int64->int32`; `envT:int64->int32`; `ntrailT:num`; `tslotT:num->int32`; `toldT:num->int32`; `sepmS:int32`;
                   `fail0:int64`; `seengenT:int32`; `seenT:int32->int32`;
                   `pairgenS:int32`; `pkeyS:int64->int64`; `pgenS:int64->int32`; `fuelS:int64`;
                   `rcS:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                   `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                  TCALC_X86_DECIDE_STEP_CHECK_RC) THEN
                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
                ]
              ];
              (* rcS > 0 *)
              ASM_REWRITE_TAC[] THEN
              ASM_CASES_TAC `nguards:int64 = word 0` THENL [
                (* nguards = 0 -> .Lds_admitted (0x124e) -> 0x12aa *)
                ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND] THEN
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                UNPACK_DS_NONOVERLAP_TAC THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
                  check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0xbc)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 188 = pc + 4412`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--5) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (6--8) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                DS_PRESERVE_ALL_TAC;
                (* nguards <> 0: check rcS = word 1 *)
                ASM_REWRITE_TAC[] THEN
                ASM_CASES_TAC `rcS:int64 = word 1` THENL [
                  (* rcS = 1 -> CALL decide_guards -> branch on rcG = 1 *)
                  ASM_REWRITE_TAC[] THEN
                  SUBGOAL_THEN `val (sepmS:int32) = val (word ntrailT:int64)` ASSUME_TAC THENL
                  [ASM_SIMP_TAC[]; ALL_TAC] THEN
                  FIRST_ASSUM (fun th ->
                    if is_imp (concl th) && can (find_term ((=) `decide_guards_halts`)) (rand (concl th))
                    then ASSUME_TAC (MP th (CONJ (ASSUME `rcS:int64 = word 1`) (ASSUME `~(nguards:int64 = word 0)`)))
                    else fail()) THEN
                  ABBREV_TAC `rG = decide_guards_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                                      capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                                                      deref_d acyc_d same_d watch_d hb_dm
                                                      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                                      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                                                      fuel_en capwork mask usteps same_steps gc_steps
                                                      nguards g_kind g_space g_a g_b g_num g_bk g_ho
                                                      bindT envT (word ntrailT) sepmS tslotT toldT
                                                      fail0 seengenT seenT pairgenS pkeyS pgenS fuelS` THEN
                  PEEL_SMALL_LETS_TAC THEN
                  ABBREV_TUPLE_TAC "rG" ["rcG"; "failG"; "seengenG"; "seenG"; "pairgenG"; "pkeyG"; "pgenG"; "fuelG"] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x116b`
                   `\s. read RSP s = word_sub stackpointer (word 88) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      read RAX s = rcG /\
                      read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                      read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
                      read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                      read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                      read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuelG /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 168))) s = seengenG /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pairgenG /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                      read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                      read (memory :> bytes32 (word_add vm (word 220))) s = sepmS /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                      trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                      seen_mem seen nnodes (seenG) s /\
                      pairs_mem pairs mask (pkeyG) (pgenG) s /\
                      sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                                     (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                      slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                      bucket_mem bk nbuckets bk_first s /\
                      guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                      heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                      step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc + 0xcc7`
                     `\s. read RSP s = word_sub stackpointer (word 96) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x116b) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read RDI s = vm /\ read RSI s = guards /\ read RDX s = nguards /\ read RCX s = out_fail /\
                        read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                        read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                        read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuelS /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                        read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                        read (memory :> bytes32 (word_add vm (word 220))) s = sepmS /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                        trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                        seen_mem seen nnodes (seenT) s /\
                        pairs_mem pairs mask (pkeyS) (pgenS) s /\
                        sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                                       (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                        bucket_mem bk nbuckets bk_first s /\
                        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                        step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                      UNPACK_DS_NONOVERLAP_TAC THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
                        check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
                      ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0xbc)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 188 = pc + 4412`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--5) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (6--7) THEN
                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (8--10) THEN
                      X86_STEP_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC 11 THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      DS_PRESERVE_ALL_TAC;
                      UNPACK_DS_NONOVERLAP_TAC THEN
                      MP_TAC (SPECL
                        [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                         `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                         `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                         `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                         `guards:int64`; `nguards:int64`; `out_fail:int64`;
                         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                         `capwork:int64`; `mask:int64`;
                         `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                         `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                         `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                         `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                         `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                         `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                         `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                         `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                         `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
                         `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                         `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                         `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
                         `watch_d:(int64->int32)->(int64->int32)->num->num`;
                         `hb_dm:int32->num`; `fuel_en:int32`;
                         `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
                         `gc_steps:int32->int32->int32->int32->num`;
                         `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                         `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                         `bindT:int64->int32`; `envT:int64->int32`; `word ntrailT:int64`; `sepmS:int32`;
                         `tslotT:num->int32`; `toldT:num->int32`;
                         `fail0:int64`; `seengenT:int32`; `seenT:int32->int32`;
                         `pairgenS:int32`; `pkeyS:int64->int64`; `pgenS:int64->int32`; `fuelS:int64`;
                         `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x116b):int64`]
                        TCALC_X86_DECIDE_GUARDS_CORRECT) THEN
                      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                      ANTS_TAC THENL [
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 56) =
                                      word_sub stackpointer (word 152)` SUBST1_TAC THENL [CONV_TAC WORD_RULE; ASM_REWRITE_TAC[]];
                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 368) =
                                        word_sub stackpointer (word 464)` SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
                          REWRITE_TAC (stack_frame_rews `464`) THEN TRY COND_CASES_TAC THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 368) =
                                        word_sub stackpointer (word 464)` SUBST_ALL_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
                          ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
                            RULE_ASSUM_TAC (fun th -> if concl th = `out_fail:int64 = word 0` then th else REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; MAYCHANGE_DROP_BYTES_0; MAYCHANGE_BYTES_0; SEQ_ID] th);
                            EVERY_ASSUM (fun th ->
                              if is_imp (concl th) && lhand (concl th) = `~(out_fail:int64 = word 0)`
                              then STRIP_ASSUME_TAC (MP th (ASSUME `~(out_fail:int64 = word 0)`))
                              else ALL_TAC) THEN
                            RULE_ASSUM_TAC (fun th -> if concl th = `~(out_fail:int64 = word 0)` then th else REWRITE_RULE[ASSUME `~(out_fail:int64 = word 0)`] th)
                          ] THEN
                          ASM_REWRITE_TAC[] THEN
                          DS_SUBCALL_POST_TAC
                            `nonoverlapping (word_sub (stackpointer:int64) (word 88), 96)
                                            (word_sub stackpointer (word 464), 368)`
                        ]
                      ]
                    ];
                    (* At 0x116b: branch on rcG = word 1 *)
                    ASM_CASES_TAC `rcG:int64 = word 1` THENL [
                      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND] THEN
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                      UNPACK_DS_NONOVERLAP_TAC THEN
                      ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0xeb)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 235 = pc + 4459`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--5) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      DS_PRESERVE_ALL_TAC;
                      ASM_REWRITE_TAC[] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x1175`
                       `\s. read RSP s = word_sub stackpointer (word 88) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          read RAX s = rcG /\
                          read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                          read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
                          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                          read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuelG /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 168))) s = seengenG /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = pairgenG /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                          read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                          read (memory :> bytes32 (word_add vm (word 220))) s = sepmS /\
                          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                     kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                          trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                          seen_mem seen nnodes (seenG) s /\
                          pairs_mem pairs mask (pkeyG) (pgenG) s /\
                          sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                                         (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                          slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                          bucket_mem bk nbuckets bk_first s /\
                          guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                          heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                          step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                        ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0xeb)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 235 = pc + 4459`]; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
                        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                        DS_PRESERVE_ALL_TAC;
                        MP_TAC (SPECL
                          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                           `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                           `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                           `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                           `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                           `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                           `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                           `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                           `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                           `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                           `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
                           `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                           `tell_l:num->int32`; `tell_r:num->int32`;
                           `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                           `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                           `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
                           `bindT:int64->int32`; `envT:int64->int32`; `ntrailT:num`; `tslotT:num->int32`; `toldT:num->int32`; `sepmS:int32`;
                           `failG:int64`; `seengenG:int32`; `seenG:int32->int32`;
                           `pairgenG:int32`; `pkeyG:int64->int64`; `pgenG:int64->int32`; `fuelG:int64`;
                           `rcG:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                           `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                          TCALC_X86_DECIDE_STEP_GUARDS_EXIT_AFTER) THEN
                        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                          SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
                        ]
                      ]
                    ]
                  ];
                  (* rcS > 0, nguards <> 0, rcS <> 1 -> jne 0x1245 (.Lds_needs_host) *)
                  ASM_REWRITE_TAC[FST; SND] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x1245`
                   `\s. read RSP s = word_sub stackpointer (word 88) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                    read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                    read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuelS /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sepmS /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                    trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                    seen_mem seen nnodes (seenT) s /\
                    pairs_mem pairs mask (pkeyS) (pgenS) s /\
                    sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                                   (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                    slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                    bucket_mem bk nbuckets bk_first s /\
                    guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                    heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                    step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
                      check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
                    ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0xbc)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 188 = pc + 4412`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--5) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                    X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (6--7) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    SUBGOAL_THEN `read memory s7 = read memory s0` ASSUME_TAC THENL
                    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                    DS_PRESERVE_ALL_TAC;
                    MP_TAC (SPECL
                      [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                       `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                       `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                       `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                       `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                       `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                       `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                       `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                       `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                       `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                       `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                       `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                       `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                       `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                       `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                       `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
                       `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                       `tell_l:num->int32`; `tell_r:num->int32`;
                       `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                       `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                       `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
                       `bindT:int64->int32`; `envT:int64->int32`; `ntrailT:num`; `tslotT:num->int32`; `toldT:num->int32`; `sepmS:int32`;
                       `fail0:int64`; `seengenT:int32`; `seenT:int32->int32`;
                       `pairgenS:int32`; `pkeyS:int64->int64`; `pgenS:int64->int32`; `fuelS:int64`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                       `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                      TCALC_X86_DECIDE_STEP_NEEDS_HOST) THEN
                    ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
                    ]
                  ]
                ]
              ]
            ]
          ];
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
        ]
      ];
      (* rcT <> 1: TCALC_X86_DECIDE_STEP_TELLS_LOOP_AFTER exits directly to 0x12aa! *)
      ASM_REWRITE_TAC[] THEN
      MP_TAC (SPECL
        [`val (ntells:int64)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
         `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
         `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
         `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
         `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
         `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
         `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
         `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
         `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
         `ws_diseq:int32->int32`; `ws_next:int32->int32`;
         `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
         `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
         `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
         `deref_d:(int64->int32)->(int64->int32)->int32->num`;
         `acyc_d:(int64->int32)->(int64->int32)->num->num`;
         `usteps:int32->int32->num`;
         `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
         `tell_l:num->int32`; `tell_r:num->int32`;
         `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
         `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
         `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
         `0`; `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`; `tslotA:num->int32`; `toldA:num->int32`; `sep_mark0:int32`;
         `fail0:int64`; `seengenA:int32`; `seenA:int32->int32`;
         `pairgenA:int32`; `pkeyA:int64->int64`; `pgenA:int64->int32`; `fuelA:int64`;
         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
         `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
        TCALC_X86_DECIDE_STEP_TELLS_LOOP_AFTER) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES; FST; SND] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
      ]
    ]
  ]);;

(* Phase B2: AskBeforeTells (pc + 0x118d -> pc + 0x12aa):
   vm->ntold := 0 -> separated -> (rcS0 <= 0 ? check_rc : rcS0 <> 1 ? needs_host :
   nguards = 0 ? skip : decide_guards) -> vm->ntold := entry_ntold ->
   tells_loop -> separated -> (rcS1 > 0 ? admitted : check_rc). *)
let TCALC_X86_DECIDE_STEP_ASK_BEFORE_TELLS = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap step pat lab tells guards
    nuse ntells nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask
    entry_ntold nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ fuel_en
    deref_d acyc_d same_d watch_d hb_dm usteps same_steps gc_steps
    ask_cut pat_fn lab_fn tell_l tell_r
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
    bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA
    rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 returnaddress stackpointer.
     decide_step_before_tells_halts
       nnodes nargv nds nws nslots nbuckets
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
       deref_d acyc_d same_d watch_d hb_dm
       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
       sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
       fuel_en capwork mask usteps same_steps gc_steps
       ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
       bindA envA ntrailA tslotA toldA sep_mark0 fail0 seengenA seenA pairgenA pkeyA pgenA fuelA /\
     trail_restores capbind capenv entry_mark ntrailA tslotA toldA bind0 env0 bindA envA /\
     (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
     (!k:int64. val k < val capbind /\ ~(bindA k = word 0) ==> val (bindA k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(envA k = word 0) ==> val (envA k) < nnodes) /\
     (!j. j < entry_mark ==> tslotA j = tslot0 j /\ toldA j = told0 j) /\
     ntrailA <= val (captrail:int64) /\
     val (sep_mark0:int32) <= ntrailA /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\ 32 * val nguards <= 2 EXP 64 /\
     4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
     ~(word_sub stackpointer (word 152) = word 0) /\
     ds_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap step pat lab tells guards
                   nuse ntells nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x118d) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
               read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuelA /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgenA /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
               trail_mem trail (ntrailA) (tslotA) (toldA) s /\
               seen_mem seen nnodes (seenA) s /\
               pairs_mem pairs mask (pkeyA) (pgenA) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                              (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (\s. let res = decide_step_before_tells_spec
                           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                           deref_d acyc_d same_d watch_d hb_dm
                           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                           sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                           fuel_en capwork mask usteps same_steps gc_steps
                           ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
                           bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
                           bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA in
               let rc' = FST res in
               let bind' = FST (SND res) in
               let env' = FST (SND (SND res)) in
               let ntrail' = FST (SND (SND (SND res))) in
               let tslot' = FST (SND (SND (SND (SND res)))) in
               let told' = FST (SND (SND (SND (SND (SND res))))) in
               let sepm' = FST (SND (SND (SND (SND (SND (SND res)))))) in
               let fail' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
               let seengen' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
               let seen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
               let pairgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
               let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
               let pgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               read RIP s = word (pc + 0x12aa) /\
               read RSP s = word_sub stackpointer (word 88) /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
               read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RAX s = rc' /\
               trail_restores capbind capenv entry_mark (ntrail') (tslot') (told') bind0 env0 (bind') (env') /\
               (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
               (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
               (ntrail') <= val captrail /\
               val (sepm':int32) <= (ntrail') /\
               (!j. j < entry_mark ==> (tslot') j = tslot0 j /\ (told') j = told0 j) /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail') /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail') /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen' /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sepm' /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind' env' argv_fn s /\
               trail_mem trail (ntrail') (tslot') (told') s /\
               seen_mem seen nnodes (seen') s /\
               pairs_mem pairs mask (pkey') (pgen') s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail')) nds nws capbind capenv
                              (tslot') (told') watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 464), 416);
                       memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8);
                       memory :> bytes (word_add vm (word 112), 8);
                       memory :> bytes (word_add vm (word 136), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (word_add vm (word 168), 4);
                       memory :> bytes (word_add vm (word 172), 4);
                       memory :> bytes (word_add vm (word 220), 4);
                       memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv);
                       memory :> bytes (trail, 8 * val captrail);
                       memory :> bytes (seen, 4 * nnodes);
                       memory :> bytes (work, 4 * val capwork);
                       memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOME_FLAGS; decide_step_before_tells_spec; decide_step_before_tells_halts] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val (word ntrailA:int64) = ntrailA` ASSUME_TAC THENL
  [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `rS0 = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn
                                   capbind capenv (deref_d bindA envA) fuel_en capwork mask
                                   (word ntrailA) sep_mark0 tslotA toldA watch_hd watch_env_hd
                                   ws_diseq ws_next ds_l ds_r ds_live
                                   (same_d bindA envA) (watch_d bindA envA)
                                   pairgenA pkeyA pgenA fuelA` THEN
  PEEL_SMALL_LETS_TAC THEN
  ABBREV_TUPLE_TAC "rS0" ["rcS0"; "sepmS0"; "pairgenS0"; "pkeyS0"; "pgenS0"; "fuelS0"] THEN
  SUBGOAL_THEN `val (sepmS0:int32) <= ntrailA /\ (rcS0:int64 = word 1 ==> val sepmS0 = ntrailA)` STRIP_ASSUME_TAC THENL
  [MP_TAC (SPECL [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                  `args_fn:int32->int32`; `val_fn:int32->int64`; `bindA:int64->int32`;
                  `envA:int64->int32`; `argv_fn:int32->int32`; `capbind:int32`; `capenv:int32`;
                  `(deref_d:(int64->int32)->(int64->int32)->int32->num) bindA envA`;
                  `fuel_en:int32`; `capwork:int64`; `mask:int64`;
                  `ntrailA:num`; `sep_mark0:int32`; `tslotA:num->int32`; `toldA:num->int32`;
                  `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                  `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                  `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                  `(same_d:(int64->int32)->(int64->int32)->int32->int32->num) bindA envA`;
                  `(watch_d:(int64->int32)->(int64->int32)->num->num) bindA envA`;
                  `pairgenA:int32`; `pkeyA:int64->int64`; `pgenA:int64->int32`; `fuelA:int64`]
                 SEPARATED_SPEC_SEP_MARK_LE) THEN
   ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
   ANTS_TAC THENL [SAFE_ARITH_TAC; SIMP_TAC[]]; ALL_TAC] THEN
  (* Step 1: 0x118d -> 0x11a0: vm->ntold := 0, CALL separated(vm) *)
  ENSURES_SEQUENCE_TAC `pc + 0x11a0`
   `\s. read RSP s = word_sub stackpointer (word 88) /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RAX s = rcS0 /\
        read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
        read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
        read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
        read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
        read (memory :> bytes64 (word_add vm (word 136))) s = word 0 /\
        read (memory :> bytes64 (word_add vm (word 144))) s = fuelS0 /\
        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
        read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
        read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS0 /\
        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
        read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
        read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
        read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
        trail_mem trail (ntrailA) (tslotA) (toldA) s /\
        seen_mem seen nnodes (seenA) s /\
        pairs_mem pairs mask (pkeyS0) (pgenS0) s /\
        sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                       (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
        bucket_mem bk nbuckets bk_first s /\
        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
        step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x8d7`
     `\s. read RSP s = word_sub stackpointer (word 96) /\
          read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x11a0) /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = vm /\
          read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
          read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
          read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 136))) s = word 0 /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuelA /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgenA /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
          read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
          trail_mem trail (ntrailA) (tslotA) (toldA) s /\
          seen_mem seen nnodes (seenA) s /\
          pairs_mem pairs mask (pkeyA) (pgenA) s /\
          sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                         (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
          slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
          bucket_mem bk nbuckets bk_first s /\
          guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
          heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
          step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
      UNPACK_DS_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_ds = pc + 0x1080` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x10d)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 269 = pc + 4493`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (1--3) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DS_PRESERVE_ALL_TAC;
      UNPACK_DS_NONOVERLAP_TAC THEN
      MP_TAC (SPECL
        [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
         `word ntrailA:int64`; `nds:num`; `nws:num`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `val_fn:int32->int64`; `bindA:int64->int32`; `envA:int64->int32`;
         `argv_fn:int32->int32`; `(deref_d:(int64->int32)->(int64->int32)->int32->num) bindA envA`;
         `tslotA:num->int32`; `toldA:num->int32`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
         `ws_diseq:int32->int32`; `ws_next:int32->int32`;
         `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
         `(same_d:(int64->int32)->(int64->int32)->int32->int32->num) bindA envA`;
         `(watch_d:(int64->int32)->(int64->int32)->num->num) bindA envA`;
         `fuel_en:int32`; `sep_mark0:int32`; `pairgenA:int32`; `pkeyA:int64->int64`; `pgenA:int64->int32`; `fuelA:int64`;
         `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x11a0):int64`]
        TCALC_X86_SEPARATED_CORRECT) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && can (find_term ((=) `sep_nonoverlap`)) (concl th) &&
             rand (rand (snd (dest_forall (concl th)))) = `word_sub (stackpointer:int64) (word 96)`
          then MP_TAC (SPEC `word ntrailA:int64` th)
          else fail()) THEN ANTS_TAC THENL
        [ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; SIMP_TAC[]];
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 128) =
                        word_sub stackpointer (word 224)` SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
          REWRITE_TAC (stack_frame_rews `464`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 128) =
                        word_sub stackpointer (word 224)` SUBST_ALL_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          DS_SUBCALL_POST_TAC
            `nonoverlapping (word_sub (stackpointer:int64) (word 88), 96)
                            (word_sub stackpointer (word 224), 128)`
        ]
      ]
    ];
    (* Step 2: at 0x11a0, test %rax,%rax; jle 0x1238; cmp $1,%rax; jne 0x1245 *)
    ASM_CASES_TAC `ival (rcS0:int64) <= &0` THENL [
      (* rcS0 <= 0 -> jle 0x1238 -> TCALC_X86_DECIDE_STEP_CHECK_RC *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x1238`
       `\s. read RSP s = word_sub stackpointer (word 88) /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RAX s = rcS0 /\
        read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
        read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
        read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
        read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
        read (memory :> bytes64 (word_add vm (word 144))) s = fuelS0 /\
        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
        read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
        read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS0 /\
        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
        read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
        read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
        read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
        trail_mem trail (ntrailA) (tslotA) (toldA) s /\
        seen_mem seen nnodes (seenA) s /\
        pairs_mem pairs mask (pkeyS0) (pgenS0) s /\
        sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                       (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
        bucket_mem bk nbuckets bk_first s /\
        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
        step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
        ABBREV_TAC `pc_ds = pc + 0x1080` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x120)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 288 = pc + 4512`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        DS_PRESERVE_ALL_TAC;
        MP_TAC (SPECL
          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
           `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
           `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
           `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
           `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
           `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
           `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
           `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
           `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
           `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
           `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
           `tell_l:num->int32`; `tell_r:num->int32`;
           `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
           `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
           `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
           `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`; `tslotA:num->int32`; `toldA:num->int32`; `sepmS0:int32`;
           `fail0:int64`; `seengenA:int32`; `seenA:int32->int32`;
           `pairgenS0:int32`; `pkeyS0:int64->int64`; `pgenS0:int64->int32`; `fuelS0:int64`;
           `rcS0:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
           `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
          TCALC_X86_DECIDE_STEP_CHECK_RC) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
        ]
      ];
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `rcS0:int64 = word 1` THENL [
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `val (sepmS0:int32) = val (word ntrailA:int64)` ASSUME_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM (fun th ->
          if is_imp (concl th) && lhand (concl th) = `rcS0:int64 = word 1` &&
             can (find_term ((=) `decide_guards_halts`)) (rand (concl th))
          then STRIP_ASSUME_TAC (MP th (ASSUME `rcS0:int64 = word 1`))
          else fail()) THEN
        ABBREV_TAC `g_cont =
          if nguards = word 0 then
            (word 1:int64, fail0, seengenA, seenA, pairgenS0, pkeyS0, pgenS0, fuelS0)
          else
            decide_guards_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                               capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                               deref_d acyc_d same_d watch_d hb_dm
                               watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                               sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                               fuel_en capwork mask usteps same_steps gc_steps
                               nguards g_kind g_space g_a g_b g_num g_bk g_ho
                               bindA envA (word ntrailA) sepmS0 tslotA toldA
                               fail0 seengenA seenA pairgenS0 pkeyS0 pgenS0 fuelS0` THEN
        PEEL_SMALL_LETS_TAC THEN
        ABBREV_TUPLE_TAC "g_cont" ["rcG"; "failG"; "seengenG"; "seenG"; "pairgenG"; "pkeyG"; "pgenG"; "fuelG"] THEN
        (
        (* Shared continuation from 0x11e9 (.Lds_before_tells_run) -> 0x12aa when rcG = word 1 *)
        let bt_run_tells_tac =
          FIRST_ASSUM (fun th ->
            if is_imp (concl th) && lhand (concl th) = `rcG:int64 = word 1` &&
               can (find_term ((=) `unify_seq_halts`)) (rand (concl th))
            then STRIP_ASSUME_TAC (MP th (ASSUME `rcG:int64 = word 1`))
            else fail()) THEN
          ABBREV_TAC `rT = unify_seq_aux (val (ntells:int64)) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                         capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                                         tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                                         seengenG seenG pairgenG pkeyG pgenG fuelG` THEN
          PEEL_SMALL_LETS_TAC THEN
          ABBREV_TUPLE_TAC "rT" ["rcT"; "bindT"; "envT"; "ntrailT"; "tslotT"; "toldT";
                                 "seengenT"; "seenT"; "pairgenT"; "pkeyT"; "pgenT"; "fuelT"] THEN
          (* 0x11e9 -> 0x1201: restore vm->ntold = entry_ntold, init i=0, n=ntells *)
          ENSURES_SEQUENCE_TAC `pc + 0x1201`
           `\s. read RSP s = word_sub stackpointer (word 88) /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word 0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = ntells /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuelG /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengenG /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgenG /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
              read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
              trail_mem trail (ntrailA) (tslotA) (toldA) s /\
              seen_mem seen nnodes (seenG) s /\
              pairs_mem pairs mask (pkeyG) (pgenG) s /\
              sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                             (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s /\
              guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
              heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
              step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
          CONJ_TAC THENL [
            DROP_ENSURES_IH_TAC THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
            UNPACK_DS_NONOVERLAP_TAC THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
              check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_ds = pc + 0x1080` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x169)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 361 = pc + 4585`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (1--4) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            DS_PRESERVE_ALL_TAC;
            ASM_CASES_TAC `rcT:int64 = word 1` THENL [
              ASM_REWRITE_TAC[] THEN
              FIRST_ASSUM (fun th ->
                if is_imp (concl th) && lhand (concl th) = `rcT:int64 = word 1` &&
                   can (find_term ((=) `separated_halts`)) (rand (concl th))
                then STRIP_ASSUME_TAC (MP th (ASSUME `rcT:int64 = word 1`))
                else fail()) THEN
              ENSURES_SEQUENCE_TAC `pc + 0x122b`
               `\s. read RSP s = word_sub stackpointer (word 88) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                  read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                  trail_restores capbind capenv entry_mark (ntrailT) (tslotT) (toldT) bind0 env0 (bindT) (envT) /\
                  (!k:int64. val k < val capbind /\ ~(bindT k = word 0) ==> val (bindT k) < nnodes) /\
                  (!k:int64. val k < val capenv /\ ~(envT k = word 0) ==> val (envT k) < nnodes) /\
                  (ntrailT) <= val captrail /\
                  val (sepmS0:int32) <= (ntrailT) /\
                  (!j. j < entry_mark ==> (tslotT) j = tslot0 j /\ (toldT) j = told0 j) /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                  read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuelT /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pairgenT /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                  read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                  read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                  trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                  seen_mem seen nnodes (seenT) s /\
                  pairs_mem pairs mask (pkeyT) (pgenT) s /\
                  sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                                 (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                  slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                  bucket_mem bk nbuckets bk_first s /\
                  guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                  heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                  step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
              CONJ_TAC THENL [
                MP_TAC (SPECL
                  [`val (ntells:int64)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                   `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                   `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                   `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                   `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                   `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                   `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                   `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                   `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                   `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                   `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                   `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                   `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                   `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
                   `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                   `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                   `usteps:int32->int32->num`;
                   `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                   `tell_l:num->int32`; `tell_r:num->int32`;
                   `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                   `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                   `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
                   `0`; `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`; `tslotA:num->int32`; `toldA:num->int32`; `sepmS0:int32`;
                   `failG:int64`; `seengenG:int32`; `seenG:int32->int32`;
                   `pairgenG:int32`; `pkeyG:int64->int64`; `pgenG:int64->int32`; `fuelG:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                   `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                  TCALC_X86_DECIDE_STEP_TELLS_LOOP_BT) THEN
                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES; FST; SND] THEN
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
                ];
                (* 0x122b (.Lds_bt_sep): CALL separated -> jg admitted / check_rc *)
                HOIST_PURE_PRE_MATCH_TAC THEN
                CONJ_TAC THENL [
                  DISCH_THEN STRIP_ASSUME_TAC THEN
                  SUBGOAL_THEN `val (word ntrailT:int64) = ntrailT` ASSUME_TAC THENL
                  [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                  ABBREV_TAC `rS1 = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn
                                                   capbind capenv (deref_d bindT envT) fuel_en capwork mask
                                                   (word ntrailT) sepmS0 tslotT toldT watch_hd watch_env_hd
                                                   ws_diseq ws_next ds_l ds_r ds_live
                                                   (same_d bindT envT) (watch_d bindT envT)
                                                   pairgenT pkeyT pgenT fuelT` THEN
                  PEEL_SMALL_LETS_TAC THEN
                  ABBREV_TUPLE_TAC "rS1" ["rcS1"; "sepmS1"; "pairgenS1"; "pkeyS1"; "pgenS1"; "fuelS1"] THEN
                  SUBGOAL_THEN `val (sepmS1:int32) <= ntrailT` ASSUME_TAC THENL
                  [MP_TAC (SPECL [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                                  `args_fn:int32->int32`; `val_fn:int32->int64`; `bindT:int64->int32`;
                                  `envT:int64->int32`; `argv_fn:int32->int32`; `capbind:int32`; `capenv:int32`;
                                  `(deref_d:(int64->int32)->(int64->int32)->int32->num) bindT envT`;
                                  `fuel_en:int32`; `capwork:int64`; `mask:int64`;
                                  `ntrailT:num`; `sepmS0:int32`; `tslotT:num->int32`; `toldT:num->int32`;
                                  `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                                  `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                                  `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                                  `(same_d:(int64->int32)->(int64->int32)->int32->int32->num) bindT envT`;
                                  `(watch_d:(int64->int32)->(int64->int32)->num->num) bindT envT`;
                                  `pairgenT:int32`; `pkeyT:int64->int64`; `pgenT:int64->int32`; `fuelT:int64`]
                                 SEPARATED_SPEC_SEP_MARK_LE) THEN
                   ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                   ANTS_TAC THENL [SAFE_ARITH_TAC; SIMP_TAC[]]; ALL_TAC] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x1233`
                   `\s. read RSP s = word_sub stackpointer (word 88) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      read RAX s = rcS1 /\
                      read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                      read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                      (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
                      read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                      read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                      read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuelS1 /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS1 /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                      read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                      read (memory :> bytes32 (word_add vm (word 220))) s = sepmS1 /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                      trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                      seen_mem seen nnodes (seenT) s /\
                      pairs_mem pairs mask (pkeyS1) (pgenS1) s /\
                      sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                                     (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                      slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                      bucket_mem bk nbuckets bk_first s /\
                      guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                      heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                      step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc + 0x8d7`
                     `\s. read RSP s = word_sub stackpointer (word 96) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x1233) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read RDI s = vm /\
                        read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                        read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                        read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuelT /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pairgenT /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                        read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                        read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                        trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                        seen_mem seen nnodes (seenT) s /\
                        pairs_mem pairs mask (pkeyT) (pgenT) s /\
                        sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                                       (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                        bucket_mem bk nbuckets bk_first s /\
                        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                        step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                      UNPACK_DS_NONOVERLAP_TAC THEN
                      ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1ab)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 427 = pc + 4651`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      DS_PRESERVE_ALL_TAC;
                      UNPACK_DS_NONOVERLAP_TAC THEN
                      MP_TAC (SPECL
                        [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                         `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
                         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
                         `word ntrailT:int64`; `nds:num`; `nws:num`;
                         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                         `args_fn:int32->int32`; `val_fn:int32->int64`; `bindT:int64->int32`; `envT:int64->int32`;
                         `argv_fn:int32->int32`; `(deref_d:(int64->int32)->(int64->int32)->int32->num) bindT envT`;
                         `tslotT:num->int32`; `toldT:num->int32`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                         `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                         `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                         `(same_d:(int64->int32)->(int64->int32)->int32->int32->num) bindT envT`;
                         `(watch_d:(int64->int32)->(int64->int32)->num->num) bindT envT`;
                         `fuel_en:int32`; `sepmS0:int32`; `pairgenT:int32`; `pkeyT:int64->int64`; `pgenT:int64->int32`; `fuelT:int64`;
                         `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x1233):int64`]
                        TCALC_X86_SEPARATED_CORRECT) THEN
                      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                      ANTS_TAC THENL [
                        REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
                        FIRST_ASSUM (fun th ->
                          if is_forall (concl th) && can (find_term ((=) `sep_nonoverlap`)) (concl th) &&
                             rand (rand (snd (dest_forall (concl th)))) = `word_sub (stackpointer:int64) (word 96)`
                          then MP_TAC (SPEC `word ntrailT:int64` th)
                          else fail()) THEN ANTS_TAC THENL
                        [ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; SIMP_TAC[]];
                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 128) =
                                        word_sub stackpointer (word 224)` SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
                          REWRITE_TAC (stack_frame_rews `464`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 128) =
                                        word_sub stackpointer (word 224)` SUBST_ALL_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
                          ASM_REWRITE_TAC[] THEN
                          DS_SUBCALL_POST_TAC
                            `nonoverlapping (word_sub (stackpointer:int64) (word 88), 96)
                                            (word_sub stackpointer (word 224), 128)`
                        ]
                      ]
                    ];
                    (* At 0x1233: test %rax,%rax; jg 0x124e; fall through to 0x1238 *)
                    ASM_CASES_TAC `ival (rcS1:int64) <= &0` THENL [
                      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x1238`
                       `\s. read RSP s = word_sub stackpointer (word 88) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          read RAX s = rcS1 /\
                          read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                          read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
                          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                          read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailT) /\
                          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuelS1 /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 168))) s = seengenT /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS1 /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                          read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                          read (memory :> bytes32 (word_add vm (word 220))) s = sepmS1 /\
                          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                     kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn s /\
                          trail_mem trail (ntrailT) (tslotT) (toldT) s /\
                          seen_mem seen nnodes (seenT) s /\
                          pairs_mem pairs mask (pkeyS1) (pgenS1) s /\
                          sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailT)) nds nws capbind capenv
                                         (tslotT) (toldT) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                          slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                          bucket_mem bk nbuckets bk_first s /\
                          guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                          heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                          step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                        ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1b3)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 435 = pc + 4659`]; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ; TEST64_JG_EQ] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
                        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                        DS_PRESERVE_ALL_TAC;
                        MP_TAC (SPECL
                          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                           `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                           `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                           `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                           `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                           `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                           `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                           `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                           `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                           `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                           `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
                           `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                           `tell_l:num->int32`; `tell_r:num->int32`;
                           `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                           `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                           `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
                           `bindT:int64->int32`; `envT:int64->int32`; `ntrailT:num`; `tslotT:num->int32`; `toldT:num->int32`; `sepmS1:int32`;
                           `failG:int64`; `seengenT:int32`; `seenT:int32->int32`;
                           `pairgenS1:int32`; `pkeyS1:int64->int64`; `pgenS1:int64->int32`; `fuelS1:int64`;
                           `rcS1:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                           `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                          TCALC_X86_DECIDE_STEP_CHECK_RC) THEN
                        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                          SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
                        ]
                      ];
                      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND] THEN
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                      UNPACK_DS_NONOVERLAP_TAC THEN
                      ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x1b3)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 435 = pc + 4659`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ; TEST64_JG_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--5) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      DS_PRESERVE_ALL_TAC
                    ]
                  ];
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
                ]
              ];
              (* rcT <> 1: tells loop exits directly to 0x12aa! *)
              ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
              MP_TAC (SPECL
                [`val (ntells:int64)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                 `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                 `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                 `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                 `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                 `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                 `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                 `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                 `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                 `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                 `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                 `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                 `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
                 `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                 `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                 `usteps:int32->int32->num`;
                 `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                 `tell_l:num->int32`; `tell_r:num->int32`;
                 `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                 `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                 `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
                 `0`; `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`; `tslotA:num->int32`; `toldA:num->int32`; `sepmS0:int32`;
                 `failG:int64`; `seengenG:int32`; `seenG:int32->int32`;
                 `pairgenG:int32`; `pkeyG:int64->int64`; `pgenG:int64->int32`; `fuelG:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                 `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                TCALC_X86_DECIDE_STEP_TELLS_LOOP_BT) THEN
              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES; FST; SND] THEN
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
              ]
            ]
          ] in
        (* Now handle guards in AskBeforeTells: nguards = 0 vs nguards <> 0 *)
        ASM_CASES_TAC `nguards:int64 = word 0` THENL [
          (* nguards = 0 -> jump straight to 0x11e9 (.Lds_before_tells_run) *)
          SUBGOAL_THEN `rcG:int64 = word 1` ASSUME_TAC THENL
          [MAP_EVERY (TRY o UNABBREV_TAC) ["rcG"; "g_cont"] THEN
           ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
          REWRITE_TAC[ASSUME `rcG:int64 = word 1`] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x11e9`
           `\s. read RSP s = word_sub stackpointer (word 88) /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 136))) s = word 0 /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuelG /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengenG /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgenG /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
              read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
              trail_mem trail (ntrailA) (tslotA) (toldA) s /\
              seen_mem seen nnodes (seenG) s /\
              pairs_mem pairs mask (pkeyG) (pgenG) s /\
              sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                             (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s /\
              guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
              heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
              step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
          CONJ_TAC THENL [
            SUBGOAL_THEN `failG:int64 = fail0 /\ seengenG:int32 = seengenA /\
                          seenG:int32->int32 = seenA /\ pairgenG:int32 = pairgenS0 /\
                          pkeyG:int64->int64 = pkeyS0 /\ pgenG:int64->int32 = pgenS0 /\ fuelG:int64 = fuelS0`
              STRIP_ASSUME_TAC THENL
            [REPEAT CONJ_TAC THEN
             MAP_EVERY (TRY o UNABBREV_TAC) ["failG"; "seengenG"; "seenG"; "pairgenG"; "pkeyG"; "pgenG"; "fuelG"; "g_cont"] THEN
             ASM_REWRITE_TAC[FST; SND]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
              check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_ds = pc + 0x1080` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x120)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 288 = pc + 4512`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
            X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (5--7) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s7 = read memory s0` ASSUME_TAC THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            DS_PRESERVE_ALL_TAC;
            bt_run_tells_tac
          ];
          (* nguards <> 0 -> CALL decide_guards -> branch on rcG = 1 *)
          FIRST_ASSUM (fun th ->
            if is_imp (concl th) && can (find_term ((=) `decide_guards_halts`)) (rand (concl th))
            then ASSUME_TAC (MP th (ASSUME `~(nguards:int64 = word 0)`))
            else fail()) THEN
          SUBGOAL_THEN `decide_guards_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                   capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                                   deref_d acyc_d same_d watch_d hb_dm
                                   watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                   sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                                   fuel_en capwork mask usteps same_steps gc_steps
                                   nguards g_kind g_space g_a g_b g_num g_bk g_ho
                                   bindA envA (word ntrailA) sepmS0 tslotA toldA
                                   fail0 seengenA seenA pairgenS0 pkeyS0 pgenS0 fuelS0 = g_cont` ASSUME_TAC THENL
          [UNABBREV_TAC "g_cont" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x11cb`
           `\s. read RSP s = word_sub stackpointer (word 88) /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RAX s = rcG /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 136))) s = word 0 /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuelG /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengenG /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgenG /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
              read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
              trail_mem trail (ntrailA) (tslotA) (toldA) s /\
              seen_mem seen nnodes (seenG) s /\
              pairs_mem pairs mask (pkeyG) (pgenG) s /\
              sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                             (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s /\
              guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
              heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
              step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0xcc7`
             `\s. read RSP s = word_sub stackpointer (word 96) /\
                read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x11cb) /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = guards /\ read RDX s = nguards /\ read RCX s = out_fail /\
                read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 136))) s = word 0 /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuelS0 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS0 /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
                trail_mem trail (ntrailA) (tslotA) (toldA) s /\
                seen_mem seen nnodes (seenA) s /\
                pairs_mem pairs mask (pkeyS0) (pgenS0) s /\
                sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                               (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                bucket_mem bk nbuckets bk_first s /\
                guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
              UNPACK_DS_NONOVERLAP_TAC THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
                check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_ds = pc + 0x1080` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x120)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 288 = pc + 4512`]; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
              X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--4) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (5--7) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
              X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (8--10) THEN
              X86_STEP_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC 11 THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              DS_PRESERVE_ALL_TAC;
              UNPACK_DS_NONOVERLAP_TAC THEN
              MP_TAC (SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                 `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                 `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                 `guards:int64`; `nguards:int64`; `out_fail:int64`;
                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                 `capwork:int64`; `mask:int64`;
                 `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                 `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                 `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                 `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                 `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                 `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                 `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
                 `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                 `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                 `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
                 `watch_d:(int64->int32)->(int64->int32)->num->num`;
                 `hb_dm:int32->num`; `fuel_en:int32`;
                 `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
                 `gc_steps:int32->int32->int32->int32->num`;
                 `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                 `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                 `bindA:int64->int32`; `envA:int64->int32`; `word ntrailA:int64`; `sepmS0:int32`;
                 `tslotA:num->int32`; `toldA:num->int32`;
                 `fail0:int64`; `seengenA:int32`; `seenA:int32->int32`;
                 `pairgenS0:int32`; `pkeyS0:int64->int64`; `pgenS0:int64->int32`; `fuelS0:int64`;
                 `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x11cb):int64`]
                TCALC_X86_DECIDE_GUARDS_CORRECT) THEN
              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              ANTS_TAC THENL [
                SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 56) =
                              word_sub stackpointer (word 152)` SUBST1_TAC THENL [CONV_TAC WORD_RULE; ASM_REWRITE_TAC[]];
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 368) =
                                word_sub stackpointer (word 464)` SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
                  REWRITE_TAC (stack_frame_rews `464`) THEN TRY COND_CASES_TAC THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 96)) (word 368) =
                                word_sub stackpointer (word 464)` SUBST_ALL_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
                  ASM_CASES_TAC `out_fail:int64 = word 0` THENL [
                    RULE_ASSUM_TAC (fun th -> if concl th = `out_fail:int64 = word 0` then th else REWRITE_RULE[ASSUME `out_fail:int64 = word 0`; MAYCHANGE_DROP_BYTES_0; MAYCHANGE_BYTES_0; SEQ_ID] th);
                    EVERY_ASSUM (fun th ->
                      if is_imp (concl th) && lhand (concl th) = `~(out_fail:int64 = word 0)`
                      then STRIP_ASSUME_TAC (MP th (ASSUME `~(out_fail:int64 = word 0)`))
                      else ALL_TAC) THEN
                    RULE_ASSUM_TAC (fun th -> if concl th = `~(out_fail:int64 = word 0)` then th else REWRITE_RULE[ASSUME `~(out_fail:int64 = word 0)`] th)
                  ] THEN
                  ASM_REWRITE_TAC[] THEN
                  DS_SUBCALL_POST_TAC
                    `nonoverlapping (word_sub (stackpointer:int64) (word 88), 96)
                                    (word_sub stackpointer (word 464), 368)`
                ]
              ]
            ];
            (* At 0x11cb: branch on rcG = word 1 *)
            ASM_CASES_TAC `rcG:int64 = word 1` THENL [
              ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x11e9`
               `\s. read RSP s = word_sub stackpointer (word 88) /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 136))) s = word 0 /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuelG /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengenG /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgenG /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
              read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
              trail_mem trail (ntrailA) (tslotA) (toldA) s /\
              seen_mem seen nnodes (seenG) s /\
              pairs_mem pairs mask (pkeyG) (pgenG) s /\
              sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                             (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s /\
              guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
              heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
              step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x14b)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 331 = pc + 4555`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                DS_PRESERVE_ALL_TAC;
                bt_run_tells_tac
              ];
              (* rcG <> 1 -> fall through to 0x11d1 -> TCALC_X86_DECIDE_STEP_GUARDS_EXIT_BT *)
              ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x11d1`
               `\s. read RSP s = word_sub stackpointer (word 88) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RAX s = rcG /\
                  read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                  read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                  (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = failG) /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                  read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
                  read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuelG /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = seengenG /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pairgenG /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                  read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                  read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
                  trail_mem trail (ntrailA) (tslotA) (toldA) s /\
                  seen_mem seen nnodes (seenG) s /\
                  pairs_mem pairs mask (pkeyG) (pgenG) s /\
                  sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                                 (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                  slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                  bucket_mem bk nbuckets bk_first s /\
                  guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                  heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                  step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x14b)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 331 = pc + 4555`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                DS_PRESERVE_ALL_TAC;
                MP_TAC (SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                   `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                   `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                   `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                   `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                   `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                   `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                   `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                   `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                   `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                   `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                   `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                   `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                   `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
                   `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                   `tell_l:num->int32`; `tell_r:num->int32`;
                   `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                   `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                   `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
                   `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`; `tslotA:num->int32`; `toldA:num->int32`; `sepmS0:int32`;
                   `failG:int64`; `seengenG:int32`; `seenG:int32->int32`;
                   `pairgenG:int32`; `pkeyG:int64->int64`; `pgenG:int64->int32`; `fuelG:int64`;
                   `rcG:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                   `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                  TCALC_X86_DECIDE_STEP_GUARDS_EXIT_BT) THEN
                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
                ]
              ]
            ]
          ]
        ]
        );
        (* rcS0 > 0, rcS0 <> 1 -> jne 0x1245 (.Lds_needs_host) *)
        ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x1245`
         `\s. read RSP s = word_sub stackpointer (word 88) /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
            read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
            (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
            read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
            read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuelS0 /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pairgenS0 /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
            read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sepmS0 /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
            trail_mem trail (ntrailA) (tslotA) (toldA) s /\
            seen_mem seen nnodes (seenA) s /\
            pairs_mem pairs mask (pkeyS0) (pgenS0) s /\
            sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                           (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
            slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
            bucket_mem bk nbuckets bk_first s /\
            guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
            heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
            step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
          ABBREV_TAC `pc_ds = pc + 0x1080` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x120)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 288 = pc + 4512`]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
          X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `read memory s4 = read memory s0` ASSUME_TAC THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
          DS_PRESERVE_ALL_TAC;
          MP_TAC (SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
             `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
             `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
             `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
             `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
             `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
             `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
             `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
             `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
             `ws_diseq:int32->int32`; `ws_next:int32->int32`;
             `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
             `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
             `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
             `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
             `tell_l:num->int32`; `tell_r:num->int32`;
             `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
             `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
             `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
             `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`; `tslotA:num->int32`; `toldA:num->int32`; `sepmS0:int32`;
             `fail0:int64`; `seengenA:int32`; `seenA:int32->int32`;
             `pairgenS0:int32`; `pkeyS0:int64->int64`; `pgenS0:int64->int32`; `fuelS0:int64`;
             `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
             `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
            TCALC_X86_DECIDE_STEP_NEEDS_HOST) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
          ]
        ]
      ]
    ]
  ]);;

(* Main Theorem: Full end-to-end machine-code correctness of tcalc_x86_decide_step
   at pc + 0x1080 (569B) over the unified 4,793-byte build/tcalc_x86_core.o .text section! *)
let TCALC_X86_DECIDE_STEP_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap step pat lab tells guards
    nuse ntells nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask
    entry_ntold nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ fuel_en
    deref_d acyc_d same_d watch_d hb_dm usteps same_steps gc_steps
    ask_cut pat_fn lab_fn tell_l tell_r
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 sep_mark0 fail0
    seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel
    stackpointer returnaddress.
     decide_step_halts
       nnodes nargv nds nws nslots nbuckets
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
       deref_d acyc_d same_d watch_d hb_dm
       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
       sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
       fuel_en capwork mask usteps same_steps gc_steps
       nuse pat_fn lab_fn ntells tell_l tell_r
       nguards g_kind g_space g_a g_b g_num g_bk g_ho ask_cut
       bind0 env0 entry_mark tslot0 told0 sep_mark0 fail0
       seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel /\
     (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
     entry_mark <= val (captrail:int64) /\
     val (sep_mark0:int32) <= entry_mark /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\ 32 * val nguards <= 2 EXP 64 /\
     4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
     ~(word_sub stackpointer (word 152) = word 0) /\
     ds_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap step pat lab tells guards
                   nuse ntells nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x1080) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = vm /\ read RSI s = step /\ read RDX s = out_fail /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (entry_mark) /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = entry_fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen0 /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen0 /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
               trail_mem trail (entry_mark) (tslot0) (told0) s /\
               seen_mem seen nnodes (seen0) s /\
               pairs_mem pairs mask (pkey0) (pgen0) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (entry_mark)) nds nws capbind capenv
                              (tslot0) (told0) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (\s. let res = decide_step_spec
                           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                           deref_d acyc_d same_d watch_d hb_dm
                           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                           sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                           fuel_en capwork mask usteps same_steps gc_steps
                           nuse pat_fn lab_fn ntells tell_l tell_r
                           nguards g_kind g_space g_a g_b g_num g_bk g_ho ask_cut
                           bind0 env0 entry_mark tslot0 told0 sep_mark0 fail0
                           seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel in
               let rc' = FST res in
               let bind' = FST (SND res) in
               let env' = FST (SND (SND res)) in
               let ntrail' = FST (SND (SND (SND res))) in
               let tslot' = FST (SND (SND (SND (SND res)))) in
               let told' = FST (SND (SND (SND (SND (SND res))))) in
               let sepm' = FST (SND (SND (SND (SND (SND (SND res)))))) in
               let fail' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
               let seengen' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
               let seen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
               let pairgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
               let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
               let pgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RAX s = rc' /\
               trail_restores capbind capenv entry_mark (ntrail') (tslot') (told') bind0 env0 (bind') (env') /\
               (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
               (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
               (ntrail') <= val captrail /\
               val (sepm':int32) <= (ntrail') /\
               (!j. j < entry_mark ==> (tslot') j = tslot0 j /\ (told') j = told0 j) /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail') /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrail') /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen' /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sepm' /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind' env' argv_fn s /\
               trail_mem trail (ntrail') (tslot') (told') s /\
               seen_mem seen nnodes (seen') s /\
               pairs_mem pairs mask (pkey') (pgen') s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (ntrail')) nds nws capbind capenv
                              (tslot') (told') watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 464), 464);
                       memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8);
                       memory :> bytes (word_add vm (word 112), 8);
                       memory :> bytes (word_add vm (word 136), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (word_add vm (word 168), 4);
                       memory :> bytes (word_add vm (word 172), 4);
                       memory :> bytes (word_add vm (word 220), 4);
                       memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv);
                       memory :> bytes (trail, 8 * val captrail);
                       memory :> bytes (seen, 4 * nnodes);
                       memory :> bytes (work, 4 * val capwork);
                       memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOME_FLAGS; decide_step_spec; decide_step_halts] THEN
  STRIP_TAC THEN
  GHOST_INTRO_TAC `rbx0:int64` `read RBX` THEN
  GHOST_INTRO_TAC `rbp0:int64` `read RBP` THEN
  GHOST_INTRO_TAC `r12_0:int64` `read R12` THEN
  GHOST_INTRO_TAC `r13_0:int64` `read R13` THEN
  GHOST_INTRO_TAC `r14_0:int64` `read R14` THEN
  GHOST_INTRO_TAC `r15_0:int64` `read R15` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBX` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R12` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R13` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R14` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R15` THEN
  ABBREV_TAC `rA = unify_seq_aux (val (nuse:int64)) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                 capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                                 pat_fn lab_fn 0 bind0 env0 entry_mark tslot0 told0
                                 seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel` THEN
  PEEL_SMALL_LETS_TAC THEN
  ABBREV_TUPLE_TAC "rA" ["rcA"; "bindA"; "envA"; "ntrailA"; "tslotA"; "toldA";
                         "seengenA"; "seenA"; "pairgenA"; "pkeyA"; "pgenA"; "fuelA"] THEN
  ABBREV_TAC `final_res =
    if ~(rcA = word 1) then
      ds_check_rc_result rcA bind0 env0 entry_mark tslot0 told0 entry_fuel
                         bindA envA ntrailA tslotA toldA sep_mark0 fail0
                         seengenA seenA pairgenA pkeyA pgenA fuelA
    else if (ask_cut:int32) = word 0 then
      decide_step_after_tells_spec
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
        deref_d acyc_d same_d watch_d hb_dm
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
        fuel_en capwork mask usteps same_steps gc_steps
        ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
        bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
        bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA
    else
      decide_step_before_tells_spec
        kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
        deref_d acyc_d same_d watch_d hb_dm
        watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
        sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
        fuel_en capwork mask usteps same_steps gc_steps
        ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
        bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
        bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA` THEN
  PEEL_SMALL_LETS_TAC THEN
  (* Sequence at .Lds_ret (pc + 0x12aa) so the 8-instruction epilogue executes ONCE *)
  ENSURES_SEQUENCE_TAC `pc + 0x12aa`
   `\s. read RSP s = word_sub stackpointer (word 88) /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RAX s = FST final_res /\
        trail_restores capbind capenv entry_mark (FST (SND (SND (SND final_res)))) (FST (SND (SND (SND (SND final_res))))) (FST (SND (SND (SND (SND (SND final_res)))))) bind0 env0 (FST (SND final_res)) (FST (SND (SND final_res))) /\
        (!k:int64. val k < val capbind /\ ~(FST (SND final_res) k = word 0) ==> val (FST (SND final_res) k) < nnodes) /\
        (!k:int64. val k < val capenv /\ ~(FST (SND (SND final_res)) k = word 0) ==> val (FST (SND (SND final_res)) k) < nnodes) /\
        (FST (SND (SND (SND final_res)))) <= val (captrail:int64) /\
        val (FST (SND (SND (SND (SND (SND (SND final_res)))))):int32) <= (FST (SND (SND (SND final_res)))) /\
        (!j. j < entry_mark ==> (FST (SND (SND (SND (SND final_res))))) j = tslot0 j /\ (FST (SND (SND (SND (SND (SND final_res)))))) j = told0 j) /\
        (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = FST (SND (SND (SND (SND (SND (SND (SND final_res)))))))) /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word (FST (SND (SND (SND final_res)))) /\
        read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
        read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND final_res)))))))))))) /\
        read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND (SND (SND (SND (SND (SND (SND (SND final_res)))))))) /\
        read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND final_res)))))))))) /\
        read (memory :> bytes32 (word_add vm (word 220))) s = FST (SND (SND (SND (SND (SND (SND final_res)))))) /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn (FST (SND final_res)) (FST (SND (SND final_res))) argv_fn s /\
        trail_mem trail (FST (SND (SND (SND final_res)))) (FST (SND (SND (SND (SND final_res))))) (FST (SND (SND (SND (SND (SND final_res)))))) s /\
        seen_mem seen nnodes (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND final_res)))))))))) s /\
        pairs_mem pairs mask (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND final_res)))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND final_res))))))))))))) s /\
        sep_arrays_mem vm ds ws watched watched_env trail (word (FST (SND (SND (SND final_res))))) nds nws capbind capenv
                       (FST (SND (SND (SND (SND final_res))))) (FST (SND (SND (SND (SND (SND final_res)))))) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
        slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
        bucket_mem bk nbuckets bk_first s /\
        guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
        heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
        step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
  CONJ_TAC THENL [
    (* Prologue 0x1080 -> 0x10ba *)
    ENSURES_SEQUENCE_TAC `pc + 0x10ba`
     `\s. read RSP s = word_sub stackpointer (word 88) /\
          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = word 0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = nuse /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
          read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
          (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
          read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 112))) s = word (entry_mark) /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
          read (memory :> bytes64 (word_add vm (word 144))) s = entry_fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen0 /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen0 /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
          read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
          trail_mem trail (entry_mark) (tslot0) (told0) s /\
          seen_mem seen nnodes (seen0) s /\
          pairs_mem pairs mask (pkey0) (pgen0) s /\
          sep_arrays_mem vm ds ws watched watched_env trail (word (entry_mark)) nds nws capbind capenv
                         (tslot0) (told0) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
          slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
          bucket_mem bk nbuckets bk_first s /\
          guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
          heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
          step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
      UNPACK_DS_NONOVERLAP_TAC THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
        check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_ds = pc + 0x1080` THEN
      SUBGOAL_THEN `read RIP s0 = word pc_ds`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_ds" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (1--7) THEN
      X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (8--13) THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (14--16) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      DS_PRESERVE_ALL_TAC;
      (* Phase A: use_loop (0x10ba -> 0x10eb if rcA = 1, else 0x12aa) *)
      ASM_CASES_TAC `rcA:int64 = word 1` THENL [
        FIRST_ASSUM (fun th ->
          if is_imp (concl th) && lhand (concl th) = `rcA:int64 = word 1` &&
             can (find_term ((=) `decide_step_after_tells_halts`)) (rand (concl th))
          then ASSUME_TAC (MP th (ASSUME `rcA:int64 = word 1`))
          else fail()) THEN
        ENSURES_SEQUENCE_TAC `pc + 0x10eb`
         `\s. read RSP s = word_sub stackpointer (word 88) /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
              read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
              trail_restores capbind capenv entry_mark (ntrailA) (tslotA) (toldA) bind0 env0 (bindA) (envA) /\
              (!k:int64. val k < val capbind /\ ~(bindA k = word 0) ==> val (bindA k) < nnodes) /\
              (!k:int64. val k < val capenv /\ ~(envA k = word 0) ==> val (envA k) < nnodes) /\
              (ntrailA) <= val captrail /\
              val (sep_mark0:int32) <= (ntrailA) /\
              (!j. j < entry_mark ==> (tslotA) j = tslot0 j /\ (toldA) j = told0 j) /\
              (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
              read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuelA /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgenA /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
              read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
              trail_mem trail (ntrailA) (tslotA) (toldA) s /\
              seen_mem seen nnodes (seenA) s /\
              pairs_mem pairs mask (pkeyA) (pgenA) s /\
              sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                             (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
              slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
              bucket_mem bk nbuckets bk_first s /\
              guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
              heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
              step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
        CONJ_TAC THENL [
          MP_TAC (SPECL
            [`val (nuse:int64)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
             `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
             `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
             `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
             `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
             `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
             `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
             `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
             `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
             `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
             `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
             `ws_diseq:int32->int32`; `ws_next:int32->int32`;
             `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
             `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
             `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
             `deref_d:(int64->int32)->(int64->int32)->int32->num`;
             `acyc_d:(int64->int32)->(int64->int32)->num->num`;
             `usteps:int32->int32->num`;
             `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
             `tell_l:num->int32`; `tell_r:num->int32`;
             `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
             `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
             `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
             `0`; `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `sep_mark0:int32`;
             `fail0:int64`; `seengen0:int32`; `seen0:int32->int32`;
             `pairgen0:int32`; `pkey0:int64->int64`; `pgen0:int64->int32`; `entry_fuel:int64`;
             `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
             `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
            TCALC_X86_DECIDE_STEP_USE_LOOP) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES; FST; SND; TRAIL_RESTORES_REFL] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC (stack_frame_rews `464`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
          ];
          (* At 0x10eb: cmpl $0, 0x38(%rbp); jne 0x118d *)
          HOIST_PURE_PRE_MATCH_TAC THEN
          CONJ_TAC THENL [
            DISCH_THEN STRIP_ASSUME_TAC THEN
            ASM_CASES_TAC `ask_cut:int32 = word 0` THENL [
              (* AskAfterTells: 0x10eb -> 0x10f5 -> TCALC_X86_DECIDE_STEP_ASK_AFTER_TELLS *)
              SUBGOAL_THEN `decide_step_after_tells_spec
                              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                              capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                              deref_d acyc_d same_d watch_d hb_dm
                              watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                              sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                              fuel_en capwork mask usteps same_steps gc_steps
                              ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
                              bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
                              bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA = final_res`
                ASSUME_TAC THENL [UNABBREV_TAC "final_res" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              RULE_ASSUM_TAC (fun th -> if concl th = `ask_cut:int32 = word 0` then th else REWRITE_RULE[ASSUME `ask_cut:int32 = word 0`] th) THEN
              ENSURES_SEQUENCE_TAC `pc + 0x10f5`
               `\s. read RSP s = word_sub stackpointer (word 88) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                    read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                    read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuelA /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgenA /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
                    trail_mem trail (ntrailA) (tslotA) (toldA) s /\
                    seen_mem seen nnodes (seenA) s /\
                    pairs_mem pairs mask (pkeyA) (pgenA) s /\
                    sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                                   (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                    slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                    bucket_mem bk nbuckets bk_first s /\
                    guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                    heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                    step_mem step pat lab tells guards nuse ntells nguards (word 0:int32) pat_fn lab_fn tell_l tell_r s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
                  check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x6b)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 107 = pc + 4331`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                DS_PRESERVE_ALL_TAC;
                MP_TAC (SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                   `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                   `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                   `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                   `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                   `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                   `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                   `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                   `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                   `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                   `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                   `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                   `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                   `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
                   `fuel_en:int32`;
                   `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                   `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                   `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
                   `watch_d:(int64->int32)->(int64->int32)->num->num`;
                   `hb_dm:int32->num`;
                   `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
                   `gc_steps:int32->int32->int32->int32->num`;
                   `word 0:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                   `tell_l:num->int32`; `tell_r:num->int32`;
                   `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                   `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                   `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `sep_mark0:int32`; `entry_fuel:int64`;
                   `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`; `tslotA:num->int32`; `toldA:num->int32`;
                   `fail0:int64`; `seengenA:int32`; `seenA:int32->int32`;
                   `pairgenA:int32`; `pkeyA:int64->int64`; `pgenA:int64->int32`; `fuelA:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                   `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                  TCALC_X86_DECIDE_STEP_ASK_AFTER_TELLS) THEN
                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  REWRITE_TAC (stack_frame_rews `464`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
                ]
              ];
              (* AskBeforeTells: 0x10eb -> 0x118d -> TCALC_X86_DECIDE_STEP_ASK_BEFORE_TELLS *)
              SUBGOAL_THEN `decide_step_before_tells_spec
                              kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                              capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                              deref_d acyc_d same_d watch_d hb_dm
                              watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                              sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                              fuel_en capwork mask usteps same_steps gc_steps
                              ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
                              bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
                              bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA = final_res`
                ASSUME_TAC THENL [UNABBREV_TAC "final_res" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              RULE_ASSUM_TAC (fun th -> if concl th = `~(ask_cut:int32 = word 0)` then th else REWRITE_RULE[ASSUME `~(ask_cut:int32 = word 0)`] th) THEN
              ENSURES_SEQUENCE_TAC `pc + 0x118d`
               `\s. read RSP s = word_sub stackpointer (word 88) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read RBX s = vm /\ read RBP s = step /\ read R12 s = out_fail /\
                    read R13 s = word entry_mark /\ read R14 s = entry_fuel /\ read R15 s = entry_ntold /\
                    (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
                    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
                    read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 112))) s = word (ntrailA) /\
                    read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuelA /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengenA /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgenA /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn s /\
                    trail_mem trail (ntrailA) (tslotA) (toldA) s /\
                    seen_mem seen nnodes (seenA) s /\
                    pairs_mem pairs mask (pkeyA) (pgenA) s /\
                    sep_arrays_mem vm ds ws watched watched_env trail (word (ntrailA)) nds nws capbind capenv
                                   (tslotA) (toldA) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                    slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                    bucket_mem bk nbuckets bk_first s /\
                    guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                    heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                    step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[step_mem] o
                  check (fun th -> can (find_term ((=) `step_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_ds = pc + 0x1080` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x6b)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 107 = pc + 4331`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_DECIDE_STEP_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                DS_PRESERVE_ALL_TAC;
                MP_TAC (SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
                   `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
                   `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                   `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
                   `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
                   `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                   `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
                   `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
                   `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
                   `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                   `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                   `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                   `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
                   `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
                   `fuel_en:int32`;
                   `deref_d:(int64->int32)->(int64->int32)->int32->num`;
                   `acyc_d:(int64->int32)->(int64->int32)->num->num`;
                   `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
                   `watch_d:(int64->int32)->(int64->int32)->num->num`;
                   `hb_dm:int32->num`;
                   `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
                   `gc_steps:int32->int32->int32->int32->num`;
                   `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
                   `tell_l:num->int32`; `tell_r:num->int32`;
                   `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
                   `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
                   `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `sep_mark0:int32`; `entry_fuel:int64`;
                   `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`; `tslotA:num->int32`; `toldA:num->int32`;
                   `fail0:int64`; `seengenA:int32`; `seenA:int32->int32`;
                   `pairgenA:int32`; `pkeyA:int64->int64`; `pgenA:int64->int32`; `fuelA:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
                   `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
                  TCALC_X86_DECIDE_STEP_ASK_BEFORE_TELLS) THEN
                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  REWRITE_TAC (stack_frame_rews `464`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
                ]
              ]
            ];
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          ]
        ];
        (* rcA <> 1: USE_LOOP exits directly to 0x12aa! *)
        SUBGOAL_THEN `ds_check_rc_result rcA bind0 env0 entry_mark tslot0 told0 entry_fuel
                                    bindA envA ntrailA tslotA toldA sep_mark0 fail0
                                    seengenA seenA pairgenA pkeyA pgenA fuelA = final_res`
          ASSUME_TAC THENL [UNABBREV_TAC "final_res" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MP_TAC (SPECL
          [`val (nuse:int64)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
           `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
           `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
           `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
           `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
           `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
           `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
           `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
           `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
           `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
           `deref_d:(int64->int32)->(int64->int32)->int32->num`;
           `acyc_d:(int64->int32)->(int64->int32)->num->num`;
           `usteps:int32->int32->num`;
           `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
           `tell_l:num->int32`; `tell_r:num->int32`;
           `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
           `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
           `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `entry_fuel:int64`;
           `0`; `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`; `tslot0:num->int32`; `told0:num->int32`; `sep_mark0:int32`;
           `fail0:int64`; `seengen0:int32`; `seen0:int32->int32`;
           `pairgen0:int32`; `pkey0:int64->int64`; `pgen0:int64->int32`; `entry_fuel:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`;
           `r14_0:int64`; `r15_0:int64`; `returnaddress:int64`; `stackpointer:int64`]
          TCALC_X86_DECIDE_STEP_USE_LOOP) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES; FST; SND; TRAIL_RESTORES_REFL] THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC (stack_frame_rews `464`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN TRY (DS_PRESERVE_CORE_BYTES_TAC THEN NO_TAC)
        ]
      ]
    ];
    (* Shared Epilogue at 0x12aa (.Lds_ret): add $0x28, %rsp; pop r15..rbx; ret *)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DECIDE_STEP) THEN
    ABBREV_TAC `pc_ds = pc + 0x1080` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ds + 0x22a)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ds" THEN REWRITE_TAC[ARITH_RULE `(pc + 4224) + 554 = pc + 4778`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_DECIDE_STEP_EXEC (1--8) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; PAIR]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; PAIR] THEN
    SUBGOAL_THEN `read memory s8 = read memory s0` ASSUME_TAC THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
    DS_PRESERVE_ALL_TAC
  ]);;

(* ========================================================================= *)
(* Host-Handoff Soundness Corollaries                                        *)
(* Proves that whenever decide_step returns TC_NEEDS_HOST (-7) or any retry  *)
(* code (rc' NOT IN {1, 0, -8, -2}), the VM state handed back to the host  *)
(* has rolled back bind[], env[], ntrail, trail[0..entry_mark), ntold, and   *)
(* fuel to their exact pre-call values, with sep_mark clamped to <=          *)
(* entry_mark (and equal to sep_mark0 whenever val sep_mark0 = entry_mark).  *)
(* ========================================================================= *)

let DS_CHECK_RC_RETRY_ROLLBACK = prove
 (`!rc bind0 env0 entry_mark tslot0 told0 entry_fuel
    bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
    seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c.
     entry_mark < 2 EXP 32
     ==> let res = ds_check_rc_result rc bind0 env0 entry_mark tslot0 told0 entry_fuel
                     bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
                     seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c in
         let rc' = FST res in
         ~(rc' = word 0) /\ ~(rc' = word 0xfffffffffffffffe)
         ==> FST (SND res) = bind0 /\
             FST (SND (SND res)) = env0 /\
             FST (SND (SND (SND res))) = entry_mark /\
             FST (SND (SND (SND (SND res)))) = tslot0 /\
             FST (SND (SND (SND (SND (SND res))))) = told0 /\
             FST (SND (SND (SND (SND (SND (SND res)))))) = undo_sep_mark sepm_c entry_mark /\
             val (FST (SND (SND (SND (SND (SND (SND res))))))) <= entry_mark /\
             SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) = entry_fuel`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ds_check_rc_result; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN
  DISCH_TAC THEN MP_TAC (SPECL [`sepm_c:int32`; `entry_mark:num`] UNDO_SEP_MARK_LE) THEN
  ASM_SIMP_TAC[]);;

let DS_GUARDS_EXIT_RETRY_ROLLBACK = prove
 (`!rc bind0 env0 entry_mark tslot0 told0 entry_fuel
    bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
    seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c.
     entry_mark < 2 EXP 32
     ==> let res = ds_guards_exit_result rc bind0 env0 entry_mark tslot0 told0 entry_fuel
                     bind_c env_c ntrail_c tslot_c told_c sepm_c fail_c
                     seengen_c seen_c pairgen_c pkey_c pgen_c fuel_c in
         let rc' = FST res in
         ~(rc' = word 0xfffffffffffffff8) /\ ~(rc' = word 0xfffffffffffffffe)
         ==> FST (SND res) = bind0 /\
             FST (SND (SND res)) = env0 /\
             FST (SND (SND (SND res))) = entry_mark /\
             FST (SND (SND (SND (SND res)))) = tslot0 /\
             FST (SND (SND (SND (SND (SND res))))) = told0 /\
             FST (SND (SND (SND (SND (SND (SND res)))))) = undo_sep_mark sepm_c entry_mark /\
             val (FST (SND (SND (SND (SND (SND (SND res))))))) <= entry_mark /\
             SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) = entry_fuel`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ds_guards_exit_result; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN
  DISCH_TAC THEN MP_TAC (SPECL [`sepm_c:int32`; `entry_mark:num`] UNDO_SEP_MARK_LE) THEN
  ASM_SIMP_TAC[]);;

let UNDO_SEP_MARK_EQ_WHEN_SEPM_EQ_MARK = prove
 (`!(sm0:int32) (sm1:int32) (nt:num) (m:num).
     val sm0 = m /\ m <= nt /\ nt < 2 EXP 32 /\
     (sm1 = sm0 \/ sm1 = word_zx (word nt:int64))
     ==> undo_sep_mark sm1 m = sm0`,
  REPEAT STRIP_TAC THENL [
    ASM_REWRITE_TAC[undo_sep_mark; LE_REFL];
    ASM_REWRITE_TAC[undo_sep_mark] THEN
    SUBGOAL_THEN `val (word_zx (word nt:int64):int32) = nt` SUBST1_TAC THENL
    [MATCH_MP_TAC WORD_ZX_WORD_64_32_VAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL [
      SUBGOAL_THEN `nt:num = m` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM VAL_EQ] THEN ASM_SIMP_TAC[WORD_ZX_WORD_64_32_VAL];
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC
    ]
  ]);;

let DECIDE_STEP_AFTER_TELLS_RETRY_ROLLBACK = prove
 (`!kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
    bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA.
     entry_mark < 2 EXP 32
     ==> let res = decide_step_after_tells_spec
                     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                     deref_d acyc_d same_d watch_d hb_dm
                     watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                     sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                     fuel_en capwork mask usteps same_steps gc_steps
                     ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
                     bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
                     bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA in
         let rc' = FST res in
         ~(rc' = word 1) /\ ~(rc' = word 0) /\
         ~(rc' = word 0xfffffffffffffff8) /\ ~(rc' = word 0xfffffffffffffffe)
         ==> FST (SND res) = bind0 /\
             FST (SND (SND res)) = env0 /\
             FST (SND (SND (SND res))) = entry_mark /\
             FST (SND (SND (SND (SND res)))) = tslot0 /\
             FST (SND (SND (SND (SND (SND res))))) = told0 /\
             val (FST (SND (SND (SND (SND (SND (SND res))))))) <= entry_mark /\
             SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) = entry_fuel`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[decide_step_after_tells_spec] THEN
  ABBREV_TAC `rT = unify_seq_aux (val (ntells:int64)) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                 capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                                 tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                                 seengenA seenA pairgenA pkeyA pgenA fuelA` THEN
  PEEL_SMALL_LETS_TAC THEN
  ABBREV_TUPLE_TAC "rT" ["rcT"; "bindT"; "envT"; "ntrailT"; "tslotT"; "toldT";
                         "seengenT"; "seenT"; "pairgenT"; "pkeyT"; "pgenT"; "fuelT"] THEN
  ASM_CASES_TAC `rcT:int64 = word 1` THENL [
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `rS = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn
                                    capbind capenv (deref_d bindT envT) fuel_en capwork mask
                                    (word ntrailT) sep_mark0 tslotT toldT watch_hd watch_env_hd
                                    ws_diseq ws_next ds_l ds_r ds_live
                                    (same_d bindT envT) (watch_d bindT envT)
                                    pairgenT pkeyT pgenT fuelT` THEN
    PEEL_SMALL_LETS_TAC THEN
    ABBREV_TUPLE_TAC "rS" ["rcS"; "sepmS"; "pairgenS"; "pkeyS"; "pgenS"; "fuelS"] THEN
    ASM_CASES_TAC `ival (rcS:int64) <= &0` THENL [
      ASM_REWRITE_TAC[ds_check_rc_result; LET_DEF; LET_END_DEF] THEN
      REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE];
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `nguards:int64 = word 0` THENL [
        ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND];
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `rcS:int64 = word 1` THENL [
          ASM_REWRITE_TAC[] THEN
          ABBREV_TAC `rG = decide_guards_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                              capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                                              deref_d acyc_d same_d watch_d hb_dm
                                              watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                              sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                                              fuel_en capwork mask usteps same_steps gc_steps
                                              nguards g_kind g_space g_a g_b g_num g_bk g_ho
                                              bindT envT (word ntrailT) sepmS tslotT toldT
                                              fail0 seengenT seenT pairgenS pkeyS pgenS fuelS` THEN
          PEEL_SMALL_LETS_TAC THEN
          ABBREV_TUPLE_TAC "rG" ["rcG"; "failG"; "seengenG"; "seenG"; "pairgenG"; "pkeyG"; "pgenG"; "fuelG"] THEN
          ASM_REWRITE_TAC[ds_guards_exit_result; LET_DEF; LET_END_DEF] THEN
          REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE];
          ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE]
        ]
      ]
    ];
    ASM_REWRITE_TAC[ds_check_rc_result; LET_DEF; LET_END_DEF] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE]
  ]);;

let DECIDE_STEP_BEFORE_TELLS_RETRY_ROLLBACK = prove
 (`!kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
    bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA.
     entry_mark < 2 EXP 32
     ==> let res = decide_step_before_tells_spec
                     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                     deref_d acyc_d same_d watch_d hb_dm
                     watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                     sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                     fuel_en capwork mask usteps same_steps gc_steps
                     ntells tell_l tell_r nguards g_kind g_space g_a g_b g_num g_bk g_ho
                     bind0 env0 entry_mark tslot0 told0 sep_mark0 entry_fuel
                     bindA envA ntrailA tslotA toldA fail0 seengenA seenA pairgenA pkeyA pgenA fuelA in
         let rc' = FST res in
         ~(rc' = word 1) /\ ~(rc' = word 0) /\
         ~(rc' = word 0xfffffffffffffff8) /\ ~(rc' = word 0xfffffffffffffffe)
         ==> FST (SND res) = bind0 /\
             FST (SND (SND res)) = env0 /\
             FST (SND (SND (SND res))) = entry_mark /\
             FST (SND (SND (SND (SND res)))) = tslot0 /\
             FST (SND (SND (SND (SND (SND res))))) = told0 /\
             val (FST (SND (SND (SND (SND (SND (SND res))))))) <= entry_mark /\
             SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) = entry_fuel`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[decide_step_before_tells_spec] THEN
  ABBREV_TAC `rS0 = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindA envA argv_fn
                                   capbind capenv (deref_d bindA envA) fuel_en capwork mask
                                   (word ntrailA) sep_mark0 tslotA toldA watch_hd watch_env_hd
                                   ws_diseq ws_next ds_l ds_r ds_live
                                   (same_d bindA envA) (watch_d bindA envA)
                                   pairgenA pkeyA pgenA fuelA` THEN
  PEEL_SMALL_LETS_TAC THEN
  ABBREV_TUPLE_TAC "rS0" ["rcS0"; "sepmS0"; "pairgenS0"; "pkeyS0"; "pgenS0"; "fuelS0"] THEN
  ASM_CASES_TAC `ival (rcS0:int64) <= &0` THENL [
    ASM_REWRITE_TAC[ds_check_rc_result; LET_DEF; LET_END_DEF] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE];
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `rcS0:int64 = word 1` THENL [
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `g_cont =
        if nguards = word 0 then
          (word 1:int64, fail0, seengenA, seenA, pairgenS0, pkeyS0, pgenS0, fuelS0)
        else
          decide_guards_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                             deref_d acyc_d same_d watch_d hb_dm
                             watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                             sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                             fuel_en capwork mask usteps same_steps gc_steps
                             nguards g_kind g_space g_a g_b g_num g_bk g_ho
                             bindA envA (word ntrailA) sepmS0 tslotA toldA
                             fail0 seengenA seenA pairgenS0 pkeyS0 pgenS0 fuelS0` THEN
      PEEL_SMALL_LETS_TAC THEN
      ABBREV_TUPLE_TAC "g_cont" ["rcG"; "failG"; "seengenG"; "seenG"; "pairgenG"; "pkeyG"; "pgenG"; "fuelG"] THEN
      ASM_CASES_TAC `rcG:int64 = word 1` THENL [
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `rT = unify_seq_aux (val (ntells:int64)) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                       capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                                       tell_l tell_r 0 bindA envA ntrailA tslotA toldA
                                       seengenG seenG pairgenG pkeyG pgenG fuelG` THEN
        PEEL_SMALL_LETS_TAC THEN
        ABBREV_TUPLE_TAC "rT" ["rcT"; "bindT"; "envT"; "ntrailT"; "tslotT"; "toldT";
                               "seengenT"; "seenT"; "pairgenT"; "pkeyT"; "pgenT"; "fuelT"] THEN
        ASM_CASES_TAC `rcT:int64 = word 1` THENL [
          ASM_REWRITE_TAC[] THEN
          ABBREV_TAC `rS1 = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bindT envT argv_fn
                                           capbind capenv (deref_d bindT envT) fuel_en capwork mask
                                           (word ntrailT) sepmS0 tslotT toldT watch_hd watch_env_hd
                                           ws_diseq ws_next ds_l ds_r ds_live
                                           (same_d bindT envT) (watch_d bindT envT)
                                           pairgenT pkeyT pgenT fuelT` THEN
          PEEL_SMALL_LETS_TAC THEN
          ABBREV_TUPLE_TAC "rS1" ["rcS1"; "sepmS1"; "pairgenS1"; "pkeyS1"; "pgenS1"; "fuelS1"] THEN
          ASM_REWRITE_TAC[ds_check_rc_result; LET_DEF; LET_END_DEF] THEN
          REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE];
          ASM_REWRITE_TAC[ds_check_rc_result; LET_DEF; LET_END_DEF] THEN
          REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE]
        ];
        ASM_REWRITE_TAC[ds_guards_exit_result; LET_DEF; LET_END_DEF] THEN
        REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE]
      ];
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE]
    ]
  ]);;

let DECIDE_STEP_SPEC_RETRY_ROLLBACK = prove
 (`!kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
    deref_d acyc_d same_d watch_d hb_dm
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
    fuel_en capwork mask usteps same_steps gc_steps
    nuse pat_fn lab_fn ntells tell_l tell_r
    nguards g_kind g_space g_a g_b g_num g_bk g_ho ask_cut
    bind0 env0 entry_mark tslot0 told0 sep_mark0 fail0
    seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel.
     entry_mark < 2 EXP 32 /\ val (sep_mark0:int32) <= entry_mark /\
     val (captrail:int64) < 2 EXP 32
     ==> let res = decide_step_spec
                     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                     deref_d acyc_d same_d watch_d hb_dm
                     watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                     sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                     fuel_en capwork mask usteps same_steps gc_steps
                     nuse pat_fn lab_fn ntells tell_l tell_r
                     nguards g_kind g_space g_a g_b g_num g_bk g_ho ask_cut
                     bind0 env0 entry_mark tslot0 told0 sep_mark0 fail0
                     seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel in
         let rc' = FST res in
         let bind' = FST (SND res) in
         let env' = FST (SND (SND res)) in
         let ntrail' = FST (SND (SND (SND res))) in
         let tslot' = FST (SND (SND (SND (SND res)))) in
         let told' = FST (SND (SND (SND (SND (SND res))))) in
         let sepm' = FST (SND (SND (SND (SND (SND (SND res)))))) in
         let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
         ~(rc' = word 1) /\ ~(rc' = word 0) /\
         ~(rc' = word 0xfffffffffffffff8) /\ ~(rc' = word 0xfffffffffffffffe)
         ==> bind' = bind0 /\ env' = env0 /\ ntrail' = entry_mark /\
             tslot' = tslot0 /\ told' = told0 /\ fuel' = entry_fuel /\
             val sepm' <= entry_mark`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[decide_step_spec] THEN
  ABBREV_TAC `rA = unify_seq_aux (val (nuse:int64)) kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                 capbind capenv captrail deref_d acyc_d fuel_en capwork mask usteps
                                 pat_fn lab_fn 0 bind0 env0 entry_mark tslot0 told0
                                 seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel` THEN
  PEEL_SMALL_LETS_TAC THEN
  ABBREV_TUPLE_TAC "rA" ["rcA"; "bindA"; "envA"; "ntrailA"; "tslotA"; "toldA";
                         "seengenA"; "seenA"; "pairgenA"; "pkeyA"; "pgenA"; "fuelA"] THEN
  ASM_CASES_TAC `rcA:int64 = word 1` THENL [
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ask_cut:int32 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN
      MP_TAC (SPECL
        [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `capbind:int32`; `capenv:int32`; `captrail:int64`; `plus_sym:int32`; `heads_cap:int64`;
         `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
         `deref_d:(int64->int32)->(int64->int32)->int32->num`;
         `acyc_d:(int64->int32)->(int64->int32)->num->num`;
         `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
         `watch_d:(int64->int32)->(int64->int32)->num->num`;
         `hb_dm:int32->num`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
         `ws_diseq:int32->int32`; `ws_next:int32->int32`;
         `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
         `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
         `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
         `fuel_en:int32`; `capwork:int64`; `mask:int64`;
         `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
         `gc_steps:int32->int32->int32->int32->num`;
         `ntells:int64`; `tell_l:num->int32`; `tell_r:num->int32`;
         `nguards:int64`; `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
         `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
         `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`;
         `tslot0:num->int32`; `told0:num->int32`; `sep_mark0:int32`; `entry_fuel:int64`;
         `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`;
         `tslotA:num->int32`; `toldA:num->int32`; `fail0:int64`;
         `seengenA:int32`; `seenA:int32->int32`; `pairgenA:int32`;
         `pkeyA:int64->int64`; `pgenA:int64->int32`; `fuelA:int64`]
        DECIDE_STEP_AFTER_TELLS_RETRY_ROLLBACK) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (fun th -> SIMP_TAC[th]);
      ASM_REWRITE_TAC[] THEN
      MP_TAC (SPECL
        [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
         `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `capbind:int32`; `capenv:int32`; `captrail:int64`; `plus_sym:int32`; `heads_cap:int64`;
         `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
         `deref_d:(int64->int32)->(int64->int32)->int32->num`;
         `acyc_d:(int64->int32)->(int64->int32)->num->num`;
         `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
         `watch_d:(int64->int32)->(int64->int32)->num->num`;
         `hb_dm:int32->num`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
         `ws_diseq:int32->int32`; `ws_next:int32->int32`;
         `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
         `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
         `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
         `fuel_en:int32`; `capwork:int64`; `mask:int64`;
         `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
         `gc_steps:int32->int32->int32->int32->num`;
         `ntells:int64`; `tell_l:num->int32`; `tell_r:num->int32`;
         `nguards:int64`; `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
         `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
         `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`;
         `tslot0:num->int32`; `told0:num->int32`; `sep_mark0:int32`; `entry_fuel:int64`;
         `bindA:int64->int32`; `envA:int64->int32`; `ntrailA:num`;
         `tslotA:num->int32`; `toldA:num->int32`; `fail0:int64`;
         `seengenA:int32`; `seenA:int32->int32`; `pairgenA:int32`;
         `pkeyA:int64->int64`; `pgenA:int64->int32`; `fuelA:int64`]
        DECIDE_STEP_BEFORE_TELLS_RETRY_ROLLBACK) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (fun th -> SIMP_TAC[th])
    ];
    ASM_REWRITE_TAC[ds_check_rc_result; LET_DEF; LET_END_DEF] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[UNDO_SEP_MARK_LE]
  ]);;

(* Standalone machine-code Host-Handoff Soundness Theorem:
   Whenever tcalc_x86_decide_step returns TC_NEEDS_HOST (-7) or any retry code
   (rc' NOT IN {1, 0, -8, -2}), the post-call x86 state handed back to the host
   has restored the exact pre-call logical snapshot (bind0, env0, entry_mark,
   tslot0, told0, entry_ntold, entry_fuel) with vm->sep_mark <= entry_mark
   (and vm->sep_mark = sep_mark0 whenever val sep_mark0 = entry_mark). *)
let TCALC_X86_DECIDE_STEP_HOST_HANDOFF_SOUND = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env sl bk
    heads_key heads_val heads_cap step pat lab tells guards
    nuse ntells nguards out_fail
    nnodes nargv capbind capenv captrail capwork mask
    entry_ntold nds nws nslots nbuckets
    plus_sym kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    hkeys_fn hvals_fn watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ fuel_en
    deref_d acyc_d same_d watch_d hb_dm usteps same_steps gc_steps
    ask_cut pat_fn lab_fn tell_l tell_r
    g_kind g_space g_a g_b g_num g_bk g_ho
    bind0 env0 entry_mark tslot0 told0 sep_mark0 fail0
    seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel
    stackpointer returnaddress.
     decide_step_halts
       nnodes nargv nds nws nslots nbuckets
       kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
       capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
       deref_d acyc_d same_d watch_d hb_dm
       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
       sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
       fuel_en capwork mask usteps same_steps gc_steps
       nuse pat_fn lab_fn ntells tell_l tell_r
       nguards g_kind g_space g_a g_b g_num g_bk g_ho ask_cut
       bind0 env0 entry_mark tslot0 told0 sep_mark0 fail0
       seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel /\
     (!k:int64. val k < val capbind /\ ~(bind0 k = word 0) ==> val (bind0 k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env0 k = word 0) ==> val (env0 k) < nnodes) /\
     entry_mark <= val (captrail:int64) /\
     val (sep_mark0:int32) <= entry_mark /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     nslots < 2 EXP 32 /\ nbuckets < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     40 * nslots <= 2 EXP 64 /\ 16 * nbuckets <= 2 EXP 64 /\
     8 * val heads_cap <= 2 EXP 64 /\ 32 * val nguards <= 2 EXP 64 /\
     4 * val nuse <= 2 EXP 64 /\ 8 * val ntells <= 2 EXP 64 /\
     ~(word_sub stackpointer (word 152) = word 0) /\
     ds_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                   ds ws watched watched_env sl bk
                   heads_key heads_val heads_cap step pat lab tells guards
                   nuse ntells nguards out_fail
                   nnodes nargv capbind capenv captrail capwork mask
                   nds nws nslots nbuckets stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x1080) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = vm /\ read RSI s = step /\ read RDX s = out_fail /\
               (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail0) /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 88))) s = sl /\
               read (memory :> bytes64 (word_add vm (word 96))) s = bk /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (entry_mark) /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
               read (memory :> bytes64 (word_add vm (word 144))) s = entry_fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen0 /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen0 /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
               read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark0 /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
               trail_mem trail (entry_mark) (tslot0) (told0) s /\
               seen_mem seen nnodes (seen0) s /\
               pairs_mem pairs mask (pkey0) (pgen0) s /\
               sep_arrays_mem vm ds ws watched watched_env trail (word (entry_mark)) nds nws capbind capenv
                              (tslot0) (told0) watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
               slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
               bucket_mem bk nbuckets bk_first s /\
               guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
               heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
               step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s)
          (\s. let res = decide_step_spec
                           kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                           capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                           deref_d acyc_d same_d watch_d hb_dm
                           watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                           sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                           fuel_en capwork mask usteps same_steps gc_steps
                           nuse pat_fn lab_fn ntells tell_l tell_r
                           nguards g_kind g_space g_a g_b g_num g_bk g_ho ask_cut
                           bind0 env0 entry_mark tslot0 told0 sep_mark0 fail0
                           seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel in
               let rc' = FST res in
               let bind' = FST (SND res) in
               let env' = FST (SND (SND res)) in
               let ntrail' = FST (SND (SND (SND res))) in
               let tslot' = FST (SND (SND (SND (SND res)))) in
               let told' = FST (SND (SND (SND (SND (SND res))))) in
               let sepm' = FST (SND (SND (SND (SND (SND (SND res)))))) in
               let fail' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
               let seengen' = FST (SND (SND (SND (SND (SND (SND (SND (SND res)))))))) in
               let seen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))) in
               let pairgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))) in
               let pkey' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res))))))))))) in
               let pgen' = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               let fuel' = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND res)))))))))))) in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RAX s = rc' /\
               ((rc' = word 0xfffffffffffffff9 \/
                 (~(rc' = word 1) /\ ~(rc' = word 0) /\
                  ~(rc' = word 0xfffffffffffffff8) /\ ~(rc' = word 0xfffffffffffffffe)))
                ==> (~(out_fail = word 0) ==> read (memory :> bytes64 out_fail) s = fail') /\
                    read (memory :> bytes64 (word_add vm (word 112))) s = word entry_mark /\
                    read (memory :> bytes64 (word_add vm (word 136))) s = entry_ntold /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = entry_fuel /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = seengen' /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sepm' /\
                    val (sepm':int32) <= entry_mark /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind0 env0 argv_fn s /\
                    trail_mem trail entry_mark tslot0 told0 s /\
                    seen_mem seen nnodes seen' s /\
                    pairs_mem pairs mask pkey' pgen' s /\
                    sep_arrays_mem vm ds ws watched watched_env trail (word entry_mark) nds nws capbind capenv
                                   tslot0 told0 watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
                    slot_mem sl nslots sl_label sl_schema sl_space sl_next sl_hnext s /\
                    bucket_mem bk nbuckets bk_first s /\
                    guards_mem guards nguards g_kind g_space g_a g_b g_num g_bk g_ho s /\
                    heads_map_mem vm heads_key heads_val heads_cap hkeys_fn hvals_fn s /\
                    step_mem step pat lab tells guards nuse ntells nguards ask_cut pat_fn lab_fn tell_l tell_r s))
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 464), 464);
                       memory :> bytes (out_fail, if out_fail = word 0 then 0 else 8);
                       memory :> bytes (word_add vm (word 112), 8);
                       memory :> bytes (word_add vm (word 136), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (word_add vm (word 168), 4);
                       memory :> bytes (word_add vm (word 172), 4);
                       memory :> bytes (word_add vm (word 220), 4);
                       memory :> bytes (bind_p, 4 * val capbind);
                       memory :> bytes (env_p, 4 * val capenv);
                       memory :> bytes (trail, 8 * val captrail);
                       memory :> bytes (seen, 4 * nnodes);
                       memory :> bytes (work, 4 * val capwork);
                       memory :> bytes (pairs, 16 * (val mask + 1))] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `entry_mark < 2 EXP 32` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
  MP_TAC (SPECL
    [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
     `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
     `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `sl:int64`; `bk:int64`;
     `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
     `step:int64`; `pat:int64`; `lab:int64`; `tells:int64`; `guards:int64`;
     `nuse:int64`; `ntells:int64`; `nguards:int64`; `out_fail:int64`;
     `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
     `capwork:int64`; `mask:int64`; `entry_ntold:int64`;
     `nds:num`; `nws:num`; `nslots:num`; `nbuckets:num`;
     `plus_sym:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
     `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
     `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
     `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
     `ws_diseq:int32->int32`; `ws_next:int32->int32`;
     `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
     `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
     `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`; `fuel_en:int32`;
     `deref_d:(int64->int32)->(int64->int32)->int32->num`;
     `acyc_d:(int64->int32)->(int64->int32)->num->num`;
     `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
     `watch_d:(int64->int32)->(int64->int32)->num->num`;
     `hb_dm:int32->num`; `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
     `gc_steps:int32->int32->int32->int32->num`;
     `ask_cut:int32`; `pat_fn:num->int32`; `lab_fn:num->int32`;
     `tell_l:num->int32`; `tell_r:num->int32`;
     `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
     `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`;
     `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`;
     `tslot0:num->int32`; `told0:num->int32`; `sep_mark0:int32`; `fail0:int64`;
     `seengen0:int32`; `seen0:int32->int32`; `pairgen0:int32`;
     `pkey0:int64->int64`; `pgen0:int64->int32`; `entry_fuel:int64`;
     `stackpointer:int64`; `returnaddress:int64`]
    TCALC_X86_DECIDE_STEP_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_POSTCONDITION_THM) th)) THEN
  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN
  ABBREV_TAC `res = decide_step_spec
                      kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                      capbind capenv captrail plus_sym heads_cap hkeys_fn hvals_fn
                      deref_d acyc_d same_d watch_d hb_dm
                      watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                      sl_label sl_schema sl_space sl_next sl_hnext bk_first first_occ
                      fuel_en capwork mask usteps same_steps gc_steps
                      nuse pat_fn lab_fn ntells tell_l tell_r
                      nguards g_kind g_space g_a g_b g_num g_bk g_ho ask_cut
                      bind0 env0 entry_mark tslot0 told0 sep_mark0 fail0
                      seengen0 seen0 pairgen0 pkey0 pgen0 entry_fuel` THEN
  PEEL_SMALL_LETS_TAC THEN
  ABBREV_TUPLE_TAC "res" ["rc'"; "bind'"; "env'"; "ntrail'"; "tslot'"; "told'"; "sepm'";
                          "fail'"; "seengen'"; "seen'"; "pairgen'"; "pkey'"; "pgen'"; "fuel'"] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(rc':int64 = word 1) /\ ~(rc' = word 0) /\
                ~(rc' = word 0xfffffffffffffff8) /\ ~(rc' = word 0xfffffffffffffffe)` STRIP_ASSUME_TAC THENL [
    FIRST_X_ASSUM DISJ_CASES_TAC THENL [
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_REDUCE_CONV;
      ASM_REWRITE_TAC[]
    ];
    ALL_TAC
  ] THEN
  MP_TAC (SPECL
    [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
     `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
     `capbind:int32`; `capenv:int32`; `captrail:int64`; `plus_sym:int32`; `heads_cap:int64`;
     `hkeys_fn:int64->int64`; `hvals_fn:int64->int32`;
     `deref_d:(int64->int32)->(int64->int32)->int32->num`;
     `acyc_d:(int64->int32)->(int64->int32)->num->num`;
     `same_d:(int64->int32)->(int64->int32)->int32->int32->num`;
     `watch_d:(int64->int32)->(int64->int32)->num->num`;
     `hb_dm:int32->num`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
     `ws_diseq:int32->int32`; `ws_next:int32->int32`;
     `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
     `sl_label:int32->int32`; `sl_schema:int32->int32`; `sl_space:int32->int32`;
     `sl_next:int32->int32`; `sl_hnext:int32->int32`; `bk_first:int32->int32`; `first_occ:int32`;
     `fuel_en:int32`; `capwork:int64`; `mask:int64`;
     `usteps:int32->int32->num`; `same_steps:int32->int32->num`;
     `gc_steps:int32->int32->int32->int32->num`;
     `nuse:int64`; `pat_fn:num->int32`; `lab_fn:num->int32`;
     `ntells:int64`; `tell_l:num->int32`; `tell_r:num->int32`;
     `nguards:int64`; `g_kind:num->int32`; `g_space:num->int32`; `g_a:num->int32`; `g_b:num->int32`;
     `g_num:num->int64`; `g_bk:num->int32`; `g_ho:num->int32`; `ask_cut:int32`;
     `bind0:int64->int32`; `env0:int64->int32`; `entry_mark:num`;
     `tslot0:num->int32`; `told0:num->int32`; `sep_mark0:int32`; `fail0:int64`;
     `seengen0:int32`; `seen0:int32->int32`; `pairgen0:int32`;
     `pkey0:int64->int64`; `pgen0:int64->int32`; `entry_fuel:int64`]
    DECIDE_STEP_SPEC_RETRY_ROLLBACK) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind' env' argv_fn s` THEN
  UNDISCH_TAC `trail_mem trail ntrail' tslot' told' s` THEN
  UNDISCH_TAC `sep_arrays_mem vm ds ws watched watched_env trail (word ntrail') nds nws capbind capenv
                              tslot' told' watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
  ASM_SIMP_TAC[]);;

Printf.printf "[PROVED] TCALC_X86_DECIDE_STEP_CORRECT + TCALC_X86_DECIDE_STEP_HOST_HANDOFF_SOUND (off=0x1080, 569B, AskAfterTells + AskBeforeTells + unify/separated/decide_guards/undo + exact transactional rollback & host handoff) + core ELF link\n";;
