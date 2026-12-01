(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_best_eval                *)
(* in build/tcalc_x86_queries.o                                              *)
(*   - Slice 9: tcalc_x86_best_eval [0x077f .. 0x0936) (439 bytes)           *)
(* ========================================================================= *)

let tcalc_x86_best_eval_mc =
  assert_elf_slice "tcalc_x86_best_eval_mc" tcalc_x86_core_object 0x077f
[
  0x53;                                      (* 77f (+0x000): push   %rbx *)
  0x55;                                      (* 780 (+0x001): push   %rbp *)
  0x41; 0x54;                                (* 781 (+0x002): push   %r12 *)
  0x41; 0x55;                                (* 783 (+0x004): push   %r13 *)
  0x41; 0x56;                                (* 785 (+0x006): push   %r14 *)
  0x41; 0x57;                                (* 787 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                    (* 789 (+0x00a): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                          (* 78d (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                          (* 790 (+0x011): mov    %rsi,%rbp *)
  0x49; 0x89; 0xd4;                          (* 793 (+0x014): mov    %rdx,%r12 *)
  0x48; 0xc7; 0x44; 0x24; 0x08; 0x00; 0x00; 0x00; 0x00; (* 796 (+0x017): movq $0x0,0x8(%rsp) *)
  0x48; 0xc7; 0x44; 0x24; 0x10; 0x00; 0x00; 0x00; 0x00; (* 79f (+0x020): movq $0x0,0x10(%rsp) *)
  0xc7; 0x44; 0x24; 0x18; 0x00; 0x00; 0x00; 0x00; (* 7a8 (+0x029): movl $0x0,0x18(%rsp) *)
  0xc7; 0x44; 0x24; 0x1c; 0x00; 0x00; 0x00; 0x00; (* 7b0 (+0x031): movl $0x0,0x1c(%rsp) *)
  0xc7; 0x44; 0x24; 0x20; 0x00; 0x00; 0x00; 0x00; (* 7b8 (+0x039): movl $0x0,0x20(%rsp) *)
  0x44; 0x8b; 0xab; 0xb8; 0x00; 0x00; 0x00;  (* 7c0 (+0x041): mov    0xb8(%rbx),%r13d *)
  0x41; 0x83; 0xfd; 0xff;                    (* 7c7 (+0x048): cmp    $0xffffffff,%r13d *)
  0x0f; 0x84; 0xfa; 0x00; 0x00; 0x00;        (* 7cb (+0x04c): je     8cb (+0x14c) *)
  0x48; 0x89; 0xdf;                          (* 7d1 (+0x052): mov    %rbx,%rdi *)
  0xe8; 0x2a; 0xf8; 0xff; 0xff;              (* 7d4 (+0x055): call   3 (.Lq_fuel_tick) *)
  0x85; 0xc0;                                (* 7d9 (+0x05a): test   %eax,%eax *)
  0x0f; 0x84; 0x3f; 0x01; 0x00; 0x00;        (* 7db (+0x05c): je     920 (+0x1a1) *)
  0x44; 0x89; 0xe8;                          (* 7e1 (+0x062): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                    (* 7e4 (+0x065): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                    (* 7e8 (+0x069): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x7b; 0x58;                    (* 7ec (+0x06d): add    0x58(%rbx),%r15 *)
  0x41; 0x8b; 0x4c; 0x24; 0x04;              (* 7f0 (+0x071): mov    0x4(%r12),%ecx *)
  0x83; 0xf9; 0xff;                          (* 7f5 (+0x076): cmp    $0xffffffff,%ecx *)
  0x74; 0x0a;                                (* 7f8 (+0x079): je     804 (+0x085) *)
  0x41; 0x3b; 0x4f; 0x10;                    (* 7fa (+0x07b): cmp    0x10(%r15),%ecx *)
  0x0f; 0x85; 0xaf; 0x00; 0x00; 0x00;        (* 7fe (+0x07f): jne    8b3 (+0x134) *)
  0x48; 0x89; 0xdf;                          (* 804 (+0x085): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                          (* 807 (+0x088): mov    %rbp,%rsi *)
  0x4c; 0x89; 0xe2;                          (* 80a (+0x08b): mov    %r12,%rdx *)
  0x44; 0x89; 0xe9;                          (* 80d (+0x08e): mov    %r13d,%ecx *)
  0xe8; 0xbf; 0xf9; 0xff; 0xff;              (* 810 (+0x091): call   1d4 (.Lq_classify) *)
  0x48; 0x85; 0xc0;                          (* 815 (+0x096): test   %rax,%rax *)
  0x0f; 0x88; 0x09; 0x01; 0x00; 0x00;        (* 818 (+0x099): js     927 (+0x1a8) *)
  0x83; 0xf8; 0x00;                          (* 81e (+0x09f): cmp    $0x0,%eax *)
  0x0f; 0x84; 0x8c; 0x00; 0x00; 0x00;        (* 821 (+0x0a2): je     8b3 (+0x134) *)
  0x83; 0xf8; 0x02;                          (* 827 (+0x0a8): cmp    $0x2,%eax *)
  0x0f; 0x84; 0xde; 0x00; 0x00; 0x00;        (* 82a (+0x0ab): je     90e (+0x18f) *)
  0x83; 0xf8; 0x03;                          (* 830 (+0x0b1): cmp    $0x3,%eax *)
  0x74; 0x76;                                (* 833 (+0x0b4): je     8ab (+0x12c) *)
  0x44; 0x89; 0xe8;                          (* 835 (+0x0b6): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                    (* 838 (+0x0b9): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                    (* 83c (+0x0bd): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x7b; 0x58;                    (* 840 (+0x0c1): add    0x58(%rbx),%r15 *)
  0x4d; 0x8b; 0x37;                          (* 844 (+0x0c5): mov    (%r15),%r14 *)
  0x48; 0x89; 0xdf;                          (* 847 (+0x0c8): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                          (* 84a (+0x0cb): mov    %rbp,%rsi *)
  0x41; 0x8b; 0x57; 0x08;                    (* 84d (+0x0ce): mov    0x8(%r15),%edx *)
  0x41; 0x8b; 0x4c; 0x24; 0x40;              (* 851 (+0x0d2): mov    0x40(%r12),%ecx *)
  0x4c; 0x8d; 0x04; 0x24;                    (* 856 (+0x0d7): lea    (%rsp),%r8 *)
  0xe8; 0x73; 0xfa; 0xff; 0xff;              (* 85a (+0x0db): call   2d2 (.Lq_score) *)
  0x48; 0x83; 0xf8; 0xff;                    (* 85f (+0x0e0): cmp    $-1,%rax *)
  0x0f; 0x8c; 0xbe; 0x00; 0x00; 0x00;        (* 863 (+0x0e4): jl     927 (+0x1a8) *)
  0x74; 0x40;                                (* 869 (+0x0ea): je     8ab (+0x12c) *)
  0x48; 0x85; 0xc0;                          (* 86b (+0x0ec): test   %rax,%rax *)
  0x0f; 0x84; 0x9a; 0x00; 0x00; 0x00;        (* 86e (+0x0ef): je     90e (+0x18f) *)
  0x48; 0x8b; 0x0c; 0x24;                    (* 874 (+0x0f5): mov    (%rsp),%rcx *)
  0x4d; 0x3b; 0x74; 0x24; 0x38;              (* 878 (+0x0f9): cmp    0x38(%r12),%r14 *)
  0x75; 0x0f;                                (* 87d (+0x0fe): jne    88e (+0x10f) *)
  0x48; 0x89; 0x4c; 0x24; 0x08;              (* 87f (+0x100): mov    %rcx,0x8(%rsp) *)
  0xc7; 0x44; 0x24; 0x18; 0x01; 0x00; 0x00; 0x00; (* 884 (+0x105): movl $0x1,0x18(%rsp) *)
  0xeb; 0x25;                                (* 88c (+0x10d): jmp    8b3 (+0x134) *)
  0x83; 0x7c; 0x24; 0x1c; 0x00;              (* 88e (+0x10f): cmpl   $0x0,0x1c(%rsp) *)
  0x74; 0x07;                                (* 893 (+0x114): je     89c (+0x11d) *)
  0x48; 0x3b; 0x4c; 0x24; 0x10;              (* 895 (+0x116): cmp    0x10(%rsp),%rcx *)
  0x7e; 0x17;                                (* 89a (+0x11b): jle    8b3 (+0x134) *)
  0x48; 0x89; 0x4c; 0x24; 0x10;              (* 89c (+0x11d): mov    %rcx,0x10(%rsp) *)
  0xc7; 0x44; 0x24; 0x1c; 0x01; 0x00; 0x00; 0x00; (* 8a1 (+0x122): movl $0x1,0x1c(%rsp) *)
  0xeb; 0x08;                                (* 8a9 (+0x12a): jmp    8b3 (+0x134) *)
  0xc7; 0x44; 0x24; 0x20; 0x01; 0x00; 0x00; 0x00; (* 8ab (+0x12c): movl $0x1,0x20(%rsp) *)
  0x44; 0x89; 0xe8;                          (* 8b3 (+0x134): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                    (* 8b6 (+0x137): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                    (* 8ba (+0x13b): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x7b; 0x58;                    (* 8be (+0x13f): add    0x58(%rbx),%r15 *)
  0x45; 0x8b; 0x6f; 0x18;                    (* 8c2 (+0x143): mov    0x18(%r15),%r13d *)
  0xe9; 0xfc; 0xfe; 0xff; 0xff;              (* 8c6 (+0x147): jmp    7c7 (+0x048) *)
  0x83; 0x7c; 0x24; 0x18; 0x00;              (* 8cb (+0x14c): cmpl   $0x0,0x18(%rsp) *)
  0x74; 0x35;                                (* 8d0 (+0x151): je     907 (+0x188) *)
  0x83; 0x7c; 0x24; 0x1c; 0x00;              (* 8d2 (+0x153): cmpl   $0x0,0x1c(%rsp) *)
  0x74; 0x1e;                                (* 8d7 (+0x158): je     8f7 (+0x178) *)
  0x48; 0x8b; 0x44; 0x24; 0x08;              (* 8d9 (+0x15a): mov    0x8(%rsp),%rax *)
  0x48; 0x8b; 0x4c; 0x24; 0x10;              (* 8de (+0x15f): mov    0x10(%rsp),%rcx *)
  0x41; 0x83; 0x7c; 0x24; 0x44; 0x00;        (* 8e3 (+0x164): cmpl   $0x0,0x44(%r12) *)
  0x75; 0x07;                                (* 8e9 (+0x16a): jne    8f2 (+0x173) *)
  0x48; 0x39; 0xc8;                          (* 8eb (+0x16c): cmp    %rcx,%rax *)
  0x7c; 0x1e;                                (* 8ee (+0x16f): jl     90e (+0x18f) *)
  0xeb; 0x05;                                (* 8f0 (+0x171): jmp    8f7 (+0x178) *)
  0x48; 0x39; 0xc8;                          (* 8f2 (+0x173): cmp    %rcx,%rax *)
  0x7e; 0x17;                                (* 8f5 (+0x176): jle    90e (+0x18f) *)
  0x83; 0x7c; 0x24; 0x20; 0x00;              (* 8f7 (+0x178): cmpl   $0x0,0x20(%rsp) *)
  0x75; 0x19;                                (* 8fc (+0x17d): jne    917 (+0x198) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;  (* 8fe (+0x17f): mov    $0x1,%rax *)
  0xeb; 0x20;                                (* 905 (+0x186): jmp    927 (+0x1a8) *)
  0x83; 0x7c; 0x24; 0x20; 0x00;              (* 907 (+0x188): cmpl   $0x0,0x20(%rsp) *)
  0x75; 0x09;                                (* 90c (+0x18d): jne    917 (+0x198) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00;  (* 90e (+0x18f): mov    $0x0,%rax *)
  0xeb; 0x10;                                (* 915 (+0x196): jmp    927 (+0x1a8) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;  (* 917 (+0x198): mov    $-1,%rax *)
  0xeb; 0x07;                                (* 91e (+0x19f): jmp    927 (+0x1a8) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff;  (* 920 (+0x1a1): mov    $-2,%rax *)
  0x48; 0x83; 0xc4; 0x28;                    (* 927 (+0x1a8): add    $0x28,%rsp *)
  0x41; 0x5f;                                (* 92b (+0x1ac): pop    %r15 *)
  0x41; 0x5e;                                (* 92d (+0x1ae): pop    %r14 *)
  0x41; 0x5d;                                (* 92f (+0x1b0): pop    %r13 *)
  0x41; 0x5c;                                (* 931 (+0x1b2): pop    %r12 *)
  0x5d;                                      (* 933 (+0x1b4): pop    %rbp *)
  0x5b;                                      (* 934 (+0x1b5): pop    %rbx *)
  0xc3                                       (* 935 (+0x1b6): ret *)
];;

let TCALC_X86_BEST_EVAL_EXEC = X86_MK_EXEC_RULE tcalc_x86_best_eval_mc;;
let BYTES_LOADED_Q_BEST_EVAL = prove_queries_slice_loaded 0x077f tcalc_x86_best_eval_mc;;

(* Abstract final verdict and loop specification for tcalc_x86_best_eval. *)
let best_eval_final_spec = new_definition
 `best_eval_final_spec (strict_uniq:int32) (found_cand:int32) (has_other:int32)
                       (undet_ovf:int32) (cand_score:int64) (best_other:int64) : int64 =
    if found_cand = word 0 then
      if ~(undet_ovf = word 0) then word 0xffffffffffffffff else word 0
    else if ~(has_other = word 0) /\
            (if strict_uniq = word 0 then ival cand_score < ival best_other
             else ival cand_score <= ival best_other) then
      word 0
    else if ~(undet_ovf = word 0) then word 0xffffffffffffffff
    else word 1`;;

(* Semantic monotonicity law: definite loss against another definite member
   refutes with TC_FALSE (0) EVEN IF undet_ovf != 0 (undetermined/overflow occurred). *)
let BEST_EVAL_DEFINITE_LOSS_BEATS_UNDET = prove
 (`!(strict_uniq:int32) (found_cand:int32) (has_other:int32)
   (undet_ovf:int32) (cand_score:int64) (best_other:int64).
     ~(found_cand = word 0) /\ ~(has_other = word 0) /\
     (if strict_uniq = word 0 then ival cand_score < ival best_other
      else ival cand_score <= ival best_other)
     ==> best_eval_final_spec strict_uniq found_cand has_other undet_ovf cand_score best_other = word 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[best_eval_final_spec] THEN ASM_REWRITE_TAC[]);;

let best_eval_loop_halts = new_recursive_definition num_RECURSION
 `(best_eval_loop_halts 0
      (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (cls_f:A->int32->int64#A) (score_f:A->int32->int64#int64#A)
      (sl_id:int32->int64) (sl_label:int32->int32) (sl_space:int32->int32) (sl_next:int32->int32)
      (g_space:int32) (cand_occ:int64)
      (cand_score:int64) (best_other:int64) (found_cand:int32) (has_other:int32) (undet_ovf:int32)
      (cur:int32) (st:A) = F) /\
  (best_eval_loop_halts (SUC nsteps)
      fuel_en vm_fuel vm_fuel_dec cls_f score_f sl_id sl_label sl_space sl_next
      g_space cand_occ cand_score best_other found_cand has_other undet_ovf cur st =
      if cur = word 0xffffffff then T
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then T
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          best_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
            sl_id sl_label sl_space sl_next g_space cand_occ
            cand_score best_other found_cand has_other undet_ovf nxt st1
        else
          let cr = cls_f st1 cur in
          let crc = FST cr in
          let st2 = SND cr in
          if ival crc < &0 then T
          else if word_subword crc (0, 32):int32 = word 0 then
            best_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
              sl_id sl_label sl_space sl_next g_space cand_occ
              cand_score best_other found_cand has_other undet_ovf nxt st2
          else if word_subword crc (0, 32):int32 = word 2 then T
          else if word_subword crc (0, 32):int32 = word 3 then
            best_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
              sl_id sl_label sl_space sl_next g_space cand_occ
              cand_score best_other found_cand has_other (word 1) nxt st2
          else
            let sr = score_f st2 (sl_label cur) in
            let src = FST sr in
            let sv = FST (SND sr) in
            let st3 = SND (SND sr) in
            if ival src < --(&1) then T
            else if src = word 0xffffffffffffffff then
              best_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                sl_id sl_label sl_space sl_next g_space cand_occ
                cand_score best_other found_cand has_other (word 1) nxt st3
            else if src = word 0 then T
            else if sl_id cur = cand_occ then
              best_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                sl_id sl_label sl_space sl_next g_space cand_occ
                sv best_other (word 1) has_other undet_ovf nxt st3
            else if has_other = word 0 \/ ival best_other < ival sv then
              best_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                sl_id sl_label sl_space sl_next g_space cand_occ
                cand_score sv found_cand (word 1) undet_ovf nxt st3
            else
              best_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                sl_id sl_label sl_space sl_next g_space cand_occ
                cand_score best_other found_cand has_other undet_ovf nxt st3)`;;

let best_eval_loop_spec = new_recursive_definition num_RECURSION
 `(best_eval_loop_spec 0
      (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (cls_f:A->int32->int64#A) (score_f:A->int32->int64#int64#A)
      (sl_id:int32->int64) (sl_label:int32->int32) (sl_space:int32->int32) (sl_next:int32->int32)
      (g_space:int32) (cand_occ:int64) (strict_uniq:int32)
      (cand_score:int64) (best_other:int64) (found_cand:int32) (has_other:int32) (undet_ovf:int32)
      (cur:int32) (st:A) =
      (word 0xfffffffffffffffe:int64, st)) /\
  (best_eval_loop_spec (SUC nsteps)
      fuel_en vm_fuel vm_fuel_dec cls_f score_f sl_id sl_label sl_space sl_next
      g_space cand_occ strict_uniq cand_score best_other found_cand has_other undet_ovf cur st =
      if cur = word 0xffffffff then
        (best_eval_final_spec strict_uniq found_cand has_other undet_ovf cand_score best_other, st)
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then
        (word 0xfffffffffffffffe:int64, st)
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          best_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
            sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq
            cand_score best_other found_cand has_other undet_ovf nxt st1
        else
          let cr = cls_f st1 cur in
          let crc = FST cr in
          let st2 = SND cr in
          if ival crc < &0 then (crc, st2)
          else if word_subword crc (0, 32):int32 = word 0 then
            best_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
              sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq
              cand_score best_other found_cand has_other undet_ovf nxt st2
          else if word_subword crc (0, 32):int32 = word 2 then (word 0:int64, st2)
          else if word_subword crc (0, 32):int32 = word 3 then
            best_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
              sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq
              cand_score best_other found_cand has_other (word 1) nxt st2
          else
            let sr = score_f st2 (sl_label cur) in
            let src = FST sr in
            let sv = FST (SND sr) in
            let st3 = SND (SND sr) in
            if ival src < --(&1) then (src, st3)
            else if src = word 0xffffffffffffffff then
              best_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq
                cand_score best_other found_cand has_other (word 1) nxt st3
            else if src = word 0 then (word 0:int64, st3)
            else if sl_id cur = cand_occ then
              best_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq
                sv best_other (word 1) has_other undet_ovf nxt st3
            else if has_other = word 0 \/ ival best_other < ival sv then
              best_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq
                cand_score sv found_cand (word 1) undet_ovf nxt st3
            else
              best_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq
                cand_score best_other found_cand has_other undet_ovf nxt st3)`;;

let best_eval_spec = new_definition
 `best_eval_spec (nsteps:num) (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
                 (cls_f:A->int32->int64#A) (score_f:A->int32->int64#int64#A)
                 (sl_id:int32->int64) (sl_label:int32->int32) (sl_space:int32->int32) (sl_next:int32->int32)
                 (g_space:int32) (cand_occ:int64) (strict_uniq:int32) (first_occ:int32) (st:A) =
    best_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
      sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq
      (word 0) (word 0) (word 0) (word 0) (word 0) first_occ st`;;

let q_guard_best_ro_mem = new_definition
 `q_guard_best_ro_mem (vm:int64) (g:int64) (fuel_en:int32) (first_occ:int32)
                      (g_space:int32) (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
                      (cand_occ:int64) (score_arg:int32) (strict_uniq:int32) s <=>
    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
    read (memory :> bytes32 (word_add g (word 4))) s = g_space /\
    read (memory :> bytes32 (word_add g (word 8))) s = g_pat /\
    read (memory :> bytes64 (word_add g (word 56))) s = cand_occ /\
    read (memory :> bytes32 (word_add g (word 64))) s = score_arg /\
    read (memory :> bytes32 (word_add g (word 68))) s = strict_uniq /\
    read (memory :> bytes32 (word_add g (word 72))) s = g_pat_wild /\
    read (memory :> bytes32 (word_add g (word 76))) s = g_wild_sym`;;

let () = q_ro_mem_defs := q_guard_best_ro_mem :: !q_ro_mem_defs;;

let Q_SIGNED_LT_CMP64 = SIGNED_CMP64_FLAGS;;

let TCALC_X86_BEST_EVAL_EPILOGUE = prove
 (`!(pc:num) (stackpointer:int64) (returnaddress:int64) (rv:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x077f)) tcalc_x86_best_eval_mc /\
            read RIP s = word (pc + 0x0927) /\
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
       (MAYCHANGE [RSP; RIP; RBX; RBP; R12; R13; R14; R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_be = pc + 0x077f` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x1a8)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 424 = pc + 2343`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOME_FLAGS] THEN TRY (CONJ_TAC THENL [WORD_PC_TAC; ALL_TAC]) THEN SAFE_MONOTONE_MAYCHANGE_TAC);;

let TCALC_X86_BEST_EVAL_FINAL = prove
 (`!(pc:num) (stackpointer:int64) (returnaddress:int64) (g:int64)
   (strict_uniq:int32) (found_cand:int32) (has_other:int32) (undet_ovf:int32)
   (cand_score:int64) (best_other:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x077f)) tcalc_x86_best_eval_mc /\
            read RIP s = word (pc + 0x08cb) /\
            read RSP s = word_sub stackpointer (word 88) /\
            read R12 s = g /\
            read (memory :> bytes32 (word_add g (word 68))) s = strict_uniq /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = best_eval_final_spec strict_uniq found_cand has_other undet_ovf cand_score best_other /\
            read RBX s = rbx0 /\ read RBP s = rbp0 /\
            read R12 s = r12_0 /\ read R13 s = r13_0 /\
            read R14 s = r14_0 /\ read R15 s = r15_0)
       (MAYCHANGE [RSP; RIP; RAX; RCX; RBX; RBP; R12; R13; R14; R15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[best_eval_final_spec] THEN
  let BE_FIN_TAC steps =
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_be = pc + 0x077f` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x14c)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 332 = pc + 2251`]; ALL_TAC] THEN
    steps THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOME_FLAGS] THEN TRY (CONJ_TAC THENL [WORD_PC_TAC; ALL_TAC]) THEN SAFE_MONOTONE_MAYCHANGE_TAC in
  ASM_CASES_TAC `found_cand:int32 = word 0` THENL [
    ASM_CASES_TAC `undet_ovf:int32 = word 0` THENL [
      ASM_REWRITE_TAC[] THEN
      BE_FIN_TAC
        (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
         RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
         X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
         RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
         X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--14));
      ASM_REWRITE_TAC[] THEN
      BE_FIN_TAC
        (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
         RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
         X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
         RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
         X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--14))
    ];
    ASM_CASES_TAC `has_other:int32 = word 0` THENL [
      ASM_CASES_TAC `undet_ovf:int32 = word 0` THENL [
        ASM_REWRITE_TAC[] THEN
        BE_FIN_TAC
          (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--6) THEN
           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (7--16));
        ASM_REWRITE_TAC[] THEN
        BE_FIN_TAC
          (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--6) THEN
           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (7--16))
      ];
      ASM_CASES_TAC `strict_uniq:int32 = word 0` THENL [
        ASM_CASES_TAC `ival (cand_score:int64) < ival (best_other:int64)` THENL [
          ASM_REWRITE_TAC[] THEN
          BE_FIN_TAC
            (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--8) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--10) THEN
             RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; INT_NOT_LE] THEN
             X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (11--20));
          ASM_CASES_TAC `undet_ovf:int32 = word 0` THENL [
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `ival (best_other:int64) <= ival (cand_score:int64)` ASSUME_TAC THENL
            [ASM_REWRITE_TAC[GSYM INT_NOT_LT]; ALL_TAC] THEN
            BE_FIN_TAC
              (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--8) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--10) THEN
               RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (11--13) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (14--23));
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `ival (best_other:int64) <= ival (cand_score:int64)` ASSUME_TAC THENL
            [ASM_REWRITE_TAC[GSYM INT_NOT_LT]; ALL_TAC] THEN
            BE_FIN_TAC
              (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--8) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--10) THEN
               RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (11--13) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (14--23))
          ]
        ];
        (* strict_uniq != 0 *)
        ASM_CASES_TAC `ival (cand_score:int64) <= ival (best_other:int64)` THENL [
          ASM_REWRITE_TAC[] THEN
          BE_FIN_TAC
            (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--8) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--10) THEN
             RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; VAL_WORD_SUB_EQ_0; VAL_EQ; INT_LE_LT; IVAL_EQ] THEN
             X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (11--20));
          ASM_CASES_TAC `undet_ovf:int32 = word 0` THENL [
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `ival (best_other:int64) < ival (cand_score:int64) /\ ~(cand_score = best_other)` STRIP_ASSUME_TAC THENL
            [CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM INT_NOT_LE] THEN NO_TAC;
              DISCH_THEN SUBST_ALL_TAC THEN
              FIRST_ASSUM (fun h ->
                let h' = REWRITE_RULE[INT_LE_REFL] h in
                if concl h' = `F` then CONTR_TAC h' else fail()) THEN NO_TAC]; ALL_TAC] THEN
            BE_FIN_TAC
              (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--8) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--10) THEN
               RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; VAL_WORD_SUB_EQ_0; VAL_EQ; INT_LT_IMP_LE] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (11--12) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (13--22));
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `ival (best_other:int64) < ival (cand_score:int64) /\ ~(cand_score = best_other)` STRIP_ASSUME_TAC THENL
            [CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM INT_NOT_LE] THEN NO_TAC;
              DISCH_THEN SUBST_ALL_TAC THEN
              FIRST_ASSUM (fun h ->
                let h' = REWRITE_RULE[INT_LE_REFL] h in
                if concl h' = `F` then CONTR_TAC h' else fail()) THEN NO_TAC]; ALL_TAC] THEN
            BE_FIN_TAC
              (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--8) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--10) THEN
               RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; VAL_WORD_SUB_EQ_0; VAL_EQ; INT_LT_IMP_LE] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (11--12) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (13--22))
          ]
        ]
      ]
    ]
  ]);;

let TCALC_X86_BEST_EVAL_LOOP = prove
 (`!(nsteps:num) (pc:num) (vm:int64) (qvm:int64) (g:int64)
   (nodes:int64) (argv:int64) (slots:int64)
   (nnodes:num) (nargv:num) (nslots:num)
   (fn_deref:int64) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
   (cb_ctx:int64) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
   (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
   (val_fn:int32->int64) (argv_fn:int32->int32)
   (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
   (sl_space:int32->int32) (sl_next:int32->int32)
   (fuel_en:int32) (first_occ:int32) (g_space:int32) (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
   (cand_occ:int64) (score_arg:int32) (strict_uniq:int32)
   (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A)
   (poss_f:A->int32->int32->int64#A) (arith_f:A->int32->int64#int64#A)
   (vm_mem:A->x86state->bool) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
   (ws_frame:x86state->x86state->bool)
   (cand_score:int64) (best_other:int64) (found_cand:int32) (has_other:int32) (undet_ovf:int32)
   (cur:int32) (st:A)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     let cls_f = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                   sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym in
     let score_f = \st0 lbl. q_score_spec deref_f arith_f kind_fn nargs_fn args_fn argv_fn st0 lbl score_arg in
     best_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
       sl_id sl_label sl_space sl_next g_space cand_occ
       cand_score best_other found_cand has_other undet_ovf cur st /\
     (cur = word 0xffffffff \/ val cur < nslots) /\
     (!i:int32. val i < nslots ==> sl_next i = word 0xffffffff \/ val (sl_next i) < nslots) /\
     q_ws_frame_ok ws_frame /\
     q_deref_contract fn_deref cb_ctx deref_f vm_mem ws_frame /\
     q_same_contract fn_same cb_ctx same_f vm_mem ws_frame /\
     q_possible_contract fn_poss cb_ctx poss_f vm_mem ws_frame /\
     q_eval_arith_contract fn_arith cb_ctx arith_f vm_mem ws_frame /\
     (!st0:A t:int32. ~(ival (FST (deref_f st0 t)) < &0)
        ==> val (word_subword (FST (deref_f st0 t)) (0, 32):int32) < nnodes) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 0
        ==> val (args_fn u) + val (nargs_fn u) <= nargv /\
            val (args_fn u) + val (nargs_fn u) < 2 EXP 32) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 8
        ==> val (args_fn u) < nargv) /\
     (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
     (!stk_p:int64 k:num s s'.
        k <= 5760 /\
        nonoverlapping (word_sub stk_p (word k), k) (word_sub stackpointer (word 5760), 0) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word k), k)] ,,
         MAYCHANGE [events]) s s' ==> !st0:A. vm_mem st0 s ==> vm_mem st0 s') /\
     (!st0:A s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 5760), 5760)] ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s' ==> vm_mem (vm_fuel_dec st0) s') /\
     (!s s'. ws_frame s s' ==>
               read (memory :> bytes (word pc, 2395)) s' = read (memory :> bytes (word pc, 2395)) s /\
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s' =
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s /\
               read (memory :> bytes (g, 96)) s' = read (memory :> bytes (g, 96)) s /\
               (q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s ==>
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s') /\
               (q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s ==>
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s') /\
               (q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s ==>
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s') /\
               (q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s ==>
                q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s')) /\
     40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\ 40 * nslots <= 2 EXP 64 /\ 4 * val nsl <= 2 EXP 64 /\
     nonoverlapping (word pc, 2395) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (word pc, 2395) (word_add vm (word 144), 8) /\
     nonoverlapping (word_add vm (word 144), 8) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (g, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (g, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (vm, 192) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (vm, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (word_add vm (word 176), 16) (word_add vm (word 144), 8) /\
     nonoverlapping (nodes, 40 * nnodes) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (nodes, 40 * nnodes) (word_add vm (word 144), 8) /\
     nonoverlapping (argv, 4 * nargv) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (argv, 4 * nargv) (word_add vm (word 144), 8) /\
     nonoverlapping (slots, 40 * nslots) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (slots, 40 * nslots) (word_add vm (word 144), 8) /\
     (~(slot_opened = word 0) ==>
        nonoverlapping (slot_opened, 4 * val nsl) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (slot_opened, 4 * val nsl) (word_add vm (word 144), 8))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x07c7) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                read R13 s = word_zx cur /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                vm_mem st s)
           (\s. let res = best_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                            sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq
                            cand_score best_other found_cand has_other undet_ovf cur st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND res) s)
           (query_eval_write_frame stackpointer vm ws_frame)`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[best_eval_loop_halts; LET_DEF; LET_END_DEF];
    REPEAT GEN_TAC THEN REWRITE_TAC[best_eval_loop_halts; best_eval_loop_spec; query_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    let BE_VM_PRES_TAC =
      FIRST_ASSUM (fun h ->
        if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
           not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
           not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
          MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
          EXISTS_TAC `s0:x86state` THEN REPEAT CONJ_TAC THENL [
            ARITH_TAC;
            NONOVERLAPPING_TAC;
            ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `5760`;
            FIRST_X_ASSUM (fun vh ->
              if is_comb (concl vh) && is_comb (rator (concl vh)) &&
                 rator (rator (concl vh)) = `vm_mem:A->x86state->bool` && rand (concl vh) = `s0:x86state`
              then MP_TAC vh THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
              else fail())
          ]
        else fail()) in
    let BE_RO_PRES_TAC = Q_RO_PRES_STACK_TAC `5760` in
    let BE_EPILOGUE_TAC =
      W (fun (_, w) ->
        let pre = lhand (rator w) in
        let rv = find_term (fun t -> is_eq t && is_comb (lhs t) && rator (lhs t) = `read RAX`) pre in
        let th = SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; rhs rv;
                        `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                       TCALC_X86_BEST_EVAL_EPILOGUE in
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC BYTES_LOADED_Q_BEST_EVAL THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        FIRST_ASSUM (fun h ->
          if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
             not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
             not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
            MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
            EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
            REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
          else fail())
      ] in
    let BE_NEXT_AND_IH_TAC cs_tm bo_tm fc_tm ho_tm uo_tm st_tm =
      ENSURES_SEQUENCE_TAC `pc + 0x07c7`
       (mk_abs (`s:x86state`, list_mk_conj [
         `bytes_loaded s (word pc) tcalc_x86_queries_mc`;
         `read RSP s = word_sub stackpointer (word 88)`;
         `read RBX s = vm`; `read RBP s = qvm`; `read R12 s = g`;
         `read R13 s = word_zx (sl_next (cur:int32))`;
         mk_eq (`read (memory :> bytes64 (word_sub stackpointer (word 80))) s`, cs_tm);
         mk_eq (`read (memory :> bytes64 (word_sub stackpointer (word 72))) s`, bo_tm);
         mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 64))) s`, fc_tm);
         mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 60))) s`, ho_tm);
         mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 56))) s`, uo_tm);
         `read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0`;
         `read (memory :> bytes64 stackpointer) s = returnaddress`;
         `q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s`;
         `q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s`;
         `q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s`;
         `q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s`;
         mk_comb (mk_comb (`vm_mem:A->x86state->bool`, st_tm), `s:x86state`)])) THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
            let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
            STRIP_ASSUME_TAC dth THEN
            STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
          else fail()) THEN
        ABBREV_TAC `pc_be = pc + 0x077f` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x134)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 308 = pc + 2227`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--6) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
        TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `5760`;
        SIMP_HALTS_ASSUM_TAC "best_eval_loop_halts" THEN
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
           `nodes:int64`; `argv:int64`; `slots:int64`;
           `nnodes:num`; `nargv:num`; `nslots:num`;
           `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
           `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
           `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
           `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
           `sl_space:int32->int32`; `sl_next:int32->int32`;
           `fuel_en:int32`; `first_occ:int32`; `g_space:int32`; `g_pat:int32`; `g_pat_wild:int32`; `g_wild_sym:int32`;
           `cand_occ:int64`; `score_arg:int32`; `strict_uniq:int32`;
           `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`;
           `poss_f:A->int32->int32->int64#A`; `arith_f:A->int32->int64#int64#A`;
           `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
           `ws_frame:x86state->x86state->bool`;
           cs_tm; bo_tm; fc_tm; ho_tm; uo_tm; `(sl_next:int32->int32) (cur:int32)`; st_tm;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
        ASM_REWRITE_TAC[query_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
        TRY (ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN LIGHT_MESON_TAC[]; ALL_TAC]) THEN
        IH_ENSURES_TAC
      ] in
    ASM_CASES_TAC `cur:int32 = word 0xffffffff` THENL [
      (* End of slot list -> jump to .Lbe_done (pc + 0x08cb) -> TCALC_X86_BEST_EVAL_FINAL *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x08cb`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read R12 s = g /\
            read (memory :> bytes32 (word_add g (word 68))) s = strict_uniq /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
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
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_best_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `q_guard_best_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_be = pc + 0x077f` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x048)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 72 = pc + 1991`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `5760`;
        MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `g:int64`;
                       `strict_uniq:int32`; `found_cand:int32`; `has_other:int32`; `undet_ovf:int32`;
                       `cand_score:int64`; `best_other:int64`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                      TCALC_X86_BEST_EVAL_FINAL) THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC BYTES_LOADED_Q_BEST_EVAL THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM (fun h ->
            if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
               not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
               not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
              MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
              EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
              REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
            else fail())
        ]
      ];
      (* cur != TR_NIL *)
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `val (cur:int32) < nslots` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `ft_ok:int64 = if ~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) st = word 0 then word 0 else word 1` THEN
      ABBREV_TAC `st1:A = if ~(fuel_en:int32 = word 0) /\ ~((vm_fuel:A->int64) st = word 0) then vm_fuel_dec st else st` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x07d9`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RAX s = ft_ok /\
            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
            read R13 s = word_zx cur /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
            q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
            q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
            q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
            (vm_mem:A->x86state->bool) (st1:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0003`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 96) /\
              read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x07d9) /\
              read RDI s = vm /\
              read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
              read R13 s = word_zx cur /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
              read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
              q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
              q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
              q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
          ABBREV_TAC `pc_be = pc + 0x077f` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x048)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 72 = pc + 1991`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 90 = pc + 2009`] THEN NO_TAC) THEN
          TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
          TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5760`;
          ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ ~((vm_fuel:A->int64) st = word 0)` THENL [
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `(vm_fuel:A->int64) st`;
                           `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x07d9):int64`]
                          TCALC_X86_Q_FUEL_TICK_CORRECT) THEN
            ANTS_TAC THENL [
              CONJ_TAC THEN NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC;
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THENL [
                MATCH_MP_TAC BYTES_LOADED_Q_FUEL_TICK THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_best_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `q_guard_best_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (fun h ->
                  if is_forall (concl h) && can (find_term ((=) `vm_fuel:A->int64`)) (concl h) &&
                     not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) then
                    MATCH_MP_TAC h THEN ASM_REWRITE_TAC[]
                  else fail())
              ];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
              FIRST_ASSUM (fun h ->
                if is_forall (concl h) && can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h) then
                  MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                  STACK_MAYCHANGE_TAC `5760`
                else fail())
            ];
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `(vm_fuel:A->int64) st`;
                           `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x07d9):int64`]
                          TCALC_X86_Q_FUEL_TICK_NOCHANGE) THEN
            ANTS_TAC THENL [LIGHT_MESON_TAC[]; DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THENL [
                MATCH_MP_TAC BYTES_LOADED_Q_FUEL_TICK THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_best_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `q_guard_best_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (fun h ->
                  if is_forall (concl h) && can (find_term ((=) `vm_fuel:A->int64`)) (concl h) &&
                     not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) then
                    MATCH_MP_TAC h THEN ASM_REWRITE_TAC[]
                  else fail())
              ];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
              BE_VM_PRES_TAC
            ]
          ]
        ];
        (* Fuel exhausted vs OK *)
        ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) st = word 0` THENL [
          FIRST_ASSUM STRIP_ASSUME_TAC THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          SUBGOAL_THEN `ft_ok:int64 = word 0 /\ st1:A = st` STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0927`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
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
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
            ABBREV_TAC `pc_be = pc + 0x077f` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x05a)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 90 = pc + 2009`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_AND_IDEM32; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC [3] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `5760`;
            BE_EPILOGUE_TAC
          ];
          (* Fuel OK *)
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `ft_ok:int64 = word 1 /\ (if ~(fuel_en:int32 = word 0) then vm_fuel_dec st else st) = st1:A`
            STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN
           ASM_CASES_TAC `fuel_en:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
           SUBGOAL_THEN `~((vm_fuel:A->int64) st = word 0)` (fun h -> REWRITE_TAC[h] THEN NO_TAC) THEN
           LIGHT_MESON_TAC[] THEN NO_TAC; ALL_TAC] THEN
          ASM_CASES_TAC `~(g_space:int32 = word 0xffffffff) /\ ~(sl_space (cur:int32) = g_space)` THENL [
            FIRST_ASSUM STRIP_ASSUME_TAC THEN
            SUBGOAL_THEN `~(g_space:int32 = sl_space (cur:int32))` ASSUME_TAC THENL
            [ASM_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x08b3`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                  read R13 s = word_zx cur /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                  read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                  q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                  q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                  q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                  let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC dth THEN
                  STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                else fail()) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_best_ro_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `q_guard_best_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_be = pc + 0x077f` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x05a)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 90 = pc + 2009`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--6) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (7--9) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (10--11) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
              TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `5760`;
              BE_NEXT_AND_IH_TAC `cand_score:int64` `best_other:int64` `found_cand:int32` `has_other:int32` `undet_ovf:int32` `st1:A`
            ];
            (* Space matches -> call .Lq_classify(vm, qvm, g, cur) -> pc + 0x0815 *)
            SUBGOAL_THEN `g_space:int32 = word 0xffffffff \/ sl_space (cur:int32) = g_space` ASSUME_TAC THENL
            [LIGHT_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ABBREV_TAC `cr = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                               sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym (st1:A) cur` THEN
            ABBREV_TUPLE_TAC "cr" ["crc"; "st2"] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0815`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RAX s = crc /\
                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                  read R13 s = word_zx cur /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                  read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                  q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                  q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                  q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x01d4`
               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                    read RSP s = word_sub stackpointer (word 96) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0815) /\
                    read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\ read ECX s = cur /\
                    read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                    read R13 s = word_zx cur /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                    read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                    q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                    q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                    q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                    (vm_mem:A->x86state->bool) (st1:A) s` THEN
              CONJ_TAC THENL [
                (let STEP_TO_CLS extra =
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                  FIRST_ASSUM (fun th ->
                    if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                      let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                      STRIP_ASSUME_TAC dth THEN
                      STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                    else fail()) THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_best_ro_mem; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `q_guard_best_ro_mem`)) (concl th))) THEN
                  ABBREV_TAC `pc_be = pc + 0x077f` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x05a)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 90 = pc + 2009`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--6) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                  extra THEN
                  ENSURES_FINAL_STATE_TAC THEN
                  ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                  TRY_CONJS_TAC [
                    PRESERVE_QUERIES_BYTES_TAC;
                    EXPAND_TAC "pc_be" THEN WORD_PC_TAC;
                    EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 150 = pc + 2069`];
                    PRESERVE_REG32_TAC ECX;
                    ALL_TAC
                  ] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
                  TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `5760` in
                ASM_CASES_TAC `g_space:int32 = word 0xffffffff` THENL [
                  STEP_TO_CLS
                    (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (7--9) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (10--14));
                  SUBGOAL_THEN `sl_space (cur:int32) = g_space` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
                  STEP_TO_CLS
                    (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (7--9) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (10--11) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (12--16))
                ]);
                (* Call TCALC_X86_Q_CLASSIFY_CORRECT at sp' = stackpointer - 96 *)
                MP_TAC (SPECL
                  [`pc:num`; `vm:int64`; `qvm:int64`; `g:int64`; `nodes:int64`; `argv:int64`; `slots:int64`;
                   `nnodes:num`; `nargv:num`; `nslots:num`;
                   `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                   `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                   `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                   `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
                   `sl_space:int32->int32`; `sl_next:int32->int32`;
                   `g_pat:int32`; `g_pat_wild:int32`; `g_wild_sym:int32`;
                   `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                   `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                   `st1:A`; `cur:int32`;
                   `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0815):int64`;
                   `vm:int64`; `qvm:int64`; `g:int64`; `word_zx (cur:int32):int64`; `word 0:int64`]
                  TCALC_X86_Q_CLASSIFY_CORRECT) THEN
                (* Note: R14 is dead across .Lq_classify; quantify r14_any via ENSURES_SUBLEMMA_CALL *)
                DISCH_THEN (K ALL_TAC) THEN
                MP_TAC (GEN `r14_any:int64` (SPECL
                  [`pc:num`; `vm:int64`; `qvm:int64`; `g:int64`; `nodes:int64`; `argv:int64`; `slots:int64`;
                   `nnodes:num`; `nargv:num`; `nslots:num`;
                   `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                   `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                   `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                   `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
                   `sl_space:int32->int32`; `sl_next:int32->int32`;
                   `g_pat:int32`; `g_pat_wild:int32`; `g_wild_sym:int32`;
                   `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
                   `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                   `st1:A`; `cur:int32`;
                   `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0815):int64`;
                   `vm:int64`; `qvm:int64`; `g:int64`; `word_zx (cur:int32):int64`; `r14_any:int64`]
                  TCALC_X86_Q_CLASSIFY_CORRECT)) THEN
                DISCH_THEN (fun gth ->
                  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
                  EXISTS_TAC `\s. ?r14_any:int64.
                    bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                    read RIP s = word (pc + 0x01d4) /\
                    read RSP s = word_sub stackpointer (word 96) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0815) /\
                    read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\ read ECX s = cur /\
                    read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                    read R13 s = word_zx cur /\ read R14 s = r14_any /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                    read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                    q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                    q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                    q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                    (vm_mem:A->x86state->bool) (st1:A) s` THEN
                  CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                    EXISTS_TAC `read R14 s` THEN ASM_REWRITE_TAC[];
                    ENSURES_EXISTS_LEFT_TAC THEN X_GEN_TAC `r14_any:int64` THEN
                    MP_TAC (SPEC `r14_any:int64` gth)
                  ]) THEN
                ANTS_TAC THENL [
                  REPEAT CONJ_TAC THEN
                  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
                  TRY (DISCH_TAC THEN NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN
                       FIRST_ASSUM (fun h -> if is_imp (concl h) && lhand (concl h) = `~(slot_opened:int64 = word 0)` then
                         STRIP_ASSUME_TAC (MP h (ASSUME `~(slot_opened:int64 = word 0)`)) else fail()) THEN
                       NONOVERLAPPING_TAC THEN NO_TAC) THEN
                  TRY (MAP_EVERY X_GEN_TAC [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] THEN
                       STRIP_TAC THEN X_GEN_TAC `st0:A` THEN DISCH_TAC THEN
                       RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
                       FIRST_X_ASSUM (fun h ->
                         if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
                            not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
                            not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
                           MP_TAC (SPECL [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] h)
                         else fail()) THEN
                       ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
                       ANTS_TAC THENL [SAFE_ARITH_TAC; DISCH_THEN (MP_TAC o SPEC `st0:A`) THEN ASM_REWRITE_TAC[]] THEN NO_TAC) THEN
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN DISCH_TAC THEN
                  FIRST_ASSUM (fun h ->
                    if is_ws_pres_term `ws_frame:x86state->x86state->bool` (concl h) then
                      STRIP_ASSUME_TAC (MP (SPECL [`s0:x86state`; `s1:x86state`] h) (ASSUME `(ws_frame:x86state->x86state->bool) s0 s1`))
                    else fail()) THEN
                  ASM_REWRITE_TAC[] THEN NORM_STACK_ASSUMS_TAC THEN
                  MATCH_MP_TAC (SPEC `16` READ_BYTES_EQ_SUBRANGE) THEN
                  EXISTS_TAC `word_sub (stackpointer:int64) (word 5760)` THEN EXISTS_TAC `5768` THEN
                  ASM_REWRITE_TAC[] THEN
                  CONJ_TAC THENL [CONV_TAC WORD_RULE; ARITH_TAC];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_best_ro_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `q_guard_best_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[];
                    REWRITE_TAC[q_classify_write_frame; SOME_FLAGS] THEN
                    NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                    REWRITE_TAC[q_classify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                    NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["crc"; "st2"; "cr"] THEN ASM_REWRITE_TAC[] THEN
                    Q_PM_TRAMPOLINE_PRES_TAC
                  ]
                ]
              ];
              (* Dispatch on crc at pc + 0x0815 *)
              ASM_CASES_TAC `ival (crc:int64) < &0` THENL [
                ASM_REWRITE_TAC[FST; SND] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x0927`
                 `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                      read RSP s = word_sub stackpointer (word 88) /\
                      read RAX s = crc /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (vm_mem:A->x86state->bool) (st2:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                  ABBREV_TAC `pc_be = pc + 0x077f` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x096)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 150 = pc + 2069`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
                  TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `5760`;
                  BE_EPILOGUE_TAC
                ];
                ASM_REWRITE_TAC[] THEN
                ABBREV_TAC `crc32:int32 = word_subword (crc:int64) (0, 32)` THEN
                ASM_CASES_TAC `crc32:int32 = word 0` THENL [
                  (* CLS_IMPOSSIBLE -> .Lbe_next *)
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x08b3`
                   `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                        read RSP s = word_sub stackpointer (word 88) /\
                        read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                        read R13 s = word_zx cur /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                        read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                        q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                        q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                        q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                        (vm_mem:A->x86state->bool) (st2:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                    ABBREV_TAC `pc_be = pc + 0x077f` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x096)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 150 = pc + 2069`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
                    RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
                    TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
                    TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                    STACK_MAYCHANGE_TAC `5760`;
                    BE_NEXT_AND_IH_TAC `cand_score:int64` `best_other:int64` `found_cand:int32` `has_other:int32` `undet_ovf:int32` `st2:A`
                  ];
                  ASM_CASES_TAC `crc32:int32 = word 2` THENL [
                    (* CLS_POSSIBLE -> return 0 *)
                    ASM_REWRITE_TAC[FST; SND] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x0927`
                     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                          read RSP s = word_sub stackpointer (word 88) /\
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
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                      ABBREV_TAC `pc_be = pc + 0x077f` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x096)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 150 = pc + 2069`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
                      RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--6) THEN
                      RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (7--8) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `5760`;
                      BE_EPILOGUE_TAC
                    ];
                    ASM_CASES_TAC `crc32:int32 = word 3` THENL [
                      (* CLS_UNDETERMINED -> undet_ovf = 1 -> .Lbe_next *)
                      ASM_REWRITE_TAC[] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x08b3`
                       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                            read RSP s = word_sub stackpointer (word 88) /\
                            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                            read R13 s = word_zx cur /\
                            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = word 1 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                            q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                            q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                            q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                            (vm_mem:A->x86state->bool) (st2:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                        ABBREV_TAC `pc_be = pc + 0x077f` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x096)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 150 = pc + 2069`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
                        RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--6) THEN
                        RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (7--8) THEN
                        RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC [9] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
                        TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
                        TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `5760`;
                        BE_NEXT_AND_IH_TAC `cand_score:int64` `best_other:int64` `found_cand:int32` `has_other:int32` `word 1:int32` `st2:A`
                      ];
                      (* CLS_DEFINITE: call .Lq_score(vm, qvm, sl_label cur, score_arg, stackpointer - 88) -> pc + 0x085f *)
                      ASM_REWRITE_TAC[] THEN
                      ABBREV_TAC `sr = q_score_spec deref_f arith_f kind_fn nargs_fn args_fn argv_fn (st2:A) ((sl_label:int32->int32) (cur:int32)) score_arg` THEN
                      ABBREV_TUPLE_TAC "sr" ["src"; "sv"; "st3"] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x085f`
                       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                            read RSP s = word_sub stackpointer (word 88) /\
                            read RAX s = src /\
                            (~(ival src < &0) /\ ~(src = word 0)
                             ==> read (memory :> bytes64 (word_sub stackpointer (word 88))) s = sv) /\
                            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                            read R13 s = word_zx cur /\ read R14 s = sl_id cur /\
                            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                            q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                            q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                            q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                            (vm_mem:A->x86state->bool) (st3:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_SEQUENCE_TAC `pc + 0x02d2`
                         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                              read RSP s = word_sub stackpointer (word 96) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x085f) /\
                              read RDI s = vm /\ read RSI s = qvm /\
                              read EDX s = sl_label cur /\ read ECX s = score_arg /\
                              read R8 s = word_sub stackpointer (word 88) /\
                              read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                              read R13 s = word_zx cur /\ read R14 s = sl_id cur /\
                              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                              read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                              q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                              q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                              q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                              (vm_mem:A->x86state->bool) (st2:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                          FIRST_ASSUM (fun th ->
                            if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                              let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                              STRIP_ASSUME_TAC dth THEN
                              STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                            else fail()) THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_best_ro_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `q_guard_best_ro_mem`)) (concl th))) THEN
                          ABBREV_TAC `pc_be = pc + 0x077f` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x096)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 150 = pc + 2069`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (3--4) THEN
                          RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (5--6) THEN
                          RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (7--8) THEN
                          RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--12) THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                          X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (13--19) THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_QUERIES_BYTES_TAC;
                            EXPAND_TAC "pc_be" THEN WORD_PC_TAC;
                            EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 224 = pc + 2143`];
                            PRESERVE_REG32_TAC EDX;
                            PRESERVE_REG32_TAC ECX;
                            ALL_TAC
                          ] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
                          TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                          STACK_MAYCHANGE_TAC `5760`;
                          (* Call TCALC_X86_Q_SCORE_CORRECT *)
                          MP_TAC (SPECL
                            [`pc:num`; `vm:int64`; `qvm:int64`; `nodes:int64`; `argv:int64`;
                             `nnodes:num`; `nargv:num`;
                             `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                             `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                             `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                             `val_fn:int32->int64`; `argv_fn:int32->int32`;
                             `deref_f:A->int32->int64#A`; `arith_f:A->int32->int64#int64#A`;
                             `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                             `st2:A`; `(sl_label:int32->int32) (cur:int32)`; `score_arg:int32`;
                             `word_sub (stackpointer:int64) (word 88)`;
                             `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x085f):int64`;
                             `vm:int64`; `qvm:int64`; `g:int64`; `word_zx (cur:int32):int64`; `(sl_id:int32->int64) (cur:int32)`]
                            TCALC_X86_Q_SCORE_CORRECT) THEN
                          ANTS_TAC THENL [
                            REPEAT CONJ_TAC THEN
                            TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            TRY (NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
                            TRY (DISCH_TAC THEN
                                 FIRST_ASSUM (fun h ->
                                   if is_imp (concl h) && lhand (concl h) = `~(slot_opened:int64 = word 0)` then
                                     STRIP_ASSUME_TAC (MP h (ASSUME `~(slot_opened:int64 = word 0)`))
                                   else fail()) THEN
                                 NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
                            TRY (REPEAT STRIP_TAC THEN
                                 FIRST_ASSUM (fun h ->
                                   if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
                                      not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
                                      not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
                                     MATCH_MP_TAC (SPECL [`word_sub (stackpointer:int64) (word 96)`; `440`] h) THEN
                                     EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                                     REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
                                   else fail()) THEN NO_TAC) THEN
                            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN DISCH_TAC THEN
                            FIRST_ASSUM (fun h ->
                              if is_ws_pres_term `ws_frame:x86state->x86state->bool` (concl h) then
                                STRIP_ASSUME_TAC (MP (SPECL [`s0:x86state`; `s1:x86state`] h) (ASSUME `(ws_frame:x86state->x86state->bool) s0 s1`))
                              else fail()) THEN
                            ASM_REWRITE_TAC[] THEN NORM_STACK_ASSUMS_TAC THEN
                            MATCH_MP_TAC (SPEC `5624` READ_BYTES_EQ_SUBRANGE) THEN
                            EXISTS_TAC `word_sub (stackpointer:int64) (word 5760)` THEN EXISTS_TAC `5768` THEN
                            ASM_REWRITE_TAC[] THEN
                            CONJ_TAC THENL [CONV_TAC WORD_RULE; ARITH_TAC];
                            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                            REPEAT CONJ_TAC THENL [
                              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                              REWRITE_TAC[q_score_write_frame; SOME_FLAGS] THEN
                              NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                              REWRITE_TAC[q_score_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                              NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["src"; "sv"; "st3"; "sr"] THEN ASM_REWRITE_TAC[] THEN
                              Q_PM_TRAMPOLINE_PRES_TAC
                            ]
                          ]
                        ];
                        (* Dispatch on src: < -1, == -1, == 0, or == 1 (score sv) *)
                        ASM_CASES_TAC `ival (src:int64) < --(&1)` THENL [
                          ASM_REWRITE_TAC[FST; SND] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x0927`
                           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                read RSP s = word_sub stackpointer (word 88) /\
                                read RAX s = src /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                (vm_mem:A->x86state->bool) (st3:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                            ABBREV_TAC `pc_be = pc + 0x077f` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x0e0)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 224 = pc + 2143`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; IVAL_WORD_NEG1; INT_NOT_LE] THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                            STACK_MAYCHANGE_TAC `5760`;
                            BE_EPILOGUE_TAC
                          ];
                          ASM_CASES_TAC `src:int64 = word 0xffffffffffffffff` THENL [
                            (* Overflow -> undet_ovf = 1 -> .Lbe_next *)
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x08b3`
                             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                  read RSP s = word_sub stackpointer (word 88) /\
                                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                                  read R13 s = word_zx cur /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = cand_score /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = best_other /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = found_cand /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 60))) s = has_other /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = word 1 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                  q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                                  q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                  q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                                  (vm_mem:A->x86state->bool) (st3:A) s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                              ABBREV_TAC `pc_be = pc + 0x077f` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x0e0)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 224 = pc + 2143`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; INT_LE_REFL] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC [3] THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC [4] THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
                              TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
                              TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                              STACK_MAYCHANGE_TAC `5760`;
                              BE_NEXT_AND_IH_TAC `cand_score:int64` `best_other:int64` `found_cand:int32` `has_other:int32` `word 1:int32` `st3:A`
                            ];
                            ASM_CASES_TAC `src:int64 = word 0` THENL [
                              (* NotInt -> return 0 *)
                              ASM_REWRITE_TAC[FST; SND] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x0927`
                               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                    read RSP s = word_sub stackpointer (word 88) /\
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
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                                ABBREV_TAC `pc_be = pc + 0x077f` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x0e0)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 224 = pc + 2143`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; IVAL_WORD_0; IVAL_WORD_NEG1; INT_ARITH `--(&1) <= &0`] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC [3] THEN
                                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (4--5) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (6--7) THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                                STACK_MAYCHANGE_TAC `5760`;
                                BE_EPILOGUE_TAC
                              ];
                              (* Valid integer score sv: update cand_score or best_other *)
                              ASM_REWRITE_TAC[] THEN
                              SUBGOAL_THEN `--(&1) <= ival (src:int64) /\ ~(ival src < &0)` STRIP_ASSUME_TAC THENL
                              [CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM INT_NOT_LT];
                                DISCH_TAC THEN
                                SUBGOAL_THEN `ival (src:int64) = ival (word 0xffffffffffffffff:int64)` MP_TAC THENL
                                [REWRITE_TAC[IVAL_WORD_NEG1] THEN SAFE_INT_ARITH_TAC;
                                 ASM_REWRITE_TAC[IVAL_EQ]]]; ALL_TAC] THEN
                              let STEP_SCORE_UPDATE_TAC cs_tm bo_tm fc_tm ho_tm steps =
                                ENSURES_SEQUENCE_TAC `pc + 0x08b3`
                                 (mk_abs (`s:x86state`, list_mk_conj [
                                   `bytes_loaded s (word pc) tcalc_x86_queries_mc`;
                                   `read RSP s = word_sub stackpointer (word 88)`;
                                   `read RBX s = vm`; `read RBP s = qvm`; `read R12 s = g`;
                                   `read R13 s = word_zx cur`;
                                   mk_eq (`read (memory :> bytes64 (word_sub stackpointer (word 80))) s`, cs_tm);
                                   mk_eq (`read (memory :> bytes64 (word_sub stackpointer (word 72))) s`, bo_tm);
                                   mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 64))) s`, fc_tm);
                                   mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 60))) s`, ho_tm);
                                   `read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet_ovf`;
                                   `read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0`;
                                   `read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0`;
                                   `read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0`;
                                   `read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0`;
                                   `read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0`;
                                   `read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0`;
                                   `read (memory :> bytes64 stackpointer) s = returnaddress`;
                                   `q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s`;
                                   `q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s`;
                                   `q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s`;
                                   `q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s`;
                                   `(vm_mem:A->x86state->bool) (st3:A) s`])) THEN
                                CONJ_TAC THENL [
                                  ENSURES_INIT_TAC "s0" THEN
                                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
                                  TRY (fun (asl, _ as gl) ->
                                    FIRST_ASSUM (fun th ->
                                      if is_imp (concl th) && can (find_term ((=) `sv:int64`)) (concl th) then
                                        ASSUME_TAC (MP th (q_find_ant asl (lhand (concl th))))
                                      else fail()) gl) THEN
                                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_best_ro_mem; LET_DEF; LET_END_DEF] o
                                    check (fun th -> can (find_term ((=) `q_guard_best_ro_mem`)) (concl th))) THEN
                                  ABBREV_TAC `pc_be = pc + 0x077f` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_be + 0x0e0)`
                                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_be" THEN REWRITE_TAC[ARITH_RULE `(pc + 1919) + 224 = pc + 2143`]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--2) THEN
                                  RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; IVAL_WORD_NEG1] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC [3] THEN
                                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (4--5) THEN
                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                  steps THEN
                                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                  REPEAT CONJ_TAC THEN
                                  TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                  TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                  TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                  TRY (BE_RO_PRES_TAC THEN NO_TAC) THEN
                                  TRY (BE_VM_PRES_TAC THEN NO_TAC) THEN
                                  STACK_MAYCHANGE_TAC `5760`;
                                  BE_NEXT_AND_IH_TAC cs_tm bo_tm fc_tm ho_tm `undet_ovf:int32` `st3:A`
                                ] in
                              (* Note: require score_f contract: ~(ival src < -1) /\ src != -1 /\ src != 0 ==> src = 1 *)
                              ASM_CASES_TAC `sl_id (cur:int32) = cand_occ` THENL [
                                ASM_REWRITE_TAC[] THEN
                                STEP_SCORE_UPDATE_TAC `sv:int64` `best_other:int64` `word 1:int32` `has_other:int32`
                                  (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (6--8) THEN
                                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                   X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--11));
                                ASM_CASES_TAC `has_other:int32 = word 0` THENL [
                                  ASM_REWRITE_TAC[] THEN
                                  STEP_SCORE_UPDATE_TAC `cand_score:int64` `sv:int64` `found_cand:int32` `word 1:int32`
                                    (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (6--8) THEN
                                     RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                     X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--10) THEN
                                     RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                                     X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (11--13));
                                  ASM_CASES_TAC `ival (best_other:int64) < ival (sv:int64)` THENL [
                                    ASM_REWRITE_TAC[] THEN
                                    SUBGOAL_THEN `~(sv:int64 = best_other)` ASSUME_TAC THENL
                                    [DISCH_THEN SUBST_ALL_TAC THEN
                                     FIRST_ASSUM (fun h ->
                                       let h' = REWRITE_RULE[INT_LT_REFL] h in
                                       if concl h' = `F` then CONTR_TAC h' else fail()) THEN NO_TAC; ALL_TAC] THEN
                                    STEP_SCORE_UPDATE_TAC `cand_score:int64` `sv:int64` `found_cand:int32` `word 1:int32`
                                      (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (6--8) THEN
                                       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                       X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--10) THEN
                                       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                                       X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (11--12) THEN
                                       RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; VAL_WORD_SUB_EQ_0; VAL_EQ; INT_LT_IMP_LE] THEN
                                       X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (13--15));
                                    ASM_REWRITE_TAC[] THEN
                                    SUBGOAL_THEN `ival (sv:int64) <= ival (best_other:int64)` ASSUME_TAC THENL
                                    [ASM_REWRITE_TAC[GSYM INT_NOT_LT]; ALL_TAC] THEN
                                    STEP_SCORE_UPDATE_TAC `cand_score:int64` `best_other:int64` `found_cand:int32` `has_other:int32`
                                      (X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (6--8) THEN
                                       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                       X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (9--10) THEN
                                       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                                       X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (11--12) THEN
                                       RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; VAL_WORD_SUB_EQ_0; VAL_EQ; INT_LE_LT; IVAL_EQ])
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
        ]
      ]
    ]
  ]);;

let TCALC_X86_BEST_EVAL_CORRECT = prove
 (`!(nsteps:num) (pc:num) (vm:int64) (qvm:int64) (g:int64)
   (nodes:int64) (argv:int64) (slots:int64)
   (nnodes:num) (nargv:num) (nslots:num)
   (fn_deref:int64) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
   (cb_ctx:int64) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
   (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
   (val_fn:int32->int64) (argv_fn:int32->int32)
   (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
   (sl_space:int32->int32) (sl_next:int32->int32)
   (fuel_en:int32) (first_occ:int32) (g_space:int32) (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
   (cand_occ:int64) (score_arg:int32) (strict_uniq:int32)
   (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A)
   (poss_f:A->int32->int32->int64#A) (arith_f:A->int32->int64#int64#A)
   (vm_mem:A->x86state->bool) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
   (ws_frame:x86state->x86state->bool)
   (st:A) (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     let cls_f = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                   sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym in
     let score_f = \st0 lbl. q_score_spec deref_f arith_f kind_fn nargs_fn args_fn argv_fn st0 lbl score_arg in
     best_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
       sl_id sl_label sl_space sl_next g_space cand_occ
       (word 0) (word 0) (word 0) (word 0) (word 0) first_occ st /\
     (first_occ = word 0xffffffff \/ val first_occ < nslots) /\
     (!i:int32. val i < nslots ==> sl_next i = word 0xffffffff \/ val (sl_next i) < nslots) /\
     q_ws_frame_ok ws_frame /\
     q_deref_contract fn_deref cb_ctx deref_f vm_mem ws_frame /\
     q_same_contract fn_same cb_ctx same_f vm_mem ws_frame /\
     q_possible_contract fn_poss cb_ctx poss_f vm_mem ws_frame /\
     q_eval_arith_contract fn_arith cb_ctx arith_f vm_mem ws_frame /\
     (!st0:A t:int32. ~(ival (FST (deref_f st0 t)) < &0)
        ==> val (word_subword (FST (deref_f st0 t)) (0, 32):int32) < nnodes) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 0
        ==> val (args_fn u) + val (nargs_fn u) <= nargv /\
            val (args_fn u) + val (nargs_fn u) < 2 EXP 32) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 8
        ==> val (args_fn u) < nargv) /\
     (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
     (!stk_p:int64 k:num s s'.
        k <= 5760 /\
        nonoverlapping (word_sub stk_p (word k), k) (word_sub stackpointer (word 5760), 0) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word k), k)] ,,
         MAYCHANGE [events]) s s' ==> !st0:A. vm_mem st0 s ==> vm_mem st0 s') /\
     (!st0:A s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 5760), 5760)] ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s' ==> vm_mem (vm_fuel_dec st0) s') /\
     (!s s'. ws_frame s s' ==>
               read (memory :> bytes (word pc, 2395)) s' = read (memory :> bytes (word pc, 2395)) s /\
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s' =
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s /\
               read (memory :> bytes (g, 96)) s' = read (memory :> bytes (g, 96)) s /\
               (q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s ==>
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s') /\
               (q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s ==>
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s') /\
               (q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s ==>
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s') /\
               (q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s ==>
                q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s')) /\
     40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\ 40 * nslots <= 2 EXP 64 /\ 4 * val nsl <= 2 EXP 64 /\
     nonoverlapping (word pc, 2395) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (word pc, 2395) (word_add vm (word 144), 8) /\
     nonoverlapping (word_add vm (word 144), 8) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (g, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (g, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (vm, 192) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (vm, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (word_add vm (word 176), 16) (word_add vm (word 144), 8) /\
     nonoverlapping (nodes, 40 * nnodes) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (nodes, 40 * nnodes) (word_add vm (word 144), 8) /\
     nonoverlapping (argv, 4 * nargv) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (argv, 4 * nargv) (word_add vm (word 144), 8) /\
     nonoverlapping (slots, 40 * nslots) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (slots, 40 * nslots) (word_add vm (word 144), 8) /\
     (~(slot_opened = word 0) ==>
        nonoverlapping (slot_opened, 4 * val nsl) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (slot_opened, 4 * val nsl) (word_add vm (word 144), 8))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x077f) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
                vm_mem st s)
           (\s. let res = best_eval_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f
                            sl_id sl_label sl_space sl_next g_space cand_occ strict_uniq first_occ st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND res) s)
           (query_eval_write_frame stackpointer vm ws_frame)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[best_eval_spec; query_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_SEQUENCE_TAC `pc + 0x07c7`
   `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
        read RSP s = word_sub stackpointer (word 88) /\
        read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
        read R13 s = word_zx first_occ /\
        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word 0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 0 /\
        read (memory :> bytes32 (word_sub stackpointer (word 60))) s = word 0 /\
        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = word 0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
        q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
        q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
        q_guard_best_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym cand_occ score_arg strict_uniq s /\
        (vm_mem:A->x86state->bool) (st:A) s` THEN
  CONJ_TAC THENL [
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_BEST_EVAL) THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_best_ro_mem; LET_DEF; LET_END_DEF] o
      check (fun th -> can (find_term ((=) `q_guard_best_ro_mem`)) (concl th))) THEN
    ABBREV_TAC `pc_be = pc + 0x077f` THEN
    X86_STEPS_NORM_TAC TCALC_X86_BEST_EVAL_EXEC (1--16) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_be" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (Q_RO_PRES_STACK_TAC `5760` THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun h ->
           if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
              not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
              not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
             MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
             EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
             REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; STACK_MAYCHANGE_TAC `5760`]
           else fail()) THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `5760`;
    MP_TAC (SPECL
      [`nsteps:num`; `pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
       `nodes:int64`; `argv:int64`; `slots:int64`;
       `nnodes:num`; `nargv:num`; `nslots:num`;
       `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
       `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
       `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
       `val_fn:int32->int64`; `argv_fn:int32->int32`;
       `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
       `sl_space:int32->int32`; `sl_next:int32->int32`;
       `fuel_en:int32`; `first_occ:int32`; `g_space:int32`; `g_pat:int32`; `g_pat_wild:int32`; `g_wild_sym:int32`;
       `cand_occ:int64`; `score_arg:int32`; `strict_uniq:int32`;
       `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`;
       `poss_f:A->int32->int32->int64#A`; `arith_f:A->int32->int64#int64#A`;
       `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
       `ws_frame:x86state->x86state->bool`;
       `word 0:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`; `word 0:int32`;
       `first_occ:int32`; `st:A`;
       `stackpointer:int64`; `returnaddress:int64`;
       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
      TCALC_X86_BEST_EVAL_LOOP) THEN
    ASM_REWRITE_TAC[query_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
    TRY (ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN IH_ENSURES_TAC
  ]);;

Printf.printf "[PROVED] TCALC_X86_BEST_EVAL_CORRECT (off=0x77f, 439B) + BEST_EVAL_DEFINITE_LOSS_BEATS_UNDET\n%!";;
