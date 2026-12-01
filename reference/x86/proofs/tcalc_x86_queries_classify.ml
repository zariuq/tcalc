(* ========================================================================= *)
(* HOL Light machine-code verification of .Lq_pat_match and .Lq_classify     *)
(* in build/tcalc_x86_queries.o                                              *)
(*   - Slice 3: .Lq_pat_match [0x002b .. 0x01d4) (425 bytes)                 *)
(*   - Slice 4: .Lq_classify  [0x01d4 .. 0x02d2) (254 bytes)                 *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Slice 3: .Lq_pat_match [0x002b .. 0x01d4) (425 bytes)                     *)
(* ========================================================================= *)

let tcalc_x86_q_pat_match_mc =
  assert_elf_slice "tcalc_x86_q_pat_match_mc" tcalc_x86_core_object 0x002b
[
  0x53;                                      (*  2b (+0x000): push   %rbx *)
  0x55;                                      (*  2c (+0x001): push   %rbp *)
  0x41; 0x54;                                (*  2d (+0x002): push   %r12 *)
  0x41; 0x55;                                (*  2f (+0x004): push   %r13 *)
  0x41; 0x56;                                (*  31 (+0x006): push   %r14 *)
  0x41; 0x57;                                (*  33 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x18;                    (*  35 (+0x00a): sub    $0x18,%rsp *)
  0x45; 0x85; 0xc9;                          (*  39 (+0x00e): test   %r9d,%r9d *)
  0x0f; 0x84; 0x7c; 0x01; 0x00; 0x00;        (*  3c (+0x011): je     1be (+0x193) *)
  0x48; 0x89; 0xfb;                          (*  42 (+0x017): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                          (*  45 (+0x01a): mov    %rsi,%rbp *)
  0x41; 0x89; 0xd4;                          (*  48 (+0x01d): mov    %edx,%r12d *)
  0x41; 0x89; 0xcd;                          (*  4b (+0x020): mov    %ecx,%r13d *)
  0x44; 0x89; 0x04; 0x24;                    (*  4e (+0x023): mov    %r8d,(%rsp) *)
  0x44; 0x89; 0x4c; 0x24; 0x04;              (*  52 (+0x027): mov    %r9d,0x4(%rsp) *)
  0x48; 0x8b; 0x7d; 0x20;                    (*  57 (+0x02c): mov    0x20(%rbp),%rdi *)
  0x44; 0x89; 0xe6;                          (*  5b (+0x030): mov    %r12d,%esi *)
  0x4c; 0x8b; 0x5d; 0x00;                    (*  5e (+0x033): mov    0x0(%rbp),%r11 *)
  0xe8; 0x99; 0xff; 0xff; 0xff;              (*  62 (+0x037): call   0 (.Lq_trampoline) *)
  0x48; 0x85; 0xc0;                          (*  67 (+0x03c): test   %rax,%rax *)
  0x0f; 0x88; 0x55; 0x01; 0x00; 0x00;        (*  6a (+0x03f): js     1c5 (+0x19a) *)
  0x41; 0x89; 0xc4;                          (*  70 (+0x045): mov    %eax,%r12d *)
  0x44; 0x89; 0xe0;                          (*  73 (+0x048): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x34; 0x80;                    (*  76 (+0x04b): lea    (%rax,%rax,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                    (*  7a (+0x04f): shl    $0x3,%r14 *)
  0x4c; 0x03; 0x33;                          (*  7e (+0x053): add    (%rbx),%r14 *)
  0x41; 0x80; 0x3e; 0x00;                    (*  81 (+0x056): cmpb   $0x0,(%r14) *)
  0x75; 0x14;                                (*  85 (+0x05a): jne    9b (+0x070) *)
  0x41; 0x83; 0x7e; 0x04; 0x00;              (*  87 (+0x05c): cmpl   $0x0,0x4(%r14) *)
  0x75; 0x0d;                                (*  8c (+0x061): jne    9b (+0x070) *)
  0x8b; 0x0c; 0x24;                          (*  8e (+0x063): mov    (%rsp),%ecx *)
  0x41; 0x3b; 0x4e; 0x18;                    (*  91 (+0x066): cmp    0x18(%r14),%ecx *)
  0x0f; 0x84; 0x1a; 0x01; 0x00; 0x00;        (*  95 (+0x06a): je     1b5 (+0x18a) *)
  0x48; 0x8b; 0x7d; 0x20;                    (*  9b (+0x070): mov    0x20(%rbp),%rdi *)
  0x44; 0x89; 0xee;                          (*  9f (+0x074): mov    %r13d,%esi *)
  0x4c; 0x8b; 0x5d; 0x00;                    (*  a2 (+0x077): mov    0x0(%rbp),%r11 *)
  0xe8; 0x55; 0xff; 0xff; 0xff;              (*  a6 (+0x07b): call   0 (.Lq_trampoline) *)
  0x48; 0x85; 0xc0;                          (*  ab (+0x080): test   %rax,%rax *)
  0x0f; 0x88; 0x11; 0x01; 0x00; 0x00;        (*  ae (+0x083): js     1c5 (+0x19a) *)
  0x41; 0x89; 0xc5;                          (*  b4 (+0x089): mov    %eax,%r13d *)
  0x45; 0x39; 0xe5;                          (*  b7 (+0x08c): cmp    %r12d,%r13d *)
  0x0f; 0x84; 0xf5; 0x00; 0x00; 0x00;        (*  ba (+0x08f): je     1b5 (+0x18a) *)
  0x44; 0x89; 0xe0;                          (*  c0 (+0x095): mov    %r12d,%eax *)
  0x4c; 0x8d; 0x34; 0x80;                    (*  c3 (+0x098): lea    (%rax,%rax,4),%r14 *)
  0x49; 0xc1; 0xe6; 0x03;                    (*  c7 (+0x09c): shl    $0x3,%r14 *)
  0x4c; 0x03; 0x33;                          (*  cb (+0x0a0): add    (%rbx),%r14 *)
  0x44; 0x89; 0xe8;                          (*  ce (+0x0a3): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                    (*  d1 (+0x0a6): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                    (*  d5 (+0x0aa): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x3b;                          (*  d9 (+0x0ae): add    (%rbx),%r15 *)
  0x41; 0x0f; 0xb6; 0x06;                    (*  dc (+0x0b1): movzbl (%r14),%eax *)
  0x41; 0x3a; 0x07;                          (*  e0 (+0x0b5): cmp    (%r15),%al *)
  0x0f; 0x85; 0xb7; 0x00; 0x00; 0x00;        (*  e3 (+0x0b8): jne    1a0 (+0x175) *)
  0x3c; 0x08;                                (*  e9 (+0x0be): cmp    $0x8,%al *)
  0x0f; 0x84; 0x84; 0x00; 0x00; 0x00;        (*  eb (+0x0c0): je     175 (+0x14a) *)
  0x3c; 0x00;                                (*  f1 (+0x0c6): cmp    $0x0,%al *)
  0x0f; 0x85; 0xa7; 0x00; 0x00; 0x00;        (*  f3 (+0x0c8): jne    1a0 (+0x175) *)
  0x49; 0x8b; 0x4e; 0x18;                    (*  f9 (+0x0ce): mov    0x18(%r14),%rcx *)
  0x49; 0x3b; 0x4f; 0x18;                    (*  fd (+0x0d2): cmp    0x18(%r15),%rcx *)
  0x0f; 0x85; 0x99; 0x00; 0x00; 0x00;        (* 101 (+0x0d6): jne    1a0 (+0x175) *)
  0x41; 0x8b; 0x4e; 0x04;                    (* 107 (+0x0dc): mov    0x4(%r14),%ecx *)
  0x41; 0x3b; 0x4f; 0x04;                    (* 10b (+0x0e0): cmp    0x4(%r15),%ecx *)
  0x0f; 0x85; 0x8b; 0x00; 0x00; 0x00;        (* 10f (+0x0e4): jne    1a0 (+0x175) *)
  0x85; 0xc9;                                (* 115 (+0x0ea): test   %ecx,%ecx *)
  0x0f; 0x84; 0x98; 0x00; 0x00; 0x00;        (* 117 (+0x0ec): je     1b5 (+0x18a) *)
  0x41; 0x8b; 0x46; 0x08;                    (* 11d (+0x0f2): mov    0x8(%r14),%eax *)
  0x89; 0x44; 0x24; 0x08;                    (* 121 (+0x0f6): mov    %eax,0x8(%rsp) *)
  0x41; 0x8b; 0x47; 0x08;                    (* 125 (+0x0fa): mov    0x8(%r15),%eax *)
  0x89; 0x44; 0x24; 0x0c;                    (* 129 (+0x0fe): mov    %eax,0xc(%rsp) *)
  0x89; 0x4c; 0x24; 0x10;                    (* 12d (+0x102): mov    %ecx,0x10(%rsp) *)
  0x45; 0x31; 0xf6;                          (* 131 (+0x106): xor    %r14d,%r14d *)
  0x44; 0x3b; 0x74; 0x24; 0x10;              (* 134 (+0x109): cmp    0x10(%rsp),%r14d *)
  0x73; 0x7a;                                (* 139 (+0x10e): jae    1b5 (+0x18a) *)
  0x48; 0x8b; 0x43; 0x08;                    (* 13b (+0x110): mov    0x8(%rbx),%rax *)
  0x8b; 0x54; 0x24; 0x08;                    (* 13f (+0x114): mov    0x8(%rsp),%edx *)
  0x44; 0x01; 0xf2;                          (* 143 (+0x118): add    %r14d,%edx *)
  0x8b; 0x14; 0x90;                          (* 146 (+0x11b): mov    (%rax,%rdx,4),%edx *)
  0x8b; 0x4c; 0x24; 0x0c;                    (* 149 (+0x11e): mov    0xc(%rsp),%ecx *)
  0x44; 0x01; 0xf1;                          (* 14d (+0x122): add    %r14d,%ecx *)
  0x8b; 0x0c; 0x88;                          (* 150 (+0x125): mov    (%rax,%rcx,4),%ecx *)
  0x48; 0x89; 0xdf;                          (* 153 (+0x128): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                          (* 156 (+0x12b): mov    %rbp,%rsi *)
  0x44; 0x8b; 0x04; 0x24;                    (* 159 (+0x12e): mov    (%rsp),%r8d *)
  0x44; 0x8b; 0x4c; 0x24; 0x04;              (* 15d (+0x132): mov    0x4(%rsp),%r9d *)
  0x41; 0xff; 0xc9;                          (* 162 (+0x137): dec    %r9d *)
  0xe8; 0xc1; 0xfe; 0xff; 0xff;              (* 165 (+0x13a): call   2b (+0x000) *)
  0x48; 0x83; 0xf8; 0x01;                    (* 16a (+0x13f): cmp    $0x1,%rax *)
  0x75; 0x55;                                (* 16e (+0x143): jne    1c5 (+0x19a) *)
  0x41; 0xff; 0xc6;                          (* 170 (+0x145): inc    %r14d *)
  0xeb; 0xbf;                                (* 173 (+0x148): jmp    134 (+0x109) *)
  0x48; 0x8b; 0x43; 0x08;                    (* 175 (+0x14a): mov    0x8(%rbx),%rax *)
  0x41; 0x8b; 0x56; 0x08;                    (* 179 (+0x14e): mov    0x8(%r14),%edx *)
  0x8b; 0x14; 0x90;                          (* 17d (+0x152): mov    (%rax,%rdx,4),%edx *)
  0x41; 0x8b; 0x4f; 0x08;                    (* 180 (+0x155): mov    0x8(%r15),%ecx *)
  0x8b; 0x0c; 0x88;                          (* 184 (+0x159): mov    (%rax,%rcx,4),%ecx *)
  0x48; 0x89; 0xdf;                          (* 187 (+0x15c): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                          (* 18a (+0x15f): mov    %rbp,%rsi *)
  0x44; 0x8b; 0x04; 0x24;                    (* 18d (+0x162): mov    (%rsp),%r8d *)
  0x44; 0x8b; 0x4c; 0x24; 0x04;              (* 191 (+0x166): mov    0x4(%rsp),%r9d *)
  0x41; 0xff; 0xc9;                          (* 196 (+0x16b): dec    %r9d *)
  0xe8; 0x8d; 0xfe; 0xff; 0xff;              (* 199 (+0x16e): call   2b (+0x000) *)
  0xeb; 0x25;                                (* 19e (+0x173): jmp    1c5 (+0x19a) *)
  0x48; 0x8b; 0x7d; 0x20;                    (* 1a0 (+0x175): mov    0x20(%rbp),%rdi *)
  0x44; 0x89; 0xe6;                          (* 1a4 (+0x179): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                          (* 1a7 (+0x17c): mov    %r13d,%edx *)
  0x4c; 0x8b; 0x5d; 0x08;                    (* 1aa (+0x17f): mov    0x8(%rbp),%r11 *)
  0xe8; 0x4d; 0xfe; 0xff; 0xff;              (* 1ae (+0x183): call   0 (.Lq_trampoline) *)
  0xeb; 0x10;                                (* 1b3 (+0x188): jmp    1c5 (+0x19a) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;  (* 1b5 (+0x18a): mov    $0x1,%rax *)
  0xeb; 0x07;                                (* 1bc (+0x191): jmp    1c5 (+0x19a) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;  (* 1be (+0x193): mov    $-7,%rax *)
  0x48; 0x83; 0xc4; 0x18;                    (* 1c5 (+0x19a): add    $0x18,%rsp *)
  0x41; 0x5f;                                (* 1c9 (+0x19e): pop    %r15 *)
  0x41; 0x5e;                                (* 1cb (+0x1a0): pop    %r14 *)
  0x41; 0x5d;                                (* 1cd (+0x1a2): pop    %r13 *)
  0x41; 0x5c;                                (* 1cf (+0x1a4): pop    %r12 *)
  0x5d;                                      (* 1d1 (+0x1a6): pop    %rbp *)
  0x5b;                                      (* 1d2 (+0x1a7): pop    %rbx *)
  0xc3                                       (* 1d3 (+0x1a8): ret *)
];;

let TCALC_X86_Q_PAT_MATCH_EXEC = X86_MK_EXEC_RULE tcalc_x86_q_pat_match_mc;;
let BYTES_LOADED_Q_PAT_MATCH = prove_queries_slice_loaded 0x002b tcalc_x86_q_pat_match_mc;;

(* Recursive specification of .Lq_pat_match indexed by fuel `d = val depth`. *)
let q_pat_match_args_spec = new_recursive_definition num_RECURSION
 `(q_pat_match_args_spec 0 (rec_f:A->int32->int32->int64#A)
      (argv_fn:int32->int32) (args_p:int32) (args_l:int32) (i:num) (st:A) =
      (word 1:int64, st)) /\
  (q_pat_match_args_spec (SUC rem_n) rec_f argv_fn args_p args_l i st =
      let ap = argv_fn (word_add args_p (word i)) in
      let al_v = argv_fn (word_add args_l (word i)) in
      let rr = rec_f st ap al_v in
      if FST rr = word 1 then
        q_pat_match_args_spec rem_n rec_f argv_fn args_p args_l (SUC i) (SND rr)
      else rr)`;;

let q_pat_match_spec = new_recursive_definition num_RECURSION
 `(q_pat_match_spec 0
      (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A)
      (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
      (val_fn:int32->int64) (argv_fn:int32->int32)
      (wild_sym:int32) (st:A) (pat:int32) (lbl:int32) =
      (word 0xfffffffffffffff9:int64, st)) /\
  (q_pat_match_spec (SUC d)
      deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn
      wild_sym st pat lbl =
      let drp = deref_f st pat in
      let dprc = FST drp in
      let st1 = SND drp in
      if ival dprc < &0 then (dprc, st1)
      else
        let dp = word_subword dprc (0, 32):int32 in
        if kind_fn dp = word 0 /\ nargs_fn dp = word 0 /\
           word_subword (val_fn dp) (0, 32):int32 = wild_sym then
          (word 1:int64, st1)
        else
          let drl = deref_f st1 lbl in
          let dlrc = FST drl in
          let st2 = SND drl in
          if ival dlrc < &0 then (dlrc, st2)
          else
            let dl_v = word_subword dlrc (0, 32):int32 in
            if dp = dl_v then (word 1:int64, st2)
            else if ~(kind_fn dp = kind_fn dl_v) then same_f st2 dp dl_v
            else if kind_fn dp = word 8 then
              q_pat_match_spec d deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn
                wild_sym st2 (argv_fn (args_fn dp)) (argv_fn (args_fn dl_v))
            else if ~(kind_fn dp = word 0) then same_f st2 dp dl_v
            else if ~(val_fn dp = val_fn dl_v) then same_f st2 dp dl_v
            else if ~(nargs_fn dp = nargs_fn dl_v) then same_f st2 dp dl_v
            else if nargs_fn dp = word 0 then (word 1:int64, st2)
            else
              q_pat_match_args_spec (val (nargs_fn dp))
                (q_pat_match_spec d deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn wild_sym)
                argv_fn (args_fn dp) (args_fn dl_v) 0 st2)`;;

let q_pm_frame = new_definition
 `q_pm_frame (stackpointer:int64) (d:num) (ws_frame:x86state->x86state->bool) =
    (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word (80 * d + 480)), 80 * d + 480)] ,,
     ws_frame ,,
     MAYCHANGE [events])`;;

let Q_PM_STACK_SLICE_SUB = prove
 (`!(stk_p:int64) (d:num).
    80 * SUC d + 480 <= 2 EXP 64
    ==> word_sub (word_sub stk_p (word 80)) (word (80 * d + 480)) =
        word_sub stk_p (word (80 * SUC d + 480))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WORD_SUB_SUB_NORM] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let TCALC_X86_Q_PM_EPILOGUE = prove
 (`!(pc:num) (stackpointer:int64) (returnaddress:int64) (rv:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x002b)) tcalc_x86_q_pat_match_mc /\
            read RIP s = word (pc + 0x01c5) /\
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
       (MAYCHANGE [RSP; RIP; RBX; RBP; R12; R13; R14; R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_pm = pc + 0x002b` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x19a)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 410 = pc + 453`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOME_FLAGS] THEN TRY (CONJ_TAC THENL [WORD_PC_TAC; ALL_TAC]) THEN SAFE_MONOTONE_MAYCHANGE_TAC);;

let Q_PM_TRAMPOLINE_PRES_TAC = Q_TRAMPOLINE_PRES_TAC;;

let TCALC_X86_Q_PAT_MATCH_CORRECT = prove
 (`!(d:num) (pc:num) (vm:int64) (qvm:int64) (nodes:int64) (argv:int64)
   (nnodes:num) (nargv:num)
   (fn_deref:int64) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
   (cb_ctx:int64) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
   (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
   (val_fn:int32->int64) (argv_fn:int32->int32)
   (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A)
   (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool)
   (st:A) (pat:int32) (lbl:int32) (wild_sym:int32) (depth:int32)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     val depth = d /\
     80 * d + 480 <= 5600 /\
     q_ws_frame_ok ws_frame /\
     q_deref_contract fn_deref cb_ctx deref_f vm_mem ws_frame /\
     q_same_contract fn_same cb_ctx same_f vm_mem ws_frame /\
     (!st0:A t:int32. ~(ival (FST (deref_f st0 t)) < &0)
        ==> val (word_subword (FST (deref_f st0 t)) (0, 32):int32) < nnodes) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 0
        ==> val (args_fn u) + val (nargs_fn u) <= nargv /\
            val (args_fn u) + val (nargs_fn u) < 2 EXP 32) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 8
        ==> val (args_fn u) < nargv) /\
     (!stk_p:int64 k:num s s'.
        k <= 5600 /\
        nonoverlapping (word_sub stk_p (word k), k) (word_sub stackpointer (word (80 * d + 480)), 0) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word k), k)] ,,
         MAYCHANGE [events]) s s' ==> !st0:A. vm_mem st0 s ==> vm_mem st0 s') /\
     (!s s'. ws_frame s s' ==>
               read (memory :> bytes (word pc, 2395)) s' = read (memory :> bytes (word pc, 2395)) s /\
               read (memory :> bytes (word_sub stackpointer (word (80 * d + 480)), 80 * d + 488)) s' =
               read (memory :> bytes (word_sub stackpointer (word (80 * d + 480)), 80 * d + 488)) s /\
               (q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s ==>
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s') /\
               (q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s ==>
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s')) /\
     40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\ 4 * val nsl <= 2 EXP 64 /\
     nonoverlapping (word pc, 2395) (word_sub stackpointer (word (80 * d + 480)), 80 * d + 488) /\
     nonoverlapping (qvm, 96) (word_sub stackpointer (word (80 * d + 480)), 80 * d + 488) /\
     nonoverlapping (vm, 16) (word_sub stackpointer (word (80 * d + 480)), 80 * d + 488) /\
     nonoverlapping (nodes, 40 * nnodes) (word_sub stackpointer (word (80 * d + 480)), 80 * d + 488) /\
     nonoverlapping (argv, 4 * nargv) (word_sub stackpointer (word (80 * d + 480)), 80 * d + 488) /\
     (~(slot_opened = word 0) ==>
        nonoverlapping (slot_opened, 4 * val nsl) (word_sub stackpointer (word (80 * d + 480)), 80 * d + 488))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x002b) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = qvm /\
                read EDX s = pat /\ read ECX s = lbl /\
                read R8D s = wild_sym /\ read R9D s = depth /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                vm_mem st s)
           (\s. let res = q_pat_match_spec d deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn
                            wild_sym st pat lbl in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND res) s)
           (q_pm_frame stackpointer d ws_frame)`,
  INDUCT_TAC THENL [
    (* Base case d = 0: depth = 0 -> immediate return -7 (TC_NEEDS_HOST) *)
    REPEAT GEN_TAC THEN REWRITE_TAC[q_pat_match_spec; q_pm_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `depth:int32 = word 0` SUBST_ALL_TAC THENL
    [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
    ABBREV_TAC `pc_pm = pc + 0x002b` THEN
    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--9) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM32; VAL_WORD_0] THEN
    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (10--18) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY (WORD_PC_TAC THEN NO_TAC) THEN
    TRY (REWRITE_TAC[ARITH_RULE `80 * 0 + 480 = 480`] THEN
         FIRST_ASSUM (fun h ->
           if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
             MATCH_MP_TAC (SPECL [`stackpointer:int64`; `480`] h) THEN
             EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
             REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; STACK_MAYCHANGE_TAC `480`]
           else fail()) THEN NO_TAC) THEN
    REWRITE_TAC[ARITH_RULE `80 * 0 + 480 = 480`] THEN STACK_MAYCHANGE_TAC `480`;

    (* Inductive step SUC d: val depth = SUC d *)
    REPEAT GEN_TAC THEN REWRITE_TAC[q_pat_match_spec; q_pm_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `~(depth:int32 = word 0)` ASSUME_TAC THENL
    [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ASM_REWRITE_TAC[NOT_SUC]; ALL_TAC] THEN
    ABBREV_TAC `fsz = 80 * SUC d + 480` THEN
    RULE_ASSUM_TAC (fun th ->
      if is_eq (concl th) && rhs (concl th) = `fsz:num` then th
      else REWRITE_RULE[ASSUME `80 * SUC d + 480 = fsz`]
             (REWRITE_RULE[ARITH_RULE `80 * SUC d + 488 = (80 * SUC d + 480) + 8`] th)) THEN
    SUBGOAL_THEN `480 <= fsz /\ fsz <= 5600 /\ fsz = 80 * d + 560 /\ 80 * d + 488 <= fsz + 8` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "fsz" THEN ASM_ARITH_TAC; ALL_TAC] THEN
    let PM_VM_PRESERVE_TAC =
      FIRST_ASSUM (fun h ->
        if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
          MATCH_MP_TAC (SPECL [`stackpointer:int64`; `fsz:num`] h) THEN
          EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
          NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC
        else fail()) in
    let PM_EPILOGUE_DISCHARGE_TAC =
      W (fun (_, w) ->
        let pre = lhand (rator w) in
        let rv = find_term (fun t -> is_eq t && is_comb (lhs t) && rator (lhs t) = `read RAX`) pre in
        let th = SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; rhs rv;
                        `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                       TCALC_X86_Q_PM_EPILOGUE in
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC BYTES_LOADED_Q_PAT_MATCH THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        FIRST_ASSUM (fun h ->
          if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
            MATCH_MP_TAC (SPECL [`stackpointer:int64`; `fsz:num`] h) THEN
            EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
            SAFE_MONOTONE_MAYCHANGE_TAC
          else fail())
      ] in
    (* Step 1: Prologue + deref(pat) via trampoline -> pc + 0x0067 *)
    ABBREV_TAC `drp = (deref_f:A->int32->int64#A) (st:A) (pat:int32)` THEN
    ABBREV_TUPLE_TAC "drp" ["dprc"; "st1"] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0067`
     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
          read RSP s = word_sub stackpointer (word 72) /\
          read RAX s = dprc /\
          read RBX s = vm /\ read RBP s = qvm /\
          read R12 s = word_zx pat /\ read R13 s = word_zx lbl /\
          read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
          read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
          q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
          (vm_mem:A->x86state->bool) (st1:A) s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc:num`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 80) /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x0067) /\
            read R11 s = fn_deref /\ read RDI s = cb_ctx /\ read ESI s = pat /\
            read RBX s = vm /\ read RBP s = qvm /\
            read R12 s = word_zx pat /\ read R13 s = word_zx lbl /\
            read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
            read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
            q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_pm = pc + 0x002b` THEN
        X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--9) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (10--19) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        TRY_CONJS_TAC [
          PRESERVE_QUERIES_BYTES_TAC;
          EXPAND_TAC "pc_pm" THEN WORD_PC_TAC;
          EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 60 = pc + 103`];
          PRESERVE_REG32_TAC ESI;
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (NORM_STACK_ASSUMS_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
        TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
        NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC;
        (* Trampoline -> fn_deref *)
        MP_TAC (SPECL [`pc:num`; `fn_deref:int64`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0067):int64`]
                      Q_TRAMPOLINE_DISPATCH) THEN
        DISCH_THEN (fun dth ->
          FIRST_ASSUM (fun cth ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = "q_deref_contract")) (concl cth) then
              let dc_th = SPECL [`st:A`; `pat:int32`;
                                 `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x0067):int64`]
                                (REWRITE_RULE[q_deref_contract] cth) in
              MP_TAC (ISPECL
                [`\s. read RDI s = cb_ctx /\ read ESI s = pat /\ vm_mem (st:A) s`;
                 `\s. read RIP s = word (pc + 0x0067) /\
                      read RSP s = word_sub (stackpointer:int64) (word 72) /\
                      read RAX s = FST ((deref_f:A->int32->int64#A) (st:A) (pat:int32)) /\
                      (vm_mem:A->x86state->bool) (SND ((deref_f:A->int32->int64#A) (st:A) (pat:int32))) s`;
                 `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                   MAYCHANGE SOME_FLAGS ,,
                   MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 80)) (word 384), 384)] ,,
                   ws_frame ,,
                   MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
              ANTS_TAC THENL [
                REPEAT CONJ_TAC THENL [
                  NORM_STACK_ASSUMS_TAC THEN NONOVERLAPPING_TAC;
                  NORM_STACK_ASSUMS_TAC THEN NONOVERLAPPING_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                  FIRST_ASSUM (fun h ->
                    if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                      MATCH_MP_TAC (SPECL [`stackpointer:int64`; `fsz:num`] h) THEN
                      EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
                      NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC
                    else fail());
                  BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN
                  ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE dc_th))
                ];
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
              ]
            else fail())) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_Q_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
          NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["dprc"; "st1"; "drp"] THEN ASM_REWRITE_TAC[] THEN
          Q_PM_TRAMPOLINE_PRES_TAC
        ]
      ];
      (* Branch on ival dprc < 0 *)
      ASM_CASES_TAC `ival (dprc:int64) < &0` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x01c5`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 72) /\
              read RAX s = dprc /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (vm_mem:A->x86state->bool) (st1:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
          ABBREV_TAC `pc_pm = pc + 0x002b` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x03c)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 60 = pc + 103`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          PM_EPILOGUE_DISCHARGE_TAC
        ];
        (* dprc >= 0: check wildcard *)
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `dp:int32 = word_subword (dprc:int64) (0, 32)` THEN
        SUBGOAL_THEN `val (dp:int32) < nnodes` ASSUME_TAC THENL
        [EXPAND_TAC "dp" THEN MAP_EVERY EXPAND_TAC ["dprc"; "drp"] THEN LIGHT_MESON_TAC[]; ALL_TAC] THEN
        ASM_CASES_TAC `kind_fn (dp:int32) = word 0 /\ nargs_fn dp = word 0 /\
                       (word_subword (val_fn dp) (0, 32):int32) = wild_sym` THENL [
          (* Wildcard hit -> return 1 *)
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x01c5`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RAX s = word 1 /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (vm_mem:A->x86state->bool) (st1:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                STRIP_ASSUME_TAC dth THEN
                STRIP_ASSUME_TAC (MP (SPEC `dp:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dp:int32) < nnodes`))
              else fail()) THEN
            ABBREV_TAC `pc_pm = pc + 0x002b` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x03c)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 60 = pc + 103`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--7) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (dprc:int64) (0, 32) = (dp:int32)`;
                                          REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (dprc:int64) (0, 32) = (dp:int32)`);
                                          WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (8--9) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (10--11) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (12--14) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (15--16) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
            SAFE_MONOTONE_MAYCHANGE_TAC;
            PM_EPILOGUE_DISCHARGE_TAC
          ];
          (* Not wildcard -> step to pc + 0x009b (.Lq_pm_deref_l), deref(lbl) -> pc + 0x00ab *)
          ASM_REWRITE_TAC[] THEN
          ABBREV_TAC `drl = (deref_f:A->int32->int64#A) (st1:A) (lbl:int32)` THEN
          ABBREV_TUPLE_TAC "drl" ["dlrc"; "st2"] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x00ab`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 72) /\
                read RAX s = dlrc /\
                read RBX s = vm /\ read RBP s = qvm /\
                read R12 s = word_zx dp /\ read R13 s = word_zx lbl /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
                read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                (vm_mem:A->x86state->bool) (st2:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc:num`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 80) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x00ab) /\
                  read R11 s = fn_deref /\ read RDI s = cb_ctx /\ read ESI s = lbl /\
                  read RBX s = vm /\ read RBP s = qvm /\
                  read R12 s = word_zx dp /\ read R13 s = word_zx lbl /\
                  read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
                  read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                  q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              (* Reach pc + 0x009b in 3 subcases, then call trampoline *)
              ENSURES_SEQUENCE_TAC `pc + 0x009b`
               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                    read RSP s = word_sub stackpointer (word 72) /\
                    read RBX s = vm /\ read RBP s = qvm /\
                    read R12 s = word_zx dp /\ read R13 s = word_zx lbl /\
                    read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
                    read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                    q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                    (vm_mem:A->x86state->bool) (st1:A) s` THEN
              CONJ_TAC THENL [
                (let STEP_NOT_WILD_TAC extra =
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                  FIRST_ASSUM (fun th ->
                    if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                      let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                      STRIP_ASSUME_TAC dth THEN
                      STRIP_ASSUME_TAC (MP (SPEC `dp:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dp:int32) < nnodes`))
                    else fail()) THEN
                  ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x03c)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 60 = pc + 103`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--7) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (dprc:int64) (0, 32) = (dp:int32)`;
                                                REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (dprc:int64) (0, 32) = (dp:int32)`);
                                                WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                  extra THEN
                  ENSURES_FINAL_STATE_TAC THEN
                  ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                  TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
                  TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                  SAFE_MONOTONE_MAYCHANGE_TAC in
                ASM_CASES_TAC `kind_fn (dp:int32) = word 0` THENL [
                  ASM_CASES_TAC `nargs_fn (dp:int32) = word 0` THENL [
                    SUBGOAL_THEN `~((word_subword (val_fn (dp:int32)) (0, 32):int32) = wild_sym)` ASSUME_TAC THENL
                    [LIGHT_MESON_TAC[]; ALL_TAC] THEN
                    STEP_NOT_WILD_TAC
                      (X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (8--9) THEN
                       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (10--11) THEN
                       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (12--14) THEN
                       RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ]);
                    STEP_NOT_WILD_TAC
                      (X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (8--9) THEN
                       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                       X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (10--11) THEN
                       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0])
                  ];
                  STEP_NOT_WILD_TAC
                    (X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (8--9) THEN
                     RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0])
                ]);
                (* pc + 0x009b -> call trampoline *)
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x070)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 112 = pc + 155`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--4) THEN
                ENSURES_FINAL_STATE_TAC THEN
                ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                TRY_CONJS_TAC [
                  PRESERVE_QUERIES_BYTES_TAC;
                  EXPAND_TAC "pc_pm" THEN WORD_PC_TAC;
                  EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 128 = pc + 171`];
                  PRESERVE_REG32_TAC ESI;
                  ALL_TAC
                ] THEN
                REPEAT CONJ_TAC THEN
                TRY (NORM_STACK_ASSUMS_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
                TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC
              ];
              (* Trampoline -> fn_deref(lbl) *)
              MP_TAC (SPECL [`pc:num`; `fn_deref:int64`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x00ab):int64`]
                            Q_TRAMPOLINE_DISPATCH) THEN
              DISCH_THEN (fun dth ->
                FIRST_ASSUM (fun cth ->
                  if can (find_term (fun t -> is_const t && fst (dest_const t) = "q_deref_contract")) (concl cth) then
                    let dc_th = SPECL [`st1:A`; `lbl:int32`;
                                       `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x00ab):int64`]
                                      (REWRITE_RULE[q_deref_contract] cth) in
                    MP_TAC (ISPECL
                      [`\s. read RDI s = cb_ctx /\ read ESI s = lbl /\ vm_mem (st1:A) s`;
                       `\s. read RIP s = word (pc + 0x00ab) /\
                            read RSP s = word_sub (stackpointer:int64) (word 72) /\
                            read RAX s = FST ((deref_f:A->int32->int64#A) (st1:A) (lbl:int32)) /\
                            (vm_mem:A->x86state->bool) (SND ((deref_f:A->int32->int64#A) (st1:A) (lbl:int32))) s`;
                       `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                         MAYCHANGE SOME_FLAGS ,,
                         MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 80)) (word 384), 384)] ,,
                         ws_frame ,,
                         MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                    ANTS_TAC THENL [
                      REPEAT CONJ_TAC THENL [
                        NORM_STACK_ASSUMS_TAC THEN NONOVERLAPPING_TAC;
                        NORM_STACK_ASSUMS_TAC THEN NONOVERLAPPING_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                        FIRST_ASSUM (fun h ->
                          if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                            MATCH_MP_TAC (SPECL [`stackpointer:int64`; `fsz:num`] h) THEN
                            EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
                            NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC
                          else fail());
                        BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN
                        ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE dc_th))
                      ];
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                    ]
                  else fail())) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_Q_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["dlrc"; "st2"; "drl"] THEN ASM_REWRITE_TAC[] THEN
                Q_PM_TRAMPOLINE_PRES_TAC
              ]
            ];
            (* Branch on dlrc < 0 *)
            ASM_CASES_TAC `ival (dlrc:int64) < &0` THENL [
              ASM_REWRITE_TAC[FST; SND] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x01c5`
               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                    read RSP s = word_sub stackpointer (word 72) /\
                    read RAX s = dlrc /\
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
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x080)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 128 = pc + 171`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                SAFE_MONOTONE_MAYCHANGE_TAC;
                PM_EPILOGUE_DISCHARGE_TAC
              ];
              (* dlrc >= 0: compare dp and dl, then structural cases *)
              ASM_REWRITE_TAC[] THEN
              ABBREV_TAC `dl_v:int32 = word_subword (dlrc:int64) (0, 32)` THEN
              SUBGOAL_THEN `val (dl_v:int32) < nnodes` ASSUME_TAC THENL
              [EXPAND_TAC "dl_v" THEN MAP_EVERY EXPAND_TAC ["dlrc"; "drl"] THEN LIGHT_MESON_TAC[]; ALL_TAC] THEN
              let PM_SAME_FALLBACK_TAC =
                ENSURES_SEQUENCE_TAC `pc + 0x01c5`
                 `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                      read RSP s = word_sub stackpointer (word 72) /\
                      read RAX s = FST (same_f (st2:A) dp dl_v) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (vm_mem:A->x86state->bool) (SND (same_f (st2:A) dp dl_v)) s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0x01b3`
                   `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                        read RSP s = word_sub stackpointer (word 72) /\
                        read RAX s = FST (same_f (st2:A) dp dl_v) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        (vm_mem:A->x86state->bool) (SND (same_f (st2:A) dp dl_v)) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc:num`
                     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                          read RSP s = word_sub stackpointer (word 80) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x01b3) /\
                          read R11 s = fn_same /\ read RDI s = cb_ctx /\ read ESI s = dp /\ read EDX s = dl_v /\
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
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
                      ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x175)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 373 = pc + 416`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--5) THEN
                      ENSURES_FINAL_STATE_TAC THEN
                      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                      TRY_CONJS_TAC [
                        PRESERVE_QUERIES_BYTES_TAC;
                        EXPAND_TAC "pc_pm" THEN WORD_PC_TAC;
                        EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 392 = pc + 435`];
                        PRESERVE_REG32_TAC ESI;
                        PRESERVE_REG32_TAC EDX;
                        ALL_TAC
                      ] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (NORM_STACK_ASSUMS_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                      NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                      (* Trampoline -> fn_same(dp, dl) *)
                      MP_TAC (SPECL [`pc:num`; `fn_same:int64`; `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x01b3):int64`]
                                    Q_TRAMPOLINE_DISPATCH) THEN
                      DISCH_THEN (fun dth ->
                        FIRST_ASSUM (fun cth ->
                          if can (find_term (fun t -> is_const t && fst (dest_const t) = "q_same_contract")) (concl cth) then
                            let sc_th = SPECL [`st2:A`; `dp:int32`; `dl_v:int32`;
                                               `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x01b3):int64`]
                                              (REWRITE_RULE[q_same_contract] cth) in
                            MP_TAC (ISPECL
                              [`\s. read RDI s = cb_ctx /\ read ESI s = dp /\ read EDX s = dl_v /\ vm_mem (st2:A) s`;
                               `\s. read RIP s = word (pc + 0x01b3) /\
                                    read RSP s = word_sub (stackpointer:int64) (word 72) /\
                                    read RAX s = FST ((same_f:A->int32->int32->int64#A) (st2:A) (dp:int32) (dl_v:int32)) /\
                                    (vm_mem:A->x86state->bool) (SND ((same_f:A->int32->int32->int64#A) (st2:A) (dp:int32) (dl_v:int32))) s`;
                               `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                                 MAYCHANGE SOME_FLAGS ,,
                                 MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 80)) (word 384), 384)] ,,
                                 ws_frame ,,
                                 MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                            ANTS_TAC THENL [
                              REPEAT CONJ_TAC THENL [
                                NORM_STACK_ASSUMS_TAC THEN NONOVERLAPPING_TAC;
                                NORM_STACK_ASSUMS_TAC THEN NONOVERLAPPING_TAC;
                                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                                TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                                FIRST_ASSUM (fun h ->
                                  if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                                    MATCH_MP_TAC (SPECL [`stackpointer:int64`; `fsz:num`] h) THEN
                                    EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
                                    NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC
                                  else fail());
                                BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN
                                ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE sc_th))
                              ];
                              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                            ]
                          else fail())) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                        MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_Q_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN Q_PM_TRAMPOLINE_PRES_TAC
                      ]
                    ];
                    (* jmp .Lq_pm_ret *)
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                    ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x188)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 392 = pc + 435`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC [1] THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                    TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                    SAFE_MONOTONE_MAYCHANGE_TAC
                  ];
                  PM_EPILOGUE_DISCHARGE_TAC
                ] in
              ASM_CASES_TAC `dp:int32 = dl_v` THENL [
                (* dp == dl -> return 1 *)
                ASM_REWRITE_TAC[FST; SND] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x01c5`
                 `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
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
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                  ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x080)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 128 = pc + 171`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--5) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`; REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`);
                                                WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (6--7) THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                  TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                  SAFE_MONOTONE_MAYCHANGE_TAC;
                  PM_EPILOGUE_DISCHARGE_TAC
                ];
                (* dp != dl: inspect kinds *)
                ASM_REWRITE_TAC[] THEN
                let STEP_FROM_AB_TO_SAME_TAC target_pc extra_steps =
                  ENSURES_SEQUENCE_TAC target_pc
                   `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                        read RSP s = word_sub stackpointer (word 72) /\
                        read RBX s = vm /\ read RBP s = qvm /\
                        read R12 s = word_zx dp /\ read R13 s = word_zx dl_v /\
                        read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
                        read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                        q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                        (vm_mem:A->x86state->bool) (st2:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                    FIRST_ASSUM (fun th ->
                      if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                        let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                        STRIP_ASSUME_TAC dth THEN
                        STRIP_ASSUME_TAC (MP (SPEC `dp:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dp:int32) < nnodes`)) THEN
                        STRIP_ASSUME_TAC (MP (SPEC `dl_v:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dl_v:int32) < nnodes`))
                      else fail()) THEN
                    ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x080)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 128 = pc + 171`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--5) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`; REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`);
                                                  WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (6--13) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                    extra_steps THEN
                    ENSURES_FINAL_STATE_TAC THEN
                    ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                    TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
                    TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                    SAFE_MONOTONE_MAYCHANGE_TAC;
                    PM_SAME_FALLBACK_TAC
                  ] in
                ASM_CASES_TAC `kind_fn (dp:int32) = kind_fn dl_v` THENL [
                  POP_ASSUM (ASSUME_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
                  ASM_CASES_TAC `kind_fn (dp:int32) = word 8` THENL [
                    (* Both KIND_LAM -> recurse on body (argv[args_p], argv[args_l]) at depth d *)
                    ASM_REWRITE_TAC[] THEN
                    ABBREV_TAC `bp_v:int32 = (argv_fn:int32->int32) ((args_fn:int32->int32) (dp:int32))` THEN
                    ABBREV_TAC `bl_v:int32 = (argv_fn:int32->int32) ((args_fn:int32->int32) (dl_v:int32))` THEN
                    SUBGOAL_THEN `val ((args_fn:int32->int32) (dp:int32)) < nargv /\ val ((args_fn:int32->int32) (dl_v:int32)) < nargv` STRIP_ASSUME_TAC THENL
                    [LIGHT_MESON_TAC[]; ALL_TAC] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x01c5`
                     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                          read RSP s = word_sub stackpointer (word 72) /\
                          read RAX s = FST (q_pat_match_spec d deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn wild_sym (st2:A) bp_v bl_v) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          (vm_mem:A->x86state->bool) (SND (q_pat_match_spec d deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn wild_sym (st2:A) bp_v bl_v)) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_SEQUENCE_TAC `pc + 0x019e`
                       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                            read RSP s = word_sub stackpointer (word 72) /\
                            read RAX s = FST (q_pat_match_spec d deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn wild_sym (st2:A) bp_v bl_v) /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            (vm_mem:A->x86state->bool) (SND (q_pat_match_spec d deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn wild_sym (st2:A) bp_v bl_v)) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_SEQUENCE_TAC `pc + 0x002b`
                         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                              read RSP s = word_sub stackpointer (word 80) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x019e) /\
                              read RDI s = vm /\ read RSI s = qvm /\
                              read EDX s = bp_v /\ read ECX s = bl_v /\
                              read R8D s = wild_sym /\ read R9D s = word_sub depth (word 1) /\
                              read RBX s = vm /\ read RBP s = qvm /\
                              read R12 s = word_zx dp /\ read R13 s = word_zx dl_v /\
                              read R14 s = word_add nodes (word (40 * val dp)) /\
                              read R15 s = word_add nodes (word (40 * val dl_v)) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                              q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                              (vm_mem:A->x86state->bool) (st2:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                          FIRST_ASSUM (fun th ->
                            if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                              let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                              STRIP_ASSUME_TAC dth THEN
                              STRIP_ASSUME_TAC (MP (SPEC `dp:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dp:int32) < nnodes`)) THEN
                              STRIP_ASSUME_TAC (MP (SPEC `dl_v:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dl_v:int32) < nnodes`)) THEN
                              let th_p = MP (SPEC `(args_fn:int32->int32) (dp:int32)` (el 3 (CONJUNCTS dth))) (ASSUME `val ((args_fn:int32->int32) (dp:int32)) < nargv`) in
                              let th_l = MP (SPEC `(args_fn:int32->int32) (dl_v:int32)` (el 3 (CONJUNCTS dth))) (ASSUME `val ((args_fn:int32->int32) (dl_v:int32)) < nargv`) in
                              ASSUME_TAC th_p THEN ASSUME_TAC (REWRITE_RULE[GSYM VAL_WORD_ZX_32_64] th_p) THEN
                              ASSUME_TAC th_l THEN ASSUME_TAC (REWRITE_RULE[GSYM VAL_WORD_ZX_32_64] th_l)
                            else fail()) THEN
                          ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x080)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 128 = pc + 171`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--5) THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`; REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`);
                                                        WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (6--13) THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                          X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (14--16) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (17--18) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (19--29) THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          MAP_EVERY EXPAND_TAC ["bp_v"; "bl_v"] THEN
                          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_QUERIES_BYTES_TAC;
                            EXPAND_TAC "pc_pm" THEN WORD_PC_TAC;
                            EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 371 = pc + 414`];
                            PRESERVE_REG32_TAC EDX;
                            PRESERVE_REG32_TAC ECX;
                            PRESERVE_REG32_TAC R8D;
                            PRESERVE_REG32_TAC R9D;
                            ALL_TAC
                          ] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (NORM_STACK_ASSUMS_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
                          TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                          NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                          (* Recursive call by IH at depth d, sp' = stackpointer - 80 *)
                          SUBGOAL_THEN `val (word_sub (depth:int32) (word 1)) = d` ASSUME_TAC THENL
                          [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
                          FIRST_X_ASSUM (MP_TAC o SPECL
                            [`pc:num`; `vm:int64`; `qvm:int64`; `nodes:int64`; `argv:int64`;
                             `nnodes:num`; `nargv:num`;
                             `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                             `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                             `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                             `val_fn:int32->int64`; `argv_fn:int32->int32`;
                             `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`;
                             `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                             `st2:A`; `bp_v:int32`; `bl_v:int32`; `wild_sym:int32`; `word_sub (depth:int32) (word 1)`;
                             `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x019e):int64`;
                             `vm:int64`; `qvm:int64`; `word_zx (dp:int32):int64`; `word_zx (dl_v:int32):int64`;
                             `word_add (nodes:int64) (word (40 * val (dp:int32)))`; `word_add (nodes:int64) (word (40 * val (dl_v:int32)))`]) THEN
                          ANTS_TAC THENL [
                            REPEAT CONJ_TAC THEN
                            (fun (asl_a, w_a as gl_a) ->
                              if is_forall w_a || is_imp w_a || can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) w_a
                              then ALL_TAC gl_a else TRY (SAFE_ARITH_TAC THEN NO_TAC) gl_a) THEN
                            TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            TRY (SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                               word_sub stackpointer (word fsz)` SUBST1_TAC THENL
                                 [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC;
                                  NONOVERLAPPING_TAC] THEN NO_TAC) THEN
                            TRY (DISCH_TAC THEN
                                 FIRST_ASSUM (fun h ->
                                   if is_imp (concl h) && lhand (concl h) = `~(slot_opened:int64 = word 0)` then
                                     STRIP_ASSUME_TAC (MP h (ASSUME `~(slot_opened:int64 = word 0)`))
                                   else fail()) THEN
                                 SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                               word_sub stackpointer (word fsz)` SUBST1_TAC THENL
                                 [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC;
                                  NONOVERLAPPING_TAC] THEN NO_TAC) THEN
                            (fun (asl_v, w_v as gl_v) ->
                               if is_forall w_v && type_of (fst (dest_forall w_v)) = `:int64` then
                                 (MAP_EVERY X_GEN_TAC [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] THEN
                                  STRIP_TAC THEN X_GEN_TAC `st0:A` THEN DISCH_TAC THEN
                                  RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
                                  FIRST_X_ASSUM (fun h ->
                                    if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                                      MP_TAC (SPECL [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] h)
                                    else fail()) THEN
                                  ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
                                  DISCH_THEN (MP_TAC o SPEC `st0:A`) THEN ASM_REWRITE_TAC[]) gl_v
                               else ALL_TAC gl_v) THEN
                            MAP_EVERY X_GEN_TAC [`ws_s0:x86state`; `ws_s1:x86state`] THEN DISCH_TAC THEN
                            FIRST_ASSUM (fun h ->
                              if is_forall (concl h) && can (find_term ((=) `ws_frame:x86state->x86state->bool`)) (concl h) then
                                STRIP_ASSUME_TAC
                                  (MP (SPECL [`ws_s0:x86state`; `ws_s1:x86state`] h)
                                      (ASSUME `(ws_frame:x86state->x86state->bool) ws_s0 ws_s1`))
                              else fail()) THEN
                            ASM_REWRITE_TAC[] THEN
                            SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                          word_sub stackpointer (word fsz)` SUBST1_TAC THENL
                            [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
                            MATCH_MP_TAC READ_BYTES_EQ_PREFIX THEN
                            EXISTS_TAC `fsz + 8` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "fsz" THEN ARITH_TAC;
                            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                            REPEAT CONJ_TAC THENL [
                              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                              REWRITE_TAC[q_pm_frame; SOME_FLAGS] THEN
                              SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                            word_sub stackpointer (word fsz)` SUBST1_TAC THENL
                              [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
                              SAFE_SUBSUMED_MAYCHANGE_TAC;
                              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                              REWRITE_TAC[q_pm_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                              SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                            word_sub stackpointer (word fsz)`
                                (fun eq_th -> RULE_ASSUM_TAC (REWRITE_RULE[eq_th])) THENL
                              [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
                              NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN Q_PM_TRAMPOLINE_PRES_TAC
                            ]
                          ]
                        ];
                        (* jmp .Lq_pm_ret *)
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                        ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x173)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 371 = pc + 414`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC [1] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                        TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                        SAFE_MONOTONE_MAYCHANGE_TAC
                      ];
                      PM_EPILOGUE_DISCHARGE_TAC
                    ];
                    (* kind_fn dp != 8 *)
                    ASM_REWRITE_TAC[] THEN
                    ASM_CASES_TAC `kind_fn (dp:int32) = word 0` THENL [
                      ASM_REWRITE_TAC[] THEN
                      ASM_CASES_TAC `val_fn (dp:int32) = val_fn dl_v` THENL [
                        ASM_REWRITE_TAC[] THEN
                        ASM_CASES_TAC `nargs_fn (dp:int32) = nargs_fn dl_v` THENL [
                          POP_ASSUM (ASSUME_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
                          ASM_CASES_TAC `nargs_fn (dp:int32) = word 0` THENL [
                            (* 0-arg matching KIND_APP -> return 1 *)
                            ASM_REWRITE_TAC[FST; SND] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x01c5`
                             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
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
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                              FIRST_ASSUM (fun th ->
                                if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                                  let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                                  STRIP_ASSUME_TAC dth THEN
                                  STRIP_ASSUME_TAC (MP (SPEC `dp:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dp:int32) < nnodes`)) THEN
                                  STRIP_ASSUME_TAC (MP (SPEC `dl_v:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dl_v:int32) < nnodes`))
                                else fail()) THEN
                              ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x080)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 128 = pc + 171`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--5) THEN
                              RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`; REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`);
                                                            WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (6--13) THEN
                              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (14--16) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (17--18) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (19--20) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (21--23) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (24--26) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (27--28) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (29--30) THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                              TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                              SAFE_MONOTONE_MAYCHANGE_TAC;
                              PM_EPILOGUE_DISCHARGE_TAC
                            ];
                            (* nargs > 0: enter argument loop at pc + 0x0134 with i = 0 *)
                            ASM_REWRITE_TAC[] THEN
                            ABBREV_TAC `ap0:int32 = (args_fn:int32->int32) (dp:int32)` THEN
                            ABBREV_TAC `al0:int32 = (args_fn:int32->int32) (dl_v:int32)` THEN
                            ABBREV_TAC `na:int32 = (nargs_fn:int32->int32) (dp:int32)` THEN
                            SUBGOAL_THEN `val (ap0:int32) + val (na:int32) <= nargv /\ val ap0 + val na < 2 EXP 32 /\
                                          val (al0:int32) + val na <= nargv /\ val al0 + val na < 2 EXP 32` STRIP_ASSUME_TAC THENL
                            [(fun (asl0, w0 as gl0) ->
                                let h = tryfind (fun (_, th) ->
                                  if is_forall (concl th) && is_imp (snd (dest_forall (concl th))) &&
                                     can (find_term ((=) `nargs_fn:int32->int32`)) (concl th)
                                  then th else fail()) asl0 in
                                let non_fa = map snd (filter (fun (_, th) -> not (is_forall (concl th))) asl0) in
                                let h_dp = REWRITE_RULE non_fa (SPEC `dp:int32` h) in
                                let h_dl = REWRITE_RULE non_fa (SPEC `dl_v:int32` h) in
                                (STRIP_ASSUME_TAC h_dp THEN STRIP_ASSUME_TAC h_dl THEN ASM_REWRITE_TAC[] THEN
                                 (fun (_, w_rem) ->
                                   failwith ("1295 rem=" ^ string_of_term w_rem ^
                                             "\n  h_dp=" ^ string_of_term (concl h_dp) ^
                                             "\n  h_dl=" ^ string_of_term (concl h_dl)))) gl0); ALL_TAC] THEN
                            (* Prove the inner argument loop by induction on rem = val na - i *)
                            SUBGOAL_THEN
                              `!rem_n i (st_l:A) (r12_c:int64) (r13_c:int64) (r15_c:int64).
                                 i + rem_n = val (na:int32)
                                 ==> ensures x86
                                       (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                            read RIP s = word (pc + 0x0134) /\
                                            read RSP s = word_sub stackpointer (word 72) /\
                                            read RBX s = vm /\ read RBP s = qvm /\
                                            read R12 s = r12_c /\ read R13 s = r13_c /\
                                            read R14 s = word i /\ read R15 s = r15_c /\
                                            read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
                                            read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
                                            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = ap0 /\
                                            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = al0 /\
                                            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = na /\
                                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                                            q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                            q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                            (vm_mem:A->x86state->bool) st_l s)
                                       (\s. let res = q_pat_match_args_spec rem_n
                                                        (q_pat_match_spec d deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn wild_sym)
                                                        argv_fn ap0 al0 i st_l in
                                            read RIP s = returnaddress /\
                                            read RSP s = word_add stackpointer (word 8) /\
                                            read RAX s = FST res /\
                                            read RBX s = rbx0 /\ read RBP s = rbp0 /\
                                            read R12 s = r12_0 /\ read R13 s = r13_0 /\
                                            read R14 s = r14_0 /\ read R15 s = r15_0 /\
                                            (vm_mem:A->x86state->bool) (SND res) s)
                                       (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
                                        MAYCHANGE SOME_FLAGS ,,
                                        MAYCHANGE [memory :> bytes (word_sub stackpointer (word fsz), fsz)] ,,
                                        ws_frame ,,
                                        MAYCHANGE [events])`
                              ASSUME_TAC THENL [
                              INDUCT_TAC THENL [
                                (* rem = 0: i = val na -> jae .Lq_pm_true -> return 1 *)
                                REPEAT STRIP_TAC THEN
                                REWRITE_TAC[q_pat_match_args_spec; LET_DEF; LET_END_DEF; FST; SND] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x01c5`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                      read RSP s = word_sub stackpointer (word 72) /\
                                      read RAX s = word 1 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      (vm_mem:A->x86state->bool) st_l s` THEN
                                CONJ_TAC THENL [
                                  ENSURES_INIT_TAC "s0" THEN
                                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                                  ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x109)`
                                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 265 = pc + 308`]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                                  SUBGOAL_THEN `val (word_subword (word i:int64) (0, 32):int32) = val (na:int32) /\
                                                val (word_zx (word i:int64):int32) = val (na:int32)` STRIP_ASSUME_TAC THENL
                                  [REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[WORD_SUBWORD_ZX32] WORD_SUBWORD_WORD_32; VAL_WORD; DIMINDEX_32] THEN
                                   SUBGOAL_THEN `i = val (na:int32)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
                                   MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `na:int32` VAL_BOUND) THEN
                                   REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
                                  RESOLVE_RIP_TAC[CMP32_CF_EQ; ARITH_RULE `a <= a`] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--4) THEN
                                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                  REPEAT CONJ_TAC THEN
                                  TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                  TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                  TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                                  SAFE_MONOTONE_MAYCHANGE_TAC;
                                  PM_EPILOGUE_DISCHARGE_TAC
                                ];
                                (* SUC rem: i < val na -> recurse on (argv[ap0+i], argv[al0+i]) *)
                                REPEAT STRIP_TAC THEN
                                REWRITE_TAC[q_pat_match_args_spec; LET_DEF; LET_END_DEF] THEN
                                ABBREV_TAC `pi:int32 = word_add ap0 (word i)` THEN
                                ABBREV_TAC `li:int32 = word_add al0 (word i)` THEN
                                SUBGOAL_THEN `val (pi:int32) < nargv /\ val (li:int32) < nargv` STRIP_ASSUME_TAC THENL
                                [MAP_EVERY EXPAND_TAC ["pi"; "li"] THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
                                 CONJ_TAC THEN MATCH_MP_TAC (ARITH_RULE `!a b c. a MOD 2 EXP 32 = b /\ b < c ==> a MOD 2 EXP 32 < c`) THENL
                                 [EXISTS_TAC `val (ap0:int32) + i`; EXISTS_TAC `val (al0:int32) + i`] THEN
                                 (SUBGOAL_THEN `i MOD 2 EXP 32 = i` SUBST1_TAC THENL
                                  [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; ALL_TAC] THEN ASM_ARITH_TAC]); ALL_TAC] THEN
                                ABBREV_TAC `ap_i:int32 = (argv_fn:int32->int32) (pi:int32)` THEN
                                ABBREV_TAC `al_i:int32 = (argv_fn:int32->int32) (li:int32)` THEN
                                ABBREV_TAC `rr = q_pat_match_spec d deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn wild_sym (st_l:A) ap_i al_i` THEN
                                ABBREV_TUPLE_TAC "rr" ["rrc"; "st_next"] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x016a`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                      read RSP s = word_sub stackpointer (word 72) /\
                                      read RAX s = rrc /\
                                      read RBX s = vm /\ read RBP s = qvm /\
                                      read R12 s = r12_c /\ read R13 s = r13_c /\
                                      read R14 s = word i /\ read R15 s = r15_c /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 64))) s = ap0 /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 60))) s = al0 /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 56))) s = na /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                      q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                      (vm_mem:A->x86state->bool) (st_next:A) s` THEN
                                CONJ_TAC THENL [
                                  ENSURES_SEQUENCE_TAC `pc + 0x002b`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                        read RSP s = word_sub stackpointer (word 80) /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word (pc + 0x016a) /\
                                        read RDI s = vm /\ read RSI s = qvm /\
                                        read EDX s = ap_i /\ read ECX s = al_i /\
                                        read R8D s = wild_sym /\ read R9D s = word_sub depth (word 1) /\
                                        read RBX s = vm /\ read RBP s = qvm /\
                                        read R12 s = r12_c /\ read R13 s = r13_c /\
                                        read R14 s = word i /\ read R15 s = r15_c /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = ap0 /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 60))) s = al0 /\
                                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = na /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                        q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                        (vm_mem:A->x86state->bool) st_l s` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN
                                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                                    FIRST_ASSUM (fun th ->
                                      if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                                        let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                                        STRIP_ASSUME_TAC dth THEN
                                        let th_pi = MP (SPEC `pi:int32` (el 3 (CONJUNCTS dth))) (ASSUME `val (pi:int32) < nargv`) in
                                        let th_li = MP (SPEC `li:int32` (el 3 (CONJUNCTS dth))) (ASSUME `val (li:int32) < nargv`) in
                                        ASSUME_TAC th_pi THEN ASSUME_TAC (REWRITE_RULE[GSYM VAL_WORD_ZX_32_64] th_pi) THEN
                                        ASSUME_TAC th_li THEN ASSUME_TAC (REWRITE_RULE[GSYM VAL_WORD_ZX_32_64] th_li)
                                      else fail()) THEN
                                    ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x109)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 265 = pc + 308`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                                    SUBGOAL_THEN `val (word_subword (word i:int64) (0, 32):int32) = i /\
                                                  val (word_zx (word i:int64):int32) = i` STRIP_ASSUME_TAC THENL
                                    [REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[WORD_SUBWORD_ZX32] WORD_SUBWORD_WORD_32; VAL_WORD; DIMINDEX_32] THEN
                                     MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
                                    RESOLVE_RIP_TAC[CMP32_CF_EQ; ARITH_RULE `~(b <= a) <=> a < b`; ARITH_RULE `i + SUC rem_n = n ==> i < n`] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--5) THEN
                                    RULE_ASSUM_TAC (fun th ->
                                      if is_eq (concl th) && rhs (concl th) = `pi:int32` then th
                                      else REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32;
                                                        REWRITE_RULE[WORD_SUBWORD_ZX32] WORD_SUBWORD_WORD_32;
                                                        ASSUME `word_add (ap0:int32) (word i) = (pi:int32)`] th) THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (6--8) THEN
                                    RULE_ASSUM_TAC (fun th ->
                                      if is_eq (concl th) && rhs (concl th) = `li:int32` then th
                                      else REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32;
                                                        REWRITE_RULE[WORD_SUBWORD_ZX32] WORD_SUBWORD_WORD_32;
                                                        ASSUME `word_add (al0:int32) (word i) = (li:int32)`] th) THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (9--15) THEN
                                    ENSURES_FINAL_STATE_TAC THEN
                                    MAP_EVERY EXPAND_TAC ["ap_i"; "al_i"] THEN
                                    ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_4_MUL_ZX32] THEN
                                    TRY_CONJS_TAC [
                                      PRESERVE_QUERIES_BYTES_TAC;
                                      EXPAND_TAC "pc_pm" THEN WORD_PC_TAC;
                                      EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 319 = pc + 362`];
                                      PRESERVE_REG32_TAC EDX;
                                      PRESERVE_REG32_TAC ECX;
                                      PRESERVE_REG32_TAC R8D;
                                      PRESERVE_REG32_TAC R9D;
                                      ALL_TAC
                                    ] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (NORM_STACK_ASSUMS_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
                                    TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                                    NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                                    (* Recursive call by outer IH at depth d *)
                                    SUBGOAL_THEN `val (word_sub (depth:int32) (word 1)) = d` ASSUME_TAC THENL
                                    [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
                                    FIRST_ASSUM (fun ih ->
                                      if is_forall (concl ih) && can (find_term (fun t -> is_const t && fst (dest_const t) = "q_pat_match_spec")) (concl ih) &&
                                         not (can (find_term (fun t -> is_const t && fst (dest_const t) = "q_pat_match_args_spec")) (concl ih)) then
                                        MP_TAC (SPECL
                                          [`pc:num`; `vm:int64`; `qvm:int64`; `nodes:int64`; `argv:int64`;
                                           `nnodes:num`; `nargv:num`;
                                           `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                                           `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                                           `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                                           `val_fn:int32->int64`; `argv_fn:int32->int32`;
                                           `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`;
                                           `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                                           `st_l:A`; `ap_i:int32`; `al_i:int32`; `wild_sym:int32`; `word_sub (depth:int32) (word 1)`;
                                           `word_sub (stackpointer:int64) (word 80)`; `word (pc + 0x016a):int64`;
                                           `vm:int64`; `qvm:int64`; `r12_c:int64`; `r13_c:int64`;
                                           `word i:int64`; `r15_c:int64`] ih)
                                      else fail()) THEN
                                    ANTS_TAC THENL [
                                      REPEAT CONJ_TAC THEN
                                      (fun (asl_a, w_a as gl_a) ->
                                        if is_forall w_a || is_imp w_a || can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) w_a
                                        then ALL_TAC gl_a else TRY (SAFE_ARITH_TAC THEN NO_TAC) gl_a) THEN
                                      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                      TRY (SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                                         word_sub stackpointer (word fsz)` SUBST1_TAC THENL
                                           [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC;
                                            NONOVERLAPPING_TAC] THEN NO_TAC) THEN
                                      TRY (DISCH_TAC THEN
                                           FIRST_ASSUM (fun h ->
                                             if is_imp (concl h) && lhand (concl h) = `~(slot_opened:int64 = word 0)` then
                                               STRIP_ASSUME_TAC (MP h (ASSUME `~(slot_opened:int64 = word 0)`))
                                             else fail()) THEN
                                           SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                                         word_sub stackpointer (word fsz)` SUBST1_TAC THENL
                                           [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC;
                                            NONOVERLAPPING_TAC] THEN NO_TAC) THEN
                                      (fun (asl_v, w_v as gl_v) ->
                                         if is_forall w_v && type_of (fst (dest_forall w_v)) = `:int64` then
                                           (MAP_EVERY X_GEN_TAC [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] THEN
                                            STRIP_TAC THEN X_GEN_TAC `st0:A` THEN DISCH_TAC THEN
                                            RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
                                            FIRST_X_ASSUM (fun h ->
                                              if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                                                MP_TAC (SPECL [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] h)
                                              else fail()) THEN
                                            ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
                                            DISCH_THEN (MP_TAC o SPEC `st0:A`) THEN ASM_REWRITE_TAC[]) gl_v
                                         else ALL_TAC gl_v) THEN
                                      MAP_EVERY X_GEN_TAC [`ws_s0:x86state`; `ws_s1:x86state`] THEN DISCH_TAC THEN
                                      FIRST_ASSUM (fun h ->
                                        if is_ws_pres_term `ws_frame:x86state->x86state->bool` (concl h) then
                                          STRIP_ASSUME_TAC
                                            (MP (SPECL [`ws_s0:x86state`; `ws_s1:x86state`] h)
                                                (ASSUME `(ws_frame:x86state->x86state->bool) ws_s0 ws_s1`))
                                        else fail()) THEN
                                      ASM_REWRITE_TAC[] THEN
                                      SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                                    word_sub stackpointer (word fsz)` SUBST1_TAC THENL
                                      [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
                                      MATCH_MP_TAC READ_BYTES_EQ_PREFIX THEN
                                      EXISTS_TAC `fsz + 8` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "fsz" THEN ARITH_TAC;
                                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                      REPEAT CONJ_TAC THENL [
                                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                                        REWRITE_TAC[q_pm_frame; SOME_FLAGS] THEN
                                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                                      word_sub stackpointer (word fsz)` SUBST1_TAC THENL
                                        [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
                                        SAFE_SUBSUMED_MAYCHANGE_TAC;
                                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                                        REWRITE_TAC[q_pm_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 80)) (word (80 * d + 480)) =
                                                      word_sub stackpointer (word fsz)`
                                          (fun eq_th -> RULE_ASSUM_TAC (REWRITE_RULE[eq_th])) THENL
                                        [EXPAND_TAC "fsz" THEN MATCH_MP_TAC Q_PM_STACK_SLICE_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
                                        NORM_STACK_ASSUMS_TAC THEN MAP_EVERY EXPAND_TAC ["rrc"; "st_next"; "rr"] THEN
                                        ASM_REWRITE_TAC[] THEN Q_PM_TRAMPOLINE_PRES_TAC
                                      ]
                                    ]
                                  ];
                                  (* Check rax == 1 *)
                                  ASM_CASES_TAC `rrc:int64 = word 1` THENL [
                                    ASM_REWRITE_TAC[] THEN
                                    ENSURES_SEQUENCE_TAC `pc + 0x0134`
                                     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                          read RSP s = word_sub stackpointer (word 72) /\
                                          read RBX s = vm /\ read RBP s = qvm /\
                                          read R12 s = r12_c /\ read R13 s = r13_c /\
                                          read R14 s = word (SUC i) /\ read R15 s = r15_c /\
                                          read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
                                          read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
                                          read (memory :> bytes32 (word_sub stackpointer (word 64))) s = ap0 /\
                                          read (memory :> bytes32 (word_sub stackpointer (word 60))) s = al0 /\
                                          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = na /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                                          q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                          q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                          (vm_mem:A->x86state->bool) (st_next:A) s` THEN
                                    CONJ_TAC THENL [
                                      ENSURES_INIT_TAC "s0" THEN
                                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                                      ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                                      SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x13f)`
                                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 319 = pc + 362`]; ALL_TAC] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--4) THEN
                                      ENSURES_FINAL_STATE_TAC THEN
                                      ASM_REWRITE_TAC[WORD_SUBWORD_WORD_32; REWRITE_RULE[WORD_SUBWORD_ZX32] WORD_SUBWORD_WORD_32; ADD1] THEN
                                      SUBGOAL_THEN `(word_zx (word_add (word i:int32) (word 1)):int64) = word (i + 1)` SUBST1_TAC THENL
                                      [REWRITE_TAC[GSYM WORD_ADD; WORD_ZX_WORD_32_64] THEN
                                       AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
                                       MP_TAC (ISPEC `na:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ASM_ARITH_TAC; ALL_TAC] THEN
                                      ASM_REWRITE_TAC[] THEN
                                      REPEAT CONJ_TAC THEN
                                      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                      TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                      TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
                                      TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                                      SAFE_MONOTONE_MAYCHANGE_TAC;
                                      FIRST_X_ASSUM (MP_TAC o SPECL [`SUC i`; `st_next:A`; `r12_c:int64`; `r13_c:int64`; `r15_c:int64`]) THEN
                                      ANTS_TAC THENL [ASM_ARITH_TAC; IH_ENSURES_TAC]
                                    ];
                                    (* rrc != 1 -> return (rrc, st_next) *)
                                    ASM_REWRITE_TAC[FST; SND] THEN
                                    ENSURES_SEQUENCE_TAC `pc + 0x01c5`
                                     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                          read RSP s = word_sub stackpointer (word 72) /\
                                          read RAX s = rrc /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                                          (vm_mem:A->x86state->bool) (st_next:A) s` THEN
                                    CONJ_TAC THENL [
                                      ENSURES_INIT_TAC "s0" THEN
                                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                                      ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                                      SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x13f)`
                                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 319 = pc + 362`]; ALL_TAC] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                      REPEAT CONJ_TAC THEN
                                      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                      TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                      TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                                      SAFE_MONOTONE_MAYCHANGE_TAC;
                                      PM_EPILOGUE_DISCHARGE_TAC
                                    ]
                                  ]
                                ]
                              ];
                              (* Step from pc + 0x00ab to pc + 0x0134 (loop entry) *)
                              ENSURES_SEQUENCE_TAC `pc + 0x0134`
                               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                    read RSP s = word_sub stackpointer (word 72) /\
                                    read RBX s = vm /\ read RBP s = qvm /\
                                    read R12 s = word_zx dp /\ read R13 s = word_zx dl_v /\
                                    read R14 s = word 0 /\ read R15 s = word_add nodes (word (40 * val dl_v)) /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 72))) s = wild_sym /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 68))) s = depth /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = ap0 /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 60))) s = al0 /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = na /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                    q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                    (vm_mem:A->x86state->bool) (st2:A) s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_PAT_MATCH) THEN
                                FIRST_ASSUM (fun th ->
                                  if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                                    let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                                    STRIP_ASSUME_TAC dth THEN
                                    STRIP_ASSUME_TAC (MP (SPEC `dp:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dp:int32) < nnodes`)) THEN
                                    STRIP_ASSUME_TAC (MP (SPEC `dl_v:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (dl_v:int32) < nnodes`))
                                  else fail()) THEN
                                ABBREV_TAC `pc_pm = pc + 0x002b` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_pm + 0x080)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_pm" THEN REWRITE_TAC[ARITH_RULE `(pc + 43) + 128 = pc + 171`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (3--5) THEN
                                RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`; REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (dlrc:int64) (0, 32) = (dl_v:int32)`);
                                                              WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (6--13) THEN
                                RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (14--16) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (17--18) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (19--20) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (21--23) THEN
                                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (24--26) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (27--28) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (29--34) THEN
                                ENSURES_FINAL_STATE_TAC THEN
                                ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_pm" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                TRY (NORM_STACK_ASSUMS_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
                                TRY (PM_VM_PRESERVE_TAC THEN NO_TAC) THEN
                                NORM_STACK_ASSUMS_TAC THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                                FIRST_X_ASSUM (MP_TAC o SPECL [`val (na:int32)`; `0`; `st2:A`;
                                  `word_zx (dp:int32):int64`; `word_zx (dl_v:int32):int64`;
                                  `word_add (nodes:int64) (word (40 * val (dl_v:int32)))`]) THEN
                                ANTS_TAC THENL [ARITH_TAC; IH_ENSURES_TAC]
                              ]
                            ]
                          ];
                          (* nargs mismatch -> .Lq_pm_same *)
                          ASM_REWRITE_TAC[] THEN
                          STEP_FROM_AB_TO_SAME_TAC `pc + 0x01a0`
                            (X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (14--16) THEN
                             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (17--18) THEN
                             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (19--20) THEN
                             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (21--23) THEN
                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (24--26) THEN
                             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ])
                        ];
                        (* val mismatch -> .Lq_pm_same *)
                        ASM_REWRITE_TAC[] THEN
                        STEP_FROM_AB_TO_SAME_TAC `pc + 0x01a0`
                          (X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (14--16) THEN
                           RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                           X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (17--18) THEN
                           RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                           X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (19--20) THEN
                           RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                           X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (21--23) THEN
                           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ])
                      ];
                      (* kind != 0 and kind != 8 -> .Lq_pm_same *)
                      ASM_REWRITE_TAC[] THEN
                      STEP_FROM_AB_TO_SAME_TAC `pc + 0x01a0`
                        (X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (14--16) THEN
                         RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                         X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (17--18) THEN
                         RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                         X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (19--20) THEN
                         RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0])
                    ]
                  ];
                  (* kind mismatch -> .Lq_pm_same *)
                  ASM_REWRITE_TAC[] THEN
                  STEP_FROM_AB_TO_SAME_TAC `pc + 0x01a0`
                    (X86_STEPS_NORM_TAC TCALC_X86_Q_PAT_MATCH_EXEC (14--16) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX8; VAL_WORD_SUB_EQ_0; VAL_EQ])
                ]
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 4: .Lq_classify [0x01d4 .. 0x02d2) (254 bytes)                      *)
(* ========================================================================= *)

let tcalc_x86_q_classify_mc =
  assert_elf_slice "tcalc_x86_q_classify_mc" tcalc_x86_core_object 0x01d4
[
  0x53;                                      (* 1d4 (+0x000): push   %rbx *)
  0x55;                                      (* 1d5 (+0x001): push   %rbp *)
  0x41; 0x54;                                (* 1d6 (+0x002): push   %r12 *)
  0x41; 0x55;                                (* 1d8 (+0x004): push   %r13 *)
  0x41; 0x56;                                (* 1da (+0x006): push   %r14 *)
  0x48; 0x89; 0xfb;                          (* 1dc (+0x008): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                          (* 1df (+0x00b): mov    %rsi,%rbp *)
  0x49; 0x89; 0xd4;                          (* 1e2 (+0x00e): mov    %rdx,%r12 *)
  0x41; 0x89; 0xcd;                          (* 1e5 (+0x011): mov    %ecx,%r13d *)
  0x44; 0x89; 0xe8;                          (* 1e8 (+0x014): mov    %r13d,%eax *)
  0x48; 0x8d; 0x04; 0x80;                    (* 1eb (+0x017): lea    (%rax,%rax,4),%rax *)
  0x48; 0xc1; 0xe0; 0x03;                    (* 1ef (+0x01b): shl    $0x3,%rax *)
  0x48; 0x03; 0x43; 0x58;                    (* 1f3 (+0x01f): add    0x58(%rbx),%rax *)
  0x44; 0x8b; 0x70; 0x08;                    (* 1f7 (+0x023): mov    0x8(%rax),%r14d *)
  0x83; 0x78; 0x0c; 0x00;                    (* 1fb (+0x027): cmpl   $0x0,0xc(%rax) *)
  0x75; 0x7d;                                (* 1ff (+0x02b): jne    27e (+0x0aa) *)
  0x45; 0x8b; 0x44; 0x24; 0x4c;              (* 201 (+0x02d): mov    0x4c(%r12),%r8d *)
  0x41; 0x83; 0xf8; 0xff;                    (* 206 (+0x032): cmp    $0xffffffff,%r8d *)
  0x74; 0x1b;                                (* 20a (+0x036): je     227 (+0x053) *)
  0x48; 0x89; 0xdf;                          (* 20c (+0x038): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                          (* 20f (+0x03b): mov    %rbp,%rsi *)
  0x41; 0x8b; 0x54; 0x24; 0x08;              (* 212 (+0x03e): mov    0x8(%r12),%edx *)
  0x44; 0x89; 0xf1;                          (* 217 (+0x043): mov    %r14d,%ecx *)
  0x41; 0xb9; 0x40; 0x00; 0x00; 0x00;        (* 21a (+0x046): mov    $0x40,%r9d *)
  0xe8; 0x06; 0xfe; 0xff; 0xff;              (* 220 (+0x04c): call   2b (.Lq_pat_match) *)
  0xeb; 0x15;                                (* 225 (+0x051): jmp    23c (+0x068) *)
  0x48; 0x8b; 0x7d; 0x20;                    (* 227 (+0x053): mov    0x20(%rbp),%rdi *)
  0x41; 0x8b; 0x74; 0x24; 0x08;              (* 22b (+0x057): mov    0x8(%r12),%esi *)
  0x44; 0x89; 0xf2;                          (* 230 (+0x05c): mov    %r14d,%edx *)
  0x4c; 0x8b; 0x5d; 0x08;                    (* 233 (+0x05f): mov    0x8(%rbp),%r11 *)
  0xe8; 0xc4; 0xfd; 0xff; 0xff;              (* 237 (+0x063): call   0 (.Lq_trampoline) *)
  0x48; 0x85; 0xc0;                          (* 23c (+0x068): test   %rax,%rax *)
  0x0f; 0x88; 0x84; 0x00; 0x00; 0x00;        (* 23f (+0x06b): js     2c9 (+0x0f5) *)
  0x75; 0x25;                                (* 245 (+0x071): jne    26c (+0x098) *)
  0x48; 0x8b; 0x7d; 0x20;                    (* 247 (+0x073): mov    0x20(%rbp),%rdi *)
  0x41; 0x8b; 0x74; 0x24; 0x48;              (* 24b (+0x077): mov    0x48(%r12),%esi *)
  0x44; 0x89; 0xf2;                          (* 250 (+0x07c): mov    %r14d,%edx *)
  0x4c; 0x8b; 0x5d; 0x10;                    (* 253 (+0x07f): mov    0x10(%rbp),%r11 *)
  0xe8; 0xa4; 0xfd; 0xff; 0xff;              (* 257 (+0x083): call   0 (.Lq_trampoline) *)
  0x48; 0x85; 0xc0;                          (* 25c (+0x088): test   %rax,%rax *)
  0x78; 0x68;                                (* 25f (+0x08b): js     2c9 (+0x0f5) *)
  0x75; 0x12;                                (* 261 (+0x08d): jne    275 (+0x0a1) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00;  (* 263 (+0x08f): mov    $0x0,%rax *)
  0xeb; 0x5d;                                (* 26a (+0x096): jmp    2c9 (+0x0f5) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;  (* 26c (+0x098): mov    $0x1,%rax *)
  0xeb; 0x54;                                (* 273 (+0x09f): jmp    2c9 (+0x0f5) *)
  0x48; 0xc7; 0xc0; 0x02; 0x00; 0x00; 0x00;  (* 275 (+0x0a1): mov    $0x2,%rax *)
  0xeb; 0x4b;                                (* 27c (+0x0a8): jmp    2c9 (+0x0f5) *)
  0x48; 0x8b; 0x4d; 0x28;                    (* 27e (+0x0aa): mov    0x28(%rbp),%rcx *)
  0x48; 0x85; 0xc9;                          (* 282 (+0x0ae): test   %rcx,%rcx *)
  0x74; 0x3b;                                (* 285 (+0x0b1): je     2c2 (+0x0ee) *)
  0x44; 0x89; 0xe8;                          (* 287 (+0x0b3): mov    %r13d,%eax *)
  0x48; 0x3b; 0x45; 0x30;                    (* 28a (+0x0b6): cmp    0x30(%rbp),%rax *)
  0x73; 0x32;                                (* 28e (+0x0ba): jae    2c2 (+0x0ee) *)
  0x8b; 0x14; 0x81;                          (* 290 (+0x0bc): mov    (%rcx,%rax,4),%edx *)
  0x85; 0xd2;                                (* 293 (+0x0bf): test   %edx,%edx *)
  0x74; 0x2b;                                (* 295 (+0x0c1): je     2c2 (+0x0ee) *)
  0x48; 0x8b; 0x7d; 0x20;                    (* 297 (+0x0c3): mov    0x20(%rbp),%rdi *)
  0x41; 0x8b; 0x74; 0x24; 0x48;              (* 29b (+0x0c7): mov    0x48(%r12),%esi *)
  0x4c; 0x8b; 0x5d; 0x10;                    (* 2a0 (+0x0cc): mov    0x10(%rbp),%r11 *)
  0xe8; 0x57; 0xfd; 0xff; 0xff;              (* 2a4 (+0x0d0): call   0 (.Lq_trampoline) *)
  0x48; 0x85; 0xc0;                          (* 2a9 (+0x0d5): test   %rax,%rax *)
  0x78; 0x1b;                                (* 2ac (+0x0d8): js     2c9 (+0x0f5) *)
  0x75; 0x09;                                (* 2ae (+0x0da): jne    2b9 (+0x0e5) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00;  (* 2b0 (+0x0dc): mov    $0x0,%rax *)
  0xeb; 0x10;                                (* 2b7 (+0x0e3): jmp    2c9 (+0x0f5) *)
  0x48; 0xc7; 0xc0; 0x03; 0x00; 0x00; 0x00;  (* 2b9 (+0x0e5): mov    $0x3,%rax *)
  0xeb; 0x07;                                (* 2c0 (+0x0ec): jmp    2c9 (+0x0f5) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;  (* 2c2 (+0x0ee): mov    $-7,%rax *)
  0x41; 0x5e;                                (* 2c9 (+0x0f5): pop    %r14 *)
  0x41; 0x5d;                                (* 2cb (+0x0f7): pop    %r13 *)
  0x41; 0x5c;                                (* 2cd (+0x0f9): pop    %r12 *)
  0x5d;                                      (* 2cf (+0x0fb): pop    %rbp *)
  0x5b;                                      (* 2d0 (+0x0fc): pop    %rbx *)
  0xc3                                       (* 2d1 (+0x0fd): ret *)
];;

let TCALC_X86_Q_CLASSIFY_EXEC = X86_MK_EXEC_RULE tcalc_x86_q_classify_mc;;
let BYTES_LOADED_Q_CLASSIFY = prove_queries_slice_loaded 0x01d4 tcalc_x86_q_classify_mc;;

let q_slots_ro_mem = new_definition
 `q_slots_ro_mem (vm:int64) (slots:int64) (nslots:num)
                 (sl_id:int32->int64) (sl_label:int32->int32)
                 (sl_schema:int32->int32) (sl_space:int32->int32)
                 (sl_next:int32->int32) s <=>
    read (memory :> bytes64 (word_add vm (word 88))) s = slots /\
    (!i:int32. val i < nslots
       ==> let stk_p = word_add slots (word (40 * val i)) in
           read (memory :> bytes64 stk_p) s = sl_id i /\
           read (memory :> bytes32 (word_add stk_p (word 8))) s = sl_label i /\
           read (memory :> bytes32 (word_add stk_p (word 12))) s = sl_schema i /\
           read (memory :> bytes32 (word_add stk_p (word 16))) s = sl_space i /\
           read (memory :> bytes32 (word_add stk_p (word 24))) s = sl_next i)`;;

let () = q_ro_mem_defs := q_slots_ro_mem :: !q_ro_mem_defs;;

let q_classify_spec = new_definition
 `q_classify_spec (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A)
                  (poss_f:A->int32->int32->int64#A)
                  (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
                  (val_fn:int32->int64) (argv_fn:int32->int32)
                  (sl_label:int32->int32) (sl_schema:int32->int32)
                  (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
                  (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
                  (st:A) (slot_idx:int32) =
    if sl_schema slot_idx = word 0 then
      let lbl = sl_label slot_idx in
      let dr =
        if g_wild_sym = word 0xffffffff then same_f st g_pat lbl
        else q_pat_match_spec 64 deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn
               g_wild_sym st g_pat lbl in
      let drc = FST dr in
      let st1 = SND dr in
      if ival drc < &0 then (drc, st1)
      else if ~(drc = word 0) then (word 1:int64, st1)
      else
        let pr = poss_f st1 g_pat_wild lbl in
        let prc = FST pr in
        let st2 = SND pr in
        if ival prc < &0 then (prc, st2)
        else if ~(prc = word 0) then (word 2:int64, st2)
        else (word 0:int64, st2)
    else
      if slot_opened = word 0 \/ val nsl <= val slot_idx \/ opened_fn slot_idx = word 0 then
        (word 0xfffffffffffffff9:int64, st)
      else
        let pr = poss_f st g_pat_wild (opened_fn slot_idx) in
        let prc = FST pr in
        let st1 = SND pr in
        if ival prc < &0 then (prc, st1)
        else if ~(prc = word 0) then (word 3:int64, st1)
        else (word 0:int64, st1)`;;

let TCALC_X86_Q_CLASSIFY_EPILOGUE = prove
 (`!(pc:num) (stackpointer:int64) (returnaddress:int64) (rv:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64).
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x01d4)) tcalc_x86_q_classify_mc /\
            read RIP s = word (pc + 0x02c9) /\
            read RSP s = word_sub stackpointer (word 40) /\
            read RAX s = rv /\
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
            read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = r14_0)
       (MAYCHANGE [RSP; RIP; RBX; RBP; R12; R13; R14] ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_cl + 0x0f5)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 245 = pc + 713`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOME_FLAGS] THEN TRY (CONJ_TAC THENL [WORD_PC_TAC; ALL_TAC]) THEN SAFE_MONOTONE_MAYCHANGE_TAC);;

let q_classify_write_frame = new_definition
 `q_classify_write_frame (stackpointer:int64) (ws_frame:x86state->x86state->bool) =
    (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 5648), 5648)] ,,
     ws_frame ,,
     MAYCHANGE [events])`;;

let TCALC_X86_Q_CLASSIFY_CORRECT = prove
 (`!(pc:num) (vm:int64) (qvm:int64) (g:int64) (nodes:int64) (argv:int64) (slots:int64)
   (nnodes:num) (nargv:num) (nslots:num)
   (fn_deref:int64) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
   (cb_ctx:int64) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
   (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
   (val_fn:int32->int64) (argv_fn:int32->int32)
   (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
   (sl_space:int32->int32) (sl_next:int32->int32)
   (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
   (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
   (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool)
   (st:A) (slot_idx:int32)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64).
     val slot_idx < nslots /\
     q_ws_frame_ok ws_frame /\
     q_deref_contract fn_deref cb_ctx deref_f vm_mem ws_frame /\
     q_same_contract fn_same cb_ctx same_f vm_mem ws_frame /\
     q_possible_contract fn_poss cb_ctx poss_f vm_mem ws_frame /\
     (!st0:A t:int32. ~(ival (FST (deref_f st0 t)) < &0)
        ==> val (word_subword (FST (deref_f st0 t)) (0, 32):int32) < nnodes) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 0
        ==> val (args_fn u) + val (nargs_fn u) <= nargv /\
            val (args_fn u) + val (nargs_fn u) < 2 EXP 32) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 8
        ==> val (args_fn u) < nargv) /\
     (!stk_p:int64 k:num s s'.
        k <= 5648 /\
        nonoverlapping (word_sub stk_p (word k), k) (word_sub stackpointer (word 5648), 0) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word k), k)] ,,
         MAYCHANGE [events]) s s' ==> !st0:A. vm_mem st0 s ==> vm_mem st0 s') /\
     (!s s'. ws_frame s s' ==>
               read (memory :> bytes (word pc, 2395)) s' = read (memory :> bytes (word pc, 2395)) s /\
               read (memory :> bytes (word_sub stackpointer (word 5648), 5656)) s' =
               read (memory :> bytes (word_sub stackpointer (word 5648), 5656)) s /\
               read (memory :> bytes (g, 96)) s' = read (memory :> bytes (g, 96)) s /\
               (q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s ==>
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s') /\
               (q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s ==>
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s') /\
               (q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s ==>
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s')) /\
     40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\ 40 * nslots <= 2 EXP 64 /\ 4 * val nsl <= 2 EXP 64 /\
     nonoverlapping (word pc, 2395) (word_sub stackpointer (word 5648), 5656) /\
     nonoverlapping (qvm, 96) (word_sub stackpointer (word 5648), 5656) /\
     nonoverlapping (g, 96) (word_sub stackpointer (word 5648), 5656) /\
     nonoverlapping (vm, 192) (word_sub stackpointer (word 5648), 5656) /\
     nonoverlapping (nodes, 40 * nnodes) (word_sub stackpointer (word 5648), 5656) /\
     nonoverlapping (argv, 4 * nargv) (word_sub stackpointer (word 5648), 5656) /\
     nonoverlapping (slots, 40 * nslots) (word_sub stackpointer (word 5648), 5656) /\
     (~(slot_opened = word 0) ==> nonoverlapping (slot_opened, 4 * val nsl) (word_sub stackpointer (word 5648), 5656))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x01d4) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = qvm /\
                read RDX s = g /\ read ECX s = slot_idx /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = r14_0 /\
                read (memory :> bytes32 (word_add g (word 8))) s = g_pat /\
                read (memory :> bytes32 (word_add g (word 72))) s = g_pat_wild /\
                read (memory :> bytes32 (word_add g (word 76))) s = g_wild_sym /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                vm_mem st s)
           (\s. let res = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                            sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym
                            st slot_idx in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = r14_0 /\
                vm_mem (SND res) s)
           (q_classify_write_frame stackpointer ws_frame)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[q_classify_spec; q_classify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let CL_VM_PRESERVE_TAC =
    FIRST_ASSUM (fun h ->
      if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
        MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5648`] h) THEN
        EXISTS_TAC `s0:x86state` THEN REPEAT CONJ_TAC THENL [
          ARITH_TAC;
          NONOVERLAPPING_TAC;
          ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `5648`;
          FIRST_X_ASSUM (fun vh ->
            if is_comb (concl vh) && is_comb (rator (concl vh)) &&
               rator (rator (concl vh)) = `vm_mem:A->x86state->bool` && rand (concl vh) = `s0:x86state`
            then MP_TAC vh THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
            else fail())
        ]
      else fail()) in
  let CL_EPILOGUE_DISCHARGE_TAC =
    W (fun (_, w) ->
      let pre = lhand (rator w) in
      let rv = find_term (fun t -> is_eq t && is_comb (lhs t) && rator (lhs t) = `read RAX`) pre in
      let th = SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; rhs rv;
                      `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`]
                     TCALC_X86_Q_CLASSIFY_EPILOGUE in
      MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_Q_CLASSIFY THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      FIRST_ASSUM (fun h ->
        if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
          MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5648`] h) THEN
          EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
          REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
        else fail())
    ] in
  ASM_CASES_TAC `sl_schema (slot_idx:int32) = word 0` THENL [
    (* Concrete slot: reach pc + 0x023c with dr = (drc, st1) *)
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `lbl:int32 = (sl_label:int32->int32) (slot_idx:int32)` THEN
    ABBREV_TAC `dr = if g_wild_sym:int32 = word 0xffffffff then (same_f:A->int32->int32->int64#A) st g_pat lbl
                     else q_pat_match_spec 64 deref_f same_f kind_fn nargs_fn args_fn val_fn argv_fn g_wild_sym st g_pat lbl` THEN
    ABBREV_TUPLE_TAC "dr" ["drc"; "st1"] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x023c`
     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RAX s = drc /\
          read RBP s = qvm /\ read R12 s = g /\ read R14 s = word_zx lbl /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes32 (word_add g (word 72))) s = g_pat_wild /\
          q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
          (vm_mem:A->x86state->bool) (st1:A) s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `g_wild_sym:int32 = word 0xffffffff` THENL [
        (* Exact same via trampoline *)
        ENSURES_SEQUENCE_TAC `pc:num`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 48) /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x023c) /\
              read R11 s = fn_same /\ read RDI s = cb_ctx /\ read ESI s = g_pat /\ read EDX s = lbl /\
              read RBP s = qvm /\ read R12 s = g /\ read R14 s = word_zx lbl /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes32 (word_add g (word 72))) s = g_pat_wild /\
              q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
              let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC dth THEN
              STRIP_ASSUME_TAC (MP (SPEC `slot_idx:int32` (CONJUNCT2 dth)) (ASSUME `val (slot_idx:int32) < nslots`))
            else fail()) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--13) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (14--16) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (17--19) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (20--24) THEN
          ENSURES_FINAL_STATE_TAC THEN EXPAND_TAC "lbl" THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          TRY_CONJS_TAC [
            PRESERVE_QUERIES_BYTES_TAC;
            EXPAND_TAC "pc_cl" THEN WORD_PC_TAC;
            EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 104 = pc + 572`];
            PRESERVE_REG32_TAC ESI;
            PRESERVE_REG32_TAC EDX;
            ALL_TAC
          ] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_STACK_FRAME_TAC `5648` THEN STACK_FRAME_TAC `5648` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[q_vm_ro_mem; LET_DEF; LET_END_DEF] THEN
               REPEAT STRIP_TAC THEN RULE_ASSUM_STACK_FRAME_TAC `5648` THEN STACK_FRAME_TAC `5648` THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5648`;
          (* Trampoline -> fn_same *)
          MP_TAC (SPECL [`pc:num`; `fn_same:int64`; `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x023c):int64`]
                        Q_TRAMPOLINE_DISPATCH) THEN
          DISCH_THEN (fun dth ->
            FIRST_ASSUM (fun cth ->
              if can (find_term (fun t -> is_const t && fst (dest_const t) = "q_same_contract")) (concl cth) then
                let sc_th = SPECL [`st:A`; `g_pat:int32`; `lbl:int32`;
                                   `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x023c):int64`]
                                  (REWRITE_RULE[q_same_contract] cth) in
                MP_TAC (ISPECL
                  [`\s. read RDI s = cb_ctx /\ read ESI s = g_pat /\ read EDX s = lbl /\ vm_mem (st:A) s`;
                   `\s. read RIP s = word (pc + 0x023c) /\
                        read RSP s = word_sub (stackpointer:int64) (word 40) /\
                        read RAX s = FST ((same_f:A->int32->int32->int64#A) (st:A) (g_pat:int32) (lbl:int32)) /\
                        (vm_mem:A->x86state->bool) (SND ((same_f:A->int32->int32->int64#A) (st:A) (g_pat:int32) (lbl:int32))) s`;
                   `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                     MAYCHANGE SOME_FLAGS ,,
                     MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 48)) (word 384), 384)] ,,
                     ws_frame ,,
                     MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                ANTS_TAC THENL [
                  REPEAT CONJ_TAC THENL [
                    NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN NONOVERLAPPING_TAC;
                    NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN NONOVERLAPPING_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                    TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                    FIRST_ASSUM (fun h ->
                      if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                        MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5648`] h) THEN
                        EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                        REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; STACK_MAYCHANGE_TAC `5648`]
                      else fail());
                    BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN
                    ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE sc_th))
                  ];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                ]
              else fail())) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_Q_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
            NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["drc"; "st1"; "dr"] THEN ASM_REWRITE_TAC[] THEN
            Q_PM_TRAMPOLINE_PRES_TAC
          ]
        ];
        (* Wildcard pattern match: call .Lq_pat_match(depth = 64) *)
        ENSURES_SEQUENCE_TAC `pc + 0x0225`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 40) /\
              read RAX s = drc /\
              read RBP s = qvm /\ read R12 s = g /\ read R14 s = word_zx lbl /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes32 (word_add g (word 72))) s = g_pat_wild /\
              q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
              (vm_mem:A->x86state->bool) (st1:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x002b`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 48) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0225) /\
                read RDI s = vm /\ read RSI s = qvm /\
                read EDX s = g_pat /\ read ECX s = lbl /\
                read R8D s = g_wild_sym /\ read R9D s = word 64 /\
                read RBX s = vm /\ read RBP s = qvm /\
                read R12 s = g /\ read R13 s = word_zx slot_idx /\ read R14 s = word_zx lbl /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 (word_add g (word 72))) s = g_pat_wild /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                (vm_mem:A->x86state->bool) (st:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                STRIP_ASSUME_TAC dth THEN
                STRIP_ASSUME_TAC (MP (SPEC `slot_idx:int32` (CONJUNCT2 dth)) (ASSUME `val (slot_idx:int32) < nslots`))
              else fail()) THEN
            ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--13) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (14--16) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (17--19) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (20--25) THEN
            ENSURES_FINAL_STATE_TAC THEN EXPAND_TAC "lbl" THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            TRY_CONJS_TAC [
              PRESERVE_QUERIES_BYTES_TAC;
              EXPAND_TAC "pc_cl" THEN WORD_PC_TAC;
              EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 81 = pc + 549`];
              PRESERVE_REG32_TAC EDX;
              PRESERVE_REG32_TAC ECX;
              PRESERVE_REG32_TAC R8D;
              PRESERVE_REG32_TAC R9D;
              ALL_TAC
            ] THEN
            REPEAT CONJ_TAC THEN
            TRY (RULE_ASSUM_STACK_FRAME_TAC `5648` THEN STACK_FRAME_TAC `5648` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (Q_RO_PRES_STACK_TAC `5648` THEN NO_TAC) THEN
            TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `5648`;
            (* Call TCALC_X86_Q_PAT_MATCH_CORRECT at d = 64 *)
            MP_TAC (GEN `r15_any:int64` (SPECL
              [`64`; `pc:num`; `vm:int64`; `qvm:int64`; `nodes:int64`; `argv:int64`;
               `nnodes:num`; `nargv:num`;
               `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
               `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
               `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
               `val_fn:int32->int64`; `argv_fn:int32->int32`;
               `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`;
               `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
               `st:A`; `g_pat:int32`; `lbl:int32`; `g_wild_sym:int32`; `word 64:int32`;
               `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x0225):int64`;
               `vm:int64`; `qvm:int64`; `g:int64`; `word_zx (slot_idx:int32):int64`;
               `word_zx (lbl:int32):int64`; `r15_any:int64`]
              TCALC_X86_Q_PAT_MATCH_CORRECT)) THEN
            DISCH_THEN (fun gth ->
              MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
              EXISTS_TAC `\s. ?r15_any:int64.
                bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x002b) /\
                read RSP s = word_sub stackpointer (word 48) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x0225) /\
                read RDI s = vm /\ read RSI s = qvm /\
                read EDX s = g_pat /\ read ECX s = lbl /\
                read R8D s = g_wild_sym /\ read R9D s = word 64 /\
                read RBX s = vm /\ read RBP s = qvm /\
                read R12 s = g /\ read R13 s = word_zx (slot_idx:int32) /\ read R14 s = word_zx lbl /\
                read R15 s = r15_any /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 (word_add g (word 72))) s = g_pat_wild /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                (vm_mem:A->x86state->bool) (st:A) s` THEN
              CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                EXISTS_TAC `read R15 s` THEN ASM_REWRITE_TAC[];
                ENSURES_EXISTS_LEFT_TAC THEN X_GEN_TAC `r15_any:int64` THEN
                MP_TAC (SPEC `r15_any:int64` gth)
              ]) THEN
            ANTS_TAC THENL [
              REPEAT CONJ_TAC THEN
              TRY (REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
              TRY (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
              TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ARITH_RULE `80 * 64 + 480 = 5600`; ARITH_RULE `80 * 64 + 488 = 5608`] THEN
                   STACK_FRAME_TAC `5648` THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
              TRY (DISCH_TAC THEN
                   FIRST_ASSUM (fun h ->
                     if is_imp (concl h) && lhand (concl h) = `~(slot_opened:int64 = word 0)` then
                       STRIP_ASSUME_TAC (MP h (ASSUME `~(slot_opened:int64 = word 0)`))
                     else fail()) THEN
                   NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[ARITH_RULE `80 * 64 + 480 = 5600`; ARITH_RULE `80 * 64 + 488 = 5608`] THEN
                   STACK_FRAME_TAC `5648` THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
              (fun (asl_v, w_v as gl_v) ->
                 if is_forall w_v && type_of (fst (dest_forall w_v)) = `:int64` then
                   (MAP_EVERY X_GEN_TAC [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] THEN
                    STRIP_TAC THEN X_GEN_TAC `st0:A` THEN DISCH_TAC THEN
                    RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
                    FIRST_X_ASSUM (fun h ->
                      if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                        MP_TAC (SPECL [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] h)
                      else fail()) THEN
                    ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
                    ANTS_TAC THENL [SAFE_ARITH_TAC; DISCH_THEN (MP_TAC o SPEC `st0:A`) THEN ASM_REWRITE_TAC[]]) gl_v
                 else ALL_TAC gl_v) THEN
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN DISCH_TAC THEN
              FIRST_ASSUM (fun h ->
                if is_ws_pres_term `ws_frame:x86state->x86state->bool` (concl h) then
                  STRIP_ASSUME_TAC
                    (MP (SPECL [`s0:x86state`; `s1:x86state`] h)
                        (ASSUME `(ws_frame:x86state->x86state->bool) s0 s1`))
                else fail()) THEN
              ASM_REWRITE_TAC[ARITH_RULE `80 * 64 + 480 = 5600`; ARITH_RULE `80 * 64 + 488 = 5608`] THEN
              NORM_STACK_ASSUMS_TAC THEN
              MATCH_MP_TAC READ_BYTES_EQ_PREFIX THEN
              EXISTS_TAC `5656` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[q_pm_frame; SOME_FLAGS; ARITH_RULE `80 * 64 + 480 = 5600`] THEN
                NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN
                SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                REWRITE_TAC[q_pm_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; ARITH_RULE `80 * 64 + 480 = 5600`] THEN
                STRIP_TAC THEN NORM_STACK_ASSUMS_TAC THEN
                MAP_EVERY UNABBREV_TAC ["drc"; "st1"; "dr"] THEN ASM_REWRITE_TAC[] THEN
                Q_PM_TRAMPOLINE_PRES_TAC
              ]
            ]
          ];
          (* jmp .Lq_cls_after_def *)
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
          ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_cl + 0x051)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 81 = pc + 549`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [1] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_cl" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
          TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5648`
        ]
      ];
      (* At pc + 0x023c: branch on drc < 0, drc != 0, or call fn_possible *)
      ASM_CASES_TAC `ival (drc:int64) < &0` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x02c9`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 40) /\
              read RAX s = drc /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (vm_mem:A->x86state->bool) (st1:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
          ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_cl + 0x068)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 104 = pc + 572`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_cl" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
          TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5648`;
          CL_EPILOGUE_DISCHARGE_TAC
        ];
        ASM_CASES_TAC `drc:int64 = word 0` THENL [
          (* drc == 0: call fn_possible(cb_ctx, g_pat_wild, lbl) *)
          ASM_REWRITE_TAC[] THEN
          ABBREV_TAC `pr = (poss_f:A->int32->int32->int64#A) (st1:A) g_pat_wild lbl` THEN
          ABBREV_TUPLE_TAC "pr" ["prc"; "st2"] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x025c`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RAX s = prc /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (vm_mem:A->x86state->bool) (st2:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc:num`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 48) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x025c) /\
                  read R11 s = fn_poss /\ read RDI s = cb_ctx /\ read ESI s = g_pat_wild /\ read EDX s = lbl /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_cl + 0x068)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 104 = pc + 572`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [3] THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (4--8) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              TRY_CONJS_TAC [
                PRESERVE_QUERIES_BYTES_TAC;
                EXPAND_TAC "pc_cl" THEN WORD_PC_TAC;
                EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 136 = pc + 604`];
                PRESERVE_REG32_TAC ESI;
                PRESERVE_REG32_TAC EDX;
                ALL_TAC
              ] THEN
              REPEAT CONJ_TAC THEN
              TRY (RULE_ASSUM_STACK_FRAME_TAC `5648` THEN STACK_FRAME_TAC `5648` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `5648`;
              (* Trampoline -> fn_possible *)
              MP_TAC (SPECL [`pc:num`; `fn_poss:int64`; `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x025c):int64`]
                            Q_TRAMPOLINE_DISPATCH) THEN
              DISCH_THEN (fun dth ->
                FIRST_ASSUM (fun cth ->
                  if can (find_term (fun t -> is_const t && fst (dest_const t) = "q_possible_contract")) (concl cth) then
                    let pc_th = SPECL [`st1:A`; `g_pat_wild:int32`; `lbl:int32`;
                                       `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x025c):int64`]
                                      (REWRITE_RULE[q_possible_contract] cth) in
                    MP_TAC (ISPECL
                      [`\s. read RDI s = cb_ctx /\ read ESI s = g_pat_wild /\ read EDX s = lbl /\ vm_mem (st1:A) s`;
                       `\s. read RIP s = word (pc + 0x025c) /\
                            read RSP s = word_sub (stackpointer:int64) (word 40) /\
                            read RAX s = FST ((poss_f:A->int32->int32->int64#A) (st1:A) (g_pat_wild:int32) (lbl:int32)) /\
                            (vm_mem:A->x86state->bool) (SND ((poss_f:A->int32->int32->int64#A) (st1:A) (g_pat_wild:int32) (lbl:int32))) s`;
                       `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                         MAYCHANGE SOME_FLAGS ,,
                         MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 48)) (word 384), 384)] ,,
                         ws_frame ,,
                         MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                    ANTS_TAC THENL [
                      REPEAT CONJ_TAC THENL [
                        NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN NONOVERLAPPING_TAC;
                        NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN NONOVERLAPPING_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                        TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                        FIRST_ASSUM (fun h ->
                          if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                            MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5648`] h) THEN
                            EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                            REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; STACK_MAYCHANGE_TAC `5648`]
                          else fail());
                        BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN
                        ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE pc_th))
                      ];
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                    ]
                  else fail())) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_Q_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN
                REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["prc"; "st2"; "pr"] THEN ASM_REWRITE_TAC[] THEN
                Q_PM_TRAMPOLINE_PRES_TAC
              ]
            ];
            (* Dispatch on prc < 0, prc != 0, prc == 0 *)
            let FINISH_PRC_TAC cond_tm rv_tm steps_tac =
              ENSURES_SEQUENCE_TAC `pc + 0x02c9`
               (mk_abs (`s:x86state`, list_mk_conj [
                 `bytes_loaded s (word pc) tcalc_x86_queries_mc`;
                 `read RSP s = word_sub stackpointer (word 40)`;
                 mk_eq (`read RAX s`, rv_tm);
                 `read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0`;
                 `read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0`;
                 `read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0`;
                 `read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0`;
                 `read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0`;
                 `read (memory :> bytes64 stackpointer) s = returnaddress`;
                 `(vm_mem:A->x86state->bool) (st2:A) s`])) THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
                ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_cl + 0x088)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 136 = pc + 604`]; ALL_TAC] THEN
                steps_tac THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_cl" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `5648`;
                CL_EPILOGUE_DISCHARGE_TAC
              ] in
            ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
              ASM_REWRITE_TAC[FST; SND] THEN
              FINISH_PRC_TAC `T` `prc:int64`
                (X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--2) THEN
                 RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0]);
              ASM_CASES_TAC `prc:int64 = word 0` THENL [
                ASM_REWRITE_TAC[FST; SND] THEN
                FINISH_PRC_TAC `T` `word 0:int64`
                  (X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--2) THEN
                   RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [3] THEN
                   RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (4--5));
                ASM_REWRITE_TAC[FST; SND] THEN
                FINISH_PRC_TAC `T` `word 2:int64`
                  (X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--2) THEN
                   RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [3] THEN
                   RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (4--5))
              ]
            ]
          ];
          (* drc > 0: CLS_DEFINITE (1) *)
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x02c9`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RAX s = word 1 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (vm_mem:A->x86state->bool) (st1:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
            ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cl + 0x068)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 104 = pc + 572`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [3] THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (4--5) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cl" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `5648`;
            CL_EPILOGUE_DISCHARGE_TAC
          ]
        ]
      ]
    ];
    (* Schema slot: check slot_opened[slot_idx] *)
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `slot_opened:int64 = word 0 \/ val (nsl:int64) <= val (slot_idx:int32) \/ opened_fn slot_idx = word 0` THENL [
      (* Return -7 (TC_NEEDS_HOST) *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x02c9`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 40) /\
            read RAX s = word 0xfffffffffffffff9 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        (let SCHEMA_HOST_TAC extra =
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
              let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC dth THEN
              STRIP_ASSUME_TAC (MP (SPEC `slot_idx:int32` (CONJUNCT2 dth)) (ASSUME `val (slot_idx:int32) < nslots`))
            else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `q_vm_ro_mem`)) (concl th) then
              let dth = REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC dth THEN
              TRY (FIRST_ASSUM (fun a1 ->
                if concl a1 = `~(slot_opened:int64 = word 0)` then
                  FIRST_ASSUM (fun a2 ->
                    if concl a2 = `val (slot_idx:int32) < val (nsl:int64)` then
                      let th_op = MP (SPEC `slot_idx:int32` (MP (el 7 (CONJUNCTS dth)) a1)) a2 in
                      ASSUME_TAC (REWRITE_RULE[GSYM VAL_WORD_ZX_32_64] a2) THEN
                      ASSUME_TAC th_op THEN ASSUME_TAC (REWRITE_RULE[GSYM VAL_WORD_ZX_32_64] th_op)
                    else fail())
                else fail()))
            else fail()) THEN
          TRY (FIRST_ASSUM (fun a1 ->
            if concl a1 = `~(slot_opened:int64 = word 0)` then
              FIRST_ASSUM (fun h ->
                if is_imp (concl h) && lhand (concl h) = `~(slot_opened:int64 = word 0)` &&
                   can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) (concl h) then
                  ASSUME_TAC (MP h a1)
                else fail())
            else fail())) THEN
          ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--13) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (14--16) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          extra THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_cl" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
          TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5648` in
        ASM_CASES_TAC `slot_opened:int64 = word 0` THENL [
          SCHEMA_HOST_TAC
            (X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (17--19) THEN
             RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [20]);
          ASM_CASES_TAC `val (nsl:int64) <= val (slot_idx:int32)` THENL [
            SCHEMA_HOST_TAC
              (X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (17--19) THEN
               RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (20--22) THEN
               RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
               X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [23]);
            SUBGOAL_THEN `val (slot_idx:int32) < val (nsl:int64) /\ opened_fn slot_idx = word 0` STRIP_ASSUME_TAC THENL
            [LIGHT_MESON_TAC[ARITH_RULE `~(b <= a) <=> a < b`]; ALL_TAC] THEN
            SCHEMA_HOST_TAC
              (X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (17--19) THEN
               RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (20--22) THEN
               RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP64_CF_EQ; VAL_WORD_ZX_32_64;
                               ARITH_RULE `~(b <= a) <=> a < b`] THEN
               RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32]) THEN
               SUBGOAL_THEN `read (memory :> bytes32 (word_add (slot_opened:int64) (word (4 * val (word_zx (slot_idx:int32):int64))))) s22 = (opened_fn:int32->int32) slot_idx` ASSUME_TAC THENL
               [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
               X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (23--25) THEN
               RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32]) THEN
               RESOLVE_RIP_TAC[WORD_AND_IDEM32; VAL_WORD_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [26])
          ]
        ]);
        CL_EPILOGUE_DISCHARGE_TAC
      ];
      (* Opened schema slot: call fn_possible(cb_ctx, g_pat_wild, opened_fn slot_idx) *)
      SUBGOAL_THEN `~(slot_opened:int64 = word 0) /\ val (slot_idx:int32) < val (nsl:int64) /\ ~((opened_fn:int32->int32) (slot_idx:int32) = word 0)`
        STRIP_ASSUME_TAC THENL [LIGHT_MESON_TAC[ARITH_RULE `~(b <= a) <=> a < b`]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `op_t:int32 = (opened_fn:int32->int32) (slot_idx:int32)` THEN
      ABBREV_TAC `pr = (poss_f:A->int32->int32->int64#A) (st:A) g_pat_wild op_t` THEN
      ABBREV_TUPLE_TAC "pr" ["prc"; "st1"] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x02a9`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 40) /\
            read RAX s = prc /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st1:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc:num`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 48) /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x02a9) /\
              read R11 s = fn_poss /\ read RDI s = cb_ctx /\ read ESI s = g_pat_wild /\ read EDX s = op_t /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
              let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC dth THEN
              STRIP_ASSUME_TAC (MP (SPEC `slot_idx:int32` (CONJUNCT2 dth)) (ASSUME `val (slot_idx:int32) < nslots`))
            else fail()) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `q_vm_ro_mem`)) (concl th) then
              let dth = REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC dth THEN
              FIRST_ASSUM (fun a1 ->
                if concl a1 = `~(slot_opened:int64 = word 0)` then
                  FIRST_ASSUM (fun a2 ->
                    if concl a2 = `val (slot_idx:int32) < val (nsl:int64)` then
                      let th_op = MP (SPEC `slot_idx:int32` (MP (el 7 (CONJUNCTS dth)) a1)) a2 in
                      ASSUME_TAC (REWRITE_RULE[GSYM VAL_WORD_ZX_32_64] a2) THEN
                      ASSUME_TAC th_op THEN ASSUME_TAC (REWRITE_RULE[GSYM VAL_WORD_ZX_32_64] th_op)
                    else fail())
                else fail())
            else fail()) THEN
          FIRST_ASSUM (fun a1 ->
            if concl a1 = `~(slot_opened:int64 = word 0)` then
              FIRST_ASSUM (fun h ->
                if is_imp (concl h) && lhand (concl h) = `~(slot_opened:int64 = word 0)` &&
                   can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) (concl h) then
                  ASSUME_TAC (MP h a1)
                else fail())
            else fail()) THEN
          ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--13) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (14--16) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (17--19) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (20--22) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP64_CF_EQ; VAL_WORD_ZX_32_64;
                          ARITH_RULE `~(b <= a) <=> a < b`] THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32]) THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add (slot_opened:int64) (word (4 * val (word_zx (slot_idx:int32):int64))))) s22 = (opened_fn:int32->int32) slot_idx` ASSUME_TAC THENL
          [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (23--25) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_ZX32]) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM32; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (26--29) THEN
          ENSURES_FINAL_STATE_TAC THEN EXPAND_TAC "op_t" THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          TRY_CONJS_TAC [
            PRESERVE_QUERIES_BYTES_TAC;
            EXPAND_TAC "pc_cl" THEN WORD_PC_TAC;
            EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 213 = pc + 681`];
            PRESERVE_REG32_TAC ESI;
            PRESERVE_REG32_TAC EDX;
            ALL_TAC
          ] THEN
          REPEAT CONJ_TAC THEN
          TRY (RULE_ASSUM_STACK_FRAME_TAC `5648` THEN STACK_FRAME_TAC `5648` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5648`;
          (* Trampoline -> fn_possible *)
          MP_TAC (SPECL [`pc:num`; `fn_poss:int64`; `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x02a9):int64`]
                        Q_TRAMPOLINE_DISPATCH) THEN
          DISCH_THEN (fun dth ->
            FIRST_ASSUM (fun cth ->
              if can (find_term (fun t -> is_const t && fst (dest_const t) = "q_possible_contract")) (concl cth) then
                let pc_th = SPECL [`st:A`; `g_pat_wild:int32`; `op_t:int32`;
                                   `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x02a9):int64`]
                                  (REWRITE_RULE[q_possible_contract] cth) in
                MP_TAC (ISPECL
                  [`\s. read RDI s = cb_ctx /\ read ESI s = g_pat_wild /\ read EDX s = op_t /\ vm_mem (st:A) s`;
                   `\s. read RIP s = word (pc + 0x02a9) /\
                        read RSP s = word_sub (stackpointer:int64) (word 40) /\
                        read RAX s = FST ((poss_f:A->int32->int32->int64#A) (st:A) (g_pat_wild:int32) (op_t:int32)) /\
                        (vm_mem:A->x86state->bool) (SND ((poss_f:A->int32->int32->int64#A) (st:A) (g_pat_wild:int32) (op_t:int32))) s`;
                   `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                     MAYCHANGE SOME_FLAGS ,,
                     MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 48)) (word 384), 384)] ,,
                     ws_frame ,,
                     MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                ANTS_TAC THENL [
                  REPEAT CONJ_TAC THENL [
                    NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN NONOVERLAPPING_TAC;
                    NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN NONOVERLAPPING_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                    TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                    FIRST_ASSUM (fun h ->
                      if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                        MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5648`] h) THEN
                        EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                        REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; STACK_MAYCHANGE_TAC `5648`]
                      else fail());
                    BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN
                    ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE pc_th))
                  ];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                ]
              else fail())) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_Q_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
            NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5648` THEN
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["prc"; "st1"; "pr"] THEN ASM_REWRITE_TAC[] THEN
            Q_PM_TRAMPOLINE_PRES_TAC
          ]
        ];
        (* Dispatch on prc < 0, prc == 0, prc != 0 *)
        let FINISH_SCH_TAC rv_tm steps_tac =
          ENSURES_SEQUENCE_TAC `pc + 0x02c9`
           (mk_abs (`s:x86state`, list_mk_conj [
             `bytes_loaded s (word pc) tcalc_x86_queries_mc`;
             `read RSP s = word_sub stackpointer (word 40)`;
             mk_eq (`read RAX s`, rv_tm);
             `read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0`;
             `read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0`;
             `read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0`;
             `read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0`;
             `read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0`;
             `read (memory :> bytes64 stackpointer) s = returnaddress`;
             `(vm_mem:A->x86state->bool) (st1:A) s`])) THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_CLASSIFY) THEN
            ABBREV_TAC `pc_cl = pc + 0x01d4` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_cl + 0x0d5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_cl" THEN REWRITE_TAC[ARITH_RULE `(pc + 468) + 213 = pc + 681`]; ALL_TAC] THEN
            steps_tac THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_cl" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (CL_VM_PRESERVE_TAC THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `5648`;
            CL_EPILOGUE_DISCHARGE_TAC
          ] in
        ASM_CASES_TAC `ival (prc:int64) < &0` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN
          FINISH_SCH_TAC `prc:int64`
            (X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--2) THEN
             RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0]);
          ASM_CASES_TAC `prc:int64 = word 0` THENL [
            ASM_REWRITE_TAC[FST; SND] THEN
            FINISH_SCH_TAC `word 0:int64`
              (X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--2) THEN
               RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [3] THEN
               RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (4--5));
            ASM_REWRITE_TAC[FST; SND] THEN
            FINISH_SCH_TAC `word 3:int64`
              (X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (1--2) THEN
               RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC [3] THEN
               RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_Q_CLASSIFY_EXEC (4--5))
          ]
        ]
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_Q_PAT_MATCH_CORRECT (425B) + TCALC_X86_Q_CLASSIFY_CORRECT (254B)\n%!";;
