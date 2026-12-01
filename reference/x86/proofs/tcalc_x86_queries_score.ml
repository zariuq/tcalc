(* ========================================================================= *)
(* HOL Light machine-code verification of .Lq_score and                      *)
(* tcalc_x86_decide_query_guard in build/tcalc_x86_queries.o                 *)
(*   - Slice 5:  .Lq_score                   [0x02d2 .. 0x0349) (119 bytes)  *)
(*   - Slice 10: tcalc_x86_decide_query_guard [0x0936 .. 0x095b) (37 bytes)  *)
(* ========================================================================= *)

(* Abstract callback contracts for zero-relocation trampoline calls from
   build/tcalc_x86_queries.o into frozen core or HO helpers. *)

let q_deref_contract = new_definition
 `q_deref_contract (fn_deref:int64) (cb_ctx:int64) (deref_f:A->int32->int64#A)
                   (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st (t:int32) stackpointer retaddr.
      ensures x86
        (\s. read RIP s = fn_deref /\
             read RSP s = stackpointer /\
             read (memory :> bytes64 stackpointer) s = retaddr /\
             read RDI s = cb_ctx /\ read ESI s = t /\
             vm_mem st s)
        (\s. read RIP s = retaddr /\
             read RSP s = word_add stackpointer (word 8) /\
             read RAX s = FST (deref_f st t) /\
             vm_mem (SND (deref_f st t)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 384), 384)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let q_same_contract = new_definition
 `q_same_contract (fn_same:int64) (cb_ctx:int64) (same_f:A->int32->int32->int64#A)
                  (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st (a:int32) (b:int32) stackpointer retaddr.
      ensures x86
        (\s. read RIP s = fn_same /\
             read RSP s = stackpointer /\
             read (memory :> bytes64 stackpointer) s = retaddr /\
             read RDI s = cb_ctx /\ read ESI s = a /\ read EDX s = b /\
             vm_mem st s)
        (\s. read RIP s = retaddr /\
             read RSP s = word_add stackpointer (word 8) /\
             read RAX s = FST (same_f st a b) /\
             vm_mem (SND (same_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 384), 384)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let q_possible_contract = new_definition
 `q_possible_contract (fn_poss:int64) (cb_ctx:int64) (poss_f:A->int32->int32->int64#A)
                      (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st (a:int32) (b:int32) stackpointer retaddr.
      ensures x86
        (\s. read RIP s = fn_poss /\
             read RSP s = stackpointer /\
             read (memory :> bytes64 stackpointer) s = retaddr /\
             read RDI s = cb_ctx /\ read ESI s = a /\ read EDX s = b /\
             vm_mem st s)
        (\s. read RIP s = retaddr /\
             read RSP s = word_add stackpointer (word 8) /\
             read RAX s = FST (poss_f st a b) /\
             vm_mem (SND (poss_f st a b)) s)
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 384), 384)] ,,
         ws_frame ,,
         MAYCHANGE [events])`;;

let q_eval_arith_contract = new_definition
 `q_eval_arith_contract (fn_arith:int64) (cb_ctx:int64) (arith_f:A->int32->int64#int64#A)
                        (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool) <=>
    !st (t:int32) (out_p:int64) stackpointer retaddr.
      nonoverlapping (out_p, 8) (word_sub stackpointer (word 384), 392)
      ==> ensures x86
            (\s. read RIP s = fn_arith /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = retaddr /\
                 read RDI s = cb_ctx /\ read ESI s = t /\ read RDX s = out_p /\
                 vm_mem st s)
            (\s. let res = arith_f st t in
                 read RIP s = retaddr /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST res /\
                 (~(ival (FST res) < &0) /\ ~(FST res = word 0)
                  ==> read (memory :> bytes64 out_p) s = FST (SND res)) /\
                 vm_mem (SND (SND res)) s)
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [memory :> bytes (out_p, 8)] ,,
             MAYCHANGE [memory :> bytes (word_sub stackpointer (word 384), 384)] ,,
             ws_frame ,,
             MAYCHANGE [events])`;;

let q_dag_ro_mem = new_definition
 `q_dag_ro_mem (vm:int64) (nodes:int64) (argv:int64) (nnodes:num) (nargv:num)
               (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
               (val_fn:int32->int64) (argv_fn:int32->int32) s <=>
    read (memory :> bytes64 vm) s = nodes /\
    read (memory :> bytes64 (word_add vm (word 8))) s = argv /\
    (!u:int32. val u < nnodes
       ==> let np = word_add nodes (word (40 * val u)) in
           read (memory :> bytes8 np) s = kind_fn u /\
           read (memory :> bytes32 (word_add np (word 4))) s = nargs_fn u /\
           read (memory :> bytes32 (word_add np (word 8))) s = args_fn u /\
           read (memory :> bytes64 (word_add np (word 24))) s = val_fn u /\
           read (memory :> bytes32 (word_add np (word 24))) s = word_subword (val_fn u) (0, 32)) /\
    (!j:int32. val j < nargv
       ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j)`;;

let q_vm_ro_mem = new_definition
 `q_vm_ro_mem (qvm:int64) (fn_deref:int64) (fn_same:int64) (fn_poss:int64)
              (fn_arith:int64) (cb_ctx:int64) (slot_opened:int64) (nsl:int64)
              (opened_fn:int32->int32) s <=>
    read (memory :> bytes64 qvm) s = fn_deref /\
    read (memory :> bytes64 (word_add qvm (word 8))) s = fn_same /\
    read (memory :> bytes64 (word_add qvm (word 16))) s = fn_poss /\
    read (memory :> bytes64 (word_add qvm (word 24))) s = fn_arith /\
    read (memory :> bytes64 (word_add qvm (word 32))) s = cb_ctx /\
    read (memory :> bytes64 (word_add qvm (word 40))) s = slot_opened /\
    read (memory :> bytes64 (word_add qvm (word 48))) s = nsl /\
    (~(slot_opened = word 0)
       ==> !i:int32. val i < val nsl
             ==> read (memory :> bytes32 (word_add slot_opened (word (4 * val i)))) s = opened_fn i)`;;

let () = q_ro_mem_defs := q_dag_ro_mem :: q_vm_ro_mem :: !q_ro_mem_defs;;

(* ========================================================================= *)
(* Slice 5: .Lq_score [0x02d2 .. 0x0349) (119 bytes)                         *)
(* ========================================================================= *)

let tcalc_x86_q_score_mc =
  assert_elf_slice "tcalc_x86_q_score_mc" tcalc_x86_core_object 0x02d2
[
  0x53;                                      (* 2d2 (+0x000): push   %rbx *)
  0x55;                                      (* 2d3 (+0x001): push   %rbp *)
  0x41; 0x54;                                (* 2d4 (+0x002): push   %r12 *)
  0x41; 0x55;                                (* 2d6 (+0x004): push   %r13 *)
  0x41; 0x56;                                (* 2d8 (+0x006): push   %r14 *)
  0x48; 0x89; 0xfb;                          (* 2da (+0x008): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                          (* 2dd (+0x00b): mov    %rsi,%rbp *)
  0x41; 0x89; 0xd4;                          (* 2e0 (+0x00e): mov    %edx,%r12d *)
  0x41; 0x89; 0xcd;                          (* 2e3 (+0x011): mov    %ecx,%r13d *)
  0x4d; 0x89; 0xc6;                          (* 2e6 (+0x014): mov    %r8,%r14 *)
  0x45; 0x85; 0xed;                          (* 2e9 (+0x017): test   %r13d,%r13d *)
  0x78; 0x3b;                                (* 2ec (+0x01a): js     329 (+0x057) *)
  0x48; 0x8b; 0x7d; 0x20;                    (* 2ee (+0x01c): mov    0x20(%rbp),%rdi *)
  0x44; 0x89; 0xe6;                          (* 2f2 (+0x020): mov    %r12d,%esi *)
  0x4c; 0x8b; 0x5d; 0x00;                    (* 2f5 (+0x023): mov    0x0(%rbp),%r11 *)
  0xe8; 0x02; 0xfd; 0xff; 0xff;              (* 2f9 (+0x027): call   0 (.Lq_trampoline) *)
  0x48; 0x85; 0xc0;                          (* 2fe (+0x02c): test   %rax,%rax *)
  0x78; 0x3d;                                (* 301 (+0x02f): js     340 (+0x06e) *)
  0x89; 0xc0;                                (* 303 (+0x031): mov    %eax,%eax *)
  0x48; 0x8d; 0x0c; 0x80;                    (* 305 (+0x033): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                    (* 309 (+0x037): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                          (* 30d (+0x03b): add    (%rbx),%rcx *)
  0x80; 0x39; 0x00;                          (* 310 (+0x03e): cmpb   $0x0,(%rcx) *)
  0x75; 0x29;                                (* 313 (+0x041): jne    33e (+0x06c) *)
  0x44; 0x3b; 0x69; 0x04;                    (* 315 (+0x043): cmp    0x4(%rcx),%r13d *)
  0x73; 0x23;                                (* 319 (+0x047): jae    33e (+0x06c) *)
  0x8b; 0x41; 0x08;                          (* 31b (+0x049): mov    0x8(%rcx),%eax *)
  0x44; 0x01; 0xe8;                          (* 31e (+0x04c): add    %r13d,%eax *)
  0x48; 0x8b; 0x53; 0x08;                    (* 321 (+0x04f): mov    0x8(%rbx),%rdx *)
  0x44; 0x8b; 0x24; 0x82;                    (* 325 (+0x053): mov    (%rdx,%rax,4),%r12d *)
  0x48; 0x8b; 0x7d; 0x20;                    (* 329 (+0x057): mov    0x20(%rbp),%rdi *)
  0x44; 0x89; 0xe6;                          (* 32d (+0x05b): mov    %r12d,%esi *)
  0x4c; 0x89; 0xf2;                          (* 330 (+0x05e): mov    %r14,%rdx *)
  0x4c; 0x8b; 0x5d; 0x18;                    (* 333 (+0x061): mov    0x18(%rbp),%r11 *)
  0xe8; 0xc4; 0xfc; 0xff; 0xff;              (* 337 (+0x065): call   0 (.Lq_trampoline) *)
  0xeb; 0x02;                                (* 33c (+0x06a): jmp    340 (+0x06e) *)
  0x31; 0xc0;                                (* 33e (+0x06c): xor    %eax,%eax *)
  0x41; 0x5e;                                (* 340 (+0x06e): pop    %r14 *)
  0x41; 0x5d;                                (* 342 (+0x070): pop    %r13 *)
  0x41; 0x5c;                                (* 344 (+0x072): pop    %r12 *)
  0x5d;                                      (* 346 (+0x074): pop    %rbp *)
  0x5b;                                      (* 347 (+0x075): pop    %rbx *)
  0xc3                                       (* 348 (+0x076): ret *)
];;

let TCALC_X86_Q_SCORE_EXEC = X86_MK_EXEC_RULE tcalc_x86_q_score_mc;;
let BYTES_LOADED_Q_SCORE = prove_queries_slice_loaded 0x02d2 tcalc_x86_q_score_mc;;

let q_score_spec = new_definition
 `q_score_spec (deref_f:A->int32->int64#A) (arith_f:A->int32->int64#int64#A)
               (kind_fn:int32->byte) (nargs_fn:int32->int32)
               (args_fn:int32->int32) (argv_fn:int32->int32)
               (st:A) (label:int32) (score_arg:int32) =
    if ival score_arg < &0 then
      arith_f st label
    else
      let dr = deref_f st label in
      let drc = FST dr in
      let st1 = SND dr in
      if ival drc < &0 then (drc, word 0:int64, st1)
      else
        let d = word_subword drc (0, 32):int32 in
        if kind_fn d = word 0 /\ val score_arg < val (nargs_fn d) then
          arith_f st1 (argv_fn (word_add (args_fn d) score_arg))
        else (word 0:int64, word 0:int64, st1)`;;

let Q_BIT31_EQ_IVAL_LT_0 = prove
 (`!x:int32. bit 31 x <=> ival x < &0`,
  REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_32; ARITH_RULE `32 - 1 = 31`]);;

let Q_BIT63_EQ_IVAL_LT_0 = prove
 (`!x:int64. bit 63 x <=> ival x < &0`,
  REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]);;

let Q_NODE40_ADDR = prove
 (`!(nodes:int64) (u:int32).
     word_add (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3) nodes =
     word_add nodes (word (40 * val u)) /\
     word_add nodes (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3) =
     word_add nodes (word (40 * val u)) /\
     word_add (word_shl (word_add (word_zx u:int64) (word_mul (word 4) (word_zx u:int64))) 3) nodes =
     word_add nodes (word (40 * val u)) /\
     word_add nodes (word_shl (word_add (word_zx u:int64) (word_mul (word 4) (word_zx u:int64))) 3) =
     word_add nodes (word (40 * val u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_40_MUL] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;

let TCALC_X86_Q_SCORE_EPILOGUE = prove
 (`!pc stackpointer returnaddress rv rbx0 rbp0 r12_0 r13_0 r14_0.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x02d2)) tcalc_x86_q_score_mc /\
            read RIP s = word (pc + 0x0340) /\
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
  ABBREV_TAC `pc_sc = pc + 0x02d2` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_sc + 0x06e)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sc" THEN REWRITE_TAC[ARITH_RULE `(pc + 722) + 110 = pc + 832`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [WORD_PC_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]);;

let q_score_write_frame = new_definition
 `q_score_write_frame (stackpointer:int64) (out_p:int64) (ws_frame:x86state->x86state->bool) =
    (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; RBX; RBP] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (out_p, 8)] ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 440), 440)] ,,
     ws_frame ,,
     MAYCHANGE [events])`;;

let TCALC_X86_Q_SCORE_EVAL_TERM = prove
 (`!pc qvm fn_arith cb_ctx term out_p (st:A)
    (arith_f:A->int32->int64#int64#A) (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0.
      q_ws_frame_ok ws_frame /\
      q_eval_arith_contract fn_arith cb_ctx arith_f vm_mem ws_frame /\
      (!s s'. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; RBX; RBP] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word 440), 440)] ,,
               MAYCHANGE [events]) s s' ==> !st0:A. vm_mem st0 s ==> vm_mem st0 s') /\
      (!s s'. ws_frame s s' ==>
                read (memory :> bytes (word pc, 2395)) s' = read (memory :> bytes (word pc, 2395)) s /\
                read (memory :> bytes (word_sub stackpointer (word 40), 48)) s' =
                read (memory :> bytes (word_sub stackpointer (word 40), 48)) s) /\
      nonoverlapping (word pc, 2395) (word_sub stackpointer (word 440), 448) /\
      nonoverlapping (word pc, 2395) (out_p, 8) /\
      nonoverlapping (out_p, 8) (word_sub stackpointer (word 440), 448) /\
      nonoverlapping (qvm, 96) (word_sub stackpointer (word 440), 448) /\
      nonoverlapping (qvm, 96) (out_p, 8)
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                 read RIP s = word (pc + 0x0329) /\
                 read RSP s = word_sub stackpointer (word 40) /\
                 read RBP s = qvm /\ read R12 s = word_zx term /\ read R14 s = out_p /\
                 read (memory :> bytes64 (word_add qvm (word 24))) s = fn_arith /\
                 read (memory :> bytes64 (word_add qvm (word 32))) s = cb_ctx /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 vm_mem st s)
            (\s. let res = arith_f st term in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST res /\
                 (~(ival (FST res) < &0) /\ ~(FST res = word 0)
                  ==> read (memory :> bytes64 out_p) s = FST (SND res)) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = r14_0 /\
                 vm_mem (SND (SND res)) s)
            (q_score_write_frame stackpointer out_p ws_frame)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[q_score_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `ar = (arith_f:A->int32->int64#int64#A) (st:A) (term:int32)` THEN
  ABBREV_TUPLE_TAC "ar" ["arc"; "aval"; "st1"] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x0340`
   `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
        read RSP s = word_sub stackpointer (word 40) /\
        read RAX s = arc /\
        (~(ival arc < &0) /\ ~(arc = word 0) ==> read (memory :> bytes64 out_p) s = aval) /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        (vm_mem:A->x86state->bool) (st1:A) s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x033c`
     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RAX s = arc /\
          (~(ival arc < &0) /\ ~(arc = word 0) ==> read (memory :> bytes64 out_p) s = aval) /\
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
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x033c) /\
            read R11 s = fn_arith /\ read RDI s = cb_ctx /\ read ESI s = term /\ read RDX s = out_p /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_SCORE) THEN
        ABBREV_TAC `pc_sc = pc + 0x02d2` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sc + 0x057)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sc" THEN REWRITE_TAC[ARITH_RULE `(pc + 722) + 87 = pc + 809`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (1--5) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        TRY_CONJS_TAC [
          PRESERVE_QUERIES_BYTES_TAC;
          EXPAND_TAC "pc_sc" THEN WORD_PC_TAC;
          EXPAND_TAC "pc_sc" THEN REWRITE_TAC[ARITH_RULE `(pc + 722) + 106 = pc + 828`];
          PRESERVE_REG32_TAC ESI;
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_STACK_FRAME_TAC `440` THEN STACK_FRAME_TAC `440` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                 MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 STACK_MAYCHANGE_TAC `440`
               else fail()) THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `440`;
        (* Trampoline -> fn_arith *)
        SUBGOAL_THEN `nonoverlapping (out_p:int64, 8) (word_sub (word_sub stackpointer (word 48)) (word 384), 392)`
          (fun nov_th ->
            MP_TAC (SPECL [`pc:num`; `fn_arith:int64`; `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x033c):int64`]
                          Q_TRAMPOLINE_DISPATCH) THEN
            DISCH_THEN (fun dth ->
              FIRST_ASSUM (fun cth ->
                if can (find_term (fun t -> is_const t && fst (dest_const t) = "q_eval_arith_contract")) (concl cth) then
                  let ac_th = MP (SPECL [`st:A`; `term:int32`; `out_p:int64`;
                                         `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x033c):int64`]
                                        (REWRITE_RULE[q_eval_arith_contract] cth)) nov_th in
                  MP_TAC (ISPECL
                    [`\s. read RDI s = cb_ctx /\ read ESI s = term /\ read RDX s = out_p /\ vm_mem (st:A) s`;
                     `\s. let res = (arith_f:A->int32->int64#int64#A) (st:A) (term:int32) in
                          read RIP s = word (pc + 0x033c) /\
                          read RSP s = word_sub (stackpointer:int64) (word 40) /\
                          read RAX s = FST res /\
                          (~(ival (FST res) < &0) /\ ~(FST res = word 0)
                           ==> read (memory :> bytes64 out_p) s = FST (SND res)) /\
                          (vm_mem:A->x86state->bool) (SND (SND res)) s`;
                     `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                       MAYCHANGE SOME_FLAGS ,,
                       MAYCHANGE [memory :> bytes (out_p, 8)] ,,
                       MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 48)) (word 384), 384)] ,,
                       ws_frame ,,
                       MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                  ANTS_TAC THENL [
                    REPEAT CONJ_TAC THENL [
                      NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `440` THEN NONOVERLAPPING_TAC;
                      NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `440` THEN NONOVERLAPPING_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                      FIRST_ASSUM (fun h ->
                        if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                          MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                          STACK_MAYCHANGE_TAC `440`
                        else fail());
                      BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                      ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS; LET_DEF; LET_END_DEF] (NORM_STACK_RULE ac_th))
                    ];
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                  ]
                else fail()))) THENL
        [NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `440` THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_Q_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
          NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `440` THEN
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN
          MAP_EVERY UNABBREV_TAC ["arc"; "aval"; "st1"; "ar"] THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
          (* Split transitive relation s0 --(trampoline)--> sm --(callee)--> s1 *)
          Q_TRAMPOLINE_PRES_TAC
        ]
      ];
      (* jmp +0x06e (pc + 0x033c -> pc + 0x0340) *)
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_SCORE) THEN
      ABBREV_TAC `pc_sc = pc + 0x02d2` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_sc + 0x06a)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sc" THEN REWRITE_TAC[ARITH_RULE `(pc + 722) + 106 = pc + 828`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC [1] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_sc" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun h ->
             if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
               MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               STACK_MAYCHANGE_TAC `440`
             else fail()) THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `440`
    ];
    (* Epilogue pc + 0x0340 -> ret *)
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `arc:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`]
                  TCALC_X86_Q_SCORE_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_Q_SCORE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      MAP_EVERY UNABBREV_TAC ["arc"; "aval"; "st1"; "ar"] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [
        DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
        FIRST_ASSUM (fun h ->
          if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
            MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
            SAFE_MONOTONE_MAYCHANGE_TAC
          else fail())
      ]
    ]
  ]);;

let TCALC_X86_Q_SCORE_CORRECT = prove
 (`!pc vm qvm nodes argv nnodes nargv
    fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn
    kind_fn nargs_fn args_fn val_fn argv_fn
    (deref_f:A->int32->int64#A) (arith_f:A->int32->int64#int64#A)
    (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool)
    (st:A) (label:int32) (score_arg:int32) (out_p:int64)
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0.
      q_deref_contract fn_deref cb_ctx deref_f vm_mem ws_frame /\
      q_ws_frame_ok ws_frame /\
      q_eval_arith_contract fn_arith cb_ctx arith_f vm_mem ws_frame /\
      (!st0:A t:int32. ~(ival (FST (deref_f st0 t)) < &0)
         ==> val (word_subword (FST (deref_f st0 t)) (0, 32):int32) < nnodes) /\
      (!u:int32. val u < nnodes /\ kind_fn u = word 0
         ==> val (args_fn u) + val (nargs_fn u) <= nargv /\
             val (args_fn u) + val (nargs_fn u) < 2 EXP 32) /\
      (!s s'. (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; RBX; RBP] ,,
               MAYCHANGE SOME_FLAGS ,,
               MAYCHANGE [memory :> bytes (word_sub stackpointer (word 440), 440)] ,,
               MAYCHANGE [events]) s s' ==> !st0:A. vm_mem st0 s ==> vm_mem st0 s') /\
      (!s s'. ws_frame s s' ==>
                read (memory :> bytes (word pc, 2395)) s' = read (memory :> bytes (word pc, 2395)) s /\
                read (memory :> bytes (word_sub stackpointer (word 40), 48)) s' =
                read (memory :> bytes (word_sub stackpointer (word 40), 48)) s /\
                (q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s ==>
                 q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s') /\
                (q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s ==>
                 q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s')) /\
      40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\ 4 * val nsl <= 2 EXP 64 /\
      nonoverlapping (word pc, 2395) (word_sub stackpointer (word 440), 448) /\
      nonoverlapping (word pc, 2395) (out_p, 8) /\
      nonoverlapping (out_p, 8) (word_sub stackpointer (word 440), 448) /\
      nonoverlapping (qvm, 96) (word_sub stackpointer (word 440), 448) /\
      nonoverlapping (qvm, 96) (out_p, 8) /\
      nonoverlapping (vm, 16) (word_sub stackpointer (word 440), 448) /\
      nonoverlapping (nodes, 40 * nnodes) (word_sub stackpointer (word 440), 448) /\
      nonoverlapping (argv, 4 * nargv) (word_sub stackpointer (word 440), 448) /\
      (~(slot_opened = word 0) ==>
         nonoverlapping (slot_opened, 4 * val nsl) (word_sub stackpointer (word 440), 448))
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                 read RIP s = word (pc + 0x02d2) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RDI s = vm /\ read RSI s = qvm /\
                 read EDX s = label /\ read ECX s = score_arg /\ read R8 s = out_p /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = r14_0 /\
                 q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                 q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                 vm_mem st s)
            (\s. let res = q_score_spec deref_f arith_f kind_fn nargs_fn args_fn argv_fn st label score_arg in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST res /\
                 (~(ival (FST res) < &0) /\ ~(FST res = word 0)
                  ==> read (memory :> bytes64 out_p) s = FST (SND res)) /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\ read R14 s = r14_0 /\
                 vm_mem (SND (SND res)) s)
            (q_score_write_frame stackpointer out_p ws_frame)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[q_score_spec; q_score_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `ival (score_arg:int32) < &0` THENL [
    (* score_arg < 0: jump directly to .Lq_sc_eval_term (pc + 0x0329) *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0329`
     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RBP s = qvm /\ read R12 s = word_zx label /\ read R14 s = out_p /\
          read (memory :> bytes64 (word_add qvm (word 24))) s = fn_arith /\
          read (memory :> bytes64 (word_add qvm (word 32))) s = cb_ctx /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_SCORE) THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_sc = pc + 0x02d2` THEN
      X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (1--12) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; Q_BIT31_EQ_IVAL_LT_0] THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_sc" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (RULE_ASSUM_STACK_FRAME_TAC `440` THEN STACK_FRAME_TAC `440` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun h ->
             if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
               MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               STACK_MAYCHANGE_TAC `440`
             else fail()) THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `440`;
      MP_TAC (SPECL [`pc:num`; `qvm:int64`; `fn_arith:int64`; `cb_ctx:int64`; `label:int32`; `out_p:int64`;
                     `st:A`; `arith_f:A->int32->int64#int64#A`; `vm_mem:A->x86state->bool`;
                     `ws_frame:x86state->x86state->bool`; `stackpointer:int64`; `returnaddress:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`]
                    TCALC_X86_Q_SCORE_EVAL_TERM) THEN
      ASM_REWRITE_TAC[q_score_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; CONJ_ASSOC;
                      TAUT `a /\ b /\ a /\ c <=> a /\ b /\ c`] THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_MESON_TAC[]; SIMP_TAC[] THEN NO_TAC]
    ];
    (* score_arg >= 0: deref(label) via trampoline, extract arg[score_arg] *)
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `dr = (deref_f:A->int32->int64#A) (st:A) (label:int32)` THEN
    ABBREV_TUPLE_TAC "dr" ["drc"; "st1"] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x02fe`
     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
          read RSP s = word_sub stackpointer (word 40) /\
          read RAX s = drc /\
          read RBX s = vm /\ read RBP s = qvm /\
          read R13 s = word_zx score_arg /\ read R14 s = out_p /\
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
            read RSP s = word_sub stackpointer (word 48) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x02fe) /\
            read R11 s = fn_deref /\ read RDI s = cb_ctx /\ read ESI s = label /\
            read RBX s = vm /\ read RBP s = qvm /\
            read R13 s = word_zx score_arg /\ read R14 s = out_p /\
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
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_SCORE) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_sc = pc + 0x02d2` THEN
        X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (1--12) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; Q_BIT31_EQ_IVAL_LT_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (13--16) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        TRY_CONJS_TAC [
          PRESERVE_QUERIES_BYTES_TAC;
          EXPAND_TAC "pc_sc" THEN WORD_PC_TAC;
          EXPAND_TAC "pc_sc" THEN REWRITE_TAC[ARITH_RULE `(pc + 722) + 44 = pc + 766`];
          PRESERVE_REG32_TAC ESI;
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_STACK_FRAME_TAC `440` THEN STACK_FRAME_TAC `440` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[q_dag_ro_mem; q_vm_ro_mem; LET_DEF; LET_END_DEF] THEN
             REPEAT STRIP_TAC THEN RULE_ASSUM_STACK_FRAME_TAC `440` THEN STACK_FRAME_TAC `440` THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                 MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 STACK_MAYCHANGE_TAC `440`
               else fail()) THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `440`;
        (* Trampoline -> fn_deref *)
        MP_TAC (SPECL [`pc:num`; `fn_deref:int64`; `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x02fe):int64`]
                      Q_TRAMPOLINE_DISPATCH) THEN
        DISCH_THEN (fun dth ->
          FIRST_ASSUM (fun cth ->
            if can (find_term (fun t -> is_const t && fst (dest_const t) = "q_deref_contract")) (concl cth) then
              let dc_th = SPECL [`st:A`; `label:int32`;
                                 `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x02fe):int64`]
                                (REWRITE_RULE[q_deref_contract] cth) in
              MP_TAC (ISPECL
                [`\s. read RDI s = cb_ctx /\ read ESI s = label /\ vm_mem (st:A) s`;
                 `\s. read RIP s = word (pc + 0x02fe) /\
                      read RSP s = word_sub (stackpointer:int64) (word 40) /\
                      read RAX s = FST ((deref_f:A->int32->int64#A) (st:A) (label:int32)) /\
                      (vm_mem:A->x86state->bool) (SND ((deref_f:A->int32->int64#A) (st:A) (label:int32))) s`;
                 `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                   MAYCHANGE SOME_FLAGS ,,
                   MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 48)) (word 384), 384)] ,,
                   ws_frame ,,
                   MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
              ANTS_TAC THENL [
                REPEAT CONJ_TAC THENL [
                  NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `440` THEN NONOVERLAPPING_TAC;
                  NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `440` THEN NONOVERLAPPING_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                  FIRST_ASSUM (fun h ->
                    if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                      MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                      STACK_MAYCHANGE_TAC `440`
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
          NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `440` THEN
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN
          MAP_EVERY UNABBREV_TAC ["drc"; "st1"; "dr"] THEN ASM_REWRITE_TAC[] THEN
          Q_TRAMPOLINE_PRES_TAC
        ]
      ];
      (* Branch on drc at pc + 0x02fe *)
      ASM_CASES_TAC `ival (drc:int64) < &0` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x0340`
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
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_SCORE) THEN
          ABBREV_TAC `pc_sc = pc + 0x02d2` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sc + 0x02c)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sc" THEN REWRITE_TAC[ARITH_RULE `(pc + 722) + 44 = pc + 766`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_sc" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                   MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                   STACK_MAYCHANGE_TAC `440`
                 else fail()) THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `440`;
          MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `drc:int64`;
                         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`]
                        TCALC_X86_Q_SCORE_EPILOGUE) THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC BYTES_LOADED_Q_SCORE THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            ASM_REWRITE_TAC[] THEN
            FIRST_ASSUM (fun h ->
              if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                SAFE_MONOTONE_MAYCHANGE_TAC
              else fail())
          ]
        ];
        (* drc >= 0: inspect nodes[d] *)
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `d:int32 = word_subword (drc:int64) (0, 32)` THEN
        SUBGOAL_THEN `val (d:int32) < nnodes` ASSUME_TAC THENL
        [EXPAND_TAC "d" THEN MAP_EVERY EXPAND_TAC ["drc"; "dr"] THEN LIGHT_MESON_TAC[]; ALL_TAC] THEN
        ASM_CASES_TAC `kind_fn (d:int32) = (word 0:byte) /\ val (score_arg:int32) < val ((nargs_fn:int32->int32) d)` THENL [
          ASM_REWRITE_TAC[] THEN
          ABBREV_TAC `arg_idx:int32 = word_add ((args_fn:int32->int32) (d:int32)) score_arg` THEN
          SUBGOAL_THEN `val (arg_idx:int32) < nargv` ASSUME_TAC THENL
          [EXPAND_TAC "arg_idx" THEN REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
           SUBGOAL_THEN `val ((args_fn:int32->int32) (d:int32)) + val ((nargs_fn:int32->int32) d) <= nargv /\
                         val (args_fn d) + val (nargs_fn d) < 2 EXP 32` STRIP_ASSUME_TAC THENL
           [LIGHT_MESON_TAC[]; ALL_TAC] THEN
           SUBGOAL_THEN `(val ((args_fn:int32->int32) (d:int32)) + val (score_arg:int32)) MOD 2 EXP 32 =
                         val (args_fn d) + val score_arg` SUBST1_TAC THENL
           [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0329`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RBP s = qvm /\ read R12 s = word_zx (argv_fn arg_idx) /\ read R14 s = out_p /\
                read (memory :> bytes64 (word_add qvm (word 24))) s = fn_arith /\
                read (memory :> bytes64 (word_add qvm (word 32))) s = cb_ctx /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (vm_mem:A->x86state->bool) (st1:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_SCORE) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                STRIP_ASSUME_TAC dth THEN
                STRIP_ASSUME_TAC (MP (SPEC `d:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (d:int32) < nnodes`)) THEN
                ASSUME_TAC (MP (SPEC `arg_idx:int32` (el 3 (CONJUNCTS dth))) (ASSUME `val (arg_idx:int32) < nargv`))
              else fail()) THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_sc = pc + 0x02d2` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_sc + 0x02c)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sc" THEN REWRITE_TAC[ARITH_RULE `(pc + 722) + 44 = pc + 766`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (3--6) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (drc:int64) (0, 32) = (d:int32)`;
                                          REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (drc:int64) (0, 32) = (d:int32)`);
                                          Q_NODE40_ADDR]) THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (7--8) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (9--10) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ;
                            ARITH_RULE `val (nargs_fn (d:int32)) <= val (score_arg:int32) <=> ~(val score_arg < val (nargs_fn d))`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (11--13) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64;
                                          ASSUME `word_add ((args_fn:int32->int32) (d:int32)) (score_arg:int32) = (arg_idx:int32)`]) THEN
            SUBGOAL_THEN `read (memory :> bytes32 (word_add (argv:int64) (word (4 * val (word_zx (arg_idx:int32):int64))))) s13 = (argv_fn:int32->int32) arg_idx` ASSUME_TAC THENL
            [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC [14] THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32;
                            ASSUME `word_add ((args_fn:int32->int32) (d:int32)) (score_arg:int32) = (arg_idx:int32)`] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_sc" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun h ->
                   if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                     MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                     STACK_MAYCHANGE_TAC `440`
                   else fail()) THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `440`;
            MP_TAC (SPECL [`pc:num`; `qvm:int64`; `fn_arith:int64`; `cb_ctx:int64`; `(argv_fn:int32->int32) arg_idx`; `out_p:int64`;
                           `st1:A`; `arith_f:A->int32->int64#int64#A`; `vm_mem:A->x86state->bool`;
                           `ws_frame:x86state->x86state->bool`; `stackpointer:int64`; `returnaddress:int64`;
                           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`]
                          TCALC_X86_Q_SCORE_EVAL_TERM) THEN
            ASM_REWRITE_TAC[q_score_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; CONJ_ASSOC;
                            TAUT `a /\ b /\ a /\ c <=> a /\ b /\ c`] THEN
            ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_MESON_TAC[]; SIMP_TAC[] THEN NO_TAC]
          ];
          (* NotInt: xor %eax,%eax -> epilogue *)
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0340`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 40) /\
                read RAX s = word 0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (vm_mem:A->x86state->bool) (st1:A) s` THEN
          CONJ_TAC THENL [
            ASM_CASES_TAC `kind_fn (d:int32) = word 0` THENL [
              SUBGOAL_THEN `val (nargs_fn (d:int32)) <= val (score_arg:int32)` ASSUME_TAC THENL
              [LIGHT_MESON_TAC[ARITH_RULE `~(a < b) <=> b <= a`]; ALL_TAC] THEN
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_SCORE) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                  let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC dth THEN
                  STRIP_ASSUME_TAC (MP (SPEC `d:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (d:int32) < nnodes`))
                else fail()) THEN
              ABBREV_TAC `pc_sc = pc + 0x02d2` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_sc + 0x02c)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sc" THEN REWRITE_TAC[ARITH_RULE `(pc + 722) + 44 = pc + 766`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (3--6) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (drc:int64) (0, 32) = (d:int32)`;
                                            REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (drc:int64) (0, 32) = (d:int32)`);
                                            Q_NODE40_ADDR]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (7--8) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (9--10) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC [11] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_sc" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (fun h ->
                     if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                       MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                       STACK_MAYCHANGE_TAC `440`
                     else fail()) THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `440`;
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_SCORE) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `q_dag_ro_mem`)) (concl th) then
                  let dth = REWRITE_RULE[q_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC dth THEN
                  STRIP_ASSUME_TAC (MP (SPEC `d:int32` (el 2 (CONJUNCTS dth))) (ASSUME `val (d:int32) < nnodes`))
                else fail()) THEN
              ABBREV_TAC `pc_sc = pc + 0x02d2` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_sc + 0x02c)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sc" THEN REWRITE_TAC[ARITH_RULE `(pc + 722) + 44 = pc + 766`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (3--6) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[ASSUME `word_subword (drc:int64) (0, 32) = (d:int32)`;
                                            REWRITE_RULE[WORD_SUBWORD_ZX32] (ASSUME `word_subword (drc:int64) (0, 32) = (d:int32)`);
                                            Q_NODE40_ADDR]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC (7--8) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_Q_SCORE_EXEC [9] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_sc" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (fun h ->
                     if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                       MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                       STACK_MAYCHANGE_TAC `440`
                     else fail()) THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `440`
            ];
            MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `word 0:int64`;
                           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`]
                          TCALC_X86_Q_SCORE_EPILOGUE) THEN
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC BYTES_LOADED_Q_SCORE THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              ASM_REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD_1; ARITH_RULE `~(0 = 1)`] THEN
              FIRST_ASSUM (fun h ->
                if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                  MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                  SAFE_MONOTONE_MAYCHANGE_TAC
                else fail())
            ]
          ]
        ]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 10: tcalc_x86_decide_query_guard [0x0936 .. 0x095b) (37 bytes)      *)
(* ========================================================================= *)

let tcalc_x86_decide_query_guard_mc =
  assert_elf_slice "tcalc_x86_decide_query_guard_mc" tcalc_x86_core_object 0x0936
[
  0x8b; 0x02;                                (* 936 (+0x000): mov    (%rdx),%eax *)
  0x83; 0xf8; 0x03;                          (* 938 (+0x002): cmp    $0x3,%eax *)
  0x0f; 0x84; 0x3d; 0xfa; 0xff; 0xff;        (* 93b (+0x005): je     37e (query_eval) *)
  0x83; 0xf8; 0x0a;                          (* 941 (+0x00b): cmp    $0xa,%eax *)
  0x0f; 0x84; 0x59; 0xfb; 0xff; 0xff;        (* 944 (+0x00e): je     4a3 (agg_eval) *)
  0x83; 0xf8; 0x0b;                          (* 94a (+0x014): cmp    $0xb,%eax *)
  0x0f; 0x84; 0x2c; 0xfe; 0xff; 0xff;        (* 94d (+0x017): je     77f (best_eval) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff;  (* 953 (+0x01d): mov    $-7,%rax *)
  0xc3                                       (* 95a (+0x024): ret *)
];;

let TCALC_X86_DECIDE_QUERY_GUARD_EXEC = X86_MK_EXEC_RULE tcalc_x86_decide_query_guard_mc;;
let BYTES_LOADED_Q_DECIDE_QUERY_GUARD =
  prove_queries_slice_loaded 0x0936 tcalc_x86_decide_query_guard_mc;;

let TCALC_X86_DECIDE_QUERY_GUARD_DISPATCH = prove
 (`!pc vm qvm g g_kind stackpointer returnaddress P Q M_q M_a M_b.
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RIP s = word (pc + 0x037e) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
            g_kind = word 3 /\ P s) Q M_q /\
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RIP s = word (pc + 0x04a3) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
            g_kind = word 10 /\ P s) Q M_a /\
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RIP s = word (pc + 0x077f) /\
            read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
            g_kind = word 11 /\ P s) Q M_b /\
     (!s s'. (MAYCHANGE [RIP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s s'
             ==> P s ==> P s') /\
     (!s s'. (MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) s s' /\
             read RIP s' = returnaddress /\ read RSP s' = word_add stackpointer (word 8) /\
             read RAX s' = word 0xfffffffffffffff9 /\
             ~(g_kind = word 3) /\ ~(g_kind = word 10) /\ ~(g_kind = word 11) /\ P s
             ==> Q s')
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x0936) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
                read (memory :> bytes32 g) s = g_kind /\
                P s)
           Q
           (if g_kind = word 3 then (MAYCHANGE [RIP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) ,, M_q
            else if g_kind = word 10 then (MAYCHANGE [RIP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) ,, M_a
            else if g_kind = word 11 then (MAYCHANGE [RIP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events]) ,, M_b
            else MAYCHANGE [RIP; RSP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `g_kind:int32 = word 3` THENL [
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ENSURES_TRANS THEN
    EXISTS_TAC `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                    read RIP s = word (pc + 0x037e) /\
                    read RSP s = stackpointer /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
                    P s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_DECIDE_QUERY_GUARD) THEN
      ABBREV_TAC `pc_dq = pc + 0x0936` THEN
      X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_dq" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (fun h ->
             if is_forall (concl h) && can (find_term ((=) `MAYCHANGE [RIP; RAX]`)) (concl h) then
               MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
               SAFE_MONOTONE_MAYCHANGE_TAC
             else fail()) THEN NO_TAC) THEN
      REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
      FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ASSUME `g_kind:int32 = word 3`])
    ];
    ASM_CASES_TAC `g_kind:int32 = word 10` THENL [
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC ENSURES_TRANS THEN
      EXISTS_TAC `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                      read RIP s = word (pc + 0x04a3) /\
                      read RSP s = stackpointer /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
                      P s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_DECIDE_QUERY_GUARD) THEN
        ABBREV_TAC `pc_dq = pc + 0x0936` THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (4--5) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_dq" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `MAYCHANGE [RIP; RAX]`)) (concl h) then
                 MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 SAFE_MONOTONE_MAYCHANGE_TAC
               else fail()) THEN NO_TAC) THEN
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
        FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ASSUME `g_kind:int32 = word 10`])
      ];
      ASM_CASES_TAC `g_kind:int32 = word 11` THENL [
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC ENSURES_TRANS THEN
        EXISTS_TAC `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                        read RIP s = word (pc + 0x077f) /\
                        read RSP s = stackpointer /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
                        P s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_DECIDE_QUERY_GUARD) THEN
          ABBREV_TAC `pc_dq = pc + 0x0936` THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (1--3) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (4--5) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (6--7) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_dq" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && can (find_term ((=) `MAYCHANGE [RIP; RAX]`)) (concl h) then
                   MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                   SAFE_MONOTONE_MAYCHANGE_TAC
                 else fail()) THEN NO_TAC) THEN
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC;
          FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ASSUME `g_kind:int32 = word 11`])
        ];
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_DECIDE_QUERY_GUARD) THEN
        ABBREV_TAC `pc_dq = pc + 0x0936` THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (4--5) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (6--7) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DECIDE_QUERY_GUARD_EXEC (8--9) THEN
        ENSURES_FINAL_STATE_TAC THEN
        REPEAT CONJ_TAC THEN
        TRY (FIRST_ASSUM (fun h ->
          if is_forall (concl h) && can (find_term ((=) `word 0xfffffffffffffff9:int64`)) (concl h) then
            MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
            SAFE_MONOTONE_MAYCHANGE_TAC
          else fail()) THEN NO_TAC) THEN
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_MONOTONE_MAYCHANGE_TAC
      ]
    ]
  ]);;
