(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_query_eval               *)
(* in build/tcalc_x86_queries.o                                              *)
(*   - Slice 7: tcalc_x86_query_eval [0x037e .. 0x04a3) (293 bytes)          *)
(* ========================================================================= *)

let tcalc_x86_query_eval_mc =
  assert_elf_slice "tcalc_x86_query_eval_mc" tcalc_x86_core_object 0x037e
[
  0x53;                                      (* 37e (+0x000): push   %rbx *)
  0x55;                                      (* 37f (+0x001): push   %rbp *)
  0x41; 0x54;                                (* 380 (+0x002): push   %r12 *)
  0x41; 0x55;                                (* 382 (+0x004): push   %r13 *)
  0x41; 0x56;                                (* 384 (+0x006): push   %r14 *)
  0x41; 0x57;                                (* 386 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x08;                    (* 388 (+0x00a): sub    $0x8,%rsp *)
  0x48; 0x89; 0xfb;                          (* 38c (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                          (* 38f (+0x011): mov    %rsi,%rbp *)
  0x49; 0x89; 0xd4;                          (* 392 (+0x014): mov    %rdx,%r12 *)
  0xc7; 0x04; 0x24; 0x00; 0x00; 0x00; 0x00;  (* 395 (+0x017): movl   $0x0,(%rsp) *)
  0x45; 0x31; 0xf6;                          (* 39c (+0x01e): xor    %r14d,%r14d *)
  0x49; 0x83; 0x7c; 0x24; 0x20; 0x00;        (* 39f (+0x021): cmpq   $0x0,0x20(%r12) *)
  0x74; 0x0c;                                (* 3a5 (+0x027): je     3b3 (+0x035) *)
  0x49; 0x83; 0x7c; 0x24; 0x18; 0x00;        (* 3a7 (+0x029): cmpq   $0x0,0x18(%r12) *)
  0x0f; 0x84; 0xc8; 0x00; 0x00; 0x00;        (* 3ad (+0x02f): je     47b (+0x0fd) *)
  0x44; 0x8b; 0xab; 0xb8; 0x00; 0x00; 0x00;  (* 3b3 (+0x035): mov    0xb8(%rbx),%r13d *)
  0x41; 0x83; 0xfd; 0xff;                    (* 3ba (+0x03c): cmp    $0xffffffff,%r13d *)
  0x0f; 0x84; 0xa1; 0x00; 0x00; 0x00;        (* 3be (+0x040): je     465 (+0x0e7) *)
  0x48; 0x89; 0xdf;                          (* 3c4 (+0x046): mov    %rbx,%rdi *)
  0xe8; 0x37; 0xfc; 0xff; 0xff;              (* 3c7 (+0x049): call   3 (.Lq_fuel_tick) *)
  0x85; 0xc0;                                (* 3cc (+0x04e): test   %eax,%eax *)
  0x0f; 0x84; 0xb9; 0x00; 0x00; 0x00;        (* 3ce (+0x050): je     48d (+0x10f) *)
  0x44; 0x89; 0xe8;                          (* 3d4 (+0x056): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                    (* 3d7 (+0x059): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                    (* 3db (+0x05d): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x7b; 0x58;                    (* 3df (+0x061): add    0x58(%rbx),%r15 *)
  0x41; 0x8b; 0x4c; 0x24; 0x04;              (* 3e3 (+0x065): mov    0x4(%r12),%ecx *)
  0x83; 0xf9; 0xff;                          (* 3e8 (+0x06a): cmp    $0xffffffff,%ecx *)
  0x74; 0x06;                                (* 3eb (+0x06d): je     3f3 (+0x075) *)
  0x41; 0x3b; 0x4f; 0x10;                    (* 3ed (+0x06f): cmp    0x10(%r15),%ecx *)
  0x75; 0x5a;                                (* 3f1 (+0x073): jne    44d (+0x0cf) *)
  0x48; 0x89; 0xdf;                          (* 3f3 (+0x075): mov    %rbx,%rdi *)
  0x48; 0x89; 0xee;                          (* 3f6 (+0x078): mov    %rbp,%rsi *)
  0x4c; 0x89; 0xe2;                          (* 3f9 (+0x07b): mov    %r12,%rdx *)
  0x44; 0x89; 0xe9;                          (* 3fc (+0x07e): mov    %r13d,%ecx *)
  0xe8; 0xd0; 0xfd; 0xff; 0xff;              (* 3ff (+0x081): call   1d4 (.Lq_classify) *)
  0x48; 0x85; 0xc0;                          (* 404 (+0x086): test   %rax,%rax *)
  0x0f; 0x88; 0x87; 0x00; 0x00; 0x00;        (* 407 (+0x089): js     494 (+0x116) *)
  0x83; 0xf8; 0x00;                          (* 40d (+0x08f): cmp    $0x0,%eax *)
  0x74; 0x3b;                                (* 410 (+0x092): je     44d (+0x0cf) *)
  0x83; 0xf8; 0x02;                          (* 412 (+0x094): cmp    $0x2,%eax *)
  0x74; 0x64;                                (* 415 (+0x097): je     47b (+0x0fd) *)
  0x83; 0xf8; 0x03;                          (* 417 (+0x099): cmp    $0x3,%eax *)
  0x74; 0x2a;                                (* 41a (+0x09c): je     446 (+0x0c8) *)
  0x44; 0x89; 0xe8;                          (* 41c (+0x09e): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                    (* 41f (+0x0a1): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                    (* 423 (+0x0a5): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x7b; 0x58;                    (* 427 (+0x0a9): add    0x58(%rbx),%r15 *)
  0x49; 0x8b; 0x7c; 0x24; 0x18;              (* 42b (+0x0ad): mov    0x18(%r12),%rdi *)
  0x49; 0x8b; 0x74; 0x24; 0x20;              (* 430 (+0x0b2): mov    0x20(%r12),%rsi *)
  0x49; 0x8b; 0x17;                          (* 435 (+0x0b7): mov    (%r15),%rdx *)
  0xe8; 0x0c; 0xff; 0xff; 0xff;              (* 438 (+0x0ba): call   349 (.Lq_bsearch_u64) *)
  0x85; 0xc0;                                (* 43d (+0x0bf): test   %eax,%eax *)
  0x74; 0x3a;                                (* 43f (+0x0c1): je     47b (+0x0fd) *)
  0x49; 0xff; 0xc6;                          (* 441 (+0x0c3): inc    %r14 *)
  0xeb; 0x07;                                (* 444 (+0x0c6): jmp    44d (+0x0cf) *)
  0xc7; 0x04; 0x24; 0x01; 0x00; 0x00; 0x00;  (* 446 (+0x0c8): movl   $0x1,(%rsp) *)
  0x44; 0x89; 0xe8;                          (* 44d (+0x0cf): mov    %r13d,%eax *)
  0x4c; 0x8d; 0x3c; 0x80;                    (* 450 (+0x0d2): lea    (%rax,%rax,4),%r15 *)
  0x49; 0xc1; 0xe7; 0x03;                    (* 454 (+0x0d6): shl    $0x3,%r15 *)
  0x4c; 0x03; 0x7b; 0x58;                    (* 458 (+0x0da): add    0x58(%rbx),%r15 *)
  0x45; 0x8b; 0x6f; 0x18;                    (* 45c (+0x0de): mov    0x18(%r15),%r13d *)
  0xe9; 0x55; 0xff; 0xff; 0xff;              (* 460 (+0x0e2): jmp    3ba (+0x03c) *)
  0x83; 0x3c; 0x24; 0x00;                    (* 465 (+0x0e7): cmpl   $0x0,(%rsp) *)
  0x75; 0x19;                                (* 469 (+0x0eb): jne    484 (+0x106) *)
  0x4d; 0x3b; 0x74; 0x24; 0x20;              (* 46b (+0x0ed): cmp    0x20(%r12),%r14 *)
  0x75; 0x09;                                (* 470 (+0x0f2): jne    47b (+0x0fd) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;  (* 472 (+0x0f4): mov    $0x1,%rax *)
  0xeb; 0x19;                                (* 479 (+0x0fb): jmp    494 (+0x116) *)
  0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00;  (* 47b (+0x0fd): mov    $0x0,%rax *)
  0xeb; 0x10;                                (* 482 (+0x104): jmp    494 (+0x116) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff;  (* 484 (+0x106): mov    $-1,%rax *)
  0xeb; 0x07;                                (* 48b (+0x10d): jmp    494 (+0x116) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff;  (* 48d (+0x10f): mov    $-2,%rax *)
  0x48; 0x83; 0xc4; 0x08;                    (* 494 (+0x116): add    $0x8,%rsp *)
  0x41; 0x5f;                                (* 498 (+0x11a): pop    %r15 *)
  0x41; 0x5e;                                (* 49a (+0x11c): pop    %r14 *)
  0x41; 0x5d;                                (* 49c (+0x11e): pop    %r13 *)
  0x41; 0x5c;                                (* 49e (+0x120): pop    %r12 *)
  0x5d;                                      (* 4a0 (+0x122): pop    %rbp *)
  0x5b;                                      (* 4a1 (+0x123): pop    %rbx *)
  0xc3                                       (* 4a2 (+0x124): ret *)
];;

let TCALC_X86_QUERY_EVAL_EXEC = X86_MK_EXEC_RULE tcalc_x86_query_eval_mc;;
let BYTES_LOADED_Q_QUERY_EVAL = prove_queries_slice_loaded 0x037e tcalc_x86_query_eval_mc;;

(* Abstract loop specification and halting predicate for tcalc_x86_query_eval. *)
let query_eval_loop_halts = new_recursive_definition num_RECURSION
 `(query_eval_loop_halts 0
      (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (cls_f:A->int32->int64#A)
      (sl_id:int32->int64) (sl_space:int32->int32) (sl_next:int32->int32)
      (seen_fn:num->int64) (nseen:int64) (g_space:int32)
      (undet:int32) (matched:int64) (cur:int32) (st:A) = F) /\
  (query_eval_loop_halts (SUC nsteps)
      fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
      seen_fn nseen g_space undet matched cur st =
      if cur = word 0xffffffff then T
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then T
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          query_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
            seen_fn nseen g_space undet matched nxt st1
        else
          let cr = cls_f st1 cur in
          let crc = FST cr in
          let st2 = SND cr in
          if ival crc < &0 then T
          else if word_subword crc (0, 32):int32 = word 0 then
            query_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
              seen_fn nseen g_space undet matched nxt st2
          else if word_subword crc (0, 32):int32 = word 2 then T
          else if word_subword crc (0, 32):int32 = word 3 then
            query_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
              seen_fn nseen g_space (word 1) matched nxt st2
          else
            if q_bsearch_aux (val nseen) seen_fn (sl_id cur) 0 (val nseen) then
              query_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
                seen_fn nseen g_space undet (word_add matched (word 1)) nxt st2
            else T)`;;

let query_eval_loop_spec = new_recursive_definition num_RECURSION
 `(query_eval_loop_spec 0
      (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (cls_f:A->int32->int64#A)
      (sl_id:int32->int64) (sl_space:int32->int32) (sl_next:int32->int32)
      (seen_fn:num->int64) (nseen:int64) (g_space:int32)
      (undet:int32) (matched:int64) (cur:int32) (st:A) =
      (word 0xfffffffffffffffe:int64, st)) /\
  (query_eval_loop_spec (SUC nsteps)
      fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
      seen_fn nseen g_space undet matched cur st =
      if cur = word 0xffffffff then
        if ~(undet = word 0) then (word 0xffffffffffffffff:int64, st)
        else if matched = nseen then (word 1:int64, st)
        else (word 0:int64, st)
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then
        (word 0xfffffffffffffffe:int64, st)
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          query_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
            seen_fn nseen g_space undet matched nxt st1
        else
          let cr = cls_f st1 cur in
          let crc = FST cr in
          let st2 = SND cr in
          if ival crc < &0 then (crc, st2)
          else if word_subword crc (0, 32):int32 = word 0 then
            query_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
              seen_fn nseen g_space undet matched nxt st2
          else if word_subword crc (0, 32):int32 = word 2 then
            (word 0:int64, st2)
          else if word_subword crc (0, 32):int32 = word 3 then
            query_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
              seen_fn nseen g_space (word 1) matched nxt st2
          else
            if q_bsearch_aux (val nseen) seen_fn (sl_id cur) 0 (val nseen) then
              query_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f sl_id sl_space sl_next
                seen_fn nseen g_space undet (word_add matched (word 1)) nxt st2
            else (word 0:int64, st2))`;;

let query_eval_spec = new_definition
 `query_eval_spec (nsteps:num) (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
                  (cls_f:A->int32->int64#A)
                  (sl_id:int32->int64) (sl_space:int32->int32) (sl_next:int32->int32)
                  (seen_ptr:int64) (seen_fn:num->int64) (nseen:int64)
                  (g_space:int32) (first_occ:int32) (st:A) =
    if ~(nseen = word 0) /\ seen_ptr = word 0 then (word 0:int64, st)
    else query_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f
           sl_id sl_space sl_next seen_fn nseen g_space (word 0) (word 0) first_occ st`;;

(* Semantic monotonicity property: CLS_POSSIBLE or un-seen definite occurrence
   immediately refutes (TC_FALSE = 0), beating any prior CLS_UNDETERMINED! *)
let QUERY_EVAL_POSSIBLE_REFUTES_BEATS_UNDET = prove
 (`!(nsteps:num) (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
   (cls_f:A->int32->int64#A)
   (sl_id:int32->int64) (sl_space:int32->int32) (sl_next:int32->int32)
   (seen_fn:num->int64) (nseen:int64) (g_space:int32)
   (undet:int32) (matched:int64) (cur:int32) (st:A).
     ~(cur = word 0xffffffff) /\
     (fuel_en = word 0 \/ ~(vm_fuel st = word 0)) /\
     (g_space = word 0xffffffff \/ sl_space cur = g_space) /\
     (let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
      let crc = FST (cls_f st1 cur) in
      ~(ival crc < &0) /\ word_subword crc (0, 32):int32 = word 2)
     ==> FST (query_eval_loop_spec (SUC nsteps) fuel_en vm_fuel vm_fuel_dec cls_f
                sl_id sl_space sl_next seen_fn nseen g_space undet matched cur st) = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[query_eval_loop_spec; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) (st:A) = word 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(~(g_space:int32 = word 0xffffffff) /\ ~(sl_space (cur:int32) = g_space))` ASSUME_TAC THENL
  [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(word 2:int32 = word 0)` (fun th -> REWRITE_TAC[th; FST]) THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let TCALC_X86_QUERY_EVAL_EPILOGUE = prove
 (`!(pc:num) (stackpointer:int64) (returnaddress:int64) (rv:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x037e)) tcalc_x86_query_eval_mc /\
            read RIP s = word (pc + 0x0494) /\
            read RSP s = word_sub stackpointer (word 56) /\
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
  ABBREV_TAC `pc_qe = pc + 0x037e` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x116)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 278 = pc + 1172`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOME_FLAGS] THEN TRY (CONJ_TAC THENL [WORD_PC_TAC; ALL_TAC]) THEN SAFE_MONOTONE_MAYCHANGE_TAC);;

let query_eval_write_frame = new_definition
 `query_eval_write_frame (stackpointer:int64) (vm:int64) (ws_frame:x86state->x86state->bool) =
    (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 5760), 5760)] ,,
     MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
     ws_frame ,,
     MAYCHANGE [events])`;;

let q_guard_query_ro_mem = new_definition
 `q_guard_query_ro_mem (vm:int64) (g:int64) (fuel_en:int32) (first_occ:int32)
                       (g_space:int32) (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
                       (seen_ptr:int64) (nseen:int64) (seen_fn:num->int64) s <=>
    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
    read (memory :> bytes32 (word_add g (word 4))) s = g_space /\
    read (memory :> bytes32 (word_add g (word 8))) s = g_pat /\
    read (memory :> bytes64 (word_add g (word 24))) s = seen_ptr /\
    read (memory :> bytes64 (word_add g (word 32))) s = nseen /\
    read (memory :> bytes32 (word_add g (word 72))) s = g_pat_wild /\
    read (memory :> bytes32 (word_add g (word 76))) s = g_wild_sym /\
    (~(seen_ptr = word 0)
       ==> !i:num. i < val nseen ==> read (memory :> bytes64 (word_add seen_ptr (word (8 * i)))) s = seen_fn i)`;;

let () = q_ro_mem_defs := q_guard_query_ro_mem :: !q_ro_mem_defs;;

let TCALC_X86_QUERY_EVAL_LOOP = prove
 (`!(nsteps:num) (pc:num) (vm:int64) (qvm:int64) (g:int64)
   (nodes:int64) (argv:int64) (slots:int64) (seen_ptr:int64)
   (nnodes:num) (nargv:num) (nslots:num) (nseen:int64)
   (fn_deref:int64) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
   (cb_ctx:int64) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
   (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
   (val_fn:int32->int64) (argv_fn:int32->int32)
   (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
   (sl_space:int32->int32) (sl_next:int32->int32)
   (fuel_en:int32) (first_occ:int32) (g_space:int32) (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
   (seen_fn:num->int64)
   (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
   (vm_mem:A->x86state->bool) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
   (ws_frame:x86state->x86state->bool)
   (undet:int32) (matched:int64) (cur:int32) (st:A)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     let cls_f = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                   sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym in
     query_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f
       sl_id sl_space sl_next seen_fn nseen g_space undet matched cur st /\
     (nseen = word 0 \/ ~(seen_ptr = word 0)) /\
     val nseen < 2 EXP 62 /\ 8 * val nseen <= 2 EXP 64 /\
     (cur = word 0xffffffff \/ val cur < nslots) /\
     (!i:int32. val i < nslots ==> sl_next i = word 0xffffffff \/ val (sl_next i) < nslots) /\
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
               (q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s ==>
                q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s')) /\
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
        nonoverlapping (slot_opened, 4 * val nsl) (word_add vm (word 144), 8)) /\
     (~(seen_ptr = word 0) ==>
        nonoverlapping (seen_ptr, 8 * val nseen) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (seen_ptr, 8 * val nseen) (word_add vm (word 144), 8))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x03ba) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                read R13 s = word_zx cur /\ read R14 s = matched /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
                q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                vm_mem st s)
           (\s. let res = query_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f
                            sl_id sl_space sl_next seen_fn nseen g_space undet matched cur st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND res) s)
           (query_eval_write_frame stackpointer vm ws_frame)`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[query_eval_loop_halts; LET_DEF; LET_END_DEF];
    REPEAT GEN_TAC THEN REWRITE_TAC[query_eval_loop_halts; query_eval_loop_spec; query_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    let QE_VM_PRES_TAC =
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
    let QE_RO_PRES_TAC = Q_RO_PRES_STACK_TAC `5760` in
    let QE_EPILOGUE_TAC =
      W (fun (_, w) ->
        let pre = lhand (rator w) in
        let rv = find_term (fun t -> is_eq t && is_comb (lhs t) && rator (lhs t) = `read RAX`) pre in
        let th = SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; rhs rv;
                        `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                       TCALC_X86_QUERY_EVAL_EPILOGUE in
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC BYTES_LOADED_Q_QUERY_EVAL THEN ASM_REWRITE_TAC[];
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
    let QE_NEXT_AND_IH_TAC undet_tm matched_tm st_tm =
      ENSURES_SEQUENCE_TAC `pc + 0x03ba`
       (mk_abs (`s:x86state`, list_mk_conj [
         `bytes_loaded s (word pc) tcalc_x86_queries_mc`;
         `read RSP s = word_sub stackpointer (word 56)`;
         `read RBX s = vm`; `read RBP s = qvm`; `read R12 s = g`;
         `read R13 s = word_zx (sl_next (cur:int32))`;
         mk_eq (`read R14 s`, matched_tm);
         mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 56))) s`, undet_tm);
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
         `q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s`;
         mk_comb (mk_comb (`vm_mem:A->x86state->bool`, st_tm), `s:x86state`)])) THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
            let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
            STRIP_ASSUME_TAC dth THEN
            STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
          else fail()) THEN
        ABBREV_TAC `pc_qe = pc + 0x037e` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x0cf)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 207 = pc + 1101`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (5--6) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
        TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `5760`;
        SIMP_HALTS_ASSUM_TAC "query_eval_loop_halts" THEN
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
           `nodes:int64`; `argv:int64`; `slots:int64`; `seen_ptr:int64`;
           `nnodes:num`; `nargv:num`; `nslots:num`; `nseen:int64`;
           `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
           `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
           `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
           `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
           `sl_space:int32->int32`; `sl_next:int32->int32`;
           `fuel_en:int32`; `first_occ:int32`; `g_space:int32`; `g_pat:int32`; `g_pat_wild:int32`; `g_wild_sym:int32`;
           `seen_fn:num->int64`;
           `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
           `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
           `ws_frame:x86state->x86state->bool`;
           undet_tm; matched_tm; `(sl_next:int32->int32) (cur:int32)`; st_tm;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
        ASM_REWRITE_TAC[query_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        TRY (ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN LIGHT_MESON_TAC[]; ALL_TAC]) THEN
        IH_ENSURES_TAC
      ] in
    ASM_CASES_TAC `cur:int32 = word 0xffffffff` THENL [
      (* End of slot list: check undet, then matched == nseen *)
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `undet:int32 = word 0` THENL [
        ASM_CASES_TAC `matched:int64 = nseen` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0494`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RAX s = word 1 /\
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
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_qe = pc + 0x037e` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x03c)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 60 = pc + 954`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (5--6) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (7--8) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `5760`;
            QE_EPILOGUE_TAC
          ];
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0494`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RAX s = word 0 /\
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
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_qe = pc + 0x037e` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x03c)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 60 = pc + 954`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (5--6) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (7--8) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `5760`;
            QE_EPILOGUE_TAC
          ]
        ];
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x0494`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 56) /\
              read RAX s = word 0xffffffffffffffff /\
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
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
          ABBREV_TAC `pc_qe = pc + 0x037e` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x03c)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 60 = pc + 954`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (5--6) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5760`;
          QE_EPILOGUE_TAC
        ]
      ];
      (* cur != TR_NIL: val cur < nslots *)
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `val (cur:int32) < nslots` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
      (* Call .Lq_fuel_tick -> pc + 0x03cc *)
      ABBREV_TAC `ft_ok:int64 = if ~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) st = word 0 then word 0 else word 1` THEN
      ABBREV_TAC `st1:A = if ~(fuel_en:int32 = word 0) /\ ~((vm_fuel:A->int64) st = word 0) then vm_fuel_dec st else st` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x03cc`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 56) /\
            read RAX s = ft_ok /\
            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
            read R13 s = word_zx cur /\ read R14 s = matched /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
            q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
            (vm_mem:A->x86state->bool) (st1:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0003`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 64) /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x03cc) /\
              read RDI s = vm /\
              read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
              read R13 s = word_zx cur /\ read R14 s = matched /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
              q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
          ABBREV_TAC `pc_qe = pc + 0x037e` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x03c)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 60 = pc + 954`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 78 = pc + 972`] THEN NO_TAC) THEN
          TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
          TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5760`;
          (* Call TCALC_X86_Q_FUEL_TICK_CORRECT (or NOCHANGE when fuel_en = 0 \/ fuel = 0) *)
          ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ ~((vm_fuel:A->int64) st = word 0)` THENL [
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `(vm_fuel:A->int64) st`;
                           `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x03cc):int64`]
                          TCALC_X86_Q_FUEL_TICK_CORRECT) THEN
            ANTS_TAC THENL [
              CONJ_TAC THEN NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC;
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THENL [
                MATCH_MP_TAC BYTES_LOADED_Q_FUEL_TICK THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[];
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
              TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
              FIRST_ASSUM (fun h ->
                if is_forall (concl h) && can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h) then
                  MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                  STACK_MAYCHANGE_TAC `5760`
                else fail())
            ];
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `(vm_fuel:A->int64) st`;
                           `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x03cc):int64`]
                          TCALC_X86_Q_FUEL_TICK_NOCHANGE) THEN
            ANTS_TAC THENL [LIGHT_MESON_TAC[]; DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THENL [
                MATCH_MP_TAC BYTES_LOADED_Q_FUEL_TICK THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[];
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
              TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
              QE_VM_PRES_TAC
            ]
          ]
        ];
        (* Branch on fuel exhausted vs fuel OK *)
        ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) st = word 0` THENL [
          (* Budget exhausted -> return -2 *)
          FIRST_ASSUM STRIP_ASSUME_TAC THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          SUBGOAL_THEN `ft_ok:int64 = word 0 /\ st1:A = st` STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0494`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 56) /\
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
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
            ABBREV_TAC `pc_qe = pc + 0x037e` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x04e)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 78 = pc + 972`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_AND_IDEM32; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC [3] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `5760`;
            QE_EPILOGUE_TAC
          ];
          (* Fuel OK: ft_ok = 1, st1 = if fuel_en != 0 then vm_fuel_dec st else st *)
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `ft_ok:int64 = word 1 /\ (if ~(fuel_en:int32 = word 0) then vm_fuel_dec st else st) = st1:A`
            STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN
           ASM_CASES_TAC `fuel_en:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
           SUBGOAL_THEN `~((vm_fuel:A->int64) st = word 0)` (fun h -> REWRITE_TAC[h] THEN NO_TAC) THEN
           LIGHT_MESON_TAC[] THEN NO_TAC; ALL_TAC] THEN
          ASM_CASES_TAC `~(g_space:int32 = word 0xffffffff) /\ ~(sl_space (cur:int32) = g_space)` THENL [
            (* Space mismatch -> jump to .Lqe_next (pc + 0x044d) -> IH *)
            FIRST_ASSUM STRIP_ASSUME_TAC THEN
            SUBGOAL_THEN `~(g_space:int32 = sl_space (cur:int32))` ASSUME_TAC THENL
            [ASM_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x044d`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                  read R13 s = word_zx cur /\ read R14 s = matched /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
                  q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                  let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC dth THEN
                  STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                else fail()) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_qe = pc + 0x037e` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x04e)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 78 = pc + 972`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--6) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (7--9) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (10--11) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
              TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `5760`;
              QE_NEXT_AND_IH_TAC `undet:int32` `matched:int64` `st1:A`
            ];
            (* Space matches -> call .Lq_classify(vm, qvm, g, cur) -> pc + 0x0404 *)
            SUBGOAL_THEN `g_space:int32 = word 0xffffffff \/ sl_space (cur:int32) = g_space` ASSUME_TAC THENL
            [LIGHT_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ABBREV_TAC `cr = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                               sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym (st1:A) cur` THEN
            ABBREV_TUPLE_TAC "cr" ["crc"; "st2"] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0404`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 56) /\
                  read RAX s = crc /\
                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                  read R13 s = word_zx cur /\ read R14 s = matched /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
                  q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x01d4`
               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                    read RSP s = word_sub stackpointer (word 64) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x0404) /\
                    read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\ read ECX s = cur /\
                    read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                    read R13 s = word_zx cur /\ read R14 s = matched /\
                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
                    q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                    (vm_mem:A->x86state->bool) (st1:A) s` THEN
              CONJ_TAC THENL [
                (let STEP_TO_CLS_TAC extra =
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
                  FIRST_ASSUM (fun th ->
                    if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                      let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                      STRIP_ASSUME_TAC dth THEN
                      STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                    else fail()) THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN
                  ABBREV_TAC `pc_qe = pc + 0x037e` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x04e)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 78 = pc + 972`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--6) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                  extra THEN
                  ENSURES_FINAL_STATE_TAC THEN
                  ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                  TRY_CONJS_TAC [
                    PRESERVE_QUERIES_BYTES_TAC;
                    EXPAND_TAC "pc_qe" THEN WORD_PC_TAC;
                    EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 134 = pc + 1028`];
                    PRESERVE_REG32_TAC ECX;
                    ALL_TAC
                  ] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
                  TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `5760` in
                ASM_CASES_TAC `g_space:int32 = word 0xffffffff` THENL [
                  STEP_TO_CLS_TAC
                    (X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (7--9) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (10--14));
                  SUBGOAL_THEN `sl_space (cur:int32) = g_space` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
                  STEP_TO_CLS_TAC
                    (X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (7--9) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (10--11) THEN
                     RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                     X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (12--16))
                ]);
                (* Call TCALC_X86_Q_CLASSIFY_CORRECT *)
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
                   `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x0404):int64`;
                   `vm:int64`; `qvm:int64`; `g:int64`; `word_zx (cur:int32):int64`; `matched:int64`]
                  TCALC_X86_Q_CLASSIFY_CORRECT) THEN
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
                  MATCH_MP_TAC (SPEC `48` READ_BYTES_EQ_SUBRANGE) THEN
                  EXISTS_TAC `word_sub (stackpointer:int64) (word 5760)` THEN EXISTS_TAC `5768` THEN
                  ASM_REWRITE_TAC[] THEN
                  CONJ_TAC THENL [CONV_TAC WORD_RULE; ARITH_TAC];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[];
                    REWRITE_TAC[q_classify_write_frame; SOME_FLAGS] THEN
                    NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                    REWRITE_TAC[q_classify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                    NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["crc"; "st2"; "cr"] THEN ASM_REWRITE_TAC[] THEN
                    Q_PM_TRAMPOLINE_PRES_TAC
                  ]
                ]
              ];
              (* Dispatch on crc at pc + 0x0404 *)
              ASM_CASES_TAC `ival (crc:int64) < &0` THENL [
                ASM_REWRITE_TAC[FST; SND] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x0494`
                 `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                      read RSP s = word_sub stackpointer (word 56) /\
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
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
                  ABBREV_TAC `pc_qe = pc + 0x037e` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x086)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 134 = pc + 1028`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
                  TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `5760`;
                  QE_EPILOGUE_TAC
                ];
                ASM_REWRITE_TAC[] THEN
                ABBREV_TAC `crc32:int32 = word_subword (crc:int64) (0, 32)` THEN
                ASM_CASES_TAC `crc32:int32 = word 0` THENL [
                  (* CLS_IMPOSSIBLE -> .Lqe_next -> IH *)
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x044d`
                   `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                        read RSP s = word_sub stackpointer (word 56) /\
                        read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                        read R13 s = word_zx cur /\ read R14 s = matched /\
                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
                        q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                        (vm_mem:A->x86state->bool) (st2:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
                    ABBREV_TAC `pc_qe = pc + 0x037e` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x086)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 134 = pc + 1028`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
                    RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
                    TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
                    TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
                    STACK_MAYCHANGE_TAC `5760`;
                    QE_NEXT_AND_IH_TAC `undet:int32` `matched:int64` `st2:A`
                  ];
                  ASM_CASES_TAC `crc32:int32 = word 2` THENL [
                    (* CLS_POSSIBLE -> return 0 (TC_FALSE) *)
                    ASM_REWRITE_TAC[FST; SND] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x0494`
                     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                          read RSP s = word_sub stackpointer (word 56) /\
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
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
                      ABBREV_TAC `pc_qe = pc + 0x037e` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x086)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 134 = pc + 1028`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
                      RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (5--6) THEN
                      RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (7--8) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `5760`;
                      QE_EPILOGUE_TAC
                    ];
                    ASM_CASES_TAC `crc32:int32 = word 3` THENL [
                      (* CLS_UNDETERMINED -> set undet = 1 -> .Lqe_next -> IH *)
                      ASM_REWRITE_TAC[] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x044d`
                       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                            read RSP s = word_sub stackpointer (word 56) /\
                            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                            read R13 s = word_zx cur /\ read R14 s = matched /\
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
                            q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                            (vm_mem:A->x86state->bool) (st2:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
                        ABBREV_TAC `pc_qe = pc + 0x037e` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x086)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 134 = pc + 1028`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
                        RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (5--6) THEN
                        RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (7--8) THEN
                        RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC [9] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
                        TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
                        TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `5760`;
                        QE_NEXT_AND_IH_TAC `word 1:int32` `matched:int64` `st2:A`
                      ];
                      (* CLS_DEFINITE: call .Lq_bsearch_u64(seen, nseen, sl_id cur) -> pc + 0x043d *)
                      ASM_REWRITE_TAC[] THEN
                      ABBREV_TAC `bs_hit:bool = q_bsearch_aux (val (nseen:int64)) seen_fn ((sl_id:int32->int64) (cur:int32)) 0 (val nseen)` THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x043d`
                       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                            read RSP s = word_sub stackpointer (word 56) /\
                            read RAX s = (if bs_hit then word 1 else word 0) /\
                            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                            read R13 s = word_zx cur /\ read R14 s = matched /\
                            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
                            q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                            (vm_mem:A->x86state->bool) (st2:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_SEQUENCE_TAC `pc + 0x0349`
                         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                              read RSP s = word_sub stackpointer (word 64) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x043d) /\
                              read RDI s = seen_ptr /\ read RSI s = nseen /\ read RDX s = sl_id cur /\
                              read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                              read R13 s = word_zx cur /\ read R14 s = matched /\
                              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
                              q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                              (vm_mem:A->x86state->bool) (st2:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
                          FIRST_ASSUM (fun th ->
                            if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                              let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                              STRIP_ASSUME_TAC dth THEN
                              STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                            else fail()) THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN
                          ABBREV_TAC `pc_qe = pc + 0x037e` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x086)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 134 = pc + 1028`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
                          RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (5--6) THEN
                          RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (7--8) THEN
                          RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (9--12) THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                          X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (13--16) THEN
                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                          TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
                          TRY (EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 191 = pc + 1085`] THEN NO_TAC) THEN
                          TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
                          TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
                          STACK_MAYCHANGE_TAC `5760`;
                          (* Call TCALC_X86_Q_BSEARCH_U64_CORRECT *)
                          MP_TAC (SPECL [`pc:num`; `seen_ptr:int64`; `val (nseen:int64)`; `seen_fn:num->int64`;
                                         `(sl_id:int32->int64) (cur:int32)`; `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x043d):int64`]
                                        TCALC_X86_Q_BSEARCH_U64_CORRECT) THEN
                          ASM_REWRITE_TAC[WORD_VAL] THEN
                          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                          REPEAT CONJ_TAC THENL [
                            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                            CONJ_TAC THENL [
                              MATCH_MP_TAC BYTES_LOADED_Q_BSEARCH_U64 THEN ASM_REWRITE_TAC[];
                              X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                              SUBGOAL_THEN `~(seen_ptr:int64 = word 0)` ASSUME_TAC THENL
                              [ASM_CASES_TAC `nseen:int64 = word 0` THENL
                               [POP_ASSUM SUBST_ALL_TAC THEN POP_ASSUM (MP_TAC o REWRITE_RULE[VAL_WORD_0]) THEN ARITH_TAC;
                                LIGHT_MESON_TAC[]]; ALL_TAC] THEN
                              FIRST_ASSUM (MP_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
                                check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN
                              ASM_SIMP_TAC[]
                            ];
                            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                            NORM_STACK_ASSUMS_TAC THEN UNABBREV_TAC "bs_hit" THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
                            QE_VM_PRES_TAC
                          ]
                        ];
                        (* Branch on bs_hit *)
                        ASM_CASES_TAC `bs_hit:bool` THENL [
                          ASM_REWRITE_TAC[] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x044d`
                           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                read RSP s = word_sub stackpointer (word 56) /\
                                read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                                read R13 s = word_zx cur /\ read R14 s = word_add matched (word 1) /\
                                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = undet /\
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
                                q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                                (vm_mem:A->x86state->bool) (st2:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
                            ABBREV_TAC `pc_qe = pc + 0x037e` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x0bf)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 191 = pc + 1085`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (QE_RO_PRES_TAC THEN NO_TAC) THEN
                            TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
                            STACK_MAYCHANGE_TAC `5760`;
                            QE_NEXT_AND_IH_TAC `undet:int32` `word_add (matched:int64) (word 1)` `st2:A`
                          ];
                          (* Not found in seen[] -> return 0 (TC_FALSE) *)
                          ASM_REWRITE_TAC[FST; SND] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x0494`
                           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                read RSP s = word_sub stackpointer (word 56) /\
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
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
                            ABBREV_TAC `pc_qe = pc + 0x037e` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_qe + 0x0bf)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_qe" THEN REWRITE_TAC[ARITH_RULE `(pc + 894) + 191 = pc + 1085`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (3--4) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (QE_VM_PRES_TAC THEN NO_TAC) THEN
                            STACK_MAYCHANGE_TAC `5760`;
                            QE_EPILOGUE_TAC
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

let TCALC_X86_QUERY_EVAL_CORRECT = prove
 (`!(nsteps:num) (pc:num) (vm:int64) (qvm:int64) (g:int64)
   (nodes:int64) (argv:int64) (slots:int64) (seen_ptr:int64)
   (nnodes:num) (nargv:num) (nslots:num) (nseen:int64)
   (fn_deref:int64) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
   (cb_ctx:int64) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
   (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
   (val_fn:int32->int64) (argv_fn:int32->int32)
   (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
   (sl_space:int32->int32) (sl_next:int32->int32)
   (fuel_en:int32) (first_occ:int32) (g_space:int32) (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
   (seen_fn:num->int64)
   (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A) (poss_f:A->int32->int32->int64#A)
   (vm_mem:A->x86state->bool) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
   (ws_frame:x86state->x86state->bool)
   (st:A) (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     let cls_f = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                   sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym in
     (~(~(nseen = word 0) /\ seen_ptr = word 0)
        ==> query_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f
              sl_id sl_space sl_next seen_fn nseen g_space (word 0) (word 0) first_occ st) /\
     val nseen < 2 EXP 62 /\ 8 * val nseen <= 2 EXP 64 /\
     (first_occ = word 0xffffffff \/ val first_occ < nslots) /\
     (!i:int32. val i < nslots ==> sl_next i = word 0xffffffff \/ val (sl_next i) < nslots) /\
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
               (q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s ==>
                q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s')) /\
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
        nonoverlapping (slot_opened, 4 * val nsl) (word_add vm (word 144), 8)) /\
     (~(seen_ptr = word 0) ==>
        nonoverlapping (seen_ptr, 8 * val nseen) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (seen_ptr, 8 * val nseen) (word_add vm (word 144), 8))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x037e) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
                vm_mem st s)
           (\s. let res = query_eval_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f
                            sl_id sl_space sl_next seen_ptr seen_fn nseen g_space first_occ st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND res) s)
           (query_eval_write_frame stackpointer vm ws_frame)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[query_eval_spec; query_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let QE_VM_PRES_E =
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
  ASM_CASES_TAC `~(nseen:int64 = word 0) /\ seen_ptr:int64 = word 0` THENL [
    (* Invalid seen list -> return 0 (TC_FALSE) *)
    FIRST_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0494`
     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
          read RSP s = word_sub stackpointer (word 56) /\
          read RAX s = word 0 /\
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
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_qe = pc + 0x037e` THEN
      X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--14) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (15--16) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (17--18) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (QE_VM_PRES_E THEN NO_TAC) THEN
      STACK_MAYCHANGE_TAC `5760`;
      MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `word 0:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                    TCALC_X86_QUERY_EVAL_EPILOGUE) THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC BYTES_LOADED_Q_QUERY_EVAL THEN ASM_REWRITE_TAC[];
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
    (* Valid seen list -> enter loop at pc + 0x03ba *)
    SUBGOAL_THEN `nseen:int64 = word 0 \/ ~(seen_ptr:int64 = word 0)` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x03ba`
     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
          read RSP s = word_sub stackpointer (word 56) /\
          read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
          read R13 s = word_zx first_occ /\ read R14 s = word 0 /\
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
          q_guard_query_ro_mem vm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym seen_ptr nseen seen_fn s /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      (let STEP_INIT_TAC extra =
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_QUERY_EVAL) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_query_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `q_guard_query_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_qe = pc + 0x037e` THEN
        X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (1--14) THEN
        extra THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_qe" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (Q_RO_PRES_STACK_TAC `5760` THEN NO_TAC) THEN
        TRY (QE_VM_PRES_E THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `5760` in
      ASM_CASES_TAC `nseen:int64 = word 0` THENL [
        STEP_INIT_TAC
          (RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC [15]);
        SUBGOAL_THEN `~(seen_ptr:int64 = word 0)` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
        STEP_INIT_TAC
          (RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC (15--16) THEN
           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_QUERY_EVAL_EXEC [17])
      ]);
      MP_TAC (SPECL
        [`nsteps:num`; `pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
         `nodes:int64`; `argv:int64`; `slots:int64`; `seen_ptr:int64`;
         `nnodes:num`; `nargv:num`; `nslots:num`; `nseen:int64`;
         `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
         `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
         `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
         `sl_space:int32->int32`; `sl_next:int32->int32`;
         `fuel_en:int32`; `first_occ:int32`; `g_space:int32`; `g_pat:int32`; `g_pat_wild:int32`; `g_wild_sym:int32`;
         `seen_fn:num->int64`;
         `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`; `poss_f:A->int32->int32->int64#A`;
         `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
         `ws_frame:x86state->x86state->bool`;
         `word 0:int32`; `word 0:int64`; `first_occ:int32`; `st:A`;
         `stackpointer:int64`; `returnaddress:int64`;
         `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
        TCALC_X86_QUERY_EVAL_LOOP) THEN
      ASM_REWRITE_TAC[query_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_SIMP_TAC[]; IH_ENSURES_TAC]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_QUERY_EVAL_CORRECT (off=0x37e, 293B) + POSSIBLE_REFUTES_BEATS_UNDET\n%!";;
