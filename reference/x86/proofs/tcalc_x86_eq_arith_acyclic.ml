(* ========================================================================= *)
(* HOL Light machine-code verification of arithmetic evaluation and Huet     *)
(* 3-color acyclicity checking in build/tcalc_x86_eq.o:                      *)
(*   - Slice 10: .Leq_eval_arith [0x030b .. 0x03e3) (216 bytes)              *)
(*   - Slice 12: .Leq_acyclic    [0x0418 .. 0x0628) (528 bytes)              *)
(* Composes TCALC_X86_EQ_DEREF_CORRECT and TCALC_X86_EQ_FUEL_TICK_CORRECT.   *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Slice 10: .Leq_eval_arith [0x030b .. 0x03e3) (216 bytes)                  *)
(* ========================================================================= *)

let tcalc_x86_eq_eval_arith_mc =
  assert_elf_slice "tcalc_x86_eq_eval_arith_mc" tcalc_x86_core_object 0x030b
[
  0x53;                                     (* 0x030b (+0x000): push   %rbx *)
  0x55;                                     (* 0x030c (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x030d (+0x002): push   %r12 *)
  0x48; 0x89; 0xfb;                         (* 0x030f (+0x004): mov    %rdi,%rbx *)
  0x89; 0xf5;                               (* 0x0312 (+0x007): mov    %esi,%ebp *)
  0x49; 0x89; 0xd4;                         (* 0x0314 (+0x009): mov    %rdx,%r12 *)
  0x89; 0xe8;                               (* 0x0317 (+0x00c): mov    %ebp,%eax *)
  0x48; 0x8d; 0x0c; 0x80;                   (* 0x0319 (+0x00e): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                   (* 0x031d (+0x012): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                         (* 0x0321 (+0x016): add    (%rbx),%rcx *)
  0x80; 0x39; 0x00;                         (* 0x0324 (+0x019): cmpb   $0x0,(%rcx) *)
  0x75; 0x7d;                               (* 0x0327 (+0x01c): jne    0x3a6 (+0x09b) *)
  0x83; 0x79; 0x04; 0x02;                   (* 0x0329 (+0x01e): cmpl   $0x2,0x4(%rcx) *)
  0x75; 0x77;                               (* 0x032d (+0x022): jne    0x3a6 (+0x09b) *)
  0x8b; 0x83; 0xb4; 0x00; 0x00; 0x00;       (* 0x032f (+0x024): mov    0xb4(%rbx),%eax *)
  0x83; 0xf8; 0xff;                         (* 0x0335 (+0x02a): cmp    $0xffffffff,%eax *)
  0x74; 0x6c;                               (* 0x0338 (+0x02d): je     0x3a6 (+0x09b) *)
  0x3b; 0x41; 0x18;                         (* 0x033a (+0x02f): cmp    0x18(%rcx),%eax *)
  0x75; 0x67;                               (* 0x033d (+0x032): jne    0x3a6 (+0x09b) *)
  0x8b; 0x41; 0x08;                         (* 0x033f (+0x034): mov    0x8(%rcx),%eax *)
  0x48; 0x8b; 0x53; 0x08;                   (* 0x0342 (+0x037): mov    0x8(%rbx),%rdx *)
  0x8b; 0x34; 0x82;                         (* 0x0346 (+0x03b): mov    (%rdx,%rax,4),%esi *)
  0x8b; 0x6c; 0x82; 0x04;                   (* 0x0349 (+0x03e): mov    0x4(%rdx,%rax,4),%ebp *)
  0x48; 0x89; 0xdf;                         (* 0x034d (+0x042): mov    %rbx,%rdi *)
  0xe8; 0xd3; 0xfc; 0xff; 0xff;             (* 0x0350 (+0x045): call   0x0028 (.Leq_deref) *)
  0x89; 0xc0;                               (* 0x0355 (+0x04a): mov    %eax,%eax *)
  0x48; 0x8d; 0x0c; 0x80;                   (* 0x0357 (+0x04c): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                   (* 0x035b (+0x050): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                         (* 0x035f (+0x054): add    (%rbx),%rcx *)
  0x80; 0x39; 0x01;                         (* 0x0362 (+0x057): cmpb   $0x1,(%rcx) *)
  0x75; 0x75;                               (* 0x0365 (+0x05a): jne    0x3dc (+0x0d1) *)
  0x4c; 0x8b; 0x41; 0x18;                   (* 0x0367 (+0x05c): mov    0x18(%rcx),%r8 *)
  0x41; 0x50;                               (* 0x036b (+0x060): push   %r8 *)
  0x48; 0x83; 0xec; 0x08;                   (* 0x036d (+0x062): sub    $0x8,%rsp *)
  0x48; 0x89; 0xdf;                         (* 0x0371 (+0x066): mov    %rbx,%rdi *)
  0x89; 0xee;                               (* 0x0374 (+0x069): mov    %ebp,%esi *)
  0xe8; 0xad; 0xfc; 0xff; 0xff;             (* 0x0376 (+0x06b): call   0x0028 (.Leq_deref) *)
  0x48; 0x83; 0xc4; 0x08;                   (* 0x037b (+0x070): add    $0x8,%rsp *)
  0x41; 0x58;                               (* 0x037f (+0x074): pop    %r8 *)
  0x89; 0xc0;                               (* 0x0381 (+0x076): mov    %eax,%eax *)
  0x48; 0x8d; 0x0c; 0x80;                   (* 0x0383 (+0x078): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                   (* 0x0387 (+0x07c): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                         (* 0x038b (+0x080): add    (%rbx),%rcx *)
  0x80; 0x39; 0x01;                         (* 0x038e (+0x083): cmpb   $0x1,(%rcx) *)
  0x75; 0x49;                               (* 0x0391 (+0x086): jne    0x3dc (+0x0d1) *)
  0x4c; 0x03; 0x41; 0x18;                   (* 0x0393 (+0x088): add    0x18(%rcx),%r8 *)
  0x70; 0x3a;                               (* 0x0397 (+0x08c): jo     0x3d3 (+0x0c8) *)
  0x4d; 0x89; 0x04; 0x24;                   (* 0x0399 (+0x08e): mov    %r8,(%r12) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x039d (+0x092): mov    $0x1,%rax *)
  0xeb; 0x38;                               (* 0x03a4 (+0x099): jmp    0x3de (+0x0d3) *)
  0x48; 0x89; 0xdf;                         (* 0x03a6 (+0x09b): mov    %rbx,%rdi *)
  0x89; 0xee;                               (* 0x03a9 (+0x09e): mov    %ebp,%esi *)
  0xe8; 0x78; 0xfc; 0xff; 0xff;             (* 0x03ab (+0x0a0): call   0x0028 (.Leq_deref) *)
  0x89; 0xc0;                               (* 0x03b0 (+0x0a5): mov    %eax,%eax *)
  0x48; 0x8d; 0x0c; 0x80;                   (* 0x03b2 (+0x0a7): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                   (* 0x03b6 (+0x0ab): shl    $0x3,%rcx *)
  0x48; 0x03; 0x0b;                         (* 0x03ba (+0x0af): add    (%rbx),%rcx *)
  0x80; 0x39; 0x01;                         (* 0x03bd (+0x0b2): cmpb   $0x1,(%rcx) *)
  0x75; 0x1a;                               (* 0x03c0 (+0x0b5): jne    0x3dc (+0x0d1) *)
  0x48; 0x8b; 0x41; 0x18;                   (* 0x03c2 (+0x0b7): mov    0x18(%rcx),%rax *)
  0x49; 0x89; 0x04; 0x24;                   (* 0x03c6 (+0x0bb): mov    %rax,(%r12) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x03ca (+0x0bf): mov    $0x1,%rax *)
  0xeb; 0x0b;                               (* 0x03d1 (+0x0c6): jmp    0x3de (+0x0d3) *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff; (* 0x03d3 (+0x0c8): mov    $-1,%rax *)
  0xeb; 0x02;                               (* 0x03da (+0x0cf): jmp    0x3de (+0x0d3) *)
  0x31; 0xc0;                               (* 0x03dc (+0x0d1): xor    %eax,%eax *)
  0x41; 0x5c;                               (* 0x03de (+0x0d3): pop    %r12 *)
  0x5d;                                     (* 0x03e0 (+0x0d5): pop    %rbp *)
  0x5b;                                     (* 0x03e1 (+0x0d6): pop    %rbx *)
  0xc3                                      (* 0x03e2 (+0x0d7): ret *)
];;

let TCALC_X86_EQ_EVAL_ARITH_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_eval_arith_mc;;
let BYTES_LOADED_EQ_EVAL_ARITH =
  prove_eq_slice_loaded 0x030b tcalc_x86_eq_eval_arith_mc;;

let eq_is_rule_plus = new_definition
 `eq_is_rule_plus (kind_fn:int32->byte) (nargs_fn:int32->int32)
                  (val_fn:int32->int64) (plus_sym:int32) (t:int32) <=>
    kind_fn t = word 0 /\ nargs_fn t = word 2 /\
    ~(plus_sym = word 0xffffffff) /\ word_zx (val_fn t) = plus_sym`;;

let eq_i64_add_ovf = new_definition
 `eq_i64_add_ovf (a:int64) (b:int64) <=> ~(ival a + ival b = ival (word_add a b))`;;

let eq_eval_arith_spec = new_definition
 `eq_eval_arith_spec (nnodes:int32) (kind_fn:int32->byte) (nargs_fn:int32->int32)
                     (args_fn:int32->int32) (val_fn:int32->int64) (argv_fn:int32->int32)
                     (bind_p:int64) (env_p:int64) (capbind:int32) (capenv:int32)
                     (bind_fn:num->int32) (env_fn:num->int32) (plus_sym:int32)
                     (t:int32) (out0:int64) =
    let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
    if eq_is_rule_plus kind_fn nargs_fn val_fn plus_sym t then
      let a = df (argv_fn (args_fn t)) in
      if ~(kind_fn a = word 1) then (word 0:int64, out0)
      else
        let b = df (argv_fn (word_add (args_fn t) (word 1))) in
        if ~(kind_fn b = word 1) then (word 0:int64, out0)
        else if eq_i64_add_ovf (val_fn a) (val_fn b) then (word 0xffffffffffffffff:int64, out0)
        else (word 1:int64, word_add (val_fn a) (val_fn b))
    else
      let u = df t in
      if kind_fn u = word 1 then (word 1:int64, val_fn u)
      else (word 0:int64, out0)`;;

let EQ_WORD_ADD_4_MUL_4 = prove
 (`!(p:int64) (a:int32).
     val a + 1 < 2 EXP 32
     ==> word_add (word_add p (word (4 * val (word_zx a:int64)))) (word 4) =
         word_add p (word (4 * val (word_add a (word 1))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_32] THEN
  SUBGOAL_THEN `(val (a:int32) + 1) MOD 2 EXP 32 = val a + 1` SUBST1_TAC THENL
  [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
   REWRITE_TAC[ARITH_RULE `4 * (n + 1) = 4 * n + 4`; WORD_ADD] THEN CONV_TAC WORD_RULE]);;

let TCALC_X86_EQ_EVAL_ARITH_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x030b)) tcalc_x86_eq_eval_arith_mc /\
            read RIP s = word (pc + 0x03de) /\
            read RSP s = word_sub stackpointer (word 24) /\
            read RAX s = rv /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = rv /\
            read RBX s = rbx0 /\ read RBP s = rbp0 /\ read R12 s = r12_0)
       (MAYCHANGE [RIP; RSP; RBX; RBP; R12] ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_ea = pc + 0x030b` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x0d3)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN REWRITE_TAC[ARITH_RULE `(pc + 779) + 211 = pc + 990`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let TCALC_X86_EQ_EVAL_ARITH_ATOM = prove
 (`!pc vm nodes argv bind_p env_p out nnodes nargv capbind capenv
     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn
     t out0 rbx0 rbp0 r12_0 stackpointer returnaddress.
     val t < val nnodes /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (word pc, 5475) (out, 8) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (out, 8) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (vm, 232) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (nodes, 40 * val nnodes) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (argv, 4 * nargv) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (bind_p, 4 * val capbind) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (env_p, 4 * val capenv)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x03a6) /\
                read RSP s = word_sub stackpointer (word 24) /\
                read RBX s = vm /\ read RBP s = word_zx t /\ read R12 s = out /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 out) s = out0 /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s)
           (\s. let u = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn t in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\ read R12 s = r12_0 /\
                read RAX s = (if kind_fn u = word 1 then word 1 else word 0) /\
                read (memory :> bytes64 out) s = (if kind_fn u = word 1 then val_fn u else out0))
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48);
                       memory :> bytes (out, 8)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
  ABBREV_TAC `u:int32 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn t` THEN
  SUBGOAL_THEN `val (u:int32) < val (nnodes:int32)` ASSUME_TAC THENL
  [EXPAND_TAC "u" THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x03b0`
   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
        read RSP s = word_sub stackpointer (word 24) /\
        read RBX s = vm /\ read R12 s = out /\ read RAX s = word_zx u /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 out) s = out0 /\
        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x0028`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 32) /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0x03b0) /\
          read RDI s = vm /\ read ESI s = t /\
          read RBX s = vm /\ read R12 s = out /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 out) s = out0 /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_EVAL_ARITH) THEN
      ABBREV_TAC `pc_ea = pc + 0x030b` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x09b)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN REWRITE_TAC[ARITH_RULE `(pc + 779) + 155 = pc + 934`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (1--3) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      TRY_CONJS_TAC [
        PRESERVE_EQ_BYTES_TAC;
        EXPAND_TAC "pc_ea" THEN WORD_PC_TAC;
        EXPAND_TAC "pc_ea" THEN REWRITE_TAC[ARITH_RULE `(pc + 779) + 165 = pc + 944`];
        PRESERVE_REG32_TAC ESI;
        ALL_TAC
      ] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (STACK_MAYCHANGE_TAC `48` THEN NO_TAC) THEN
      TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
           TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
           RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
           FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o
             check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN
           ASM_SIMP_TAC[] THEN NO_TAC) THEN
      REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
      TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN
      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o
        check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                     `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                     `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                     `bind_fn:num->int32`; `env_fn:num->int32`; `t:int32`;
                     `word_sub (stackpointer:int64) (word 32)`; `word (pc + 0x03b0):int64`]
                    TCALC_X86_EQ_DEREF_CORRECT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC BYTES_LOADED_EQ_DEREF THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s1 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; READ_COMPONENT_COMPOSE] THEN
                     PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
      ]
    ];
    (* Check kind_fn u = 1, store val_fn u to *out, epilogue *)
    ENSURES_SEQUENCE_TAC `pc + 0x03de`
     `\s. bytes_loaded s (word (pc + 0x030b)) tcalc_x86_eq_eval_arith_mc /\
          read RSP s = word_sub stackpointer (word 24) /\
          read RAX s = (if kind_fn u = word 1 then word 1 else word 0) /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 out) s = (if kind_fn u = word 1 then val_fn u else out0)` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_EVAL_ARITH) THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
          let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
          STRIP_ASSUME_TAC d THEN
          STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (u:int32) < val (nnodes:int32)`))
        else fail()) THEN
      ABBREV_TAC `pc_ea = pc + 0x030b` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x0a5)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN REWRITE_TAC[ARITH_RULE `(pc + 779) + 165 = pc + 944`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (1--6) THEN
      ASM_CASES_TAC `kind_fn (u:int32) = (word 1:byte)` THENL [
        ASM_REWRITE_TAC[] THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (7--10) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_eval_arith_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
             SUBGOAL_THEN `nonoverlapping (word (pc + 779):int64, 216) (out:int64, 8)` ASSUME_TAC THENL
             [NONOVERLAPPING_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `tcalc_x86_eq_eval_arith_mc`)) (concl th))) THEN
             REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_eval_arith_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[] THEN NO_TAC) THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `48`;
        ASM_REWRITE_TAC[] THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC [7] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s7 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`;
                     `if kind_fn (u:int32) = (word 1:byte) then (word 1:int64) else (word 0:int64)`]
                    TCALC_X86_EQ_EVAL_ARITH_EPILOGUE) THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

let TCALC_X86_EQ_EVAL_ARITH_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p out nnodes nargv capbind capenv plus_sym
     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn
     t out0 rbx0 rbp0 r12_0 stackpointer returnaddress.
     val t < val nnodes /\ nargv < 2 EXP 32 /\
     (!u:int32. val u < val nnodes /\ kind_fn u = word 0 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     nonoverlapping (word pc, 5475) (word_sub stackpointer (word 48), 56) /\
     nonoverlapping (word pc, 5475) (out, 8) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (out, 8) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (vm, 232) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (nodes, 40 * val nnodes) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (argv, 4 * nargv) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (bind_p, 4 * val capbind) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (env_p, 4 * val capenv)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x030b) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read ESI s = t /\ read RDX s = out /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\ read R12 s = r12_0 /\
                read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                read (memory :> bytes64 out) s = out0 /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s)
           (\s. let res = eq_eval_arith_spec nnodes kind_fn nargs_fn args_fn val_fn argv_fn
                            bind_p env_p capbind capenv bind_fn env_fn plus_sym t out0 in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\ read R12 s = r12_0 /\
                read RAX s = FST res /\
                read (memory :> bytes64 out) s = SND res)
           (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48);
                       memory :> bytes (out, 8)] ,,
            MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[eq_eval_arith_spec; LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
  let EA_EPILOGUE_DISCHARGE rv_tm =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; rv_tm]
                  TCALC_X86_EQ_EVAL_ARITH_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
    ] in
  let EA_PRESERVE_FRAME =
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (STACK_MAYCHANGE_TAC `48` THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
         TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN
         ASM_SIMP_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
    TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
    FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o
      check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN
    ASM_SIMP_TAC[] in
  ASM_CASES_TAC `eq_is_rule_plus kind_fn nargs_fn val_fn plus_sym t` THENL [
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_is_rule_plus]) THEN
    SUBGOAL_THEN `val ((args_fn:int32->int32) (t:int32)) + 2 <= nargv /\ val (args_fn t) < nargv /\
                  val (word_add (args_fn t) (word 1)) < nargv` STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN `val ((args_fn:int32->int32) (t:int32)) + val ((nargs_fn:int32->int32) t) <= nargv` MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
     ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32; VAL_WORD_ADD; VAL_WORD_1] THEN
     CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
     SUBGOAL_THEN `(val ((args_fn:int32->int32) (t:int32)) + 1) MOD 2 EXP 32 = val (args_fn t) + 1` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
    ABBREV_TAC `t0:int32 = (argv_fn:int32->int32) ((args_fn:int32->int32) (t:int32))` THEN
    ABBREV_TAC `t1:int32 = (argv_fn:int32->int32) (word_add ((args_fn:int32->int32) (t:int32)) (word 1))` THEN
    ABBREV_TAC `a:int32 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn t0` THEN
    ABBREV_TAC `b:int32 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn t1` THEN
    SUBGOAL_THEN `val (t0:int32) < val (nnodes:int32) /\ val (t1:int32) < val nnodes` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [
       EXPAND_DROP_TAC "t0" THEN ASM_SIMP_TAC[];
       EXPAND_DROP_TAC "t1" THEN ASM_SIMP_TAC[]
     ]; ALL_TAC] THEN
    SUBGOAL_THEN `val (a:int32) < val (nnodes:int32) /\ val (b:int32) < val nnodes` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [
       EXPAND_DROP_TAC "a" THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_SIMP_TAC[];
       EXPAND_DROP_TAC "b" THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_SIMP_TAC[]
     ]; ALL_TAC] THEN
    (* Step 1: check plus header & call deref(t0) -> pc + 0x0355 *)
    ENSURES_SEQUENCE_TAC `pc + 0x0355`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 24) /\
          read RBX s = vm /\ read RBP s = word_zx t1 /\ read R12 s = out /\
          read RAX s = word_zx a /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 out) s = out0 /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x0028`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 32) /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0x0355) /\
            read RDI s = vm /\ read ESI s = t0 /\
            read RBX s = vm /\ read RBP s = word_zx t1 /\ read R12 s = out /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 out) s = out0 /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s` THEN
      CONJ_TAC THENL [
        GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
        ENSURES_INIT_TAC "s0" THEN
        EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_EVAL_ARITH) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
            let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
            STRIP_ASSUME_TAC d THEN
            STRIP_ASSUME_TAC (MP (SPEC `t:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (t:int32) < val (nnodes:int32)`)) THEN
            ASSUME_TAC (MP (SPEC `(args_fn:int32->int32) (t:int32)` (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val ((args_fn:int32->int32) (t:int32)) < nargv`)) THEN
            ASSUME_TAC (MP (SPEC `word_add ((args_fn:int32->int32) (t:int32)) (word 1)` (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (word_add ((args_fn:int32->int32) (t:int32)) (word 1)) < nargv`))
          else fail()) THEN
        ABBREV_TAC `pc_ea = pc + 0x030b` THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (1--12) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (13--14) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (15--17) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (18--19) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        SUBGOAL_THEN
          `read (memory :> bytes32 (word_add (word_add (argv:int64) (word (4 * val (word_zx ((args_fn:int32->int32) (t:int32)):int64)))) (word 4))) s19 = t1 /\
           read (memory :> bytes32 (word_add argv (word (4 * val (word_zx (args_fn t):int64) + 4)))) s19 = t1 /\
           read (memory :> bytes32 (word_add argv (word (4 * val (args_fn t) + 4)))) s19 = t1`
          STRIP_ASSUME_TAC THENL
        [SUBGOAL_THEN `word_add (word_add (argv:int64) (word (4 * val (word_zx ((args_fn:int32->int32) (t:int32)):int64)))) (word 4) =
                       word_add argv (word (4 * val (word_add (args_fn t) (word 1)))) /\
                       word_add argv (word (4 * val (word_zx (args_fn t):int64) + 4)) =
                       word_add argv (word (4 * val (word_add (args_fn t) (word 1)))) /\
                       word_add argv (word (4 * val (args_fn t) + 4)) =
                       word_add argv (word (4 * val (word_add (args_fn t) (word 1))))`
           (fun th -> REWRITE_TAC[th]) THENL
         [CONJ_TAC THENL
          [MATCH_MP_TAC EQ_WORD_ADD_4_MUL_4 THEN ASM_ARITH_TAC;
           REWRITE_TAC[VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_32] THEN
           SUBGOAL_THEN `(val ((args_fn:int32->int32) (t:int32)) + 1) MOD 2 EXP 32 = val (args_fn t) + 1` SUBST1_TAC THENL
           [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
            REWRITE_TAC[ARITH_RULE `4 * (n + 1) = 4 * n + 4`]]];
          EXPAND_DROP_TAC "t1" THEN ASM_SIMP_TAC[]]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (20--25) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
        TRY_CONJS_TAC [
          PRESERVE_EQ_BYTES_TAC;
          EXPAND_TAC "pc_ea" THEN WORD_PC_TAC;
          EXPAND_TAC "pc_ea" THEN REWRITE_TAC[ARITH_RULE `(pc + 779) + 74 = pc + 853`];
          PRESERVE_REG32_TAC ESI;
          ALL_TAC
        ] THEN
        EA_PRESERVE_FRAME;
        MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                       `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                       `bind_fn:num->int32`; `env_fn:num->int32`; `t0:int32`;
                       `word_sub (stackpointer:int64) (word 32)`; `word (pc + 0x0355):int64`]
                      TCALC_X86_EQ_DEREF_CORRECT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC BYTES_LOADED_EQ_DEREF THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `read memory s1 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; READ_COMPONENT_COMPOSE] THEN
                       PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
        ]
      ];
      (* Check kind_fn a = 1 *)
      ASM_CASES_TAC `kind_fn (a:int32) = (word 1:byte)` THENL [
        ASM_REWRITE_TAC[] THEN
        (* Step 2: push val_fn a, call deref(t1) -> pc + 0x037b *)
        ENSURES_SEQUENCE_TAC `pc + 0x037b`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 40) /\
              read RBX s = vm /\ read R12 s = out /\ read RAX s = word_zx b /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = val_fn a /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 out) s = out0 /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x0028`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 48) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0x037b) /\
                read RDI s = vm /\ read ESI s = t1 /\
                read RBX s = vm /\ read R12 s = out /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = val_fn a /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 out) s = out0 /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_EVAL_ARITH) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                STRIP_ASSUME_TAC d THEN
                STRIP_ASSUME_TAC (MP (SPEC `a:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (a:int32) < val (nnodes:int32)`))
              else fail()) THEN
            ABBREV_TAC `pc_ea = pc + 0x030b` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x04a)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN REWRITE_TAC[ARITH_RULE `(pc + 779) + 74 = pc + 853`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (1--6) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (7--12) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            TRY_CONJS_TAC [
              PRESERVE_EQ_BYTES_TAC;
              EXPAND_TAC "pc_ea" THEN WORD_PC_TAC;
              EXPAND_TAC "pc_ea" THEN REWRITE_TAC[ARITH_RULE `(pc + 779) + 112 = pc + 891`];
              PRESERVE_REG32_TAC ESI;
              ALL_TAC
            ] THEN
            EA_PRESERVE_FRAME;
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                           `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                           `bind_fn:num->int32`; `env_fn:num->int32`; `t1:int32`;
                           `word_sub (stackpointer:int64) (word 48)`; `word (pc + 0x037b):int64`]
                          TCALC_X86_EQ_DEREF_CORRECT) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC BYTES_LOADED_EQ_DEREF THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `read memory s1 = read memory s0`
                (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; READ_COMPONENT_COMPOSE] THEN
                           PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
            ]
          ];
          (* Check kind_fn b = 1 and overflow *)
          ENSURES_SEQUENCE_TAC `pc + 0x03de`
           `\s. bytes_loaded s (word (pc + 0x030b)) tcalc_x86_eq_eval_arith_mc /\
                read RSP s = word_sub stackpointer (word 24) /\
                read RAX s = (if ~(kind_fn b = word 1) then word 0
                              else if eq_i64_add_ovf (val_fn a) (val_fn b) then word 0xffffffffffffffff
                              else word 1) /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 out) s =
                  (if ~(kind_fn b = word 1) \/ eq_i64_add_ovf (val_fn a) (val_fn b) then out0
                   else word_add (val_fn a) (val_fn b))` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_EVAL_ARITH) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                STRIP_ASSUME_TAC d THEN
                STRIP_ASSUME_TAC (MP (SPEC `b:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (b:int32) < val (nnodes:int32)`))
              else fail()) THEN
            ABBREV_TAC `pc_ea = pc + 0x030b` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x070)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN REWRITE_TAC[ARITH_RULE `(pc + 779) + 112 = pc + 891`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (1--8) THEN
            ASM_CASES_TAC `kind_fn (b:int32) = (word 1:byte)` THENL [
              ASM_REWRITE_TAC[] THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (9--10) THEN
              ASM_CASES_TAC `eq_i64_add_ovf (val_fn (a:int32)) (val_fn (b:int32))` THENL [
                ASM_REWRITE_TAC[] THEN
                RESOLVE_RIP_TAC[GSYM eq_i64_add_ovf] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (11--12) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN `read memory s12 = read memory s0`
                  (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                ASM_REWRITE_TAC[] THEN
                RESOLVE_RIP_TAC[GSYM eq_i64_add_ovf] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (11--13) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EQ_BYTES_TAC THEN NO_TAC) THEN
                TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC THEN NO_TAC) THEN
                TRY (REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_eval_arith_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
                     SUBGOAL_THEN `nonoverlapping (word (pc + 779):int64, 216) (out:int64, 8)` ASSUME_TAC THENL
                     [NONOVERLAPPING_TAC; ALL_TAC] THEN
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                     FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `tcalc_x86_eq_eval_arith_mc`)) (concl th))) THEN
                     REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_eval_arith_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[] THEN NO_TAC) THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `48`)) THEN REWRITE_TAC (stack_frame_rews `48`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                STACK_MAYCHANGE_TAC `48`
              ];
              ASM_REWRITE_TAC[] THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC [9] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `read memory s9 = read memory s0`
                (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
              REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC
            ];
            COND_CASES_TAC THENL [
              ASM_REWRITE_TAC[FST; SND] THEN EA_EPILOGUE_DISCHARGE `word 0:int64`;
              COND_CASES_TAC THENL [
                ASM_REWRITE_TAC[FST; SND] THEN EA_EPILOGUE_DISCHARGE `word 0xffffffffffffffff:int64`;
                ASM_REWRITE_TAC[FST; SND] THEN EA_EPILOGUE_DISCHARGE `word 1:int64`
              ]
            ]
          ]
        ];
        (* kind_fn a <> 1 -> xor eax,eax -> epilogue *)
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x03de`
         `\s. bytes_loaded s (word (pc + 0x030b)) tcalc_x86_eq_eval_arith_mc /\
              read RSP s = word_sub stackpointer (word 24) /\
              read RAX s = word 0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 out) s = out0` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_EVAL_ARITH) THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
              let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
              STRIP_ASSUME_TAC d THEN
              STRIP_ASSUME_TAC (MP (SPEC `a:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (a:int32) < val (nnodes:int32)`))
            else fail()) THEN
          ABBREV_TAC `pc_ea = pc + 0x030b` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x04a)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN REWRITE_TAC[ARITH_RULE `(pc + 779) + 74 = pc + 853`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (1--6) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC [7] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `read memory s7 = read memory s0`
            (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded]) THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
          EA_EPILOGUE_DISCHARGE `word 0:int64`
        ]
      ]
    ];
    (* Not rule-plus: jump to .Leq_ea_atom (pc + 0x03a6) -> TCALC_X86_EQ_EVAL_ARITH_ATOM *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x03a6`
     `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
          read RSP s = word_sub stackpointer (word 24) /\
          read RBX s = vm /\ read RBP s = word_zx t /\ read R12 s = out /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 out) s = out0 /\
          eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
          eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s` THEN
    CONJ_TAC THENL [
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_EVAL_ARITH) THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
          let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
          STRIP_ASSUME_TAC d THEN
          STRIP_ASSUME_TAC (MP (SPEC `t:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (t:int32) < val (nnodes:int32)`))
        else fail()) THEN
      ABBREV_TAC `pc_ea = pc + 0x030b` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (1--12) THEN
      (let FINISH_TO_ATOM =
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        TRY_CONJS_TAC [
          PRESERVE_EQ_BYTES_TAC;
          EXPAND_TAC "pc_ea" THEN WORD_PC_TAC;
          ALL_TAC
        ] THEN
        EA_PRESERVE_FRAME in
      ASM_CASES_TAC `kind_fn (t:int32) = (word 0:byte)` THENL [
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (13--14) THEN
        ASM_CASES_TAC `nargs_fn (t:int32) = (word 2:int32)` THENL [
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (15--17) THEN
          ASM_CASES_TAC `plus_sym:int32 = word 0xffffffff` THENL [
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            FINISH_TO_ATOM;
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            SUBGOAL_THEN `~(word_zx ((val_fn:int32->int64) t):int32 = plus_sym)` ASSUME_TAC THENL
            [UNDISCH_TAC `~eq_is_rule_plus kind_fn nargs_fn val_fn plus_sym t` THEN
             REWRITE_TAC[eq_is_rule_plus] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_EVAL_ARITH_EXEC (18--19) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            FINISH_TO_ATOM
          ];
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN FINISH_TO_ATOM
        ];
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        FINISH_TO_ATOM
      ]);
      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                     `out:int64`; `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                     `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                     `bind_fn:num->int32`; `env_fn:num->int32`; `t:int32`; `out0:int64`;
                     `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `stackpointer:int64`; `returnaddress:int64`]
                    TCALC_X86_EQ_EVAL_ARITH_ATOM) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[FST; SND]
      ]
    ]
  ]);;

(* ========================================================================= *)
(* Slice 12: .Leq_acyclic [0x0418 .. 0x0628) (528 bytes)                     *)
(* Huet (1976) 3-color DFS over trail[entry_mark .. ntrail).                 *)
(* ========================================================================= *)

let tcalc_x86_eq_acyclic_mc =
  assert_elf_slice "tcalc_x86_eq_acyclic_mc" tcalc_x86_core_object 0x0418
[
  0x53;                                     (* 0x0418 (+0x000): push   %rbx *)
  0x55;                                     (* 0x0419 (+0x001): push   %rbp *)
  0x41; 0x54;                               (* 0x041a (+0x002): push   %r12 *)
  0x41; 0x55;                               (* 0x041c (+0x004): push   %r13 *)
  0x41; 0x56;                               (* 0x041e (+0x006): push   %r14 *)
  0x41; 0x57;                               (* 0x0420 (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x08;                   (* 0x0422 (+0x00a): sub    $0x8,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0x0426 (+0x00e): mov    %rdi,%rbx *)
  0x49; 0x89; 0xf4;                         (* 0x0429 (+0x011): mov    %rsi,%r12 *)
  0x4c; 0x8b; 0x6b; 0x70;                   (* 0x042c (+0x014): mov    0x70(%rbx),%r13 *)
  0x4d; 0x39; 0xec;                         (* 0x0430 (+0x018): cmp    %r13,%r12 *)
  0x0f; 0x83; 0xba; 0x01; 0x00; 0x00;       (* 0x0433 (+0x01b): jae    0x5f3 (+0x1db) *)
  0x8b; 0x83; 0xa8; 0x00; 0x00; 0x00;       (* 0x0439 (+0x021): mov    0xa8(%rbx),%eax *)
  0x83; 0xf8; 0xfd;                         (* 0x043f (+0x027): cmp    $0xfffffffd,%eax *)
  0x0f; 0x83; 0xca; 0x01; 0x00; 0x00;       (* 0x0442 (+0x02a): jae    0x612 (+0x1fa) *)
  0x8d; 0x68; 0x01;                         (* 0x0448 (+0x030): lea    0x1(%rax),%ebp *)
  0x83; 0xc0; 0x02;                         (* 0x044b (+0x033): add    $0x2,%eax *)
  0x89; 0x83; 0xa8; 0x00; 0x00; 0x00;       (* 0x044e (+0x036): mov    %eax,0xa8(%rbx) *)
  0x4c; 0x8b; 0x3b;                         (* 0x0454 (+0x03c): mov    (%rbx),%r15 *)
  0x4d; 0x39; 0xec;                         (* 0x0457 (+0x03f): cmp    %r13,%r12 *)
  0x0f; 0x83; 0x93; 0x01; 0x00; 0x00;       (* 0x045a (+0x042): jae    0x5f3 (+0x1db) *)
  0x48; 0x8b; 0x43; 0x20;                   (* 0x0460 (+0x048): mov    0x20(%rbx),%rax *)
  0x42; 0x83; 0x7c; 0xe0; 0x04; 0x00;       (* 0x0464 (+0x04c): cmpl   $0x0,0x4(%rax,%r12,8) *)
  0x0f; 0x85; 0x7b; 0x01; 0x00; 0x00;       (* 0x046a (+0x052): jne    0x5eb (+0x1d3) *)
  0x42; 0x8b; 0x0c; 0xe0;                   (* 0x0470 (+0x058): mov    (%rax,%r12,8),%ecx *)
  0xf7; 0xc1; 0x00; 0x00; 0x00; 0x80;       (* 0x0474 (+0x05c): test   $0x80000000,%ecx *)
  0x75; 0x09;                               (* 0x047a (+0x062): jne    0x485 (+0x06d) *)
  0x48; 0x8b; 0x43; 0x10;                   (* 0x047c (+0x064): mov    0x10(%rbx),%rax *)
  0x8b; 0x34; 0x88;                         (* 0x0480 (+0x068): mov    (%rax,%rcx,4),%esi *)
  0xeb; 0x0d;                               (* 0x0483 (+0x06b): jmp    0x492 (+0x07a) *)
  0x81; 0xe1; 0xff; 0xff; 0xff; 0x7f;       (* 0x0485 (+0x06d): and    $0x7fffffff,%ecx *)
  0x48; 0x8b; 0x43; 0x18;                   (* 0x048b (+0x073): mov    0x18(%rbx),%rax *)
  0x8b; 0x34; 0x88;                         (* 0x048f (+0x077): mov    (%rax,%rcx,4),%esi *)
  0x85; 0xf6;                               (* 0x0492 (+0x07a): test   %esi,%esi *)
  0x0f; 0x84; 0x51; 0x01; 0x00; 0x00;       (* 0x0494 (+0x07c): je     0x5eb (+0x1d3) *)
  0x48; 0x89; 0xdf;                         (* 0x049a (+0x082): mov    %rbx,%rdi *)
  0xe8; 0x86; 0xfb; 0xff; 0xff;             (* 0x049d (+0x085): call   0x0028 (.Leq_deref) *)
  0x89; 0xc1;                               (* 0x04a2 (+0x08a): mov    %eax,%ecx *)
  0x48; 0x8d; 0x14; 0x89;                   (* 0x04a4 (+0x08c): lea    (%rcx,%rcx,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                   (* 0x04a8 (+0x090): shl    $0x3,%rdx *)
  0x4c; 0x01; 0xfa;                         (* 0x04ac (+0x094): add    %r15,%rdx *)
  0xf6; 0x42; 0x01; 0x03;                   (* 0x04af (+0x097): testb  $0x3,0x1(%rdx) *)
  0x0f; 0x84; 0x32; 0x01; 0x00; 0x00;       (* 0x04b3 (+0x09b): je     0x5eb (+0x1d3) *)
  0x44; 0x8b; 0x83; 0xa8; 0x00; 0x00; 0x00; (* 0x04b9 (+0x0a1): mov    0xa8(%rbx),%r8d *)
  0x4c; 0x8b; 0x4b; 0x28;                   (* 0x04c0 (+0x0a8): mov    0x28(%rbx),%r9 *)
  0x45; 0x39; 0x04; 0x89;                   (* 0x04c4 (+0x0ac): cmp    %r8d,(%r9,%rcx,4) *)
  0x0f; 0x84; 0x1d; 0x01; 0x00; 0x00;       (* 0x04c8 (+0x0b0): je     0x5eb (+0x1d3) *)
  0x44; 0x0f; 0xb6; 0x02;                   (* 0x04ce (+0x0b6): movzbl (%rdx),%r8d *)
  0x41; 0x83; 0xf8; 0x00;                   (* 0x04d2 (+0x0ba): cmp    $0x0,%r8d *)
  0x74; 0x0a;                               (* 0x04d6 (+0x0be): je     0x4e2 (+0x0ca) *)
  0x41; 0x83; 0xf8; 0x08;                   (* 0x04d8 (+0x0c0): cmp    $0x8,%r8d *)
  0x0f; 0x85; 0x09; 0x01; 0x00; 0x00;       (* 0x04dc (+0x0c4): jne    0x5eb (+0x1d3) *)
  0x48; 0x83; 0xbb; 0x80; 0x00; 0x00; 0x00; 0x01; (* 0x04e2 (+0x0ca): cmpq $0x1,0x80(%rbx) *)
  0x0f; 0x82; 0x19; 0x01; 0x00; 0x00;       (* 0x04ea (+0x0d2): jb     0x609 (+0x1f1) *)
  0x48; 0x8b; 0x43; 0x30;                   (* 0x04f0 (+0x0d8): mov    0x30(%rbx),%rax *)
  0x89; 0x08;                               (* 0x04f4 (+0x0dc): mov    %ecx,(%rax) *)
  0x49; 0xc7; 0xc6; 0x01; 0x00; 0x00; 0x00; (* 0x04f6 (+0x0de): mov    $0x1,%r14 *)
  0x4d; 0x85; 0xf6;                         (* 0x04fd (+0x0e5): test   %r14,%r14 *)
  0x0f; 0x84; 0xe5; 0x00; 0x00; 0x00;       (* 0x0500 (+0x0e8): je     0x5eb (+0x1d3) *)
  0x48; 0x89; 0xdf;                         (* 0x0506 (+0x0ee): mov    %rbx,%rdi *)
  0xe8; 0xf2; 0xfa; 0xff; 0xff;             (* 0x0509 (+0x0f1): call   0x0000 (.Leq_fuel_tick) *)
  0x85; 0xc0;                               (* 0x050e (+0x0f6): test   %eax,%eax *)
  0x0f; 0x84; 0xea; 0x00; 0x00; 0x00;       (* 0x0510 (+0x0f8): je     0x600 (+0x1e8) *)
  0x49; 0xff; 0xce;                         (* 0x0516 (+0x0fe): dec    %r14 *)
  0x48; 0x8b; 0x43; 0x30;                   (* 0x0519 (+0x101): mov    0x30(%rbx),%rax *)
  0x42; 0x8b; 0x34; 0xb0;                   (* 0x051d (+0x105): mov    (%rax,%r14,4),%esi *)
  0xf7; 0xc6; 0x00; 0x00; 0x00; 0x80;       (* 0x0521 (+0x109): test   $0x80000000,%esi *)
  0x74; 0x16;                               (* 0x0527 (+0x10f): je     0x53f (+0x127) *)
  0x81; 0xe6; 0xff; 0xff; 0xff; 0x7f;       (* 0x0529 (+0x111): and    $0x7fffffff,%esi *)
  0x8b; 0x83; 0xa8; 0x00; 0x00; 0x00;       (* 0x052f (+0x117): mov    0xa8(%rbx),%eax *)
  0x4c; 0x8b; 0x43; 0x28;                   (* 0x0535 (+0x11d): mov    0x28(%rbx),%r8 *)
  0x41; 0x89; 0x04; 0xb0;                   (* 0x0539 (+0x121): mov    %eax,(%r8,%rsi,4) *)
  0xeb; 0xbe;                               (* 0x053d (+0x125): jmp    0x4fd (+0x0e5) *)
  0x48; 0x89; 0xdf;                         (* 0x053f (+0x127): mov    %rbx,%rdi *)
  0xe8; 0xe1; 0xfa; 0xff; 0xff;             (* 0x0542 (+0x12a): call   0x0028 (.Leq_deref) *)
  0x89; 0xc1;                               (* 0x0547 (+0x12f): mov    %eax,%ecx *)
  0x48; 0x8d; 0x14; 0x89;                   (* 0x0549 (+0x131): lea    (%rcx,%rcx,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                   (* 0x054d (+0x135): shl    $0x3,%rdx *)
  0x4c; 0x01; 0xfa;                         (* 0x0551 (+0x139): add    %r15,%rdx *)
  0xf6; 0x42; 0x01; 0x03;                   (* 0x0554 (+0x13c): testb  $0x3,0x1(%rdx) *)
  0x74; 0xa3;                               (* 0x0558 (+0x140): je     0x4fd (+0x0e5) *)
  0x4c; 0x8b; 0x43; 0x28;                   (* 0x055a (+0x142): mov    0x28(%rbx),%r8 *)
  0x45; 0x8b; 0x0c; 0x88;                   (* 0x055e (+0x146): mov    (%r8,%rcx,4),%r9d *)
  0x44; 0x3b; 0x8b; 0xa8; 0x00; 0x00; 0x00; (* 0x0562 (+0x14a): cmp    0xa8(%rbx),%r9d *)
  0x74; 0x92;                               (* 0x0569 (+0x151): je     0x4fd (+0x0e5) *)
  0x41; 0x39; 0xe9;                         (* 0x056b (+0x153): cmp    %ebp,%r9d *)
  0x0f; 0x84; 0x88; 0x00; 0x00; 0x00;       (* 0x056e (+0x156): je     0x5fc (+0x1e4) *)
  0x44; 0x0f; 0xb6; 0x0a;                   (* 0x0574 (+0x15c): movzbl (%rdx),%r9d *)
  0x41; 0x83; 0xf9; 0x00;                   (* 0x0578 (+0x160): cmp    $0x0,%r9d *)
  0x74; 0x15;                               (* 0x057c (+0x164): je     0x593 (+0x17b) *)
  0x41; 0x83; 0xf9; 0x08;                   (* 0x057e (+0x166): cmp    $0x8,%r9d *)
  0x74; 0x0f;                               (* 0x0582 (+0x16a): je     0x593 (+0x17b) *)
  0x8b; 0x83; 0xa8; 0x00; 0x00; 0x00;       (* 0x0584 (+0x16c): mov    0xa8(%rbx),%eax *)
  0x41; 0x89; 0x04; 0x88;                   (* 0x058a (+0x172): mov    %eax,(%r8,%rcx,4) *)
  0xe9; 0x6a; 0xff; 0xff; 0xff;             (* 0x058e (+0x176): jmp    0x4fd (+0x0e5) *)
  0x44; 0x8b; 0x4a; 0x04;                   (* 0x0593 (+0x17b): mov    0x4(%rdx),%r9d *)
  0x4b; 0x8d; 0x44; 0x0e; 0x01;             (* 0x0597 (+0x17f): lea    0x1(%r14,%r9,1),%rax *)
  0x48; 0x3b; 0x83; 0x80; 0x00; 0x00; 0x00; (* 0x059c (+0x184): cmp    0x80(%rbx),%rax *)
  0x77; 0x64;                               (* 0x05a3 (+0x18b): ja     0x609 (+0x1f1) *)
  0x41; 0x89; 0x2c; 0x88;                   (* 0x05a5 (+0x18d): mov    %ebp,(%r8,%rcx,4) *)
  0x4c; 0x8b; 0x5b; 0x30;                   (* 0x05a9 (+0x191): mov    0x30(%rbx),%r11 *)
  0x81; 0xc9; 0x00; 0x00; 0x00; 0x80;       (* 0x05ad (+0x195): or     $0x80000000,%ecx *)
  0x43; 0x89; 0x0c; 0xb3;                   (* 0x05b3 (+0x19b): mov    %ecx,(%r11,%r14,4) *)
  0x49; 0xff; 0xc6;                         (* 0x05b7 (+0x19f): inc    %r14 *)
  0x45; 0x85; 0xc9;                         (* 0x05ba (+0x1a2): test   %r9d,%r9d *)
  0x0f; 0x84; 0x3a; 0xff; 0xff; 0xff;       (* 0x05bd (+0x1a5): je     0x4fd (+0x0e5) *)
  0x45; 0x89; 0xc8;                         (* 0x05c3 (+0x1ab): mov    %r9d,%r8d *)
  0x44; 0x8b; 0x4a; 0x08;                   (* 0x05c6 (+0x1ae): mov    0x8(%rdx),%r9d *)
  0x4c; 0x8b; 0x53; 0x08;                   (* 0x05ca (+0x1b2): mov    0x8(%rbx),%r10 *)
  0x31; 0xc9;                               (* 0x05ce (+0x1b6): xor    %ecx,%ecx *)
  0x41; 0x8d; 0x04; 0x09;                   (* 0x05d0 (+0x1b8): lea    (%r9,%rcx,1),%eax *)
  0x41; 0x8b; 0x04; 0x82;                   (* 0x05d4 (+0x1bc): mov    (%r10,%rax,4),%eax *)
  0x43; 0x89; 0x04; 0xb3;                   (* 0x05d8 (+0x1c0): mov    %eax,(%r11,%r14,4) *)
  0x49; 0xff; 0xc6;                         (* 0x05dc (+0x1c4): inc    %r14 *)
  0xff; 0xc1;                               (* 0x05df (+0x1c7): inc    %ecx *)
  0x44; 0x39; 0xc1;                         (* 0x05e1 (+0x1c9): cmp    %r8d,%ecx *)
  0x72; 0xea;                               (* 0x05e4 (+0x1cc): jb     0x5d0 (+0x1b8) *)
  0xe9; 0x12; 0xff; 0xff; 0xff;             (* 0x05e6 (+0x1ce): jmp    0x4fd (+0x0e5) *)
  0x49; 0xff; 0xc4;                         (* 0x05eb (+0x1d3): inc    %r12 *)
  0xe9; 0x64; 0xfe; 0xff; 0xff;             (* 0x05ee (+0x1d6): jmp    0x457 (+0x03f) *)
  0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00; (* 0x05f3 (+0x1db): mov    $0x1,%rax *)
  0xeb; 0x1d;                               (* 0x05fa (+0x1e2): jmp    0x619 (+0x201) *)
  0x31; 0xc0;                               (* 0x05fc (+0x1e4): xor    %eax,%eax *)
  0xeb; 0x19;                               (* 0x05fe (+0x1e6): jmp    0x619 (+0x201) *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* 0x0600 (+0x1e8): mov    $-2,%rax *)
  0xeb; 0x10;                               (* 0x0607 (+0x1ef): jmp    0x619 (+0x201) *)
  0x48; 0xc7; 0xc0; 0xfd; 0xff; 0xff; 0xff; (* 0x0609 (+0x1f1): mov    $-3,%rax *)
  0xeb; 0x07;                               (* 0x0610 (+0x1f8): jmp    0x619 (+0x201) *)
  0x48; 0xc7; 0xc0; 0xfa; 0xff; 0xff; 0xff; (* 0x0612 (+0x1fa): mov    $-6,%rax *)
  0x48; 0x83; 0xc4; 0x08;                   (* 0x0619 (+0x201): add    $0x8,%rsp *)
  0x41; 0x5f;                               (* 0x061d (+0x205): pop    %r15 *)
  0x41; 0x5e;                               (* 0x061f (+0x207): pop    %r14 *)
  0x41; 0x5d;                               (* 0x0621 (+0x209): pop    %r13 *)
  0x41; 0x5c;                               (* 0x0623 (+0x20b): pop    %r12 *)
  0x5d;                                     (* 0x0625 (+0x20d): pop    %rbp *)
  0x5b;                                     (* 0x0626 (+0x20e): pop    %rbx *)
  0xc3                                      (* 0x0627 (+0x20f): ret *)
];;

let TCALC_X86_EQ_ACYCLIC_EXEC = X86_MK_EXEC_RULE tcalc_x86_eq_acyclic_mc;;
let BYTES_LOADED_EQ_ACYCLIC =
  prove_eq_slice_loaded 0x0418 tcalc_x86_eq_acyclic_mc;;

let eq_u32_stack_mem = new_definition
 `eq_u32_stack_mem (work:int64) (stk:(int32)list) (s:x86state) <=>
    !j:num. j < LENGTH stk
      ==> read (memory :> bytes32 (word_add work (word (4 * j)))) s = EL j (REVERSE stk)`;;

let eq_seen_mem = new_definition
 `eq_seen_mem (seen:int64) (nnodes:int32) (seen_fn:int32->int32) (s:x86state) <=>
    !u:int32. val u < val nnodes
      ==> read (memory :> bytes32 (word_add seen (word (4 * val u)))) s = seen_fn u`;;
let () = ro_mem_defs := eq_u32_stack_mem :: eq_seen_mem :: !ro_mem_defs;;

let eq_acyclic_push_args_rec = define
 `(eq_acyclic_push_args_rec (argv_fn:int32->int32) (base:int32) (k:num) 0 (stk:(int32)list) = stk) /\
  (eq_acyclic_push_args_rec argv_fn base k (SUC cnt) stk =
     eq_acyclic_push_args_rec argv_fn base (SUC k) cnt (CONS (argv_fn (word_add base (word k))) stk))`;;

let LENGTH_EQ_ACYCLIC_PUSH_ARGS = prove
 (`!cnt argv_fn base k stk.
     LENGTH (eq_acyclic_push_args_rec argv_fn base k cnt stk) = LENGTH stk + cnt`,
  INDUCT_TAC THEN REWRITE_TAC[eq_acyclic_push_args_rec; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let eq_acyclic_dfs_spec = new_recursive_definition num_RECURSION
 `(eq_acyclic_dfs_spec 0 (df:int32->int32) (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
     (capwork:int64) (fuel_en:int32) (gray:int32) (black:int32) (fuel:int64)
     (stk:(int32)list) (seen_fn:int32->int32) =
     (word 1:int64, fuel, seen_fn)) /\
  (eq_acyclic_dfs_spec (SUC nsteps) df kind_fn flags_fn nargs_fn args_fn argv_fn
     capwork fuel_en gray black fuel stk seen_fn =
     if stk = [] then (word 1:int64, fuel, seen_fn)
     else if ~(fuel_en = word 0) /\ fuel = word 0 then (word 0xfffffffffffffffe:int64, fuel, seen_fn)
     else
       let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
       let top_v = HD stk in
       let rest = TL stk in
       if bit 31 top_v then
         let u = word_and top_v (word 0x7fffffff) in
         eq_acyclic_dfs_spec nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
           capwork fuel_en gray black fuel1 rest (\x. if x = u then black else seen_fn x)
       else
         let c = df top_v in
         if word_and (flags_fn c) (word 3) = word 0 then
           eq_acyclic_dfs_spec nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
             capwork fuel_en gray black fuel1 rest seen_fn
         else if seen_fn c = black then
           eq_acyclic_dfs_spec nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
             capwork fuel_en gray black fuel1 rest seen_fn
         else if seen_fn c = gray then
           (word 0:int64, fuel1, seen_fn)
         else if ~(kind_fn c = word 0 \/ kind_fn c = word 8) then
           eq_acyclic_dfs_spec nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
             capwork fuel_en gray black fuel1 rest (\x. if x = c then black else seen_fn x)
         else if val capwork < LENGTH rest + val (nargs_fn c) + 1 then
           (word 0xfffffffffffffffd:int64, fuel1, seen_fn)
         else
           let seen1 = (\x. if x = c then gray else seen_fn x) in
           let stk1 = eq_acyclic_push_args_rec argv_fn (args_fn c) 0 (val (nargs_fn c))
                        (CONS (word_or c (word 0x80000000)) rest) in
           eq_acyclic_dfs_spec nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
             capwork fuel_en gray black fuel1 stk1 seen1)`;;

let eq_acyclic_dfs_halts = new_recursive_definition num_RECURSION
 `(eq_acyclic_dfs_halts 0 (df:int32->int32) (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
     (capwork:int64) (fuel_en:int32) (gray:int32) (black:int32) (fuel:int64)
     (stk:(int32)list) (seen_fn:int32->int32) <=>
     stk = []) /\
  (eq_acyclic_dfs_halts (SUC nsteps) df kind_fn flags_fn nargs_fn args_fn argv_fn
     capwork fuel_en gray black fuel stk seen_fn <=>
     if stk = [] then T
     else if ~(fuel_en = word 0) /\ fuel = word 0 then T
     else
       let fuel1 = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
       let top_v = HD stk in
       let rest = TL stk in
       if bit 31 top_v then
         let u = word_and top_v (word 0x7fffffff) in
         eq_acyclic_dfs_halts nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
           capwork fuel_en gray black fuel1 rest (\x. if x = u then black else seen_fn x)
       else
         let c = df top_v in
         if word_and (flags_fn c) (word 3) = word 0 then
           eq_acyclic_dfs_halts nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
             capwork fuel_en gray black fuel1 rest seen_fn
         else if seen_fn c = black then
           eq_acyclic_dfs_halts nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
             capwork fuel_en gray black fuel1 rest seen_fn
         else if seen_fn c = gray then T
         else if ~(kind_fn c = word 0 \/ kind_fn c = word 8) then
           eq_acyclic_dfs_halts nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
             capwork fuel_en gray black fuel1 rest (\x. if x = c then black else seen_fn x)
         else if val capwork < LENGTH rest + val (nargs_fn c) + 1 then T
         else
           let seen1 = (\x. if x = c then gray else seen_fn x) in
           let stk1 = eq_acyclic_push_args_rec argv_fn (args_fn c) 0 (val (nargs_fn c))
                        (CONS (word_or c (word 0x80000000)) rest) in
           eq_acyclic_dfs_halts nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
             capwork fuel_en gray black fuel1 stk1 seen1)`;;

let eq_acyclic_trail_spec = new_recursive_definition num_RECURSION
 `(eq_acyclic_trail_spec 0 (df:int32->int32) (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
     (bind_fn:num->int32) (env_fn:num->int32) (trail_slot:num->int32) (trail_old:num->int32)
     (dfs_steps:num->num) (capwork:int64) (fuel_en:int32) (gray:int32) (black:int32)
     (idx:num) (fuel:int64) (seen_fn:int32->int32) =
     (word 1:int64, fuel, seen_fn)) /\
  (eq_acyclic_trail_spec (SUC rem_n) df kind_fn flags_fn nargs_fn args_fn argv_fn
     bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
     idx fuel seen_fn =
     if ~(trail_old idx = word 0) then
       eq_acyclic_trail_spec rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
         bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
         (SUC idx) fuel seen_fn
     else
       let slot = trail_slot idx in
       let target = if bit 31 slot then env_fn (val (word_and slot (word 0x7fffffff))) else bind_fn (val slot) in
       if target = word 0 then
         eq_acyclic_trail_spec rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
           bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
           (SUC idx) fuel seen_fn
       else
         let c = df target in
         if word_and (flags_fn c) (word 3) = word 0 \/ seen_fn c = black \/
            ~(kind_fn c = word 0 \/ kind_fn c = word 8) then
           eq_acyclic_trail_spec rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
             bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
             (SUC idx) fuel seen_fn
         else if val capwork < 1 then
           (word 0xfffffffffffffffd:int64, fuel, seen_fn)
         else
           let dr = eq_acyclic_dfs_spec (dfs_steps idx) df kind_fn flags_fn nargs_fn args_fn argv_fn
                      capwork fuel_en gray black fuel [c] seen_fn in
           let rc = FST dr in
           let fuel1 = FST (SND dr) in
           let seen1 = SND (SND dr) in
           if rc = word 1 then
             eq_acyclic_trail_spec rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
               bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
               (SUC idx) fuel1 seen1
           else (rc, fuel1, seen1))`;;

let eq_acyclic_trail_halts = new_recursive_definition num_RECURSION
 `(eq_acyclic_trail_halts 0 (df:int32->int32) (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32) (argv_fn:int32->int32)
     (bind_fn:num->int32) (env_fn:num->int32) (trail_slot:num->int32) (trail_old:num->int32)
     (dfs_steps:num->num) (capwork:int64) (fuel_en:int32) (gray:int32) (black:int32)
     (idx:num) (fuel:int64) (seen_fn:int32->int32) <=> T) /\
  (eq_acyclic_trail_halts (SUC rem_n) df kind_fn flags_fn nargs_fn args_fn argv_fn
     bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
     idx fuel seen_fn <=>
     if ~(trail_old idx = word 0) then
       eq_acyclic_trail_halts rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
         bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
         (SUC idx) fuel seen_fn
     else
       let slot = trail_slot idx in
       let target = if bit 31 slot then env_fn (val (word_and slot (word 0x7fffffff))) else bind_fn (val slot) in
       if target = word 0 then
         eq_acyclic_trail_halts rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
           bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
           (SUC idx) fuel seen_fn
       else
         let c = df target in
         if word_and (flags_fn c) (word 3) = word 0 \/ seen_fn c = black \/
            ~(kind_fn c = word 0 \/ kind_fn c = word 8) then
           eq_acyclic_trail_halts rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
             bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
             (SUC idx) fuel seen_fn
         else if val capwork < 1 then T
         else
           eq_acyclic_dfs_halts (dfs_steps idx) df kind_fn flags_fn nargs_fn args_fn argv_fn
             capwork fuel_en gray black fuel [c] seen_fn /\
           (let dr = eq_acyclic_dfs_spec (dfs_steps idx) df kind_fn flags_fn nargs_fn args_fn argv_fn
                       capwork fuel_en gray black fuel [c] seen_fn in
            if FST dr = word 1 then
              eq_acyclic_trail_halts rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
                bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
                (SUC idx) (FST (SND dr)) (SND (SND dr))
            else T))`;;

let eq_acyclic_spec = new_definition
 `eq_acyclic_spec df kind_fn flags_fn nargs_fn args_fn argv_fn
    bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en
    mark ntrail seengen fuel seen_fn =
    if ntrail <= mark then (word 1:int64, seengen, fuel, seen_fn)
    else if 0xfffffffd <= val seengen then (word 0xfffffffffffffffa:int64, seengen, fuel, seen_fn)
    else
      let gray = word_add seengen (word 1) in
      let black = word_add seengen (word 2) in
      let tr = eq_acyclic_trail_spec (ntrail - mark) df kind_fn flags_fn nargs_fn args_fn argv_fn
                 bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
                 mark fuel seen_fn in
      (FST tr, black, FST (SND tr), SND (SND tr))`;;

let eq_acyclic_halts = new_definition
 `eq_acyclic_halts df kind_fn flags_fn nargs_fn args_fn argv_fn
    bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en
    mark ntrail seengen fuel seen_fn <=>
    if ntrail <= mark \/ 0xfffffffd <= val seengen then T
    else
      let gray = word_add seengen (word 1) in
      let black = word_add seengen (word 2) in
      eq_acyclic_trail_halts (ntrail - mark) df kind_fn flags_fn nargs_fn args_fn argv_fn
        bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
        mark fuel seen_fn`;;

let eq_acyclic_write_frame = new_definition
 `eq_acyclic_write_frame (stackpointer:int64) (vm:int64) (work:int64) (seen:int64)
                         (capwork:int64) (nnodes:int32) =
    (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; RBX; RBP; R12; R13; R14; R15] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 64), 64);
                memory :> bytes (work, 4 * val capwork);
                memory :> bytes (seen, 4 * val nnodes)] ,,
     MAYCHANGE [memory :> bytes64 (word_add vm (word 144))] ,,
     MAYCHANGE [memory :> bytes32 (word_add vm (word 168))] ,,
     MAYCHANGE [events])`;;

let eq_acyclic_nonoverlap = new_definition
 `eq_acyclic_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                        (bind_p:int64) (env_p:int64) (trail_p:int64)
                        (work:int64) (seen:int64)
                        (nnodes:int32) (nargv:num) (capbind:int32) (capenv:int32)
                        (ntrail:num) (capwork:int64) (stackpointer:int64) <=>
    let code_r = (word pc, 5475) in
    let sp_r = (word_sub stackpointer (word 64), 72) in
    let vm_r = (vm, 232) in
    let nodes_r = (nodes, 40 * val nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let trail_r = (trail_p, 8 * ntrail) in
    let work_r = (work, 4 * val capwork) in
    let seen_r = (seen, 4 * val nnodes) in
    nonoverlapping code_r sp_r /\ nonoverlapping code_r vm_r /\
    nonoverlapping code_r work_r /\ nonoverlapping code_r seen_r /\
    nonoverlapping sp_r vm_r /\ nonoverlapping sp_r nodes_r /\ nonoverlapping sp_r argv_r /\
    nonoverlapping sp_r bind_r /\ nonoverlapping sp_r env_r /\ nonoverlapping sp_r trail_r /\
    nonoverlapping sp_r work_r /\ nonoverlapping sp_r seen_r /\
    nonoverlapping vm_r nodes_r /\ nonoverlapping vm_r argv_r /\
    nonoverlapping vm_r bind_r /\ nonoverlapping vm_r env_r /\ nonoverlapping vm_r trail_r /\
    nonoverlapping vm_r work_r /\ nonoverlapping vm_r seen_r /\
    nonoverlapping nodes_r work_r /\ nonoverlapping nodes_r seen_r /\
    nonoverlapping argv_r work_r /\ nonoverlapping argv_r seen_r /\
    nonoverlapping bind_r work_r /\ nonoverlapping bind_r seen_r /\
    nonoverlapping env_r work_r /\ nonoverlapping env_r seen_r /\
    nonoverlapping trail_r work_r /\ nonoverlapping trail_r seen_r /\
    nonoverlapping work_r seen_r`;;

let TCALC_X86_EQ_ACYCLIC_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
            read RIP s = word (pc + 0x0619) /\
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
       (MAYCHANGE [RIP; RSP; RBX; RBP; R12; R13; R14; R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_ac = pc + 0x0418` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x201)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 513 = pc + 1561`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN TRY SAFE_MONOTONE_MAYCHANGE_TAC);;

let EQ_U32_STACK_PUSH = prove
 (`!work x stk s.
     eq_u32_stack_mem work stk s /\
     read (memory :> bytes32 (word_add work (word (4 * LENGTH stk)))) s = x
     ==> eq_u32_stack_mem work (CONS x stk) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_u32_stack_mem; LENGTH; REVERSE] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j < LENGTH (stk:(int32)list)` THENL [
    ASM_SIMP_TAC[EL_APPEND; LENGTH_REVERSE];
    SUBGOAL_THEN `j = LENGTH (stk:(int32)list)` SUBST_ALL_TAC THENL
    [ASM_ARITH_TAC; ASM_REWRITE_TAC[EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD]]
  ]);;

let EQ_U32_STACK_TOP_POP = prove
 (`!work x rest s.
     eq_u32_stack_mem work (CONS x rest) s
     ==> read (memory :> bytes32 (word_add work (word (4 * LENGTH rest)))) s = x /\
         eq_u32_stack_mem work rest s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[eq_u32_stack_mem; LENGTH; REVERSE] THEN DISCH_TAC THEN CONJ_TAC THENL [
    FIRST_X_ASSUM (MP_TAC o SPEC `LENGTH (rest:(int32)list)`) THEN
    REWRITE_TAC[LT_SUC_LE; LE_REFL; EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[ARITH_RULE `j < n ==> j < SUC n`; EL_APPEND; LENGTH_REVERSE]
  ]);;

let TCALC_X86_EQ_ACYCLIC_PUSH_ARGS = prove
 (`!cnt pc work argv argv_fn (capwork:int64) base k nargv stk.
     val base + k + cnt <= nargv /\ nargv < 2 EXP 32 /\
     LENGTH stk + cnt <= val capwork /\ 4 * val capwork <= 2 EXP 64 /\
     1 <= cnt /\
     nonoverlapping (word (pc + 0x0418), 528) (work, 4 * val capwork) /\
     nonoverlapping (argv, 4 * nargv) (work, 4 * val capwork)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
                read RIP s = word (pc + 0x05d0) /\
                read R8 s = word (k + cnt) /\
                read R9 s = word_zx base /\
                read R10 s = argv /\
                read R11 s = work /\
                read RCX s = word k /\
                read R14 s = word (LENGTH stk) /\
                (!j:int32. val j < nargv ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
                eq_u32_stack_mem work stk s)
           (\s. read RIP s = word (pc + 0x04fd) /\
                read R14 s = word (LENGTH stk + cnt) /\
                eq_u32_stack_mem work (eq_acyclic_push_args_rec argv_fn base k cnt stk) s)
           (MAYCHANGE [RIP; RAX; RCX; R14] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (work, 4 * val capwork)] ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THENL [
    ARITH_TAC;
    STRIP_TAC THEN REWRITE_TAC[eq_acyclic_push_args_rec] THEN
    SUBGOAL_THEN `val (word (LENGTH (stk:(int32)list)):int64) = LENGTH stk /\
                  val (word k:int32) = k /\ val (word (k + SUC cnt):int32) = k + SUC cnt /\
                  val (word_add (base:int32) (word k)) = val base + k /\
                  val (word_add base (word k)) < nargv /\
                  word_add (word (LENGTH stk):int64) (word 1) = word (SUC (LENGTH stk)) /\
                  (word_zx (word_add (word k:int32) (word 1)):int64) = word (SUC k)` STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THENL [
       REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
       MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC;
       REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
       REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
       REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
       MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
       REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
       SUBGOAL_THEN `(val (base:int32) + k) MOD 2 EXP 32 = val base + k` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
       REWRITE_TAC[ADD1; WORD_ADD];
       REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD; VAL_WORD_1; DIMINDEX_32; DIMINDEX_64] THEN
       SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ (k + 1) MOD 2 EXP 32 = k + 1 /\ SUC k MOD 2 EXP 64 = SUC k`
         (fun th -> REWRITE_TAC[th] THEN ARITH_TAC) THEN
       REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC
     ]; ALL_TAC] THEN
    ABBREV_TAC `elem:int32 = argv_fn (word_add (base:int32) (word k))` THEN
    ASM_CASES_TAC `cnt = 0` THENL [
      SUBST_ALL_TAC (ASSUME `cnt = 0`) THEN REWRITE_TAC[eq_acyclic_push_args_rec] THEN
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (word_add (base:int32) (word k)))))) s0 = elem` ASSUME_TAC THENL
      [EXPAND_DROP_TAC "elem" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `pc_ac = pc + 0x0418` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x1b8)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 440 = pc + 1488`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC [1] THEN
      SUBGOAL_THEN `read RAX s1 = word_zx (word_add (base:int32) (word k))`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ADD_0] THEN
       TRY (AP_TERM_TAC THEN MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN ASM_ARITH_TAC THEN NO_TAC) THEN
       ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; MULT_CLAUSES; WORD_VAL] THEN
       REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
       MP_TAC (ISPEC `base:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
       SUBGOAL_THEN `val (base:int32) MOD 2 EXP 64 = val base /\ k MOD 2 EXP 64 = k /\ k MOD 2 EXP 32 = k /\
                     (val (base:int32) + k) MOD 2 EXP 64 = val base + k /\
                     (val (base:int32) + k) MOD 2 EXP 32 = val base + k`
         (fun th -> REWRITE_TAC[th] THEN TRY ASM_ARITH_TAC) THEN
       REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (2--7) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; WORD_ZX_32_64_32; CMP32_CF_EQ;
                      VAL_WORD_ADD; VAL_WORD_1; VAL_WORD; DIMINDEX_32;
                      ADD1; LE_REFL; GSYM NOT_LT;
                      ARITH_RULE `k + SUC 0 = k + 1`;
                      ARITH_RULE `~(n < n)`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC [8] THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; ADD_CLAUSES; ADD1] THEN
      REPEAT CONJ_TAC THENL [
        EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
        MATCH_MP_TAC EQ_U32_STACK_PUSH THEN CONJ_TAC THENL [
          REWRITE_TAC[eq_u32_stack_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN `nonoverlapping (word_add work (word (4 * j)):int64, 4)
                                       (word_add work (word (4 * LENGTH (stk:(int32)list))), 4)` ASSUME_TAC THENL
          [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_ARITH_TAC; ALL_TAC] THEN
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN
          FIRST_ASSUM (MP_TAC o SPEC `j:num` o REWRITE_RULE[eq_u32_stack_mem] o
            check (fun th -> can (find_term ((=) `eq_u32_stack_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]
        ];
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      (* cnt >= 1: push elem, loop back to pc + 0x05d0 -> IH *)
      ENSURES_SEQUENCE_TAC `pc + 0x05d0`
       `\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
            read R8 s = word (SUC k + cnt) /\
            read R9 s = word_zx base /\ read R10 s = argv /\ read R11 s = work /\
            read RCX s = word (SUC k) /\
            read R14 s = word (LENGTH (CONS elem stk)) /\
            (!j:int32. val j < nargv ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
            eq_u32_stack_mem work (CONS elem stk) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (word_add (base:int32) (word k)))))) s0 = elem` ASSUME_TAC THENL
        [EXPAND_DROP_TAC "elem" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        ABBREV_TAC `pc_ac = pc + 0x0418` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x1b8)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 440 = pc + 1488`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC [1] THEN
        SUBGOAL_THEN `read RAX s1 = word_zx (word_add (base:int32) (word k))`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ADD_0] THEN
         TRY (AP_TERM_TAC THEN MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN ASM_ARITH_TAC THEN NO_TAC) THEN
         ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; MULT_CLAUSES; WORD_VAL] THEN
         REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_32_64; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
         MP_TAC (ISPEC `base:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
         SUBGOAL_THEN `val (base:int32) MOD 2 EXP 64 = val base /\ k MOD 2 EXP 64 = k /\ k MOD 2 EXP 32 = k /\
                       (val (base:int32) + k) MOD 2 EXP 64 = val base + k /\
                       (val (base:int32) + k) MOD 2 EXP 32 = val base + k`
           (fun th -> REWRITE_TAC[th] THEN TRY ASM_ARITH_TAC) THEN
         REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (2--7) THEN
        SUBGOAL_THEN `val (word_add (word k:int32) (word 1)) = SUC k /\ val (word (SUC k):int32) = SUC k /\ SUC k < k + SUC cnt` STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THENL
         [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; VAL_WORD_1; DIMINDEX_32] THEN
          SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
          REWRITE_TAC[ADD1] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
          REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
          ASM_ARITH_TAC]; ALL_TAC] THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; WORD_ZX_32_64_32; CMP32_CF_EQ; GSYM NOT_LT] THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32;
                        LENGTH; ARITH_RULE `SUC k + cnt = k + SUC cnt`] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_acyclic_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
             SUBGOAL_THEN `nonoverlapping (word (pc + 1048):int64, 528) (word_add work (word (4 * LENGTH (stk:(int32)list))), 4)` ASSUME_TAC THENL
             [NONOVERLAPPING_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `tcalc_x86_eq_acyclic_mc`)) (concl th))) THEN
             REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_acyclic_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[] THEN NO_TAC) THEN
        TRY (X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `nonoverlapping (word_add argv (word (4 * val (j:int32))):int64, 4)
                                          (word_add work (word (4 * LENGTH (stk:(int32)list))), 4)` ASSUME_TAC THENL
             [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EQ_U32_STACK_PUSH THEN CONJ_TAC THENL [
               REWRITE_TAC[eq_u32_stack_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
               SUBGOAL_THEN `nonoverlapping (word_add work (word (4 * j)):int64, 4)
                                            (word_add work (word (4 * LENGTH (stk:(int32)list))), 4)` ASSUME_TAC THENL
               [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_ARITH_TAC; ALL_TAC] THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               FIRST_ASSUM (MP_TAC o SPEC `j:num` o REWRITE_RULE[eq_u32_stack_mem] o
                 check (fun th -> can (find_term ((=) `eq_u32_stack_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
               ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]
             ] THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `work:int64`; `argv:int64`; `argv_fn:int32->int32`;
           `capwork:int64`; `base:int32`; `SUC k`; `nargv:num`; `CONS (elem:int32) stk`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[LENGTH; ARITH_RULE `SUC n + cnt = n + SUC cnt`; SOME_FLAGS] THEN
        IH_ENSURES_TAC
      ]
    ]
  ]);;

(* Acyclicity DFS loop theorem at pc + 0x04fd (.Leqa_dfs_loop). *)
let TCALC_X86_EQ_ACYCLIC_DFS_LOOP = prove
 (`!nsteps pc vm nodes argv bind_p env_p trail_p work seen
     nnodes nargv capbind capenv ntrail capwork fuel_en gray black
     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn
     trail_slot trail_old idx fuel stk seen_fn
     stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     nargv < 2 EXP 32 /\ val nnodes < 2 EXP 31 /\
     4 * val capwork <= 2 EXP 64 /\ 4 * val nnodes <= 2 EXP 64 /\
     LENGTH stk <= val capwork /\
     ALL (\x. (~bit 31 x ==> val x < val nnodes) /\
              (bit 31 x ==> val (word_and x (word 0x7fffffff)) < val nnodes)) stk /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     eq_acyclic_nonoverlap pc vm nodes argv bind_p env_p trail_p work seen
       nnodes nargv capbind capenv ntrail capwork stackpointer /\
     eq_acyclic_dfs_halts nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
       capwork fuel_en gray black fuel stk seen_fn
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x04fd) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read RBP s = word_zx gray /\
                read R12 s = word idx /\ read R13 s = word ntrail /\
                read R14 s = word (LENGTH stk) /\ read R15 s = nodes /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                (!i. i < ntrail
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_u32_stack_mem work stk s /\
                eq_seen_mem seen nnodes seen_fn s)
           (\s. let dr = eq_acyclic_dfs_spec nsteps df kind_fn flags_fn nargs_fn args_fn argv_fn
                           capwork fuel_en gray black fuel stk seen_fn in
                let rc = FST dr in
                let fuel1 = FST (SND dr) in
                let seen1 = SND (SND dr) in
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                eq_seen_mem seen nnodes seen1 s /\
                (if rc = word 1 then
                   bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                   read RIP s = word (pc + 0x05eb) /\
                   read RSP s = word_sub stackpointer (word 56) /\
                   read RBX s = vm /\ read RBP s = word_zx gray /\
                   read R12 s = word idx /\ read R13 s = word ntrail /\ read R15 s = nodes /\
                   read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                   read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                   read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                   read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                   read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                   read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                   read (memory :> bytes64 stackpointer) s = returnaddress /\
                   read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                   read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                   read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                   read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                   read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                   (!i. i < ntrail
                        ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                            read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                   eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                   eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s
                 else
                   read RIP s = returnaddress /\
                   read RSP s = word_add stackpointer (word 8) /\
                   read RAX s = rc /\
                   read RBX s = rbx0 /\ read RBP s = rbp0 /\
                   read R12 s = r12_0 /\ read R13 s = r13_0 /\
                   read R14 s = r14_0 /\ read R15 s = r15_0))
           (eq_acyclic_write_frame stackpointer vm work seen capwork nnodes)`,
  let UNPACK_AC_NO =
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_acyclic_nonoverlap; LET_DEF; LET_END_DEF] o
      check (fun th -> can (find_term ((=) `eq_acyclic_nonoverlap`)) (concl th))) in
  let AC_EPILOGUE_DISCHARGE rv_tm =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; rv_tm]
                  TCALC_X86_EQ_ACYCLIC_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s1 = read memory s0`
        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                   PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM eq_seen_mem]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
    ] in
  let AC_PRESERVE_MEM_TAC =
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (STACK_MAYCHANGE_TAC `64` THEN NO_TAC) THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
         TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
         TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o
           check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_u32_stack_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o SPEC `j:num` o REWRITE_RULE[eq_u32_stack_mem] o
           check (fun th -> can (find_term ((=) `eq_u32_stack_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC `w:int32` o REWRITE_RULE[eq_seen_mem] o
      check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] in
  let AC_EMPTY_STK_TAC =
    REWRITE_TAC[LENGTH; FST; SND] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
    ABBREV_TAC `pc_ac = pc + 0x0418` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x0e5)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 229 = pc + 1277`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `read memory s2 = read memory s0`
      (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                 PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_seen_mem]) THENL
    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC in
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_acyclic_dfs_spec; eq_acyclic_dfs_halts; eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN AC_EMPTY_STK_TAC;
    STRIP_TAC THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `top_v:int32` (X_CHOOSE_THEN `rest:(int32)list` SUBST_ALL_TAC))
      (ISPEC `stk:(int32)list` list_CASES) THENL [
      REWRITE_TAC[] THEN AC_EMPTY_STK_TAC;
      REWRITE_TAC[NOT_CONS_NIL; HD; TL] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[NOT_CONS_NIL; HD; TL]) THEN
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[ALL] o check (fun th -> can (find_term ((=) `ALL:(int32->bool)->(int32)list->bool`)) (concl th))) THEN
      BETA_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(word (LENGTH (CONS (top_v:int32) rest)):int64 = word 0) /\
                    word_sub (word (LENGTH (CONS top_v rest)):int64) (word 1) = word (LENGTH rest) /\
                    val (word (LENGTH rest):int64) = LENGTH rest /\
                    LENGTH rest < val (capwork:int64)` STRIP_ASSUME_TAC THENL
      [MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN DISCH_TAC THEN
       REPEAT CONJ_TAC THENL [
         REWRITE_TAC[LENGTH; GSYM VAL_EQ; VAL_WORD_0; VAL_WORD; DIMINDEX_64] THEN
         SUBGOAL_THEN `SUC (LENGTH (rest:(int32)list)) MOD 2 EXP 64 = SUC (LENGTH rest)` SUBST1_TAC THENL
         [MATCH_MP_TAC MOD_LT THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC; ARITH_TAC];
         REWRITE_TAC[LENGTH; ADD1; WORD_ADD] THEN CONV_TAC WORD_RULE;
         REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
         RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC;
         RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC
       ]; ALL_TAC] THEN
      (* Call .Leq_fuel_tick -> pc + 0x050e *)
      ABBREV_TAC `ft_ok:bool = ~(~(fuel_en:int32 = word 0) /\ fuel:int64 = word 0)` THEN
      ABBREV_TAC `fuel1:int64 = if ~(fuel_en:int32 = word 0) /\ ~(fuel:int64 = word 0) then word_sub fuel (word 1) else fuel` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x050e`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 56) /\
            read RAX s = (if ft_ok then word 1 else word 0) /\
            read RBX s = vm /\ read RBP s = word_zx gray /\
            read R12 s = word idx /\ read R13 s = word ntrail /\
            read R14 s = word (LENGTH (CONS top_v rest)) /\ read R15 s = nodes /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            (!i. i < ntrail
                 ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                     read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_u32_stack_mem work (CONS top_v rest) s /\
            eq_seen_mem seen nnodes seen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0000`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 64) /\
              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x050e) /\
              read RDI s = vm /\
              read RBX s = vm /\ read RBP s = word_zx gray /\
              read R12 s = word idx /\ read R13 s = word ntrail /\
              read R14 s = word (LENGTH (CONS top_v rest)) /\ read R15 s = nodes /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes32 (word_add vm (word 168))) s = black /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              (!i. i < ntrail
                   ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                       read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_u32_stack_mem work (CONS top_v rest) s /\
              eq_seen_mem seen nnodes seen_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
          ABBREV_TAC `pc_ac = pc + 0x0418` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x0e5)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 229 = pc + 1277`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (3--4) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[ADD_0] THEN
          TRY_CONJS_TAC [
            PRESERVE_EQ_BYTES_TAC;
            EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
            EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 246 = pc + 1294`];
            ALL_TAC
          ] THEN
          AC_PRESERVE_MEM_TAC;
          UNPACK_AC_NO THEN
          MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `fuel:int64`;
                         `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x050e):int64`]
                        TCALC_X86_EQ_FUEL_TICK_CORRECT) THEN
          ANTS_TAC THENL [REWRITE_TAC (stack_frame_rews `64`) THEN CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_0] THEN
            MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EQ_FUEL_TICK) THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN UNABBREV_TAC "ft_ok" THEN UNABBREV_TAC "fuel1" THEN
            ASM_REWRITE_TAC[COND_SWAP] THEN
            TRY_CONJS_TAC [PRESERVE_EQ_BYTES_TAC; ALL_TAC] THEN
            AC_PRESERVE_MEM_TAC
          ]
        ];
        (* Branch on fuel exhausted *)
        ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ (fuel:int64 = word 0)` THENL [
          SUBGOAL_THEN `ft_ok = F /\ fuel1 = (fuel:int64)` STRIP_ASSUME_TAC THENL
          [UNABBREV_TAC "ft_ok" THEN UNABBREV_TAC "fuel1" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          SUBGOAL_THEN `~((word 0xfffffffffffffffe:int64) = word 1)` (fun h -> REWRITE_TAC[h]) THENL
          [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0619`
           `\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RAX s = word 0xfffffffffffffffe /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                eq_seen_mem seen nnodes seen_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
            ABBREV_TAC `pc_ac = pc + 0x0418` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x0f6)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 246 = pc + 1294`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (3--4) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s4 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                         PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_seen_mem]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
            AC_EPILOGUE_DISCHARGE `word 0xfffffffffffffffe:int64`
          ];
          (* Fuel OK *)
          SUBGOAL_THEN `ft_ok = T /\ fuel1 = (if ~(fuel_en:int32 = word 0) then word_sub fuel (word 1) else fuel)`
            STRIP_ASSUME_TAC THENL
          [UNABBREV_TAC "ft_ok" THEN UNABBREV_TAC "fuel1" THEN ASM_REWRITE_TAC[] THEN
           ASM_CASES_TAC `fuel_en:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
           SUBGOAL_THEN `~(fuel:int64 = word 0)` (fun h -> REWRITE_TAC[h]) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM (MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_acyclic_dfs_halts")) (concl th) && not (is_forall (concl th)))) THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          ASM_CASES_TAC `bit 31 (top_v:int32)` THENL [
            (* Post-order finish marker: mark u = top_v & 0x7fffffff as black, loop *)
            ASM_REWRITE_TAC[] THEN
            ABBREV_TAC `u:int32 = word_and (top_v:int32) (word 0x7fffffff)` THEN
            SUBGOAL_THEN `val (u:int32) < val (nnodes:int32)` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `seen1:int32->int32 = (\x. if x = u then black else seen_fn x)` THEN
            ENSURES_SEQUENCE_TAC `pc + 0x04fd`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\ read RBP s = word_zx gray /\
                  read R12 s = word idx /\ read R13 s = word ntrail /\
                  read R14 s = word (LENGTH rest) /\ read R15 s = nodes /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  (!i. i < ntrail
                       ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                           read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_u32_stack_mem work rest s /\
                  eq_seen_mem seen nnodes seen1 s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP EQ_U32_STACK_TOP_POP o
                check (fun th -> can (find_term ((=) `eq_u32_stack_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_ac = pc + 0x0418` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x0f6)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 246 = pc + 1294`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(1 MOD 2 EXP 32 = 0)`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (3--7) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (8--10) THEN
              SUBGOAL_THEN `read RSI s10 = word_zx (u:int32) /\ val (word_zx (u:int32):int64) < val (nnodes:int32)`
                (fun th -> let h1, h2 = CONJ_PAIR th in
                  ASSUME_TAC h2 THEN
                  RULE_ASSUM_TAC (fun a -> if is_eq (concl a) && lhs (concl a) = `read RSI s10` then h1 else a)) THENL
              [CONJ_TAC THENL
               [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
                REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--12) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_ZX_32_64; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
              TRY_CONJS_TAC [
                PRESERVE_EQ_BYTES_TAC;
                EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
                ALL_TAC
              ] THEN
              REPEAT CONJ_TAC THEN
              TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                   EXPAND_TAC "seen1" THEN BETA_TAC THEN
                   ASM_CASES_TAC `w:int32 = u` THEN ASM_REWRITE_TAC[] THEN
                   SUBGOAL_THEN `nonoverlapping (word_add seen (word (4 * val (w:int32))):int64, 4) (word_add seen (word (4 * val (u:int32))), 4)` ASSUME_TAC THENL
                   [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (nnodes:int32)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o SPEC `w:int32` o REWRITE_RULE[eq_seen_mem] o
                     check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              AC_PRESERVE_MEM_TAC;
              FIRST_X_ASSUM (MP_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `trail_p:int64`; `work:int64`; `seen:int64`;
                 `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                 `ntrail:num`; `capwork:int64`; `fuel_en:int32`; `gray:int32`; `black:int32`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `bind_fn:num->int32`; `env_fn:num->int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
                 `idx:num`; `fuel1:int64`; `rest:(int32)list`; `seen1:int32->int32`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
              ANTS_TAC THENL [
                TRY (FIRST_X_ASSUM (MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_acyclic_dfs_halts")) (concl th) && not (is_forall (concl th)))) THEN ASM_REWRITE_TAC[FST; SND; LET_DEF; LET_END_DEF] THEN DISCH_TAC) THEN
                ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC);
                ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                IH_ENSURES_TAC
              ]
            ];
            (* Enter node: deref(top_v) -> c at pc + 0x0547 *)
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `val (top_v:int32) < val (nnodes:int32)` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
            ABBREV_TAC `c:int32 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn top_v` THEN
            SUBGOAL_THEN `val (c:int32) < val (nnodes:int32)`
              (fun h -> ASSUME_TAC h THEN ASSUME_TAC (GEN_REWRITE_RULE LAND_CONV [GSYM VAL_WORD_ZX_32_64] h)) THENL
            [EXPAND_TAC "c" THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0547`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 56) /\
                  read RAX s = word_zx c /\
                  read RBX s = vm /\ read RBP s = word_zx gray /\
                  read R12 s = word idx /\ read R13 s = word ntrail /\
                  read R14 s = word (LENGTH rest) /\ read R15 s = nodes /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  (!i. i < ntrail
                       ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                           read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_u32_stack_mem work rest s /\
                  eq_seen_mem seen nnodes seen_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x0028`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 64) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x0547) /\
                    read RDI s = vm /\ read ESI s = top_v /\
                    read RBX s = vm /\ read RBP s = word_zx gray /\
                    read R12 s = word idx /\ read R13 s = word ntrail /\
                    read R14 s = word (LENGTH rest) /\ read R15 s = nodes /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    (!i. i < ntrail
                         ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                             read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                    eq_u32_stack_mem work rest s /\
                    eq_seen_mem seen nnodes seen_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o MATCH_MP EQ_U32_STACK_TOP_POP o
                  check (fun th -> can (find_term ((=) `eq_u32_stack_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x0f6)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 246 = pc + 1294`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD; DIMINDEX_32; ARITH_RULE `~(1 MOD 2 EXP 32 = 0)`] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (3--7) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (8--9) THEN
                ENSURES_FINAL_STATE_TAC THEN
                ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                TRY_CONJS_TAC [
                  PRESERVE_EQ_BYTES_TAC;
                  EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
                  EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 303 = pc + 1351`];
                  PRESERVE_REG32_TAC ESI;
                  ALL_TAC
                ] THEN
                AC_PRESERVE_MEM_TAC;
                MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                               `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                               `bind_fn:num->int32`; `env_fn:num->int32`; `top_v:int32`;
                               `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x0547):int64`]
                              TCALC_X86_EQ_DEREF_CORRECT) THEN
                ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                  MATCH_MP_TAC BYTES_LOADED_EQ_DEREF THEN ASM_REWRITE_TAC[];
                  REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                  SUBGOAL_THEN `read memory s1 = read memory s0`
                    (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_u32_stack_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                               PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_u32_stack_mem; GSYM eq_seen_mem]) THENL
                  [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
                ]
              ];
              (* Dispatch at pc + 0x0547 on open flags, color, kind, capacity *)
              let UNPACK_C_S0 =
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                    let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                    STRIP_ASSUME_TAC d THEN
                    STRIP_ASSUME_TAC (MP (SPEC `c:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (c:int32) < val (nnodes:int32)`))
                  else fail()) THEN
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `eq_seen_mem`)) (concl th) then
                    ASSUME_TAC (MP (SPEC `c:int32` (REWRITE_RULE[eq_seen_mem] th)) (ASSUME `val (c:int32) < val (nnodes:int32)`))
                  else fail()) in
              let DFS_IH_CALL stk_tm seen_tm extra_tac =
                FIRST_X_ASSUM (MP_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `trail_p:int64`; `work:int64`; `seen:int64`;
                   `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                   `ntrail:num`; `capwork:int64`; `fuel_en:int32`; `gray:int32`; `black:int32`;
                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `bind_fn:num->int32`; `env_fn:num->int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
                   `idx:num`; `fuel1:int64`; stk_tm; seen_tm;
                   `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                ANTS_TAC THENL [
                  TRY (FIRST_X_ASSUM (MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_acyclic_dfs_halts")) (concl th) && not (is_forall (concl th)))) THEN ASM_REWRITE_TAC[FST; SND; LET_DEF; LET_END_DEF] THEN DISCH_TAC) THEN
                  extra_tac;
                  ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC] in
              ASM_CASES_TAC `word_and (flags_fn (c:int32)) (word 3:byte) = word 0` THENL [
                (* Closed node: skip -> loop *)
                ASM_REWRITE_TAC[] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x04fd`
                 `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                      read RSP s = word_sub stackpointer (word 56) /\
                      read RBX s = vm /\ read RBP s = word_zx gray /\
                      read R12 s = word idx /\ read R13 s = word ntrail /\
                      read R14 s = word (LENGTH rest) /\ read R15 s = nodes /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                      read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      (!i. i < ntrail
                           ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                               read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                      eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                      eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                      eq_u32_stack_mem work rest s /\
                      eq_seen_mem seen nnodes seen_fn s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
                  ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x12f)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 303 = pc + 1351`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  SUBGOAL_THEN `read memory s6 = read memory s0`
                    (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_u32_stack_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                               PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_u32_stack_mem; GSYM eq_seen_mem]) THENL
                  [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                  REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                  DFS_IH_CALL `rest:(int32)list` `seen_fn:int32->int32`
                    (ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC)
                ];
                ASM_CASES_TAC `(seen_fn:int32->int32) (c:int32) = black` THENL [
                  (* Already black: skip -> loop *)
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x04fd`
                   `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                        read RSP s = word_sub stackpointer (word 56) /\
                        read RBX s = vm /\ read RBP s = word_zx gray /\
                        read R12 s = word idx /\ read R13 s = word ntrail /\
                        read R14 s = word (LENGTH rest) /\ read R15 s = nodes /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        (!i. i < ntrail
                             ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                                 read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                        eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                        eq_u32_stack_mem work rest s /\
                        eq_seen_mem seen nnodes seen_fn s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
                    ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x12f)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 303 = pc + 1351`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_EQ_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (7--10) THEN
                    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    SUBGOAL_THEN `read memory s10 = read memory s0`
                      (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_u32_stack_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                                 PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_u32_stack_mem; GSYM eq_seen_mem]) THENL
                    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                    DFS_IH_CALL `rest:(int32)list` `seen_fn:int32->int32`
                      (ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC)
                  ];
                  ASM_CASES_TAC `seen_fn (c:int32) = gray` THENL [
                    (* Cycle detected! Return 0 -> epilogue *)
                    SUBGOAL_THEN `~(gray:int32 = black)` ASSUME_TAC THENL
                    [UNDISCH_TAC `~(seen_fn (c:int32) = black)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                    ASM_REWRITE_TAC[FST; SND] THEN
                    SUBGOAL_THEN `~((word 0:int64) = word 1)` (fun h -> REWRITE_TAC[h]) THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x0619`
                     `\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
                          read RSP s = word_sub stackpointer (word 56) /\
                          read RAX s = word 0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                          read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                          eq_seen_mem seen nnodes seen_fn s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
                      ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x12f)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 303 = pc + 1351`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
                      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (7--10) THEN
                      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--12) THEN
                      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--14) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      SUBGOAL_THEN `read memory s14 = read memory s0`
                        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                                   PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_seen_mem]) THENL
                      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                      AC_EPILOGUE_DISCHARGE `word 0:int64`
                    ];
                    ASM_CASES_TAC `kind_fn (c:int32) = (word 0:byte) \/ kind_fn c = (word 8:byte)` THENL [
                      (* APP or LAM: check work capacity, mark gray, push exit marker + children *)
                      ASM_REWRITE_TAC[] THEN
                      SUBGOAL_THEN `val ((args_fn:int32->int32) (c:int32)) + val ((nargs_fn:int32->int32) c) <= nargv` ASSUME_TAC THENL
                      [FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `args_fn:int32->int32`)) (concl th) then MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] else fail()); ALL_TAC] THEN
                      ASM_CASES_TAC `val (capwork:int64) < LENGTH (rest:(int32)list) + val ((nargs_fn:int32->int32) (c:int32)) + 1` THENL [
                        (* Work overflow -> return -3 *)
                        ASM_REWRITE_TAC[FST; SND] THEN
                        SUBGOAL_THEN `~((word 0xfffffffffffffffd:int64) = word 1)` (fun h -> REWRITE_TAC[h]) THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x0619`
                         `\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
                              read RSP s = word_sub stackpointer (word 56) /\
                              read RAX s = word 0xfffffffffffffffd /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                              eq_seen_mem seen nnodes seen_fn s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
                          ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x12f)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 303 = pc + 1351`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_EQ_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (7--10) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--12) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                          SUBGOAL_THEN `val (word_add (word (LENGTH (rest:(int32)list)):int64) (word (1 * val ((nargs_fn:int32->int32) (c:int32)) + 1))) = LENGTH rest + val (nargs_fn c) + 1` ASSUME_TAC THENL
                          [REWRITE_TAC[MULT_CLAUSES; GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
                           MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN
                           MP_TAC (ISPEC `(nargs_fn:int32->int32) (c:int32)` VAL_BOUND) THEN
                           REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
                          FIRST_ASSUM (DISJ_CASES_TAC o check (fun th -> is_disj (concl th) && can (find_term ((=) `word 8:byte`)) (concl th))) THENL [
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--15) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--19) THEN
                            RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (20--21) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            SUBGOAL_THEN `read memory s21 = read memory s0`
                              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                                         PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_seen_mem]) THENL
                            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--15) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`; WORD_EQ; DIMINDEX_8; ARITH_RULE `~(8 MOD 2 EXP 8 = 0 MOD 2 EXP 8)`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--17) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `8 < 256`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (18--21) THEN
                            RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (22--23) THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            SUBGOAL_THEN `read memory s23 = read memory s0`
                              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                                         PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_seen_mem]) THENL
                            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC
                          ];
                          AC_EPILOGUE_DISCHARGE `word 0xfffffffffffffffd:int64`
                        ];
                        (* Sufficient work capacity: mark gray, push exit marker + children, loop *)
                        ASM_REWRITE_TAC[] THEN
                        ABBREV_TAC `seen1:int32->int32 = (\x. if x = c then gray else seen_fn x)` THEN
                        ABBREV_TAC `stk0:(int32)list = CONS (word_or (c:int32) (word 0x80000000)) rest` THEN
                        ABBREV_TAC `stk1:(int32)list = eq_acyclic_push_args_rec argv_fn ((args_fn:int32->int32) (c:int32)) 0 (val ((nargs_fn:int32->int32) (c:int32))) stk0` THEN
                        SUBGOAL_THEN `LENGTH (stk1:(int32)list) <= val (capwork:int64) /\
                                      ALL (\x. (~bit 31 x ==> val x < val (nnodes:int32)) /\
                                               (bit 31 x ==> val (word_and x (word 0x7fffffff)) < val nnodes)) stk1`
                          STRIP_ASSUME_TAC THENL
                        [EXPAND_TAC "stk1" THEN REWRITE_TAC[LENGTH_EQ_ACYCLIC_PUSH_ARGS] THEN CONJ_TAC THENL [
                           EXPAND_TAC "stk0" THEN REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC;
                           SUBGOAL_THEN
                             `!cnt k s. val (args_fn (c:int32)) + k + cnt <= nargv /\
                                        ALL (\x. (~bit 31 x ==> val x < val (nnodes:int32)) /\
                                                 (bit 31 x ==> val (word_and x (word 0x7fffffff)) < val nnodes)) s
                                        ==> ALL (\x. (~bit 31 x ==> val x < val nnodes) /\
                                                     (bit 31 x ==> val (word_and x (word 0x7fffffff)) < val nnodes))
                                              (eq_acyclic_push_args_rec argv_fn (args_fn c) k cnt s)`
                             (fun h -> MATCH_MP_TAC h THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
                                       EXPAND_TAC "stk0" THEN REWRITE_TAC[ALL] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
                                       CONJ_TAC THENL [BITBLAST_TAC;
                                         SUBGOAL_THEN `~bit 31 (c:int32)` ASSUME_TAC THENL
                                         [REWRITE_TAC[BIT_VAL] THEN SUBGOAL_THEN `val (c:int32) DIV 2 EXP 31 = 0` SUBST1_TAC THENL
                                          [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]]; ALL_TAC] THEN
                                         SUBGOAL_THEN `word_and (word_or (c:int32) (word 0x80000000)) (word 0x7fffffff) = c`
                                           (fun th -> ASM_REWRITE_TAC[th]) THEN
                                         UNDISCH_TAC `~bit 31 (c:int32)` THEN SPEC_TAC (`c:int32`, `w:int32`) THEN BITBLAST_TAC]) THEN
                           INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[eq_acyclic_push_args_rec] THENL [
                             SIMP_TAC[];
                             STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
                             ASM_REWRITE_TAC[ALL] THEN BETA_TAC THEN
                             SUBGOAL_THEN `val (word_add (args_fn (c:int32)) (word k)) < nargv` ASSUME_TAC THENL
                             [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
                              SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
                              SUBGOAL_THEN `(val ((args_fn:int32->int32) (c:int32)) + k) MOD 2 EXP 32 = val (args_fn c) + k` SUBST1_TAC THENL
                              [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
                             SUBGOAL_THEN `val ((argv_fn:int32->int32) (word_add (args_fn (c:int32)) (word k))) < val (nnodes:int32)` ASSUME_TAC THENL
                             [ASM_SIMP_TAC[]; ALL_TAC] THEN
                             CONJ_TAC THENL [ASM_MESON_TAC[];
                               DISCH_TAC THEN UNDISCH_TAC `bit 31 ((argv_fn:int32->int32) (word_add (args_fn (c:int32)) (word k)))` THEN
                               REWRITE_TAC[BIT_VAL] THEN SUBGOAL_THEN `val ((argv_fn:int32->int32) (word_add (args_fn (c:int32)) (word k))) DIV 2 EXP 31 = 0` SUBST1_TAC THENL
                               [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]]]
                           ]
                         ]; ALL_TAC] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x04fd`
                         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                              read RSP s = word_sub stackpointer (word 56) /\
                              read RBX s = vm /\ read RBP s = word_zx gray /\
                              read R12 s = word idx /\ read R13 s = word ntrail /\
                              read R14 s = word (LENGTH stk1) /\ read R15 s = nodes /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                              read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                              (!i. i < ntrail
                                   ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                                       read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                              eq_u32_stack_mem work stk1 s /\
                              eq_seen_mem seen nnodes seen1 s` THEN
                        CONJ_TAC THENL [
                          ASM_CASES_TAC `(nargs_fn:int32->int32) (c:int32) = word 0` THENL [
                            (* 0-ary APP/LAM: mark gray, push exit marker, skip push_args *)
                            SUBGOAL_THEN `stk1:(int32)list = stk0` (fun h -> REWRITE_TAC[h]) THENL
                            [EXPAND_DROP_TAC "stk1" THEN ASM_REWRITE_TAC[VAL_WORD_0; eq_acyclic_push_args_rec]; ALL_TAC] THEN
                            ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
                            ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x12f)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 303 = pc + 1351`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (7--10) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--12) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                            SUBGOAL_THEN `val (word_add (word (LENGTH (rest:(int32)list)):int64) (word (1 * val (word 0:int32) + 1))) = LENGTH rest + 1 /\
                                          val (word_add (word (LENGTH (rest:(int32)list)):int64) (word 1)) = LENGTH rest + 1` STRIP_ASSUME_TAC THENL
                            [CONJ_TAC THEN REWRITE_TAC[VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES; GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
                             MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
                            (let FINISH_ZERO_ARITY =
                              RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_ZX_32_64; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                              ENSURES_FINAL_STATE_TAC THEN
                              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; ADD1; WORD_ADD] THEN
                              TRY_CONJS_TAC [
                                PRESERVE_EQ_BYTES_TAC;
                                EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
                                EXPAND_TAC "stk0" THEN REWRITE_TAC[LENGTH; ADD1; WORD_ADD];
                                ALL_TAC
                              ] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (EXPAND_TAC "stk0" THEN MATCH_MP_TAC EQ_U32_STACK_PUSH THEN CONJ_TAC THENL [
                                     REWRITE_TAC[eq_u32_stack_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                                     SUBGOAL_THEN `nonoverlapping (word_add work (word (4 * j)):int64, 4) (word_add work (word (4 * LENGTH (rest:(int32)list))), 4) /\
                                                   nonoverlapping (word_add work (word (4 * j)):int64, 4) (word_add seen (word (4 * val (c:int32))), 4)`
                                       STRIP_ASSUME_TAC THENL
                                     [CONJ_TAC THENL [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_ARITH_TAC; NONOVERLAPPING_TAC]; ALL_TAC] THEN
                                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                                     FIRST_ASSUM (MP_TAC o SPEC `j:num` o REWRITE_RULE[eq_u32_stack_mem] o
                                       check (fun th -> can (find_term ((=) `eq_u32_stack_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                                     ASM_REWRITE_TAC[]
                                   ] THEN NO_TAC) THEN
                              TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                                   EXPAND_TAC "seen1" THEN BETA_TAC THEN
                                   ASM_CASES_TAC `w:int32 = c` THENL [
                                     ASM_REWRITE_TAC[] THEN
                                     SUBGOAL_THEN `nonoverlapping (word_add seen (word (4 * val (c:int32))):int64, 4)
                                                                  (word_add work (word (4 * LENGTH (rest:(int32)list))), 4)` ASSUME_TAC THENL
                                     [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]];
                                     ASM_REWRITE_TAC[] THEN
                                     SUBGOAL_THEN `nonoverlapping (word_add seen (word (4 * val (w:int32))):int64, 4) (word_add seen (word (4 * val (c:int32))), 4) /\
                                                   nonoverlapping (word_add seen (word (4 * val w)):int64, 4) (word_add work (word (4 * LENGTH (rest:(int32)list))), 4)`
                                       STRIP_ASSUME_TAC THENL
                                     [CONJ_TAC THENL [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (nnodes:int32)` THEN ASM_REWRITE_TAC[VAL_EQ]; NONOVERLAPPING_TAC]; ALL_TAC] THEN
                                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                                     FIRST_ASSUM (MP_TAC o SPEC `w:int32` o REWRITE_RULE[eq_seen_mem] o
                                       check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
                                   ] THEN NO_TAC) THEN
                              AC_PRESERVE_MEM_TAC in
                            FIRST_ASSUM (DISJ_CASES_TAC o check (fun th -> is_disj (concl th) && can (find_term ((=) `word 8:byte`)) (concl th))) THENL [
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--15) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--19) THEN
                              RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; VAL_WORD_0; ADD_CLAUSES] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (20--26) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                              FINISH_ZERO_ARITY;
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--15) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`; WORD_EQ; DIMINDEX_8; ARITH_RULE `~(8 MOD 2 EXP 8 = 0 MOD 2 EXP 8)`] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--17) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `8 < 256`] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (18--21) THEN
                              RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP; VAL_WORD_0; ADD_CLAUSES] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (22--28) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                              FINISH_ZERO_ARITY
                            ]);
                            (* Non-zero arity: mark gray, push exit marker, enter push_args at pc + 0x05d0 *)
                            ENSURES_SEQUENCE_TAC `pc + 0x05d0`
                             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                                  read RSP s = word_sub stackpointer (word 56) /\
                                  read RBX s = vm /\ read RBP s = word_zx gray /\
                                  read R12 s = word idx /\ read R13 s = word ntrail /\
                                  read R14 s = word (LENGTH stk0) /\ read R15 s = nodes /\
                                  read R8 s = word (0 + val (nargs_fn c)) /\
                                  read R9 s = word_zx (args_fn c) /\
                                  read R10 s = argv /\ read R11 s = work /\ read RCX s = word 0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  (!i. i < ntrail
                                       ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                                           read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                                  eq_u32_stack_mem work stk0 s /\
                                  eq_seen_mem seen nnodes seen1 s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
                              ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x12f)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 303 = pc + 1351`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_EQ_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (7--10) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--12) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                              SUBGOAL_THEN `val (word_add (word (LENGTH (rest:(int32)list)):int64) (word (1 * val ((nargs_fn:int32->int32) (c:int32)) + 1))) = LENGTH rest + val (nargs_fn c) + 1` ASSUME_TAC THENL
                              [REWRITE_TAC[MULT_CLAUSES; GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
                               MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `capwork:int64` VAL_BOUND) THEN
                               MP_TAC (ISPEC `(nargs_fn:int32->int32) (c:int32)` VAL_BOUND) THEN
                               REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
                              (let FINISH_TO_PUSH_ARGS =
                                RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_ZX_32_64; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                                ENSURES_FINAL_STATE_TAC THEN
                                ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_ZX_32_64_EQ_WORD; ADD_CLAUSES] THEN
                                TRY_CONJS_TAC [
                                  PRESERVE_EQ_BYTES_TAC;
                                  EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
                                  EXPAND_TAC "stk0" THEN REWRITE_TAC[LENGTH; ADD1; WORD_ADD];
                                  ALL_TAC
                                ] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (EXPAND_TAC "stk0" THEN MATCH_MP_TAC EQ_U32_STACK_PUSH THEN CONJ_TAC THENL [
                                       REWRITE_TAC[eq_u32_stack_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                                       SUBGOAL_THEN `nonoverlapping (word_add work (word (4 * j)):int64, 4) (word_add work (word (4 * LENGTH (rest:(int32)list))), 4) /\
                                                     nonoverlapping (word_add work (word (4 * j)):int64, 4) (word_add seen (word (4 * val (c:int32))), 4)`
                                         STRIP_ASSUME_TAC THENL
                                       [CONJ_TAC THENL [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN ASM_ARITH_TAC; NONOVERLAPPING_TAC]; ALL_TAC] THEN
                                       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                                       FIRST_ASSUM (MP_TAC o SPEC `j:num` o REWRITE_RULE[eq_u32_stack_mem] o
                                         check (fun th -> can (find_term ((=) `eq_u32_stack_mem`)) (concl th))) THEN ASM_SIMP_TAC[];
                                       ASM_REWRITE_TAC[]
                                     ] THEN NO_TAC) THEN
                                TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                                     EXPAND_TAC "seen1" THEN BETA_TAC THEN
                                     ASM_CASES_TAC `w:int32 = c` THENL [
                                       ASM_REWRITE_TAC[] THEN
                                       SUBGOAL_THEN `nonoverlapping (word_add seen (word (4 * val (c:int32))):int64, 4)
                                                                    (word_add work (word (4 * LENGTH (rest:(int32)list))), 4)` ASSUME_TAC THENL
                                       [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]];
                                       ASM_REWRITE_TAC[] THEN
                                       SUBGOAL_THEN `nonoverlapping (word_add seen (word (4 * val (w:int32))):int64, 4) (word_add seen (word (4 * val (c:int32))), 4) /\
                                                     nonoverlapping (word_add seen (word (4 * val w)):int64, 4) (word_add work (word (4 * LENGTH (rest:(int32)list))), 4)`
                                         STRIP_ASSUME_TAC THENL
                                       [CONJ_TAC THENL [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (nnodes:int32)` THEN ASM_REWRITE_TAC[VAL_EQ]; NONOVERLAPPING_TAC]; ALL_TAC] THEN
                                       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                                       FIRST_ASSUM (MP_TAC o SPEC `w:int32` o REWRITE_RULE[eq_seen_mem] o
                                         check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[]
                                     ] THEN NO_TAC) THEN
                                AC_PRESERVE_MEM_TAC in
                              FIRST_ASSUM (DISJ_CASES_TAC o check (fun th -> is_disj (concl th) && can (find_term ((=) `word 8:byte`)) (concl th))) THENL [
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--15) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--19) THEN
                                RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (20--26) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (27--30) THEN
                                FINISH_TO_PUSH_ARGS;
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--15) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`; WORD_EQ; DIMINDEX_8; ARITH_RULE `~(8 MOD 2 EXP 8 = 0 MOD 2 EXP 8)`] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--17) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `8 < 256`] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (18--21) THEN
                                RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (22--28) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (29--32) THEN
                                FINISH_TO_PUSH_ARGS
                              ]);
                              (* Call TCALC_X86_EQ_ACYCLIC_PUSH_ARGS *)
                              UNPACK_AC_NO THEN
                              MP_TAC (SPECL [`val ((nargs_fn:int32->int32) (c:int32))`; `pc:num`; `work:int64`; `argv:int64`;
                                             `argv_fn:int32->int32`; `capwork:int64`; `(args_fn:int32->int32) (c:int32)`;
                                             `0`; `nargv:num`; `stk0:(int32)list`] TCALC_X86_EQ_ACYCLIC_PUSH_ARGS) THEN
                              ANTS_TAC THENL [
                                ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
                                TRY (EXPAND_TAC "stk0" THEN REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC THEN NO_TAC) THEN
                                TRY (UNDISCH_TAC `~((nargs_fn:int32->int32) (c:int32) = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN ARITH_TAC THEN NO_TAC) THEN
                                NONOVERLAPPING_TAC;
                                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                              ] THEN
                              REPEAT CONJ_TAC THENL [
                                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [
                                  MATCH_MP_TAC BYTES_LOADED_EQ_ACYCLIC THEN ASM_REWRITE_TAC[];
                                  FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o
                                    check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN SIMP_TAC[]
                                ];
                                REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                SUBGOAL_THEN `LENGTH (stk0:(int32)list) + val (nargs_fn (c:int32)) = LENGTH (stk1:(int32)list)`
                                  (fun th -> ASM_REWRITE_TAC[th]) THENL
                                [EXPAND_TAC "stk1" THEN REWRITE_TAC[LENGTH_EQ_ACYCLIC_PUSH_ARGS]; ALL_TAC] THEN
                                TRY_CONJS_TAC [PRESERVE_EQ_BYTES_TAC; EXPAND_DROP_TAC "stk1" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                                AC_PRESERVE_MEM_TAC
                              ]
                            ]
                          ];
                          DFS_IH_CALL `stk1:(int32)list` `seen1:int32->int32`
                            (ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF])
                        ]
                      ];
                      (* Non-APP/LAM open leaf: mark black and continue *)
                      ASM_REWRITE_TAC[] THEN
                      ABBREV_TAC `seen1:int32->int32 = (\x. if x = c then black else seen_fn x)` THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x04fd`
                       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                            read RSP s = word_sub stackpointer (word 56) /\
                            read RBX s = vm /\ read RBP s = word_zx gray /\
                            read R12 s = word idx /\ read R13 s = word ntrail /\
                            read R14 s = word (LENGTH rest) /\ read R15 s = nodes /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                            (!i. i < ntrail
                                 ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                                     read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                            eq_u32_stack_mem work rest s /\
                            eq_seen_mem seen nnodes seen1 s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
                        ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x12f)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 303 = pc + 1351`]; ALL_TAC] THEN
                        SUBGOAL_THEN `~(kind_fn (c:int32) = (word 0:byte)) /\ ~(kind_fn c = (word 8:byte))` STRIP_ASSUME_TAC THENL
                        [ASM_MESON_TAC[]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (7--10) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--12) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--15) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--17) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `8 < 256`] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (18--20) THEN
                        RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_ZX_32_64; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                        ENSURES_FINAL_STATE_TAC THEN
                        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN
                        TRY_CONJS_TAC [
                          PRESERVE_EQ_BYTES_TAC;
                          EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
                          ALL_TAC
                        ] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                             EXPAND_TAC "seen1" THEN BETA_TAC THEN
                             ASM_CASES_TAC `w:int32 = c` THEN ASM_REWRITE_TAC[] THEN
                             SUBGOAL_THEN `nonoverlapping (word_add seen (word (4 * val (w:int32))):int64, 4) (word_add seen (word (4 * val (c:int32))), 4)` ASSUME_TAC THENL
                             [MATCH_MP_TAC EQ_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (nnodes:int32)` THEN ASM_REWRITE_TAC[VAL_EQ]; ALL_TAC] THEN
                             PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                             FIRST_ASSUM (MP_TAC o SPEC `w:int32` o REWRITE_RULE[eq_seen_mem] o
                               check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                        AC_PRESERVE_MEM_TAC;
                        DFS_IH_CALL `rest:(int32)list` `seen1:int32->int32`
                          (ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN ASM_ARITH_TAC)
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

(* Trail loop theorem for .Leq_acyclic at pc + 0x0457 (.Leqa_trail_loop). *)
let TCALC_X86_EQ_ACYCLIC_TRAIL_LOOP = prove
 (`!rem_n pc vm nodes argv bind_p env_p trail_p work seen
     nnodes nargv capbind capenv ntrail capwork fuel_en gray black
     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn
     trail_slot trail_old dfs_steps idx fuel seen_fn
     stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     idx + rem_n = ntrail /\ ntrail < 2 EXP 64 /\ 8 * ntrail <= 2 EXP 64 /\
     nargv < 2 EXP 32 /\ val nnodes < 2 EXP 31 /\
     4 * val capwork <= 2 EXP 64 /\ 4 * val nnodes <= 2 EXP 64 /\
     ~(bind_p = word 0) /\ ~(env_p = word 0) /\
     (!i. i < ntrail /\ trail_old i = word 0
          ==> (~bit 31 (trail_slot i) ==> val (trail_slot i) < val capbind) /\
              (bit 31 (trail_slot i) ==> val (word_and (trail_slot i) (word 0x7fffffff)) < val capenv)) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     eq_acyclic_nonoverlap pc vm nodes argv bind_p env_p trail_p work seen
       nnodes nargv capbind capenv ntrail capwork stackpointer /\
     eq_acyclic_trail_halts rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
       bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
       idx fuel seen_fn
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0457) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read RBP s = word_zx gray /\
                read R12 s = word idx /\ read R13 s = word ntrail /\ read R15 s = nodes /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                (!i. i < ntrail
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_seen_mem seen nnodes seen_fn s)
           (\s. let tr = eq_acyclic_trail_spec rem_n df kind_fn flags_fn nargs_fn args_fn argv_fn
                           bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en gray black
                           idx fuel seen_fn in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST tr /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 144))) s = FST (SND tr) /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                eq_seen_mem seen nnodes (SND (SND tr)) s)
           (eq_acyclic_write_frame stackpointer vm work seen capwork nnodes)`,
  let UNPACK_AC_NO =
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_acyclic_nonoverlap; LET_DEF; LET_END_DEF] o
      check (fun th -> can (find_term ((=) `eq_acyclic_nonoverlap`)) (concl th))) in
  let AC_EPILOGUE_DISCHARGE rv_tm =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; rv_tm]
                  TCALC_X86_EQ_ACYCLIC_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s1 = read memory s0`
        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                   PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM eq_seen_mem]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
    ] in
  let AC_PRESERVE_MEM_TAC =
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (STACK_MAYCHANGE_TAC `64` THEN NO_TAC) THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
         TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
         TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o
           check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC `w:int32` o REWRITE_RULE[eq_seen_mem] o
      check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] in
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[eq_acyclic_trail_spec; eq_acyclic_trail_halts; eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    (* Base case rem = 0: idx = ntrail -> return 1 *)
    REWRITE_TAC[ADD_CLAUSES; FST; SND] THEN STRIP_TAC THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0619`
     `\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
          read RSP s = word_sub stackpointer (word 56) /\
          read RAX s = word 1 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes32 (word_add vm (word 168))) s = black /\
          eq_seen_mem seen nnodes seen_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
      ABBREV_TAC `pc_ac = pc + 0x0418` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x03f)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 63 = pc + 1111`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (3--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s4 = read memory s0`
        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                   PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_seen_mem]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
      AC_EPILOGUE_DISCHARGE `word 1:int64`
    ];
    (* Inductive step rem = SUC rem *)
    STRIP_TAC THEN
    SUBGOAL_THEN `idx < ntrail /\ val (word idx:int64) = idx /\ val (word ntrail:int64) = ntrail /\
                  word_add (word idx:int64) (word 1) = word (SUC idx) /\
                  word_add (word_add (trail_p:int64) (word (8 * idx))) (word 4) = word_add trail_p (word (8 * idx + 4))`
      STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THENL [
       ASM_ARITH_TAC;
       REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
       REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
       REWRITE_TAC[ADD1; WORD_ADD];
       REWRITE_TAC[EQ_WORD_ADD_4_MUL_8]
     ]; ALL_TAC] THEN
    let TRAIL_NEXT_AND_IH fuel_tm seen_tm =
      ENSURES_SEQUENCE_TAC `pc + 0x0457`
       (subst [fuel_tm, `fuel_v:int64`; seen_tm, `seen_v:int32->int32`]
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 56) /\
              read RBX s = vm /\ read RBP s = word_zx gray /\
              read R12 s = word (SUC idx) /\ read R13 s = word ntrail /\ read R15 s = nodes /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel_v /\
              read (memory :> bytes32 (word_add vm (word 168))) s = black /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              (!i. i < ntrail
                   ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                       read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_seen_mem seen nnodes seen_v s`) THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
        ABBREV_TAC `pc_ac = pc + 0x0418` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x1d3)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 467 = pc + 1515`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s2 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                     PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_seen_mem]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
        FIRST_X_ASSUM (MP_TAC o REWRITE_RULE[LET_DEF; LET_END_DEF] o SPECL
          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `trail_p:int64`; `work:int64`; `seen:int64`;
           `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
           `ntrail:num`; `capwork:int64`; `fuel_en:int32`; `gray:int32`; `black:int32`;
           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `bind_fn:num->int32`; `env_fn:num->int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
           `dfs_steps:num->num`; `SUC idx`; fuel_tm; seen_tm;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
        ANTS_TAC THENL [
          TRY (FIRST_X_ASSUM (MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_acyclic_trail_halts")) (concl th) && not (is_forall (concl th)))) THEN ASM_REWRITE_TAC[FST; SND; LET_DEF; LET_END_DEF] THEN STRIP_TAC) THEN
          ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN TRY ASM_ARITH_TAC;
          ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN IH_ENSURES_TAC]
      ] in
    ASM_CASES_TAC `trail_old (idx:num) = (word 0:int32)` THENL [
      (* Fresh bind: trail_old idx = 0 *)
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM (MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_acyclic_trail_halts")) (concl th) && not (is_forall (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ABBREV_TAC `slot:int32 = trail_slot (idx:num)` THEN
      ABBREV_TAC `target:int32 = if bit 31 (slot:int32) then env_fn (val (word_and slot (word 0x7fffffff))) else bind_fn (val slot)` THEN
      SUBGOAL_THEN `(~bit 31 (slot:int32) ==> val slot < val (capbind:int32)) /\
                    (bit 31 slot ==> val (word_and slot (word 0x7fffffff)) < val (capenv:int32))` STRIP_ASSUME_TAC THENL
      [EXPAND_DROP_TAC "slot" THEN FIRST_ASSUM (fun th ->
         if is_forall (concl th) && is_imp (snd (dest_forall (concl th))) &&
            can (find_term ((=) `trail_slot:num->int32`)) (concl th) then
           MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]
         else fail()); ALL_TAC] THEN
      ASM_CASES_TAC `target:int32 = word 0` THENL [
        (* Target is 0 -> skip to pc + 0x05eb -> next trail entry *)
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x05eb`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 56) /\
              read RBX s = vm /\ read RBP s = word_zx gray /\
              read R12 s = word idx /\ read R13 s = word ntrail /\ read R15 s = nodes /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes32 (word_add vm (word 168))) s = black /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              (!i. i < ntrail
                   ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                       read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_seen_mem seen nnodes seen_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add trail_p (word (8 * idx)))) s0 = slot /\
                        read (memory :> bytes32 (word_add trail_p (word (8 * idx + 4)))) s0 = word 0` STRIP_ASSUME_TAC THENL
          [EXPAND_DROP_TAC "slot" THEN CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
          FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_bind_env_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_bind_env_mem] th) else fail()) THEN
          ABBREV_TAC `pc_ac = pc + 0x0418` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x03f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 63 = pc + 1111`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (6--8) THEN
          ASM_CASES_TAC `bit 31 (slot:int32)` THENL [
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
            SUBGOAL_THEN `read (memory :> bytes32 (word_add env_p (word (4 * val (word_and (slot:int32) (word 0x7fffffff)))))) s8 = word 0` ASSUME_TAC THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN SUBGOAL_THEN `env_fn (val (word_and (slot:int32) (word 0x7fffffff))) = target` MP_TAC THENL
             [EXPAND_DROP_TAC "target" THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (9--13) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_AND_IDEM32; VAL_WORD_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s13 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                         PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_seen_mem]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
            SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val (slot:int32))))) s8 = word 0` ASSUME_TAC THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN SUBGOAL_THEN `bind_fn (val (slot:int32)) = target` MP_TAC THENL
             [EXPAND_DROP_TAC "target" THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (9--13) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_AND_IDEM32; VAL_WORD_0] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `read memory s13 = read memory s0`
              (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                         PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_seen_mem]) THENL
            [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC
          ];
          TRAIL_NEXT_AND_IH `fuel:int64` `seen_fn:int32->int32`
        ];
        (* Target <> 0: deref(target) -> c at pc + 0x04a2 *)
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `val (target:int32) < val (nnodes:int32)` ASSUME_TAC THENL
        [EXPAND_TAC "target" THEN COND_CASES_TAC THENL
         [FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `env_fn:num->int32`)) (concl th) then MATCH_MP_TAC th THEN ASM_MESON_TAC[] else fail());
          FIRST_ASSUM (fun th -> if is_forall (concl th) && can (find_term ((=) `bind_fn:num->int32`)) (concl th) then MATCH_MP_TAC th THEN ASM_MESON_TAC[] else fail())]; ALL_TAC] THEN
        ABBREV_TAC `c:int32 = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn target` THEN
        SUBGOAL_THEN `val (c:int32) < val (nnodes:int32)` ASSUME_TAC THENL
        [EXPAND_TAC "c" THEN MATCH_MP_TAC EQ_DEREF_IN_BOUNDS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x04a2`
         `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
              read RSP s = word_sub stackpointer (word 56) /\
              read RAX s = word_zx c /\
              read RBX s = vm /\ read RBP s = word_zx gray /\
              read R12 s = word idx /\ read R13 s = word ntrail /\ read R15 s = nodes /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes32 (word_add vm (word 168))) s = black /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              (!i. i < ntrail
                   ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                       read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
              eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
              eq_seen_mem seen nnodes seen_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x0028`
           `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RSP s = word_sub stackpointer (word 64) /\
                read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x04a2) /\
                read RDI s = vm /\ read ESI s = target /\
                read RBX s = vm /\ read RBP s = word_zx gray /\
                read R12 s = word idx /\ read R13 s = word ntrail /\ read R15 s = nodes /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                (!i. i < ntrail
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_seen_mem seen nnodes seen_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
            SUBGOAL_THEN `read (memory :> bytes32 (word_add trail_p (word (8 * idx)))) s0 = slot /\
                          read (memory :> bytes32 (word_add trail_p (word (8 * idx + 4)))) s0 = word 0` STRIP_ASSUME_TAC THENL
            [EXPAND_DROP_TAC "slot" THEN CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
            FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_bind_env_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_bind_env_mem] th) else fail()) THEN
            ABBREV_TAC `pc_ac = pc + 0x0418` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x03f)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 63 = pc + 1111`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (3--5) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (6--8) THEN
            (let FINISH_TO_DEREF =
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              TRY_CONJS_TAC [
                PRESERVE_EQ_BYTES_TAC;
                EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
                EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 138 = pc + 1186`];
                PRESERVE_REG32_TAC ESI;
                ALL_TAC
              ] THEN
              AC_PRESERVE_MEM_TAC in
            ASM_CASES_TAC `bit 31 (slot:int32)` THENL [
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
              SUBGOAL_THEN `read (memory :> bytes32 (word_add env_p (word (4 * val (word_and (slot:int32) (word 0x7fffffff)))))) s8 = target` ASSUME_TAC THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN SUBGOAL_THEN `env_fn (val (word_and (slot:int32) (word 0x7fffffff))) = target` MP_TAC THENL
               [EXPAND_DROP_TAC "target" THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (9--13) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_AND_IDEM32; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (14--15) THEN FINISH_TO_DEREF;
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_TESTL_BIT31] THEN
              SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val (slot:int32))))) s8 = target` ASSUME_TAC THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN SUBGOAL_THEN `bind_fn (val (slot:int32)) = target` MP_TAC THENL
               [EXPAND_DROP_TAC "target" THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (9--13) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; WORD_AND_IDEM32; VAL_EQ_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (14--15) THEN FINISH_TO_DEREF
            ]);
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                           `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                           `bind_fn:num->int32`; `env_fn:num->int32`; `target:int32`;
                           `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x04a2):int64`]
                          TCALC_X86_EQ_DEREF_CORRECT) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC BYTES_LOADED_EQ_DEREF THEN ASM_REWRITE_TAC[];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `read memory s1 = read memory s0`
                (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                           PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_seen_mem]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
            ]
          ];
          (* Check open/black/APP|LAM at pc + 0x04a2 *)
          let UNPACK_C_S0 =
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then
                let d = REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                STRIP_ASSUME_TAC d THEN
                STRIP_ASSUME_TAC (MP (SPEC `c:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 d))))) (ASSUME `val (c:int32) < val (nnodes:int32)`))
              else fail()) THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `eq_seen_mem`)) (concl th) then
                ASSUME_TAC (MP (SPEC `c:int32` (REWRITE_RULE[eq_seen_mem] th)) (ASSUME `val (c:int32) < val (nnodes:int32)`))
              else fail()) in
          ASM_CASES_TAC `word_and (flags_fn (c:int32)) (word 3:byte) = word 0 \/ (seen_fn:int32->int32) c = black \/ ~(kind_fn c = word 0 \/ kind_fn c = word 8)` THENL [
            (* Skip to pc + 0x05eb -> next trail entry *)
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x05eb`
             `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                  read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\ read RBP s = word_zx gray /\
                  read R12 s = word idx /\ read R13 s = word ntrail /\ read R15 s = nodes /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  (!i. i < ntrail
                       ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                           read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                  eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                  eq_seen_mem seen nnodes seen_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
              ABBREV_TAC `pc_ac = pc + 0x0418` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x08a)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 138 = pc + 1186`]; ALL_TAC] THEN
              (let FINISH_SKIP_TO_5EB s_step =
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                SUBGOAL_THEN (mk_eq (mk_comb (`read memory`, s_step), `read memory s0`))
                  (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                             PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_seen_mem]) THENL
                [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC in
              X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
              ASM_CASES_TAC `word_and (flags_fn (c:int32)) (word 3:byte) = word 0` THENL [
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_WORD_0] THEN
                FINISH_SKIP_TO_5EB `s6:x86state`;
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (7--10) THEN
                ASM_CASES_TAC `(seen_fn:int32->int32) (c:int32) = black` THENL [
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  FINISH_SKIP_TO_5EB `s10:x86state`;
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  SUBGOAL_THEN `~(kind_fn (c:int32) = (word 0:byte)) /\ ~(kind_fn c = (word 8:byte))` STRIP_ASSUME_TAC THENL
                  [ASM_MESON_TAC[]; ALL_TAC] THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--13) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (14--15) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `8 < 256`] THEN
                  FINISH_SKIP_TO_5EB `s15:x86state`
                ]
              ]);
              TRAIL_NEXT_AND_IH `fuel:int64` `seen_fn:int32->int32`
            ];
            (* Start DFS on [c] *)
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `~(word_and (flags_fn (c:int32)) (word 3:byte) = word 0) /\
                          ~((seen_fn:int32->int32) c = black) /\
                          (kind_fn c = word 0 \/ kind_fn c = word 8)` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
            ASM_CASES_TAC `val (capwork:int64) < 1` THENL [
              (* capwork = 0 -> return -3 *)
              ASM_REWRITE_TAC[FST; SND] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x0619`
               `\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
                    read RSP s = word_sub stackpointer (word 56) /\
                    read RAX s = word 0xfffffffffffffffd /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                    eq_seen_mem seen nnodes seen_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
                ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x08a)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 138 = pc + 1186`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (7--10) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                FIRST_ASSUM (DISJ_CASES_TAC o check (fun th -> is_disj (concl th) && can (find_term ((=) `word 8:byte`)) (concl th))) THENL [
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--13) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (14--15) THEN
                  RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_1; GSYM NOT_LT] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--17) THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  SUBGOAL_THEN `read memory s17 = read memory s0`
                    (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                               PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_seen_mem]) THENL
                  [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                  REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--13) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`; WORD_EQ; DIMINDEX_8; ARITH_RULE `~(8 MOD 2 EXP 8 = 0 MOD 2 EXP 8)`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (14--15) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `8 < 256`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--17) THEN
                  RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_1; GSYM NOT_LT] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (18--19) THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  SUBGOAL_THEN `read memory s19 = read memory s0`
                    (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                               PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_seen_mem]) THENL
                  [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                  REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC
                ];
                AC_EPILOGUE_DISCHARGE `word 0xfffffffffffffffd:int64`
              ];
              (* capwork >= 1: push c onto work[0], enter DFS at pc + 0x04fd *)
              ASM_REWRITE_TAC[] THEN
              FIRST_X_ASSUM (MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_acyclic_dfs_halts")) (concl th) && not (is_forall (concl th)))) THEN
              ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
              ABBREV_TAC `dr = eq_acyclic_dfs_spec (dfs_steps (idx:num)) (eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn)
                                 kind_fn flags_fn nargs_fn args_fn argv_fn capwork fuel_en gray black fuel [c] seen_fn` THEN
              ABBREV_TUPLE_TAC "dr" ["drc"; "fuel1"; "seen1"] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x04fd`
               `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                    read RSP s = word_sub stackpointer (word 56) /\
                    read RBX s = vm /\ read RBP s = word_zx gray /\
                    read R12 s = word idx /\ read R13 s = word ntrail /\
                    read R14 s = word (LENGTH [c:int32]) /\ read R15 s = nodes /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    (!i. i < ntrail
                         ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                             read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                    eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                    eq_u32_stack_mem work [c] s /\
                    eq_seen_mem seen nnodes seen_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN UNPACK_C_S0 THEN
                ABBREV_TAC `pc_ac = pc + 0x0418` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x08a)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 138 = pc + 1186`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--6) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (7--10) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_ZX_32_64; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; EQ_NODE40_ADDR]) THEN
                (let FINISH_PUSH_C =
                  RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_ZX_32_64; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                  ENSURES_FINAL_STATE_TAC THEN
                  ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; LENGTH; ARITH_RULE `SUC 0 = 1`] THEN
                  TRY_CONJS_TAC [
                    PRESERVE_EQ_BYTES_TAC;
                    EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
                    REWRITE_TAC[eq_u32_stack_mem; LENGTH; REVERSE; APPEND; ARITH_RULE `j < SUC 0 <=> j = 0`] THEN
                    X_GEN_TAC `j:num` THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0; EL; HD] THEN ASM_REWRITE_TAC[];
                    ALL_TAC
                  ] THEN
                  AC_PRESERVE_MEM_TAC in
                FIRST_ASSUM (DISJ_CASES_TAC o check (fun th -> is_disj (concl th) && can (find_term ((=) `word 8:byte`)) (concl th))) THENL [
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--13) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (14--15) THEN
                  RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_1; GSYM NOT_LT] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--18) THEN FINISH_PUSH_C;
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (11--13) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `0 < 256`; WORD_EQ; DIMINDEX_8; ARITH_RULE `~(8 MOD 2 EXP 8 = 0 MOD 2 EXP 8)`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (14--15) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE; ARITH_RULE `8 < 256`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--17) THEN
                  RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_1; GSYM NOT_LT] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (18--20) THEN FINISH_PUSH_C
                ]);
                (* Call TCALC_X86_EQ_ACYCLIC_DFS_LOOP *)
                SUBGOAL_THEN `~bit 31 (c:int32)` ASSUME_TAC THENL
                [REWRITE_TAC[BIT_VAL] THEN SUBGOAL_THEN `val (c:int32) DIV 2 EXP 31 = 0` SUBST1_TAC THENL
                 [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]]; ALL_TAC] THEN
                MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] (SPECL [`(dfs_steps:num->num) idx`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
                               `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `work:int64`; `seen:int64`;
                               `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                               `ntrail:num`; `capwork:int64`; `fuel_en:int32`; `gray:int32`; `black:int32`;
                               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                               `bind_fn:num->int32`; `env_fn:num->int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
                               `idx:num`; `fuel:int64`; `[c:int32]`; `seen_fn:int32->int32`;
                               `stackpointer:int64`; `returnaddress:int64`;
                               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                              TCALC_X86_EQ_ACYCLIC_DFS_LOOP)) THEN
                ANTS_TAC THENL [
                  ASM_REWRITE_TAC[LENGTH; ALL; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
                  REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC
                ] THEN
                ASM_CASES_TAC `drc:int64 = word 1` THENL [
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x05eb`
                    `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                         read RSP s = word_sub stackpointer (word 56) /\
                         read RBX s = vm /\ read RBP s = word_zx gray /\
                         read R12 s = word idx /\ read R13 s = word ntrail /\ read R15 s = nodes /\
                         read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                         read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                         read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                         read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                         read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                         read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                         read (memory :> bytes64 stackpointer) s = returnaddress /\
                         read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                         read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                         read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                         read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                         read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                         read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                         read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                         (!i. i < ntrail
                              ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                                  read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                         eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                         eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                         eq_seen_mem seen nnodes seen1 s` THEN
                  CONJ_TAC THENL [
                    FIRST_X_ASSUM (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
                    ];
                    TRAIL_NEXT_AND_IH `fuel1:int64` `seen1:int32->int32`
                  ];
                  (* DFS returned early (cycle / budget / need_work): postcondition already matches! *)
                  ASM_REWRITE_TAC[FST; SND] THEN
                  FIRST_X_ASSUM (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                    REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
                  ]
                ]
              ]
            ]
          ]
        ]
      ];
      (* Non-fresh bind (trail_old idx <> 0): jump straight to pc + 0x05eb -> next trail entry *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x05eb`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 56) /\
            read RBX s = vm /\ read RBP s = word_zx gray /\
            read R12 s = word idx /\ read R13 s = word ntrail /\ read R15 s = nodes /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            (!i. i < ntrail
                 ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                     read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_seen_mem seen nnodes seen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add trail_p (word (8 * idx + 4)))) s0 = trail_old idx` ASSUME_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ABBREV_TAC `pc_ac = pc + 0x0418` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x03f)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 1048) + 63 = pc + 1111`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (3--5) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `read memory s5 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; eq_dag_ro_mem; eq_bind_env_mem; eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                     PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM bytes_loaded; GSYM eq_dag_ro_mem; GSYM eq_bind_env_mem; GSYM eq_seen_mem]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
        TRAIL_NEXT_AND_IH `fuel:int64` `seen_fn:int32->int32`
      ]
    ]
  ]);;

let TCALC_X86_EQ_ACYCLIC_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p trail_p work seen
     nnodes nargv capbind capenv mark ntrail capwork fuel_en seengen
     kind_fn flags_fn nargs_fn args_fn val_fn argv_fn bind_fn env_fn
     trail_slot trail_old dfs_steps fuel seen_fn
     stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
     let df = eq_deref_spec nnodes kind_fn val_fn bind_p env_p capbind capenv bind_fn env_fn in
     mark < 2 EXP 64 /\ ntrail < 2 EXP 64 /\ 8 * ntrail <= 2 EXP 64 /\
     nargv < 2 EXP 32 /\ val nnodes < 2 EXP 31 /\
     4 * val capwork <= 2 EXP 64 /\ 4 * val nnodes <= 2 EXP 64 /\
     ~(bind_p = word 0) /\ ~(env_p = word 0) /\
     (!i. i < ntrail /\ trail_old i = word 0
          ==> (~bit 31 (trail_slot i) ==> val (trail_slot i) < val capbind) /\
              (bit 31 (trail_slot i) ==> val (word_and (trail_slot i) (word 0x7fffffff)) < val capenv)) /\
     (!u:int32. val u < val nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
     (!j:int32. val j < nargv ==> val (argv_fn j) < val nnodes) /\
     (!i. i < val capbind /\ ~(bind_fn i = word 0) ==> val (bind_fn i) < val nnodes) /\
     (!i. i < val capenv /\ ~(env_fn i = word 0) ==> val (env_fn i) < val nnodes) /\
     eq_acyclic_nonoverlap pc vm nodes argv bind_p env_p trail_p work seen
       nnodes nargv capbind capenv ntrail capwork stackpointer /\
     eq_acyclic_halts df kind_fn flags_fn nargs_fn args_fn argv_fn
       bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en
       mark ntrail seengen fuel seen_fn
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
                read RIP s = word (pc + 0x0418) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = word mark /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                (!i. i < ntrail
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
                eq_seen_mem seen nnodes seen_fn s)
           (\s. let res = eq_acyclic_spec df kind_fn flags_fn nargs_fn args_fn argv_fn
                            bind_fn env_fn trail_slot trail_old dfs_steps capwork fuel_en
                            mark ntrail seengen fuel seen_fn in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND res) /\
                read (memory :> bytes64 (word_add vm (word 144))) s = FST (SND (SND res)) /\
                eq_seen_mem seen nnodes (SND (SND (SND res))) s)
           (eq_acyclic_write_frame stackpointer vm work seen capwork nnodes)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[eq_acyclic_spec; eq_acyclic_halts; eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `val (word mark:int64) = mark /\ val (word ntrail:int64) = ntrail` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  let UNPACK_AC_NO =
    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[eq_acyclic_nonoverlap; LET_DEF; LET_END_DEF] o
      check (fun th -> can (find_term ((=) `eq_acyclic_nonoverlap`)) (concl th))) in
  let AC_EPILOGUE_DISCHARGE rv_tm =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`; rv_tm]
                  TCALC_X86_EQ_ACYCLIC_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `read memory s1 = read memory s0`
        (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[eq_seen_mem; READ_COMPONENT_COMPOSE] THEN
                   PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM eq_seen_mem]) THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN ASM_REWRITE_TAC[]]
    ] in
  let AC_PRESERVE_MEM_TAC =
    REPEAT CONJ_TAC THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (STACK_MAYCHANGE_TAC `64` THEN NO_TAC) THEN
    TRY (X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
         TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `eq_dag_ro_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (REWRITE_TAC[eq_bind_env_mem] THEN REPEAT CONJ_TAC THEN
         TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[eq_bind_env_mem] o
           check (fun th -> can (find_term ((=) `eq_bind_env_mem`)) (concl th))) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[eq_seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC `w:int32` o REWRITE_RULE[eq_seen_mem] o
      check (fun th -> can (find_term ((=) `eq_seen_mem`)) (concl th))) THEN ASM_SIMP_TAC[] in
  ASM_CASES_TAC `ntrail <= mark` THENL [
    ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0619`
     `\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
          read RSP s = word_sub stackpointer (word 56) /\
          read RAX s = word 1 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          eq_seen_mem seen nnodes seen_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
      ABBREV_TAC `pc_ac = pc + 0x0418` THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--12) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--14) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY_CONJS_TAC [
        PRESERVE_EQ_BYTES_TAC;
        EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
        REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_acyclic_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
        SUBGOAL_THEN `nonoverlapping (word (pc + 1048):int64, 528) (word_sub stackpointer (word 64), 72)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
        FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `tcalc_x86_eq_acyclic_mc`)) (concl th))) THEN
        REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_acyclic_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
        ALL_TAC
      ] THEN
      AC_PRESERVE_MEM_TAC;
      AC_EPILOGUE_DISCHARGE `word 1:int64`
    ];
    ASM_CASES_TAC `0xfffffffd <= val (seengen:int32)` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0619`
       `\s. bytes_loaded s (word (pc + 0x0418)) tcalc_x86_eq_acyclic_mc /\
            read RSP s = word_sub stackpointer (word 56) /\
            read RAX s = word 0xfffffffffffffffa /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            eq_seen_mem seen nnodes seen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
        ABBREV_TAC `pc_ac = pc + 0x0418` THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--12) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--15) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC [16] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        TRY_CONJS_TAC [
          PRESERVE_EQ_BYTES_TAC;
          EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
          REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_acyclic_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN
          SUBGOAL_THEN `nonoverlapping (word (pc + 1048):int64, 528) (word_sub stackpointer (word 64), 72)` ASSUME_TAC THENL
          [NONOVERLAPPING_TAC; ALL_TAC] THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN REWRITE_TAC (stack_frame_rews `64`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
          FIRST_ASSUM (MP_TAC o check (fun th -> can (find_term ((=) `tcalc_x86_eq_acyclic_mc`)) (concl th))) THEN
          REWRITE_TAC[bytes_loaded; LENGTH; tcalc_x86_eq_acyclic_mc] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
          ALL_TAC
        ] THEN
        AC_PRESERVE_MEM_TAC;
        AC_EPILOGUE_DISCHARGE `word 0xfffffffffffffffa:int64`
      ];
      (* Normal entry: bump seengen by 2, enter trail loop at pc + 0x0457 *)
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM (MP_TAC o check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "eq_acyclic_halts")) (concl th) && not (is_forall (concl th)))) THEN
      REWRITE_TAC[eq_acyclic_halts; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ABBREV_TAC `gray:int32 = word_add seengen (word 1)` THEN
      ABBREV_TAC `black:int32 = word_add seengen (word 2)` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0457`
       `\s. bytes_loaded s (word pc) tcalc_x86_eq_mc /\
            read RSP s = word_sub stackpointer (word 56) /\
            read RBX s = vm /\ read RBP s = word_zx gray /\
            read R12 s = word mark /\ read R13 s = word ntrail /\ read R15 s = nodes /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            (!i. i < ntrail
                 ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                     read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
            eq_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            eq_bind_env_mem vm bind_p env_p capbind capenv bind_fn env_fn s /\
            eq_seen_mem seen nnodes seen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN UNPACK_AC_NO THEN FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EQ_ACYCLIC) THEN
        FIRST_ASSUM (fun th -> if can (find_term ((=) `eq_dag_ro_mem`)) (concl th) then STRIP_ASSUME_TAC (REWRITE_RULE[eq_dag_ro_mem; LET_DEF; LET_END_DEF] th) else fail()) THEN
        ABBREV_TAC `pc_ac = pc + 0x0418` THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (1--12) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (13--15) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EQ_ACYCLIC_EXEC (16--19) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[VAL_WORD_ZX_32_64; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_ADD_32_64] THEN
        TRY_CONJS_TAC [
          PRESERVE_EQ_BYTES_TAC;
          EXPAND_TAC "pc_ac" THEN WORD_PC_TAC;
          (fun (_, w as gl) -> if can (find_term ((=) `gray:int32`)) w then
            (EXPAND_TAC "gray" THEN AP_TERM_TAC THEN
             REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD_ZX_32_64; VAL_WORD_1;
                         DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN; ARITH_RULE `MIN 64 32 = 32`]) gl else failwith "no gray");
          (fun (_, w as gl) -> if can (find_term ((=) `black:int32`)) w then (EXPAND_TAC "black" THEN CONV_TAC WORD_RULE) gl else failwith "no black");
          ALL_TAC
        ] THEN
        AC_PRESERVE_MEM_TAC;
        MP_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] (SPECL [`ntrail - mark`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
                       `bind_p:int64`; `env_p:int64`; `trail_p:int64`; `work:int64`; `seen:int64`;
                       `nnodes:int32`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                       `ntrail:num`; `capwork:int64`; `fuel_en:int32`; `gray:int32`; `black:int32`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                       `bind_fn:num->int32`; `env_fn:num->int32`; `trail_slot:num->int32`; `trail_old:num->int32`;
                       `dfs_steps:num->num`; `mark:num`; `fuel:int64`; `seen_fn:int32->int32`;
                       `stackpointer:int64`; `returnaddress:int64`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                      TCALC_X86_EQ_ACYCLIC_TRAIL_LOOP)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN ASM_ARITH_TAC;
          ASM_REWRITE_TAC[eq_acyclic_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN IH_ENSURES_TAC]
      ]
    ]
  ]);;

let () = Printf.printf "[PROVED] eq_arith_acyclic (eval_arith 216B + acyclic 528B)\n%!";;
