(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_eval_arith               *)
(* Target: build/tcalc_x86_core.o, section .text slice [0xa42 .. 0xa42+214)  *)
(* Composes 3 calls to proved Tier-0 tcalc_x86_deref (off=0x0) over the      *)
(* unified 4,156B core ELF image for exact TR_CODE and rule-level (+ A B).   *)
(* ========================================================================= *)

let tcalc_x86_eval_arith_mc =
  assert_elf_slice "tcalc_x86_eval_arith_mc" tcalc_x86_core_object 0xa42
[
  0x53;                                     (* 7df: push   %rbx              *)
  0x41; 0x54;                               (* 7e0: push   %r12              *)
  0x41; 0x55;                               (* 7e2: push   %r13              *)
  0x48; 0x89; 0xfb;                         (* 7e4: mov    %rdi,%rbx         *)
  0x49; 0x89; 0xd4;                         (* 7e7: mov    %rdx,%r12         *)
  0x4c; 0x8b; 0x03;                         (* 7ea: mov    (%rbx),%r8        *)
  0x89; 0xf0;                               (* 7ed: mov    %esi,%eax         *)
  0x48; 0x8d; 0x0c; 0x80;                   (* 7ef: lea    (%rax,%rax,4),%rcx*)
  0x48; 0xc1; 0xe1; 0x03;                   (* 7f3: shl    $0x3,%rcx         *)
  0x4c; 0x01; 0xc1;                         (* 7f7: add    %r8,%rcx          *)
  0x80; 0x39; 0x00;                         (* 7fa: cmpb   $0x0,(%rcx)       *)
  0x75; 0x7d;                               (* 7fd: jne    87c (.Lar_atom)   *)
  0x83; 0x79; 0x04; 0x02;                   (* 7ff: cmpl   $0x2,0x4(%rcx)    *)
  0x75; 0x77;                               (* 803: jne    87c (.Lar_atom)   *)
  0x8b; 0x83; 0xb4; 0x00; 0x00; 0x00;       (* 805: mov    0xb4(%rbx),%eax   *)
  0x83; 0xf8; 0xff;                         (* 80b: cmp    $0xffffffff,%eax  *)
  0x74; 0x6c;                               (* 80e: je     87c (.Lar_atom)   *)
  0x48; 0x3b; 0x41; 0x18;                   (* 810: cmp    0x18(%rcx),%rax   *)
  0x75; 0x66;                               (* 814: jne    87c (.Lar_atom)   *)
  0x44; 0x8b; 0x49; 0x08;                   (* 816: mov    0x8(%rcx),%r9d    *)
  0x4c; 0x8b; 0x53; 0x08;                   (* 81a: mov    0x8(%rbx),%r10    *)
  0x43; 0x8b; 0x34; 0x8a;                   (* 81e: mov    (%r10,%r9,4),%esi *)
  0x47; 0x8b; 0x6c; 0x8a; 0x04;             (* 822: mov    0x4(%r10,%r9,4),%r13d *)
  0x48; 0x89; 0xdf;                         (* 827: mov    %rbx,%rdi         *)
  0xe8; 0x6e; 0xf5; 0xff; 0xff;             (* 82a: call   0 <deref>         *)
  0x4c; 0x8b; 0x03;                         (* 82f: mov    (%rbx),%r8        *)
  0x48; 0x8d; 0x0c; 0x80;                   (* 832: lea    (%rax,%rax,4),%rcx*)
  0x48; 0xc1; 0xe1; 0x03;                   (* 836: shl    $0x3,%rcx         *)
  0x4c; 0x01; 0xc1;                         (* 83a: add    %r8,%rcx          *)
  0x80; 0x39; 0x01;                         (* 83d: cmpb   $0x1,(%rcx)       *)
  0x75; 0x64;                               (* 840: jne    8a6 (.Lar_fail)   *)
  0x4c; 0x8b; 0x49; 0x18;                   (* 842: mov    0x18(%rcx),%r9    *)
  0x41; 0x51;                               (* 846: push   %r9               *)
  0x48; 0x83; 0xec; 0x08;                   (* 848: sub    $0x8,%rsp         *)
  0x48; 0x89; 0xdf;                         (* 84c: mov    %rbx,%rdi         *)
  0x44; 0x89; 0xee;                         (* 84f: mov    %r13d,%esi        *)
  0xe8; 0x46; 0xf5; 0xff; 0xff;             (* 852: call   0 <deref>         *)
  0x48; 0x83; 0xc4; 0x08;                   (* 857: add    $0x8,%rsp         *)
  0x41; 0x59;                               (* 85b: pop    %r9               *)
  0x4c; 0x8b; 0x03;                         (* 85d: mov    (%rbx),%r8        *)
  0x48; 0x8d; 0x0c; 0x80;                   (* 860: lea    (%rax,%rax,4),%rcx*)
  0x48; 0xc1; 0xe1; 0x03;                   (* 864: shl    $0x3,%rcx         *)
  0x4c; 0x01; 0xc1;                         (* 868: add    %r8,%rcx          *)
  0x80; 0x39; 0x01;                         (* 86b: cmpb   $0x1,(%rcx)       *)
  0x75; 0x36;                               (* 86e: jne    8a6 (.Lar_fail)   *)
  0x4c; 0x03; 0x49; 0x18;                   (* 870: add    0x18(%rcx),%r9    *)
  0x70; 0x34;                               (* 874: jo     8aa (.Lar_ovf)    *)
  0x4d; 0x89; 0x0c; 0x24;                   (* 876: mov    %r9,(%r12)        *)
  0xeb; 0x23;                               (* 87a: jmp    89f (.Lar_ok)     *)
  0x48; 0x89; 0xdf;                         (* 87c: mov    %rbx,%rdi         *)
  0xe8; 0x19; 0xf5; 0xff; 0xff;             (* 87f: call   0 <deref>         *)
  0x4c; 0x8b; 0x03;                         (* 884: mov    (%rbx),%r8        *)
  0x48; 0x8d; 0x0c; 0x80;                   (* 887: lea    (%rax,%rax,4),%rcx*)
  0x48; 0xc1; 0xe1; 0x03;                   (* 88b: shl    $0x3,%rcx         *)
  0x4c; 0x01; 0xc1;                         (* 88f: add    %r8,%rcx          *)
  0x80; 0x39; 0x01;                         (* 892: cmpb   $0x1,(%rcx)       *)
  0x75; 0x0f;                               (* 895: jne    8a6 (.Lar_fail)   *)
  0x48; 0x8b; 0x41; 0x18;                   (* 897: mov    0x18(%rcx),%rax   *)
  0x49; 0x89; 0x04; 0x24;                   (* 89b: mov    %rax,(%r12)       *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 89f: mov    $0x1,%eax         *)
  0xeb; 0x09;                               (* 8a4: jmp    8af (.Lar_ret)    *)
  0x31; 0xc0;                               (* 8a6: xor    %eax,%eax         *)
  0xeb; 0x05;                               (* 8a8: jmp    8af (.Lar_ret)    *)
  0x31; 0xc0;                               (* 8aa: xor    %eax,%eax         *)
  0x48; 0xff; 0xc8;                         (* 8ac: dec    %rax              *)
  0x41; 0x5d;                               (* 8af: pop    %r13              *)
  0x41; 0x5c;                               (* 8b1: pop    %r12              *)
  0x5b;                                     (* 8b3: pop    %rbx              *)
  0xc3                                      (* 8b4: ret                      *)
];;

let TCALC_X86_EVAL_ARITH_EXEC = X86_MK_EXEC_RULE tcalc_x86_eval_arith_mc;;
let BYTES_LOADED_CORE_EVAL_ARITH =
  prove_core_slice_loaded 0xa42 tcalc_x86_eval_arith_mc;;

(* Pure mathematical predicate for rule-written binary addition (+ A B). *)
let is_rule_plus = new_definition
 `is_rule_plus (kind_fn:int32->byte) (nargs_fn:int32->int32)
               (val_fn:int32->int64) (plus_sym:int32) (t:int32) <=>
    kind_fn t = word 0 /\
    nargs_fn t = word 2 /\
    ~(plus_sym = word 0xffffffff) /\
    val_fn t = word_zx plus_sym`;;

(* Pure mathematical predicate for signed 64-bit addition overflow. *)
let i64_add_ovf = new_definition
 `i64_add_ovf (a:int64) (b:int64) <=> ~(ival a + ival b = ival (word_add a b))`;;

(* Join-point lemma at pc + 0xadf (.Lar_atom):
   Dereferences term t, checks KIND_CODE (1), writes *out = val(u) and
   returns 1 if TR_CODE, else returns 0 leaving *out untouched. *)
let TCALC_X86_EVAL_ARITH_ATOM = prove
 (`!pc vm nodes bind_p env_p capbind capenv kind_fn val_fn bind_fn env_fn
       t d out out0 rbx0 r12_0 r13_0 stackpointer returnaddress.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     let u = deref_at next t d in
     (!i. i < d ==> ~(next (deref_at next t i) = word 0)) /\
     next u = word 0 /\
     nonoverlapping (word pc, 4793) (word_sub stackpointer (word 32), 32) /\
     nonoverlapping (word pc, 4793) (out, 8) /\
     nonoverlapping (word_sub stackpointer (word 32), 40) (out, 8) /\
     nonoverlapping (vm, 232) (word_sub stackpointer (word 32), 32) /\
     nonoverlapping (word_add nodes (word (40 * val u)), 40) (word_sub stackpointer (word 32), 32) /\
     (!i. i <= d
          ==> let ui = deref_at next t i in
              let ni = word_add nodes (word (40 * val ui)) in
              nonoverlapping (ni, 40) (word_sub stackpointer (word 32), 32) /\
              (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
               ==> nonoverlapping (word_add bind_p (word (4 * val (val_fn ui))), 4)
                                  (word_sub stackpointer (word 32), 32)) /\
              (kind_fn ui = word 4 /\ val (val_fn ui) < val capenv
               ==> nonoverlapping (word_add env_p (word (4 * val (val_fn ui))), 4)
                                  (word_sub stackpointer (word 32), 32)))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RIP s = word (pc + 0xadf) /\
                read RSP s = word_sub stackpointer (word 24) /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
                read RBX s = vm /\
                read R12 s = out /\
                read ESI s = t /\
                read (memory :> bytes64 out) s = out0 /\
                read (memory :> bytes64 vm) s = nodes /\
                deref_chain_mem vm nodes bind_p env_p capbind capenv
                                kind_fn val_fn bind_fn env_fn t d s /\
                (kind_fn u = word 1
                 ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s =
                       val_fn u))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\
                read R12 s = r12_0 /\
                read R13 s = r13_0 /\
                read RAX s = (if kind_fn u = word 1 then word 1 else word 0) /\
                read (memory :> bytes64 out) s = (if kind_fn u = word 1 then val_fn u else out0))
           (MAYCHANGE [RSP; RIP; RAX; RBX; R12; R13; RDI; RSI; RDX; RCX; R8; R9] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 32), 8)] ,,
            MAYCHANGE [memory :> bytes (out, if kind_fn u = word 1 then 8 else 0)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `u:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t d` THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Sequence 1: mov %rbx,%rdi; call deref (pc+0xadf -> pc+0x0) *)
  ENSURES_SEQUENCE_TAC `pc + 0x0`
   `\s. read RSP s = word_sub stackpointer (word 32) /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0xae7) /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
        read RBX s = vm /\
        read R12 s = out /\
        read RDI s = vm /\
        read ESI s = t /\
        read (memory :> bytes64 out) s = out0 /\
        read (memory :> bytes64 vm) s = nodes /\
        deref_chain_mem vm nodes bind_p env_p capbind capenv
                        kind_fn val_fn bind_fn env_fn t d s /\
        (kind_fn u = word 1
         ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s =
               val_fn u)` THEN
  CONJ_TAC THENL [
    ABBREV_TAC `pc_ea = pc + 0xa42` THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
      `kind_fn (u:int32) = (word 1:byte)
       ==> (val_fn:int32->int64) u = read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s0`
      (fun th -> SIMP_TAC[LET_DEF; LET_END_DEF; th]) THENL [
      DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
      ALL_TAC
    ] THEN
    FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x9d)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
      `nonoverlapping (word pc_ea:int64, 214) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (out:int64, 8) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add vm (word 16):int64, 8) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add vm (word 24):int64, 8) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add vm (word 160):int64, 4) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add vm (word 164):int64, 4) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add (word_add nodes (word (40 * val (u:int32)))) (word 24):int64, 8)
                      (word_sub stackpointer (word 32), 8)` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "pc_ea" THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (1--2) THEN
    NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN
    FIRST_ASSUM (fun th ->
      if can (find_term ((=) `deref_chain_mem`)) (concl th)
      then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem] th)
      else fail()) THEN
    REWRITE_TAC[deref_chain_mem] THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC) THEN
    TRY PRESERVE_CORE_BYTES_TAC THEN
    TRY (STACK_MAYCHANGE_TAC `32`) THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]) THENL [
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      INST_LE_ASSUM_TAC `i:num` `d:num` (fun t ->
        can (find_term ((=) `deref_at`)) t &&
        can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) t) THEN
      INST_LE_ASSUM_TAC `i:num` `d:num` (fun t ->
        can (find_term ((=) `deref_at`)) t &&
        can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
      REPEAT CONJ_TAC THENL [
        SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i))):int64, 1)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))) (word 24):int64, 8)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
        DISCH_THEN (fun h ->
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
        SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))):int64, 4)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN (fun h ->
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
        SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))):int64, 4)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
      ];
      DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
    ];
    (* Sequence 2: CALL deref (pc+0x0 -> pc+0xae7), then check KIND_CODE and return *)
    ENSURES_SEQUENCE_TAC `pc + 0xae7`
     `\s. read RSP s = word_sub stackpointer (word 24) /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read RBX s = vm /\
          read R12 s = out /\
          read RAX s = word_zx (u:int32) /\
          read (memory :> bytes64 out) s = out0 /\
          read (memory :> bytes64 vm) s = nodes /\
          read (memory :> bytes8 (word_add nodes (word (40 * val (u:int32))))) s = kind_fn u /\
          (kind_fn u = word 1
           ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s =
                 val_fn u)` THEN
    CONJ_TAC THENL [
      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                     `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`; `t:int32`; `d:num`;
                     `word_sub stackpointer (word 32):int64`; `word (pc + 0xae7):int64`]
                    TCALC_X86_DEREF_CORRECT) THEN
      ASM_SIMP_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (MATCH_MP_TAC o MATCH_MP ENSURES_SUBLEMMA_CALL) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        MP_TAC (SPECL [`s:x86state`; `pc:num`] BYTES_LOADED_CORE_DEREF) THEN
        ASM_REWRITE_TAC[ADD_CLAUSES];
        SUBSUMED_MAYCHANGE_TAC;
        X_GEN_TAC `s:x86state` THEN X_GEN_TAC `s':x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `read memory s' = read memory s /\ read RBX s' = read RBX s /\ read R12 s' = read R12 s`
          STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `word_add (word_sub stackpointer (word 32)) (word 8):int64 =
                      word_sub stackpointer (word 24)` ASSUME_TAC THENL
        [CONV_TAC WORD_RULE; ALL_TAC] THEN
        RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF]) THEN
        ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
        REPEAT CONJ_TAC THEN TRY PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `deref_chain_mem`)) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem; READ_COMPONENT_COMPOSE] th)
          else fail()) THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && can (find_term ((=) `deref_at`)) (concl th) &&
             can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] (MP (SPEC `d:num` th) (SPEC `d:num` LE_REFL)))
          else fail()) THEN
        EXPAND_TAC "u" THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]
      ];
      (* Check KIND_CODE at pc + 0xae7 and return *)
      ABBREV_TAC `pc_ea = pc + 0xa42` THEN
      ABBREV_TAC `node:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
      ASM_CASES_TAC `kind_fn (u:int32) = (word 1:byte)` THENL [
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0xa5)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `nonoverlapping (word pc_ea:int64, 214) (out, 8)` ASSUME_TAC THENL
        [EXPAND_TAC "pc_ea" THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (1--4) THEN
        SUBGOAL_THEN `read RCX s4 = node`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_40_MUL_ZX] THEN EXPAND_TAC "node" THEN REFL_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (5--6) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (7--14) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0xa5)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (1--4) THEN
        SUBGOAL_THEN `read RCX s4 = node`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_40_MUL_ZX] THEN EXPAND_TAC "node" THEN REFL_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (5--6) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (7--12) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* Helper lemma for rule-level (+ A B) evaluation after both arguments are
   extracted into ESI=arg0, R13=word_zx arg1 and CALL deref(arg0) begins at pc+0xa8d. *)
let TCALC_X86_EVAL_ARITH_PLUS = prove
 (`!pc vm nodes bind_p env_p capbind capenv kind_fn val_fn bind_fn env_fn
       arg0 d0 arg1 d1 out out0 rbx0 r12_0 r13_0 stackpointer returnaddress.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     let u0 = deref_at next arg0 d0 in
     let u1 = deref_at next arg1 d1 in
     let ok = (kind_fn u0 = word 1 /\ kind_fn u1 = word 1 /\
               ~i64_add_ovf (val_fn u0) (val_fn u1)) in
     let ovf = (kind_fn u0 = word 1 /\ kind_fn u1 = word 1 /\
                i64_add_ovf (val_fn u0) (val_fn u1)) in
     (!i. i < d0 ==> ~(next (deref_at next arg0 i) = word 0)) /\
     next u0 = word 0 /\
     (!i. i < d1 ==> ~(next (deref_at next arg1 i) = word 0)) /\
     next u1 = word 0 /\
     nonoverlapping (word pc, 4793) (word_sub stackpointer (word 48), 48) /\
     nonoverlapping (word pc, 4793) (out, 8) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (out, 8) /\
     nonoverlapping (vm, 232) (word_sub stackpointer (word 48), 48) /\
     nonoverlapping (word_add nodes (word (40 * val u0)), 40) (word_sub stackpointer (word 48), 48) /\
     nonoverlapping (word_add nodes (word (40 * val u1)), 40) (word_sub stackpointer (word 48), 48) /\
     (!i. i <= d0
          ==> let ui = deref_at next arg0 i in
              let ni = word_add nodes (word (40 * val ui)) in
              nonoverlapping (ni, 40) (word_sub stackpointer (word 48), 48) /\
              (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
               ==> nonoverlapping (word_add bind_p (word (4 * val (val_fn ui))), 4)
                                  (word_sub stackpointer (word 48), 48)) /\
              (kind_fn ui = word 4 /\ val (val_fn ui) < val capenv
               ==> nonoverlapping (word_add env_p (word (4 * val (val_fn ui))), 4)
                                  (word_sub stackpointer (word 48), 48))) /\
     (!i. i <= d1
          ==> let ui = deref_at next arg1 i in
              let ni = word_add nodes (word (40 * val ui)) in
              nonoverlapping (ni, 40) (word_sub stackpointer (word 48), 48) /\
              (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
               ==> nonoverlapping (word_add bind_p (word (4 * val (val_fn ui))), 4)
                                  (word_sub stackpointer (word 48), 48)) /\
              (kind_fn ui = word 4 /\ val (val_fn ui) < val capenv
               ==> nonoverlapping (word_add env_p (word (4 * val (val_fn ui))), 4)
                                  (word_sub stackpointer (word 48), 48)))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RIP s = word (pc + 0xa8d) /\
                read RSP s = word_sub stackpointer (word 24) /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
                read RBX s = vm /\
                read R12 s = out /\
                read R13 s = word_zx arg1 /\
                read RDI s = vm /\
                read ESI s = arg0 /\
                read (memory :> bytes64 out) s = out0 /\
                read (memory :> bytes64 vm) s = nodes /\
                deref_chain_mem vm nodes bind_p env_p capbind capenv
                                kind_fn val_fn bind_fn env_fn arg0 d0 s /\
                deref_chain_mem vm nodes bind_p env_p capbind capenv
                                kind_fn val_fn bind_fn env_fn arg1 d1 s /\
                (kind_fn u0 = word 1
                 ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u0))) (word 24))) s =
                       val_fn u0) /\
                (kind_fn u1 = word 1
                 ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s =
                       val_fn u1))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\
                read R12 s = r12_0 /\
                read R13 s = r13_0 /\
                read RAX s = (if ok then word 1 else if ovf then word 0xffffffffffffffff else word 0) /\
                read (memory :> bytes64 out) s =
                  (if ok
                   then word_add (val_fn u0) (val_fn u1)
                   else out0))
           (MAYCHANGE [RSP; RIP; RAX; RBX; R12; R13; RDI; RSI; RDX; RCX; R8; R9] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 24)] ,,
            MAYCHANGE [memory :> bytes (out, if ok then 8 else 0)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `u0:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 d0` THEN
  ABBREV_TAC `u1:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 d1` THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Sequence 1: call deref(arg0) (pc+0xa8d -> pc+0x0) *)
  ENSURES_SEQUENCE_TAC `pc + 0x0`
   `\s. read RSP s = word_sub stackpointer (word 32) /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0xa92) /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
        read RBX s = vm /\
        read R12 s = out /\
        read R13 s = word_zx arg1 /\
        read RDI s = vm /\
        read ESI s = arg0 /\
        read (memory :> bytes64 out) s = out0 /\
        read (memory :> bytes64 vm) s = nodes /\
        deref_chain_mem vm nodes bind_p env_p capbind capenv
                        kind_fn val_fn bind_fn env_fn arg0 d0 s /\
        deref_chain_mem vm nodes bind_p env_p capbind capenv
                        kind_fn val_fn bind_fn env_fn arg1 d1 s /\
        (kind_fn u0 = word 1
         ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u0))) (word 24))) s =
               val_fn u0) /\
        (kind_fn u1 = word 1
         ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s =
               val_fn u1)` THEN
  CONJ_TAC THENL [
    (* Keep deref_chain_mem folded across X86_STEPS_TAC so CALL push never erases its quantifiers! *)
    ABBREV_TAC `pc_ea = pc + 0xa42` THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
      `(kind_fn (u0:int32) = (word 1:byte)
        ==> (val_fn:int32->int64) u0 = read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u0))) (word 24))) s0) /\
       (kind_fn (u1:int32) = (word 1:byte)
        ==> (val_fn:int32->int64) u1 = read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s0)`
      (fun th -> SIMP_TAC[LET_DEF; LET_END_DEF; th]) THENL [
      CONJ_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
      ALL_TAC
    ] THEN
    FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x4b)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
      `nonoverlapping (word pc_ea:int64, 214) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (out:int64, 8) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add vm (word 16):int64, 8) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add vm (word 24):int64, 8) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add vm (word 160):int64, 4) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add vm (word 164):int64, 4) (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add (word_add nodes (word (40 * val (u0:int32)))) (word 24):int64, 8)
                      (word_sub stackpointer (word 32), 8) /\
       nonoverlapping (word_add (word_add nodes (word (40 * val (u1:int32)))) (word 24):int64, 8)
                      (word_sub stackpointer (word 32), 8)` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "pc_ea" THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC [1] THEN
    NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN
    FIRST_ASSUM (fun th ->
      if can (find_term ((=) `deref_chain_mem`)) (concl th) && can (find_term ((=) `arg0:int32`)) (concl th)
      then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem] th)
      else fail()) THEN
    FIRST_ASSUM (fun th ->
      if can (find_term ((=) `deref_chain_mem`)) (concl th) && can (find_term ((=) `arg1:int32`)) (concl th)
      then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem] th)
      else fail()) THEN
    REWRITE_TAC[deref_chain_mem] THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC) THEN
    TRY PRESERVE_CORE_BYTES_TAC THEN
    TRY (STACK_MAYCHANGE_TAC `48`) THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]) THENL [
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      INST_LE_ASSUM_TAC `i:num` `d0:num` (fun t ->
        can (find_term ((=) `arg0:int32`)) t &&
        can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) t) THEN
      INST_LE_ASSUM_TAC `i:num` `d0:num` (fun t ->
        can (find_term ((=) `arg0:int32`)) t &&
        can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
      REPEAT CONJ_TAC THENL [
        SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 i))):int64, 1)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 i)))) (word 24):int64, 8)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
        DISCH_THEN (fun h ->
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
        SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 i)))):int64, 4)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN (fun h ->
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
        SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 i)))):int64, 4)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
      ];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      INST_LE_ASSUM_TAC `i:num` `d1:num` (fun t ->
        can (find_term ((=) `arg1:int32`)) t &&
        can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) t) THEN
      INST_LE_ASSUM_TAC `i:num` `d1:num` (fun t ->
        can (find_term ((=) `arg1:int32`)) t &&
        can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
      REPEAT CONJ_TAC THENL [
        SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i))):int64, 1)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i)))) (word 24):int64, 8)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
        DISCH_THEN (fun h ->
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
        SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i)))):int64, 4)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN (fun h ->
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
        SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i)))):int64, 4)
                                     (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
      ];
      DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
    ];
    (* Sequence 2: execute deref(arg0) -> pc+0xa92 *)
    ENSURES_SEQUENCE_TAC `pc + 0xa92`
     `\s. read RSP s = word_sub stackpointer (word 24) /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read RBX s = vm /\
          read R12 s = out /\
          read R13 s = word_zx arg1 /\
          read RAX s = word_zx (u0:int32) /\
          read (memory :> bytes64 out) s = out0 /\
          read (memory :> bytes64 vm) s = nodes /\
          read (memory :> bytes8 (word_add nodes (word (40 * val (u0:int32))))) s = kind_fn u0 /\
          deref_chain_mem vm nodes bind_p env_p capbind capenv
                          kind_fn val_fn bind_fn env_fn arg1 d1 s /\
          (kind_fn u0 = word 1
           ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u0))) (word 24))) s =
                 val_fn u0) /\
          (kind_fn u1 = word 1
           ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s =
                 val_fn u1)` THEN
    CONJ_TAC THENL [
      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                     `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`; `arg0:int32`; `d0:num`;
                     `word_sub stackpointer (word 32):int64`; `word (pc + 0xa92):int64`]
                    TCALC_X86_DEREF_CORRECT) THEN
      ASM_SIMP_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (MATCH_MP_TAC o MATCH_MP ENSURES_SUBLEMMA_CALL) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        MP_TAC (SPECL [`s:x86state`; `pc:num`] BYTES_LOADED_CORE_DEREF) THEN
        ASM_REWRITE_TAC[ADD_CLAUSES];
        SUBSUMED_MAYCHANGE_TAC;
        X_GEN_TAC `s:x86state` THEN X_GEN_TAC `s':x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `read memory s' = read memory s /\ read RBX s' = read RBX s /\
                      read R12 s' = read R12 s /\ read R13 s' = read R13 s`
          STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `word_add (word_sub stackpointer (word 32)) (word 8):int64 =
                      word_sub stackpointer (word 24)` ASSUME_TAC THENL
        [CONV_TAC WORD_RULE; ALL_TAC] THEN
        RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF]) THEN
        ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
        REPEAT CONJ_TAC THEN TRY PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN
        TRY (REWRITE_TAC[deref_chain_mem; READ_COMPONENT_COMPOSE] THEN
             FIRST_ASSUM (fun th ->
               if can (find_term ((=) `deref_chain_mem`)) (concl th) && can (find_term ((=) `arg1:int32`)) (concl th)
               then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem; READ_COMPONENT_COMPOSE] th)
               else fail()) THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `deref_chain_mem`)) (concl th) && can (find_term ((=) `arg0:int32`)) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem; READ_COMPONENT_COMPOSE] th)
          else fail()) THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && can (find_term ((=) `arg0:int32`)) (concl th) &&
             can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] (MP (SPEC `d0:num` th) (SPEC `d0:num` LE_REFL)))
          else fail()) THEN
        EXPAND_TAC "u0" THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]
      ];
      (* Check kind(u0) = 1 *)
      ASM_CASES_TAC `kind_fn (u0:int32) = (word 1:byte)` THENL [
        (* kind(u0) = 1: push val(u0), sub $8,%rsp, call deref(arg1) *)
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x0`
         `\s. read RSP s = word_sub stackpointer (word 48) /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = word (pc + 0xaba) /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = val_fn u0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
              read RBX s = vm /\
              read R12 s = out /\
              read RDI s = vm /\
              read ESI s = arg1 /\
              read (memory :> bytes64 out) s = out0 /\
              read (memory :> bytes64 vm) s = nodes /\
              deref_chain_mem vm nodes bind_p env_p capbind capenv
                              kind_fn val_fn bind_fn env_fn arg1 d1 s /\
              (kind_fn u1 = word 1
               ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s =
                     val_fn u1)` THEN
        CONJ_TAC THENL [
          ABBREV_TAC `pc_ea = pc + 0xa42` THEN
          ABBREV_TAC `node0:int64 = word_add nodes (word (40 * val (u0:int32)))` THEN
          ENSURES_INIT_TAC "s0" THEN
          SUBGOAL_THEN
            `kind_fn (u1:int32) = (word 1:byte)
             ==> (val_fn:int32->int64) u1 = read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s0`
            (fun th -> SIMP_TAC[LET_DEF; LET_END_DEF; th]) THENL [
            DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
            ALL_TAC
          ] THEN
          FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x50)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN
            `nonoverlapping (word pc_ea:int64, 214) (word_sub stackpointer (word 48), 24) /\
             nonoverlapping (out:int64, 8) (word_sub stackpointer (word 48), 24) /\
             nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 48), 24) /\
             nonoverlapping (word_add vm (word 16):int64, 8) (word_sub stackpointer (word 48), 24) /\
             nonoverlapping (word_add vm (word 24):int64, 8) (word_sub stackpointer (word 48), 24) /\
             nonoverlapping (word_add vm (word 160):int64, 4) (word_sub stackpointer (word 48), 24) /\
             nonoverlapping (word_add vm (word 164):int64, 4) (word_sub stackpointer (word 48), 24) /\
             nonoverlapping (word_add (word_add nodes (word (40 * val (u1:int32)))) (word 24):int64, 8)
                            (word_sub stackpointer (word 48), 24)` STRIP_ASSUME_TAC THENL
          [EXPAND_TAC "pc_ea" THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (1--4) THEN
          SUBGOAL_THEN `read RCX s4 = node0`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s4` then h else th)) THENL
          [ASM_REWRITE_TAC[WORD_40_MUL_ZX] THEN EXPAND_TAC "node0" THEN REFL_TAC; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (5--6) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (7--12) THEN
          ENSURES_FINAL_STATE_TAC THEN
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `deref_chain_mem`)) (concl th) && can (find_term ((=) `arg1:int32`)) (concl th)
            then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem] th)
            else fail()) THEN
          REWRITE_TAC[deref_chain_mem] THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; WORD_ZX_32_64_32] THEN
          REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC) THEN
          TRY PRESERVE_CORE_BYTES_TAC THEN
          TRY (STACK_MAYCHANGE_TAC `48`) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]) THEN
          TRY (REWRITE_TAC[ESI; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32; READ_BOTTOM_32_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
               ASM_REWRITE_TAC[READ_ZEROTOP_32; READ_BOTTOM_32_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THENL [
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN
            INST_LE_ASSUM_TAC `i:num` `d1:num` (fun t ->
              can (find_term ((=) `arg1:int32`)) t &&
              can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) t) THEN
            INST_LE_ASSUM_TAC `i:num` `d1:num` (fun t ->
              can (find_term ((=) `arg1:int32`)) t &&
              can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
            REPEAT CONJ_TAC THENL [
              SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i))):int64, 1)
                                           (word_sub stackpointer (word 48), 24)` ASSUME_TAC THENL
              [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
              DISCH_TAC THEN
              SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i)))) (word 24):int64, 8)
                                           (word_sub stackpointer (word 48), 24)` ASSUME_TAC THENL
              [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
              DISCH_THEN (fun h ->
                FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
                FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
              SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i)))):int64, 4)
                                           (word_sub stackpointer (word 48), 24)` ASSUME_TAC THENL
              [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
              DISCH_THEN (fun h ->
                FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
                FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
              SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i)))):int64, 4)
                                           (word_sub stackpointer (word 48), 24)` ASSUME_TAC THENL
              [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
            ];
            DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
          ];
          (* Execute deref(arg1) -> pc+0xaba, then check kind(u1) = 1 and add with overflow check *)
          ENSURES_SEQUENCE_TAC `pc + 0xaba`
           `\s. read RSP s = word_sub stackpointer (word 40) /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = val_fn u0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
                read RBX s = vm /\
                read R12 s = out /\
                read RAX s = word_zx (u1:int32) /\
                read (memory :> bytes64 out) s = out0 /\
                read (memory :> bytes64 vm) s = nodes /\
                read (memory :> bytes8 (word_add nodes (word (40 * val (u1:int32))))) s = kind_fn u1 /\
                (kind_fn u1 = word 1
                 ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s =
                       val_fn u1)` THEN
          CONJ_TAC THENL [
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                           `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                           `bind_fn:int64->int32`; `env_fn:int64->int32`; `arg1:int32`; `d1:num`;
                           `word_sub stackpointer (word 48):int64`; `word (pc + 0xaba):int64`]
                          TCALC_X86_DEREF_CORRECT) THEN
            ASM_SIMP_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
            DISCH_THEN (MATCH_MP_TAC o MATCH_MP ENSURES_SUBLEMMA_CALL) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
              MP_TAC (SPECL [`s:x86state`; `pc:num`] BYTES_LOADED_CORE_DEREF) THEN
              ASM_REWRITE_TAC[ADD_CLAUSES];
              SUBSUMED_MAYCHANGE_TAC;
              X_GEN_TAC `s:x86state` THEN X_GEN_TAC `s':x86state` THEN BETA_TAC THEN STRIP_TAC THEN
              SUBGOAL_THEN `read memory s' = read memory s /\ read RBX s' = read RBX s /\ read R12 s' = read R12 s`
                STRIP_ASSUME_TAC THENL
              [REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
              SUBGOAL_THEN `word_add (word_sub stackpointer (word 48)) (word 8):int64 =
                            word_sub stackpointer (word 40)` ASSUME_TAC THENL
              [CONV_TAC WORD_RULE; ALL_TAC] THEN
              RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF]) THEN
              ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
              REPEAT CONJ_TAC THEN TRY PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `deref_chain_mem`)) (concl th)
                then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem; READ_COMPONENT_COMPOSE] th)
                else fail()) THEN
              FIRST_ASSUM (fun th ->
                if is_forall (concl th) && can (find_term ((=) `arg1:int32`)) (concl th) &&
                   can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) (concl th)
                then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF] (MP (SPEC `d1:num` th) (SPEC `d1:num` LE_REFL)))
                else fail()) THEN
              EXPAND_TAC "u1" THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]
            ];
            (* Finish at pc + 0xaba: add $8,%rsp; pop %r9; check kind(u1)=1; add + jo .Lar_ovf + store *out *)
            ABBREV_TAC `pc_ea = pc + 0xa42` THEN
            ABBREV_TAC `node1:int64 = word_add nodes (word (40 * val (u1:int32)))` THEN
            ASM_CASES_TAC `kind_fn (u1:int32) = (word 1:byte)` THENL [
              ASM_CASES_TAC `i64_add_ovf (val_fn (u0:int32)) (val_fn (u1:int32))` THENL [
                (* Signed 64-bit overflow -> jo .Lar_ovf -> return -1 leaving *out untouched *)
                ASM_REWRITE_TAC[] THEN
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x78)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (1--2) THEN
                X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (3--6) THEN
                SUBGOAL_THEN `read RCX s6 = node1`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                [ASM_REWRITE_TAC[WORD_40_MUL_ZX] THEN EXPAND_TAC "node1" THEN REFL_TAC; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (7--8) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (9--10) THEN
                RESOLVE_RIP_TAC[GSYM i64_add_ovf] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (11--16) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
                (* No signed 64-bit overflow -> store sum in *out, return 1 *)
                ASM_REWRITE_TAC[] THEN
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x78)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
                SUBGOAL_THEN `nonoverlapping (word pc_ea:int64, 214) (out, 8)` ASSUME_TAC THENL
                [EXPAND_TAC "pc_ea" THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (1--2) THEN
                X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (3--6) THEN
                SUBGOAL_THEN `read RCX s6 = node1`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                [ASM_REWRITE_TAC[WORD_40_MUL_ZX] THEN EXPAND_TAC "node1" THEN REFL_TAC; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (7--8) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (9--10) THEN
                RESOLVE_RIP_TAC[GSYM i64_add_ovf] THEN
                X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (11--18) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE
              ];
              ASM_REWRITE_TAC[] THEN
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x78)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (1--2) THEN
              X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (3--6) THEN
              SUBGOAL_THEN `read RCX s6 = node1`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
              [ASM_REWRITE_TAC[WORD_40_MUL_ZX] THEN EXPAND_TAC "node1" THEN REFL_TAC; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (7--8) THEN
              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (9--14) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
            ]
          ]
        ];
        (* kind(u0) <> 1: return 0 immediately *)
        ABBREV_TAC `pc_ea = pc + 0xa42` THEN
        ABBREV_TAC `node0:int64 = word_add nodes (word (40 * val (u0:int32)))` THEN
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ea + 0x50)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (1--4) THEN
        SUBGOAL_THEN `read RCX s4 = node0`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_40_MUL_ZX] THEN EXPAND_TAC "node0" THEN REFL_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (5--6) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (7--12) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* Main Theorem: Full compositional correctness of tcalc_x86_eval_arith
   over the unified 4,156-byte build/tcalc_x86_core.o .text section! *)
let TCALC_X86_EVAL_ARITH_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p capbind capenv plus_sym
       kind_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
       t d d0 d1 out out0 rbx0 r12_0 r13_0 stackpointer returnaddress.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     let plus = is_rule_plus kind_fn nargs_fn val_fn plus_sym t in
     let arg0 = argv_fn (args_fn t) in
     let arg1 = argv_fn (word_add (args_fn t) (word 1)) in
     let u = deref_at next t d in
     let u0 = deref_at next arg0 d0 in
     let u1 = deref_at next arg1 d1 in
     let ok = if plus then kind_fn u0 = word 1 /\ kind_fn u1 = word 1 /\
                           ~i64_add_ovf (val_fn u0) (val_fn u1)
              else kind_fn u = word 1 in
     let ovf = (plus /\ kind_fn u0 = word 1 /\ kind_fn u1 = word 1 /\
                i64_add_ovf (val_fn u0) (val_fn u1)) in
     let res_val = if plus then word_add (val_fn u0) (val_fn u1) else val_fn u in
     (~plus ==> (!i. i < d ==> ~(next (deref_at next t i) = word 0)) /\ next u = word 0) /\
     (plus ==> (!i. i < d0 ==> ~(next (deref_at next arg0 i) = word 0)) /\ next u0 = word 0 /\
               (!i. i < d1 ==> ~(next (deref_at next arg1 i) = word 0)) /\ next u1 = word 0) /\
     nonoverlapping (word pc, 4793) (word_sub stackpointer (word 48), 48) /\
     nonoverlapping (word pc, 4793) (out, 8) /\
     nonoverlapping (word_sub stackpointer (word 48), 56) (out, 8) /\
     nonoverlapping (vm, 232) (word_sub stackpointer (word 48), 48) /\
     nonoverlapping (word_add nodes (word (40 * val t)), 40) (word_sub stackpointer (word 48), 48) /\
     (plus ==>
       nonoverlapping (word_add argv (word (4 * val (args_fn t))), 8) (word_sub stackpointer (word 48), 48) /\
       nonoverlapping (word_add nodes (word (40 * val u0)), 40) (word_sub stackpointer (word 48), 48) /\
       nonoverlapping (word_add nodes (word (40 * val u1)), 40) (word_sub stackpointer (word 48), 48) /\
       (!i. i <= d0
            ==> let ui = deref_at next arg0 i in
                let ni = word_add nodes (word (40 * val ui)) in
                nonoverlapping (ni, 40) (word_sub stackpointer (word 48), 48) /\
                (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
                 ==> nonoverlapping (word_add bind_p (word (4 * val (val_fn ui))), 4)
                                    (word_sub stackpointer (word 48), 48)) /\
                (kind_fn ui = word 4 /\ val (val_fn ui) < val capenv
                 ==> nonoverlapping (word_add env_p (word (4 * val (val_fn ui))), 4)
                                    (word_sub stackpointer (word 48), 48))) /\
       (!i. i <= d1
            ==> let ui = deref_at next arg1 i in
                let ni = word_add nodes (word (40 * val ui)) in
                nonoverlapping (ni, 40) (word_sub stackpointer (word 48), 48) /\
                (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
                 ==> nonoverlapping (word_add bind_p (word (4 * val (val_fn ui))), 4)
                                    (word_sub stackpointer (word 48), 48)) /\
                (kind_fn ui = word 4 /\ val (val_fn ui) < val capenv
                 ==> nonoverlapping (word_add env_p (word (4 * val (val_fn ui))), 4)
                                    (word_sub stackpointer (word 48), 48)))) /\
     (~plus ==>
       nonoverlapping (word_add nodes (word (40 * val u)), 40) (word_sub stackpointer (word 48), 48) /\
       (!i. i <= d
            ==> let ui = deref_at next t i in
                let ni = word_add nodes (word (40 * val ui)) in
                nonoverlapping (ni, 40) (word_sub stackpointer (word 48), 48) /\
                (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
                 ==> nonoverlapping (word_add bind_p (word (4 * val (val_fn ui))), 4)
                                    (word_sub stackpointer (word 48), 48)) /\
                (kind_fn ui = word 4 /\ val (val_fn ui) < val capenv
                 ==> nonoverlapping (word_add env_p (word (4 * val (val_fn ui))), 4)
                                    (word_sub stackpointer (word 48), 48))))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RIP s = word (pc + 0xa42) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RBX s = rbx0 /\
                read R12 s = r12_0 /\
                read R13 s = r13_0 /\
                read RDI s = vm /\
                read ESI s = t /\
                read RDX s = out /\
                read (memory :> bytes64 out) s = out0 /\
                read (memory :> bytes64 vm) s = nodes /\
                read (memory :> bytes64 (word_add vm (word 8))) s = argv /\
                read (memory :> bytes32 (word_add vm (word 180))) s = plus_sym /\
                read (memory :> bytes8 (word_add nodes (word (40 * val t)))) s = kind_fn t /\
                read (memory :> bytes32 (word_add (word_add nodes (word (40 * val t))) (word 4))) s = nargs_fn t /\
                read (memory :> bytes32 (word_add (word_add nodes (word (40 * val t))) (word 8))) s = args_fn t /\
                read (memory :> bytes64 (word_add (word_add nodes (word (40 * val t))) (word 24))) s = val_fn t /\
                (plus
                 ==> read (memory :> bytes32 (word_add argv (word (4 * val (args_fn t))))) s = arg0 /\
                     read (memory :> bytes32 (word_add (word_add argv (word (4 * val (args_fn t)))) (word 4))) s = arg1 /\
                     deref_chain_mem vm nodes bind_p env_p capbind capenv
                                     kind_fn val_fn bind_fn env_fn arg0 d0 s /\
                     deref_chain_mem vm nodes bind_p env_p capbind capenv
                                     kind_fn val_fn bind_fn env_fn arg1 d1 s /\
                     (kind_fn u0 = word 1
                      ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u0))) (word 24))) s =
                            val_fn u0) /\
                     (kind_fn u1 = word 1
                      ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s =
                            val_fn u1)) /\
                (~plus
                 ==> deref_chain_mem vm nodes bind_p env_p capbind capenv
                                     kind_fn val_fn bind_fn env_fn t d s /\
                     (kind_fn u = word 1
                      ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s =
                            val_fn u)))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\
                read R12 s = r12_0 /\
                read R13 s = r13_0 /\
                read RAX s = (if ok then word 1 else if ovf then word 0xffffffffffffffff else word 0) /\
                read (memory :> bytes64 out) s = (if ok then res_val else out0))
           (MAYCHANGE [RSP; RIP; RAX; RBX; R12; R13; RDI; RSI; RDX; RCX; R8; R9; R10] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 48), 48)] ,,
            MAYCHANGE [memory :> bytes (out, if ok then 8 else 0)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `arg0:int32 = argv_fn (args_fn (t:int32):int32)` THEN
  ABBREV_TAC `arg1:int32 = argv_fn (word_add (args_fn (t:int32):int32) (word 1))` THEN
  ABBREV_TAC `u:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t d` THEN
  ABBREV_TAC `u0:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 d0` THEN
  ABBREV_TAC `u1:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 d1` THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `is_rule_plus kind_fn nargs_fn val_fn plus_sym (t:int32)` THENL [
    (* Case 1: rule-written (+ A B) -> prologue + extract args -> TCALC_X86_EVAL_ARITH_PLUS *)
    FIRST_ASSUM (MP_TAC o REWRITE_RULE[is_rule_plus]) THEN STRIP_TAC THEN
    REPEAT (FIRST_X_ASSUM (fun th ->
      if is_imp (concl th) && concl (ASSUME `is_rule_plus kind_fn nargs_fn val_fn plus_sym (t:int32)`) = lhand (concl th)
      then MP_TAC (MATCH_MP th (ASSUME `is_rule_plus kind_fn nargs_fn val_fn plus_sym (t:int32)`))
      else fail())) THEN
    REPEAT (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0xa8d`
     `\s. read RSP s = word_sub stackpointer (word 24) /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read RBX s = vm /\
          read R12 s = out /\
          read R13 s = word_zx (arg1:int32) /\
          read RDI s = vm /\
          read ESI s = arg0 /\
          read (memory :> bytes64 out) s = out0 /\
          read (memory :> bytes64 vm) s = nodes /\
          deref_chain_mem vm nodes bind_p env_p capbind capenv
                          kind_fn val_fn bind_fn env_fn arg0 d0 s /\
          deref_chain_mem vm nodes bind_p env_p capbind capenv
                          kind_fn val_fn bind_fn env_fn arg1 d1 s /\
          (kind_fn (u0:int32) = (word 1:byte)
           ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u0))) (word 24))) s =
                 val_fn u0) /\
          (kind_fn (u1:int32) = (word 1:byte)
           ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s =
                 val_fn u1)` THEN
    CONJ_TAC THENL [
      ABBREV_TAC `pc_ea = pc + 0xa42` THEN
      ABBREV_TAC `node_t:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      SUBGOAL_THEN
        `(kind_fn (u0:int32) = (word 1:byte)
          ==> (val_fn:int32->int64) u0 = read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u0))) (word 24))) s0) /\
         (kind_fn (u1:int32) = (word 1:byte)
          ==> (val_fn:int32->int64) u1 = read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u1))) (word 24))) s0)`
        (fun th -> SIMP_TAC[LET_DEF; LET_END_DEF; th]) THENL [
        CONJ_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
        ALL_TAC
      ] THEN
      FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
      SUBGOAL_THEN `read RIP s0 = word pc_ea`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN REFL_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc_ea:int64, 214) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (out:int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 8):int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 16):int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 24):int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 160):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 164):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 180):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (node_t:int64, 1) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add node_t (word 4):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add node_t (word 8):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add node_t (word 24):int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add argv (word (4 * val (args_fn (t:int32):int32))):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add (word_add argv (word (4 * val (args_fn (t:int32):int32)))) (word 4):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add (word_add nodes (word (40 * val (u0:int32)))) (word 24):int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add (word_add nodes (word (40 * val (u1:int32)))) (word 24):int64, 8) (word_sub stackpointer (word 24), 24)`
        STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "pc_ea" THEN REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (1--3) THEN
      X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (4--10) THEN
      SUBGOAL_THEN `read RCX s10 = node_t`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s10` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node_t" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (11--12) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_EQ_0; WORD_SUB_0; WORD_SUB_EQ_0] THEN
      X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (13--14) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (15--17) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_RULE `word 4294967295:int32 = word 0xffffffff`] THEN
      X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (18--19) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (20--21) THEN
      (* Normalize R9 = word (val (args_fn t)) so argv[args_fn t] and argv[args_fn t + 1] match *)
      SUBGOAL_THEN `read R9 s21 = word (val (args_fn (t:int32):int32)):int64`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R9 s21` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
      SUBGOAL_THEN `val (word (val (args_fn (t:int32):int32)):int64) = val (args_fn (t:int32):int32)` ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
       MP_TAC (ISPEC `args_fn (t:int32):int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (22--24) THEN
      ENSURES_FINAL_STATE_TAC THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `deref_chain_mem`)) (concl th) && can (find_term ((=) `arg0:int32`)) (concl th)
        then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem] th)
        else fail()) THEN
      FIRST_ASSUM (fun th ->
        if can (find_term ((=) `deref_chain_mem`)) (concl th) && can (find_term ((=) `arg1:int32`)) (concl th)
        then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem] th)
        else fail()) THEN
      REWRITE_TAC[deref_chain_mem] THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC) THEN
      TRY PRESERVE_CORE_BYTES_TAC THEN
      TRY (STACK_MAYCHANGE_TAC `48`) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]) THEN
      TRY (REWRITE_TAC[ESI; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32; READ_BOTTOM_32_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
           ASM_REWRITE_TAC[READ_ZEROTOP_32; READ_BOTTOM_32_ZX; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THENL [
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        INST_LE_ASSUM_TAC `i:num` `d0:num` (fun t ->
          can (find_term ((=) `arg0:int32`)) t &&
          can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) t) THEN
        INST_LE_ASSUM_TAC `i:num` `d0:num` (fun t ->
          can (find_term ((=) `arg0:int32`)) t &&
          can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
        REPEAT CONJ_TAC THENL [
          SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 i))):int64, 1)
                                       (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
          [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          DISCH_TAC THEN
          SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 i)))) (word 24):int64, 8)
                                       (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
          [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
          DISCH_THEN (fun h ->
            FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
            FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
          SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 i)))):int64, 4)
                                       (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
          [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN (fun h ->
            FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
            FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
          SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg0 i)))):int64, 4)
                                       (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
          [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
        ];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        INST_LE_ASSUM_TAC `i:num` `d1:num` (fun t ->
          can (find_term ((=) `arg1:int32`)) t &&
          can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) t) THEN
        INST_LE_ASSUM_TAC `i:num` `d1:num` (fun t ->
          can (find_term ((=) `arg1:int32`)) t &&
          can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
        REPEAT CONJ_TAC THENL [
          SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i))):int64, 1)
                                       (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
          [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          DISCH_TAC THEN
          SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i)))) (word 24):int64, 8)
                                       (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
          [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
          DISCH_THEN (fun h ->
            FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
            FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
          SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i)))):int64, 4)
                                       (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
          [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          DISCH_THEN (fun h ->
            FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
            FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
          SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) arg1 i)))):int64, 4)
                                       (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
          [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
        ];
        DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
        DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
      ];
      (* Invoke TCALC_X86_EVAL_ARITH_PLUS *)
      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                     `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`;
                     `arg0:int32`; `d0:num`; `arg1:int32`; `d1:num`;
                     `out:int64`; `out0:int64`; `rbx0:int64`; `r12_0:int64`; `r13_0:int64`;
                     `stackpointer:int64`; `returnaddress:int64`]
                    TCALC_X86_EVAL_ARITH_PLUS) THEN
      ASM_SIMP_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (WEAKEN_FRAME_STACK_TAC `48`)
    ];
    (* Case 2: NOT rule-written (+ A B) -> route any of the 4 failing checks to pc+0xadf (.Lar_atom) *)
    REPEAT (FIRST_X_ASSUM (fun th ->
      if is_imp (concl th) && concl (ASSUME `~is_rule_plus kind_fn nargs_fn val_fn plus_sym (t:int32)`) = lhand (concl th)
      then MP_TAC (MATCH_MP th (ASSUME `~is_rule_plus kind_fn nargs_fn val_fn plus_sym (t:int32)`))
      else fail())) THEN
    REPEAT (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0xadf`
     `\s. read RSP s = word_sub stackpointer (word 24) /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read RBX s = vm /\
          read R12 s = out /\
          read ESI s = t /\
          read (memory :> bytes64 out) s = out0 /\
          read (memory :> bytes64 vm) s = nodes /\
          deref_chain_mem vm nodes bind_p env_p capbind capenv
                          kind_fn val_fn bind_fn env_fn t d s /\
          (kind_fn (u:int32) = (word 1:byte)
           ==> read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s =
                 val_fn u)` THEN
    CONJ_TAC THENL [
      ABBREV_TAC `pc_ea = pc + 0xa42` THEN
      ABBREV_TAC `node_t:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      SUBGOAL_THEN
        `kind_fn (u:int32) = (word 1:byte)
         ==> (val_fn:int32->int64) u = read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s0`
        (fun th -> SIMP_TAC[LET_DEF; LET_END_DEF; th]) THENL [
        DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
        ALL_TAC
      ] THEN
      FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xa42 = pc_ea`] (MATCH_MP BYTES_LOADED_CORE_EVAL_ARITH h))) THEN
      SUBGOAL_THEN `read RIP s0 = word pc_ea`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ea" THEN REFL_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc_ea:int64, 214) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (out:int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 16):int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 24):int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 160):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 164):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add vm (word 180):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (node_t:int64, 1) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add node_t (word 4):int64, 4) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add node_t (word 24):int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add (word_add nodes (word (40 * val (u:int32)))) (word 24):int64, 8) (word_sub stackpointer (word 24), 24)`
        STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "pc_ea" THEN REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN
      (let finish_to_atom =
        ENSURES_FINAL_STATE_TAC THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `deref_chain_mem`)) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem] th)
          else fail()) THEN
        REWRITE_TAC[deref_chain_mem] THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
        REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_ea" THEN WORD_PC_TAC) THEN
        TRY PRESERVE_CORE_BYTES_TAC THEN
        TRY (STACK_MAYCHANGE_TAC `48`) THEN
        TRY (PRESERVE_REG32_TAC ESI) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL [
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          INST_LE_ASSUM_TAC `i:num` `d:num` (fun t ->
            can (find_term ((=) `deref_at`)) t &&
            can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) t) THEN
          INST_LE_ASSUM_TAC `i:num` `d:num` (fun t ->
            can (find_term ((=) `deref_at`)) t &&
            can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
          REPEAT CONJ_TAC THENL [
            SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i))):int64, 1)
                                         (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
            [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
            DISCH_TAC THEN
            SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))) (word 24):int64, 8)
                                         (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
            [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
            DISCH_THEN (fun h ->
              FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
              FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
            SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))):int64, 4)
                                         (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
            [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
            DISCH_THEN (fun h ->
              FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
              FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
            SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))):int64, 4)
                                         (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
            [STACK_NONOVERLAPPING_TAC `48`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
          ];
          DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
        ] in
      X86_STEPS_NORM_TAC TCALC_X86_EVAL_ARITH_EXEC (1--3) THEN
      X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (4--10) THEN
      SUBGOAL_THEN `read RCX s10 = node_t`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s10` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node_t" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (11--12) THEN
      ASM_CASES_TAC `kind_fn (t:int32) = (word 0:byte)` THENL [
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_EQ_0; WORD_SUB_0; WORD_SUB_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (13--14) THEN
        ASM_CASES_TAC `nargs_fn (t:int32) = (word 2:int32)` THENL [
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (15--17) THEN
          ASM_CASES_TAC `plus_sym:int32 = word 0xffffffff` THENL [
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_RULE `word 4294967295:int32 = word 0xffffffff`] THEN
            finish_to_atom;
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_RULE `word 4294967295:int32 = word 0xffffffff`] THEN
            SUBGOAL_THEN `~(val_fn (t:int32) = (word_zx (plus_sym:int32):int64)) /\
                          ~((word_zx (plus_sym:int32):int64) = val_fn (t:int32))` STRIP_ASSUME_TAC THENL
            [UNDISCH_TAC `~is_rule_plus kind_fn nargs_fn val_fn plus_sym (t:int32)` THEN
             ASM_REWRITE_TAC[is_rule_plus] THEN MESON_TAC[]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_EVAL_ARITH_EXEC (18--19) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            finish_to_atom
          ];
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN finish_to_atom
        ];
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_EQ_0; WORD_SUB_0; WORD_SUB_EQ_0] THEN finish_to_atom
      ]);
      (* Invoke TCALC_X86_EVAL_ARITH_ATOM *)
      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                     `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`; `t:int32`; `d:num`;
                     `out:int64`; `out0:int64`; `rbx0:int64`; `r12_0:int64`; `r13_0:int64`;
                     `stackpointer:int64`; `returnaddress:int64`]
                    TCALC_X86_EVAL_ARITH_ATOM) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (STACK_NONOVERLAPPING_TAC `48`) THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        INST_LE_ASSUM_TAC `i:num` `d:num` (fun t ->
          can (find_term ((=) `deref_at`)) t &&
          can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
        REPEAT CONJ_TAC THENL [
          STACK_NONOVERLAPPING_TAC `48`;
          STRIP_TAC THEN
          SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))):int64, 4)
                                       (word_sub stackpointer (word 48), 48)` ASSUME_TAC THENL
          [ASM_SIMP_TAC[]; STACK_NONOVERLAPPING_TAC `48`];
          STRIP_TAC THEN
          SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))):int64, 4)
                                       (word_sub stackpointer (word 48), 48)` ASSUME_TAC THENL
          [ASM_SIMP_TAC[]; STACK_NONOVERLAPPING_TAC `48`]
        ];
        DISCH_THEN (WEAKEN_FRAME_STACK_TAC `48`)
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_EVAL_ARITH_CORRECT (off=0xa42, 214B, 3 compositional CALLs to deref) + core ELF link\n";;
