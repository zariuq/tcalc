(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_deref                    *)
(* Target: build/tcalc_x86_core.o, section .text slice [0x0 .. 0x0 + 97)     *)
(* Follows real frame bind[] and WAM local env[] chains over 40B tr_nodes.   *)
(* ========================================================================= *)

let tcalc_x86_deref_mc =
  assert_elf_slice "tcalc_x86_deref_mc" tcalc_x86_core_object 0x0
[
  0x89; 0xf0;                               (* mov    %esi,%eax           *)
  0x4c; 0x8b; 0x07;                         (* mov    (%rdi),%r8          *)
  0x89; 0xc1;                               (* mov    %eax,%ecx           *)
  0x48; 0x8d; 0x14; 0x89;                   (* lea    (%rcx,%rcx,4),%rdx  *)
  0x48; 0xc1; 0xe2; 0x03;                   (* shl    $0x3,%rdx           *)
  0x4c; 0x01; 0xc2;                         (* add    %r8,%rdx            *)
  0x0f; 0xb6; 0x0a;                         (* movzbl (%rdx),%ecx         *)
  0x83; 0xf9; 0x03;                         (* cmp    $0x3,%ecx           *)
  0x74; 0x06;                               (* je     +0x20 (.Lderef_var) *)
  0x83; 0xf9; 0x04;                         (* cmp    $0x4,%ecx           *)
  0x74; 0x21;                               (* je     +0x40 (.Lderef_local)*)
  0xc3;                                     (* ret                        *)
  0x48; 0x8b; 0x4a; 0x18;                   (* mov    0x18(%rdx),%rcx     *)
  0x44; 0x8b; 0x8f; 0xa0; 0x00; 0x00; 0x00; (* mov    0xa0(%rdi),%r9d     *)
  0x4c; 0x39; 0xc9;                         (* cmp    %r9,%rcx            *)
  0x73; 0x30;                               (* jae    +0x60 (.Lderef_done)*)
  0x4c; 0x8b; 0x4f; 0x10;                   (* mov    0x10(%rdi),%r9      *)
  0x41; 0x8b; 0x0c; 0x89;                   (* mov    (%r9,%rcx,4),%ecx   *)
  0x85; 0xc9;                               (* test   %ecx,%ecx           *)
  0x74; 0x24;                               (* je     +0x60 (.Lderef_done)*)
  0x89; 0xc8;                               (* mov    %ecx,%eax           *)
  0xeb; 0xc5;                               (* jmp    +0x05 (.Lderef_loop)*)
  0x48; 0x8b; 0x4a; 0x18;                   (* mov    0x18(%rdx),%rcx     *)
  0x44; 0x8b; 0x8f; 0xa4; 0x00; 0x00; 0x00; (* mov    0xa4(%rdi),%r9d     *)
  0x4c; 0x39; 0xc9;                         (* cmp    %r9,%rcx            *)
  0x73; 0x10;                               (* jae    +0x60 (.Lderef_done)*)
  0x4c; 0x8b; 0x4f; 0x18;                   (* mov    0x18(%rdi),%r9      *)
  0x41; 0x8b; 0x0c; 0x89;                   (* mov    (%r9,%rcx,4),%ecx   *)
  0x85; 0xc9;                               (* test   %ecx,%ecx           *)
  0x74; 0x04;                               (* je     +0x60 (.Lderef_done)*)
  0x89; 0xc8;                               (* mov    %ecx,%eax           *)
  0xeb; 0xa5;                               (* jmp    +0x05 (.Lderef_loop)*)
  0xc3                                      (* ret                        *)
];;

let TCALC_X86_DEREF_EXEC = X86_MK_EXEC_RULE tcalc_x86_deref_mc;;

(* One-step dereference relation over real 40-byte tr_node + bind[] + env[].
   Returns TR_NONE (word 0) iff term t is already a dereferenced representative. *)
let deref_next = new_definition
 `deref_next (kind_fn:int32->byte) (val_fn:int32->int64)
             (bind_fn:int64->int32) (env_fn:int64->int32)
             (capbind:int32) (capenv:int32) (t:int32) : int32 =
    if kind_fn t = word 3 then
      if val ((val_fn (t:int32):int64)) < val capbind then bind_fn ((val_fn (t:int32):int64)) else word 0
    else if kind_fn t = word 4 then
      if val ((val_fn (t:int32):int64)) < val capenv then env_fn ((val_fn (t:int32):int64)) else word 0
    else word 0`;;

let deref_at = define
 `deref_at (next:int32->int32) (t:int32) 0 = t /\
  deref_at next t (SUC n) = deref_at next (next t) n`;;

let WORD_SUB_ZX_BYTE_3 = prove
 (`!b:byte. (val (word_sub (word_zx b:int32) (word 3)) = 0) <=> b = word 3`,
  GEN_TAC THEN MP_TAC (SPECL [`b:byte`; `3`] WORD_SUB_ZX_BYTE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let WORD_SUB_ZX_BYTE_4 = prove
 (`!b:byte. (val (word_sub (word_zx b:int32) (word 4)) = 0) <=> b = word 4`,
  GEN_TAC THEN MP_TAC (SPECL [`b:byte`; `4`] WORD_SUB_ZX_BYTE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let DEREF_NEXT_NZ_VAR = prove
 (`!kind_fn val_fn bind_fn env_fn capbind capenv t t'.
     deref_next kind_fn val_fn bind_fn env_fn capbind capenv t = t' /\
     ~(t' = word 0) /\ kind_fn t = word 3
     ==> val (val_fn t) < val capbind /\ bind_fn (val_fn t) = t'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[deref_next] THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let DEREF_NEXT_NZ_LOCAL = prove
 (`!kind_fn val_fn bind_fn env_fn capbind capenv t t'.
     deref_next kind_fn val_fn bind_fn env_fn capbind capenv t = t' /\
     ~(t' = word 0) /\ ~(kind_fn t = word 3)
     ==> kind_fn t = word 4 /\ val (val_fn t) < val capenv /\ env_fn (val_fn t) = t'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[deref_next] THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let deref_chain_mem = new_definition
 `deref_chain_mem vm nodes bind_p env_p capbind capenv kind_fn val_fn bind_fn env_fn t d s <=>
    read (memory :> bytes64 (word_add vm (word 16))) s = bind_p /\
    read (memory :> bytes64 (word_add vm (word 24))) s = env_p /\
    read (memory :> bytes32 (word_add vm (word 160))) s = capbind /\
    read (memory :> bytes32 (word_add vm (word 164))) s = capenv /\
    (!i. i <= d
         ==> let u = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i in
             let node = word_add nodes (word (40 * val u)) in
             read (memory :> bytes8 node) s = kind_fn u /\
             (kind_fn u = word 3 \/ kind_fn u = word 4
              ==> read (memory :> bytes64 (word_add node (word 24))) s = val_fn u) /\
             (kind_fn u = word 3 /\ val (val_fn u) < val capbind
              ==> read (memory :> bytes32 (word_add bind_p (word (4 * val (val_fn u))))) s =
                    bind_fn (val_fn u)) /\
             (kind_fn u = word 4 /\ val (val_fn u) < val capenv
              ==> read (memory :> bytes32 (word_add env_p (word (4 * val (val_fn u))))) s =
                    env_fn (val_fn u)))`;;

let TCALC_X86_DEREF_LOOP_CORRECT = prove
 (`!d pc vm nodes bind_p env_p capbind capenv kind_fn val_fn bind_fn env_fn
      t stackpointer returnaddress.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     (!i. i < d ==> ~(next (deref_at next t i) = word 0)) /\
     next (deref_at next t d) = word 0
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_deref_mc /\
                read RIP s = word (pc + 0x05) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\
                read R8 s = nodes /\
                read RAX s = word_zx t /\
                deref_chain_mem vm nodes bind_p env_p capbind capenv
                                kind_fn val_fn bind_fn env_fn t d s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word_zx (deref_at next t d))
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    (* Base case d = 0: term t is terminal (next t = 0) *)
    REWRITE_TAC[deref_at; deref_chain_mem] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
      is_forall (concl th) && can (find_term ((=) `(<=):num->num->bool`)) (concl th))) THEN
    REWRITE_TAC[LE_REFL; deref_at; LET_DEF; LET_END_DEF] THEN
    ABBREV_TAC `node:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
    STRIP_TAC THEN
    (* Steps 1-4: compute RDX = &nodes[t] = node *)
    X86_STEPS_TAC TCALC_X86_DEREF_EXEC (1--4) THEN
    SUBGOAL_THEN `read RDX s4 = node`
      (fun h_new -> RULE_ASSUM_TAC (fun th ->
        if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h_new else th)) THENL
    [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node" THEN REFL_TAC;
     ALL_TAC] THEN
    (* Steps 5-7: movzbl (%rdx),%ecx ; cmp $3,%ecx ; je .Lderef_var *)
    X86_STEPS_TAC TCALC_X86_DEREF_EXEC (5--7) THEN
    ASM_CASES_TAC `kind_fn (t:int32) = (word 3:byte)` THENL [
      (* kind = KIND_VAR (3) *)
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
      SUBGOAL_THEN `read (memory :> bytes64 (word_add node (word 24))) s7 = (val_fn (t:int32):int64)`
        ASSUME_TAC THENL
      [FIRST_X_ASSUM (MP_TAC o check (fun th ->
         is_imp (concl th) && can (find_term ((=) `word 24:int64`)) (concl th))) THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_DEREF_EXEC (8--11) THEN
      ASM_CASES_TAC `val ((val_fn (t:int32):int64)) < val (capbind:int32)` THENL [
        (* val < capbind -> bind[val] must be 0 *)
        SUBGOAL_THEN `bind_fn ((val_fn (t:int32):int64)) = (word 0:int32)` ASSUME_TAC THENL
        [FIRST_X_ASSUM (MP_TAC o check (fun th ->
           is_eq (concl th) && can (find_term ((=) `deref_next`)) (concl th))) THEN
         ASM_REWRITE_TAC[deref_next]; ALL_TAC] THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val ((val_fn (t:int32):int64)))))) s11 = (word 0:int32)`
          ASSUME_TAC THENL
        [FIRST_X_ASSUM (MP_TAC o check (fun th ->
           is_imp (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th))) THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC (12--15) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM32; VAL_WORD_0] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC [16] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
        (* val >= capbind -> .Lderef_done -> ret *)
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC [12] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
      ];
      (* kind <> KIND_VAR (3): check KIND_LOCAL (4) *)
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
      X86_STEPS_TAC TCALC_X86_DEREF_EXEC (8--9) THEN
      ASM_CASES_TAC `kind_fn (t:int32) = (word 4:byte)` THENL [
        (* kind = KIND_LOCAL (4) *)
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_4] THEN
        SUBGOAL_THEN `read (memory :> bytes64 (word_add node (word 24))) s9 = (val_fn (t:int32):int64)`
          ASSUME_TAC THENL
        [FIRST_X_ASSUM (MP_TAC o check (fun th ->
           is_imp (concl th) && can (find_term ((=) `word 24:int64`)) (concl th))) THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC (10--13) THEN
        ASM_CASES_TAC `val ((val_fn (t:int32):int64)) < val (capenv:int32)` THENL [
          (* val < capenv -> env[val] must be 0 *)
          SUBGOAL_THEN `env_fn ((val_fn (t:int32):int64)) = (word 0:int32)` ASSUME_TAC THENL
          [FIRST_X_ASSUM (MP_TAC o check (fun th ->
             is_eq (concl th) && can (find_term ((=) `deref_next`)) (concl th))) THEN
           ASM_REWRITE_TAC[deref_next]; ALL_TAC] THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add env_p (word (4 * val ((val_fn (t:int32):int64)))))) s13 = (word 0:int32)`
            ASSUME_TAC THENL
          [FIRST_X_ASSUM (MP_TAC o check (fun th ->
             is_imp (concl th) && can (find_term ((=) `env_p:int64`)) (concl th))) THEN
           ASM_REWRITE_TAC[]; ALL_TAC] THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_EXEC (14--17) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM32; VAL_WORD_0] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_EXEC [18] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
          (* val >= capenv -> .Lderef_done -> ret *)
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_EXEC [14] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
        ];
        (* Non-variable, non-local term: immediate ret! *)
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_4] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC [10] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ];
    (* Inductive step d = SUC d: next t <> 0, take one hop to t' = next t and invoke IH *)
    DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) THEN
    ABBREV_TAC `t':int32 = deref_next kind_fn val_fn bind_fn env_fn capbind capenv t` THEN
    SUBGOAL_THEN `~(t':int32 = (word 0:int32))` ASSUME_TAC THENL
    [FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
       is_forall (concl th) && can (find_term ((=) `(<):num->num->bool`)) (concl th))) THEN
     REWRITE_TAC[LT_0; deref_at] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x05`
     `\s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = vm /\
          read R8 s = nodes /\
          read RAX s = word_zx t' /\
          deref_chain_mem vm nodes bind_p env_p capbind capenv
                          kind_fn val_fn bind_fn env_fn t' d s` THEN
    CONJ_TAC THENL [
      REWRITE_TAC[deref_chain_mem] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
        is_forall (concl th) && can (find_term ((=) `(<=):num->num->bool`)) (concl th))) THEN
      REWRITE_TAC[LE_0; deref_at; LET_DEF; LET_END_DEF] THEN
      ABBREV_TAC `node:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
      STRIP_TAC THEN
      X86_STEPS_TAC TCALC_X86_DEREF_EXEC (1--4) THEN
      SUBGOAL_THEN `read RDX s4 = node`
        (fun h_new -> RULE_ASSUM_TAC (fun th ->
          if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h_new else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node" THEN REFL_TAC;
       ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_DEREF_EXEC (5--7) THEN
      ASM_CASES_TAC `kind_fn (t:int32) = (word 3:byte)` THENL [
        (* Hop via KIND_VAR (3) *)
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
        MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                       `bind_fn:int64->int32`; `env_fn:int64->int32`;
                       `capbind:int32`; `capenv:int32`; `t:int32`; `t':int32`]
                      DEREF_NEXT_NZ_VAR) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN `read (memory :> bytes64 (word_add node (word 24))) s7 = (val_fn (t:int32):int64)`
          ASSUME_TAC THENL
        [FIRST_X_ASSUM (MP_TAC o check (fun th ->
           is_imp (concl th) && can (find_term ((=) `word 24:int64`)) (concl th))) THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val ((val_fn (t:int32):int64)))))) s7 = t'`
          ASSUME_TAC THENL
        [FIRST_X_ASSUM (MP_TAC o check (fun th ->
           is_imp (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th))) THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC (8--11) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC (12--15) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC (16--17) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC `SUC i` o check (fun th ->
          is_forall (concl th) && can (find_term ((=) `(<=):num->num->bool`)) (concl th))) THEN
        REWRITE_TAC[LE_SUC; deref_at; LET_DEF; LET_END_DEF] THEN ASM_SIMP_TAC[];
        (* Must be KIND_LOCAL (4) since t' <> 0 *)
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
        MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                       `bind_fn:int64->int32`; `env_fn:int64->int32`;
                       `capbind:int32`; `capenv:int32`; `t:int32`; `t':int32`]
                      DEREF_NEXT_NZ_LOCAL) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN `read (memory :> bytes64 (word_add node (word 24))) s7 = (val_fn (t:int32):int64)`
          ASSUME_TAC THENL
        [FIRST_X_ASSUM (MP_TAC o check (fun th ->
           is_imp (concl th) && can (find_term ((=) `word 24:int64`)) (concl th))) THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add env_p (word (4 * val ((val_fn (t:int32):int64)))))) s7 = t'`
          ASSUME_TAC THENL
        [FIRST_X_ASSUM (MP_TAC o check (fun th ->
           is_imp (concl th) && can (find_term ((=) `env_p:int64`)) (concl th))) THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC (8--9) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_4] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC (10--13) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64; GSYM NOT_LT] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC (14--17) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_EXEC (18--19) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC `SUC i` o check (fun th ->
          is_forall (concl th) && can (find_term ((=) `(<=):num->num->bool`)) (concl th))) THEN
        REWRITE_TAC[LE_SUC; deref_at; LET_DEF; LET_END_DEF] THEN ASM_SIMP_TAC[]
      ];
      (* Induction hypothesis at d from t' *)
      REWRITE_TAC[deref_at] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
         `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
         `bind_fn:int64->int32`; `env_fn:int64->int32`; `t':int32`;
         `stackpointer:int64`; `returnaddress:int64`]) THEN
      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; CONJ_ASSOC] THEN
      ANTS_TAC THENL [
        CONJ_TAC THENL [
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          FIRST_ASSUM (MP_TAC o SPEC `SUC i` o check (fun th ->
            is_forall (concl th) && can (find_term ((=) `(<):num->num->bool`)) (concl th))) THEN
          REWRITE_TAC[LT_SUC; deref_at] THEN ASM_SIMP_TAC[];
          RULE_ASSUM_TAC (REWRITE_RULE[deref_at]) THEN
          EXPAND_TAC "t'" THEN ASM_REWRITE_TAC[]
        ];
        ASM_REWRITE_TAC[CONJ_ASSOC]
      ]
    ]
  ]);;

let TCALC_X86_DEREF_CORRECT = prove
 (`!pc vm nodes bind_p env_p capbind capenv kind_fn val_fn bind_fn env_fn
       t d stackpointer returnaddress.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     (!i. i < d ==> ~(next (deref_at next t i) = word 0)) /\
     next (deref_at next t d) = word 0
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_deref_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\
                read ESI s = t /\
                read (memory :> bytes64 vm) s = nodes /\
                deref_chain_mem vm nodes bind_p env_p capbind capenv
                                kind_fn val_fn bind_fn env_fn t d s)
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word_zx (deref_at next t d))
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; R8; R9] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN (CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_SEQUENCE_TAC `pc + 0x05`
   `\s. read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RDI s = vm /\
        read R8 s = nodes /\
        read RAX s = word_zx t /\
        deref_chain_mem vm nodes bind_p env_p capbind capenv
                        kind_fn val_fn bind_fn env_fn t d s` THEN
  CONJ_TAC THENL [
    REWRITE_TAC[deref_chain_mem] THEN
    GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
    ENSURES_INIT_TAC "s0" THEN
    EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
    X86_STEPS_TAC TCALC_X86_DEREF_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC (SPECL [`d:num`; `pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                   `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                   `bind_fn:int64->int32`; `env_fn:int64->int32`; `t:int32`;
                   `stackpointer:int64`; `returnaddress:int64`]
                  TCALC_X86_DEREF_LOOP_CORRECT) THEN
    ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; CONJ_ASSOC] THEN
    DISCH_THEN WEAKEN_FRAME_TAC
  ]);;

let BYTES_LOADED_CORE_DEREF =
  prove_core_slice_loaded 0x0 tcalc_x86_deref_mc;;

Printf.printf "[PROVED] TCALC_X86_DEREF_CORRECT (off=0x0, 97B) + core ELF link\n";;
