(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_resolve_fast             *)
(* Target: build/tcalc_x86_core.o, section .text slice [0xed6 .. 0xed6+195)  *)
(* Verifies both resolve_env <> 0 (compositional CALL to proved Tier-0       *)
(* tcalc_x86_deref) and resolve_env = 0 (arbitrary-depth bind[] chase loop)  *)
(* with exact FLAG_HAS_APPLY/FLAG_HAS_VAR/FLAG_OPEN bitmask checks.          *)
(* ========================================================================= *)

let tcalc_x86_resolve_fast_mc =
  assert_elf_slice "tcalc_x86_resolve_fast_mc" tcalc_x86_core_object 0xed6
[
  0x53;                                     (* c78: push   %rbx              *)
  0x55;                                     (* c79: push   %rbp              *)
  0x48; 0x83; 0xec; 0x08;                   (* c7a: sub    $0x8,%rsp         *)
  0x48; 0x89; 0xfb;                         (* c7e: mov    %rdi,%rbx         *)
  0x89; 0xd5;                               (* c81: mov    %edx,%ebp         *)
  0x41; 0xb8; 0x11; 0x00; 0x00; 0x00;       (* c83: mov    $0x11,%r8d        *)
  0x85; 0xed;                               (* c89: test   %ebp,%ebp         *)
  0x74; 0x06;                               (* c8b: je     c93               *)
  0x41; 0xb8; 0x13; 0x00; 0x00; 0x00;       (* c8d: mov    $0x13,%r8d        *)
  0x89; 0xf0;                               (* c93: mov    %esi,%eax         *)
  0x48; 0x8d; 0x0c; 0x80;                   (* c95: lea    (%rax,%rax,4),%rcx*)
  0x48; 0xc1; 0xe1; 0x03;                   (* c99: shl    $0x3,%rcx         *)
  0x48; 0x03; 0x0b;                         (* c9d: add    (%rbx),%rcx       *)
  0x44; 0x0f; 0xb6; 0x49; 0x01;             (* ca0: movzbl 0x1(%rcx),%r9d    *)
  0x45; 0x85; 0xc1;                         (* ca5: test   %r8d,%r9d         *)
  0x74; 0x7f;                               (* ca8: je     d29 (.Lrf_ret)    *)
  0x44; 0x0f; 0xb6; 0x09;                   (* caa: movzbl (%rcx),%r9d       *)
  0x85; 0xed;                               (* cae: test   %ebp,%ebp         *)
  0x74; 0x33;                               (* cb0: je     ce5 (.Lrf_vonly)  *)
  0x41; 0x83; 0xf9; 0x03;                   (* cb2: cmp    $0x3,%r9d         *)
  0x74; 0x06;                               (* cb6: je     cbe               *)
  0x41; 0x83; 0xf9; 0x04;                   (* cb8: cmp    $0x4,%r9d         *)
  0x75; 0x6f;                               (* cbc: jne    d2d (.Lrf_slow)   *)
  0x48; 0x89; 0xdf;                         (* cbe: mov    %rbx,%rdi         *)
  0xe8; 0xdc; 0xf0; 0xff; 0xff;             (* cc1: call   0 <deref>         *)
  0x89; 0xc6;                               (* cc6: mov    %eax,%esi         *)
  0x89; 0xc2;                               (* cc8: mov    %eax,%edx         *)
  0x48; 0x8d; 0x0c; 0x92;                   (* cca: lea    (%rdx,%rdx,4),%rcx*)
  0x48; 0xc1; 0xe1; 0x03;                   (* cce: shl    $0x3,%rcx         *)
  0x48; 0x03; 0x0b;                         (* cd2: add    (%rbx),%rcx       *)
  0x44; 0x0f; 0xb6; 0x49; 0x01;             (* cd5: movzbl 0x1(%rcx),%r9d    *)
  0x41; 0xf7; 0xc1; 0x13; 0x00; 0x00; 0x00; (* cda: test   $0x13,%r9d        *)
  0x74; 0x46;                               (* ce1: je     d29 (.Lrf_ret)    *)
  0xeb; 0x48;                               (* ce3: jmp    d2d (.Lrf_slow)   *)
  0x41; 0x83; 0xf9; 0x03;                   (* ce5: cmp    $0x3,%r9d         *)
  0x75; 0x42;                               (* ce9: jne    d2d (.Lrf_slow)   *)
  0x4c; 0x8b; 0x53; 0x10;                   (* ceb: mov    0x10(%rbx),%r10   *)
  0x44; 0x8b; 0x9b; 0xa0; 0x00; 0x00; 0x00; (* cef: mov    0xa0(%rbx),%r11d  *)
  0x48; 0x8b; 0x41; 0x18;                   (* cf6: mov    0x18(%rcx),%rax   *)
  0x4c; 0x39; 0xd8;                         (* cfa: cmp    %r11,%rax         *)
  0x73; 0x1c;                               (* cfd: jae    d1b (.Lrf_vdone)  *)
  0x41; 0x8b; 0x14; 0x82;                   (* cff: mov    (%r10,%rax,4),%edx*)
  0x85; 0xd2;                               (* d03: test   %edx,%edx         *)
  0x74; 0x14;                               (* d05: je     d1b (.Lrf_vdone)  *)
  0x89; 0xd6;                               (* d07: mov    %edx,%esi         *)
  0x89; 0xd0;                               (* d09: mov    %edx,%eax         *)
  0x48; 0x8d; 0x0c; 0x80;                   (* d0b: lea    (%rax,%rax,4),%rcx*)
  0x48; 0xc1; 0xe1; 0x03;                   (* d0f: shl    $0x3,%rcx         *)
  0x48; 0x03; 0x0b;                         (* d13: add    (%rbx),%rcx       *)
  0x80; 0x39; 0x03;                         (* d16: cmpb   $0x3,(%rcx)       *)
  0x74; 0xdb;                               (* d19: je     cf6 (.Lrf_vloop)  *)
  0x44; 0x0f; 0xb6; 0x49; 0x01;             (* d1b: movzbl 0x1(%rcx),%r9d    *)
  0x41; 0xf7; 0xc1; 0x11; 0x00; 0x00; 0x00; (* d20: test   $0x11,%r9d        *)
  0x75; 0x04;                               (* d27: jne    d2d (.Lrf_slow)   *)
  0x89; 0xf0;                               (* d29: mov    %esi,%eax         *)
  0xeb; 0x07;                               (* d2b: jmp    d34 (.Lrf_exit)   *)
  0x48; 0xc7; 0xc0; 0xff; 0xff; 0xff; 0xff; (* d2d: mov    $-1,%rax          *)
  0x48; 0x83; 0xc4; 0x08;                   (* d34: add    $0x8,%rsp         *)
  0x5d;                                     (* d38: pop    %rbp              *)
  0x5b;                                     (* d39: pop    %rbx              *)
  0xc3                                      (* d3a: ret                      *)
];;

let TCALC_X86_RESOLVE_FAST_EXEC = X86_MK_EXEC_RULE tcalc_x86_resolve_fast_mc;;
let BYTES_LOADED_CORE_RESOLVE_FAST =
  prove_core_slice_loaded 0xed6 tcalc_x86_resolve_fast_mc;;

(* One-step frame-var-only dereference (resolve_env = 0). *)
let vderef_next = new_definition
 `vderef_next (kind_fn:int32->byte) (val_fn:int32->int64)
              (bind_fn:int64->int32) (capbind:int32) (t:int32) : int32 =
    if kind_fn t = word 3 /\ val (val_fn t) < val capbind
    then bind_fn (val_fn t)
    else word 0`;;

let WORD_AND_ZX_BYTE = prove
 (`!(b:byte) (m:num).
     m < 256
     ==> ((val (word_and (word_zx b:int32) (word m)) = 0) <=>
          word_and b (word m) = word 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word m:int32 = word_zx (word m:byte)` SUBST1_TAC THENL [
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `m < 256 ==> m < 2 EXP 8 /\ m < 2 EXP 32`];
    REWRITE_TAC[GSYM WORD_ZX_AND; VAL_EQ_0; WORD_ZX_8_32_EQ_0]
  ]);;

let WORD_AND_ZX_BYTE_COMM = prove
 (`!(b:byte) (m:num).
     m < 256
     ==> ((val (word_and (word_zx b:int32) (word_zx (word m:int64):int32)) = 0) <=>
          word_and b (word m) = word 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_zx (word m:int64):int32 = word m` SUBST1_TAC THENL [
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `m < 256 ==> m < 2 EXP 32 /\ m < 2 EXP 64`];
    ASM_SIMP_TAC[WORD_AND_ZX_BYTE]
  ]);;

let WORD_AND_ZX_BYTE_REV = prove
 (`!(b:byte) (m:num).
     m < 256
     ==> ((val (word_and (word_zx (word m:int64):int32) (word_zx b:int32)) = 0) <=>
          word_and b (word m) = word 0)`,
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[WORD_AND_ZX_BYTE_COMM; WORD_AND_SYM]);;

let VDEREF_NEXT_NZ = prove
 (`!kind_fn val_fn bind_fn capbind t t'.
     vderef_next kind_fn val_fn bind_fn capbind t = t' /\ ~(t' = word 0)
     ==> kind_fn t = word 3 /\ val (val_fn t) < val capbind /\ bind_fn (val_fn t) = t'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vderef_next] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let DEREF_AT_1 = prove
 (`!f x. deref_at f x 1 = f x`,
  REWRITE_TAC[ONE; deref_at]);;

(* Pure mathematical specification of tcalc_x86_resolve_fast return value. *)
let resolve_fast_spec = new_definition
 `resolve_fast_spec (flags_fn:int32->byte) (kind_fn:int32->byte)
                    (resolve_env:int32) (t:int32) (u_all:int32) (u_var:int32) : int64 =
    let mask = if resolve_env = word 0 then word 0x11 else word 0x13 in
    if word_and (flags_fn t) mask = word 0 then word_zx t
    else if ~(resolve_env = word 0) then
      if (kind_fn t = word 3 \/ kind_fn t = word 4) /\
         word_and (flags_fn u_all) (word 0x13) = word 0
      then word_zx u_all
      else word 0xffffffffffffffff
    else
      if kind_fn t = word 3 /\
         word_and (flags_fn u_var) (word 0x11) = word 0
      then word_zx u_var
      else word 0xffffffffffffffff`;;

(* Arbitrary-depth frame-var-only loop lemma at pc + 0xf54 (.Lrf_vloop) *)
let TCALC_X86_RESOLVE_FAST_VLOOP = prove
 (`!dv pc vm nodes bind_p capbind kind_fn flags_fn val_fn bind_fn
       cur rbx0 rbp0 stackpointer returnaddress.
     let vnext = vderef_next kind_fn val_fn bind_fn capbind in
     let uv = deref_at vnext cur dv in
     kind_fn cur = word 3 /\
     (!i. i < dv ==> ~(vnext (deref_at vnext cur i) = word 0)) /\
     vnext uv = word 0
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_resolve_fast_mc /\
                read RIP s = word (pc + 0x7e) /\
                read RSP s = word_sub stackpointer (word 24) /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read RBX s = vm /\
                read ESI s = cur /\
                read RCX s = word_add nodes (word (40 * val cur)) /\
                read R10 s = bind_p /\
                read R11 s = word_zx capbind /\
                read (memory :> bytes64 vm) s = nodes /\
                (!i. i <= dv
                     ==> let ui = deref_at vnext cur i in
                         let ni = word_add nodes (word (40 * val ui)) in
                         read (memory :> bytes8 ni) s = kind_fn ui /\
                         read (memory :> bytes8 (word_add ni (word 1))) s = flags_fn ui /\
                         (kind_fn ui = word 3
                          ==> read (memory :> bytes64 (word_add ni (word 24))) s = val_fn ui) /\
                         (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
                          ==> read (memory :> bytes32 (word_add bind_p (word (4 * val (val_fn ui))))) s =
                                bind_fn (val_fn ui))))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\
                read RBP s = rbp0 /\
                read RAX s =
                  (if word_and (flags_fn uv) (word 0x11) = word 0
                   then word_zx uv
                   else word 0xffffffffffffffff))
           (MAYCHANGE [RSP; RIP; RAX; RBX; RBP; RSI; RDX; RCX; R9] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    (* Base case dv = 0: vnext cur = 0 -> exit loop to .Lrf_vdone *)
    REWRITE_TAC[deref_at] THEN STRIP_TAC THEN
    GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
    ENSURES_INIT_TAC "s0" THEN
    EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
    FIRST_ASSUM (fun th ->
      if is_forall (concl th) && can (find_term ((=) `deref_at`)) (concl th) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes8")) (concl th)
      then STRIP_ASSUME_TAC (REWRITE_RULE[deref_at; LET_DEF; LET_END_DEF] (MP (SPEC `0` th) (SPEC `0` LE_REFL)))
      else fail()) THEN
    ABBREV_TAC `node:int64 = word_add nodes (word (40 * val (cur:int32)))` THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add node (word 24))) s0 = val_fn (cur:int32)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
    (* mov 0x18(%rcx),%rax; cmp %r11,%rax; jae .Lrf_vdone *)
    X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--3) THEN
    ASM_CASES_TAC `val (val_fn (cur:int32):int64) < val (capbind:int32)` THENL [
      (* In bounds, so bind_fn (val_fn cur) = word 0 *)
      SUBGOAL_THEN `(bind_fn:int64->int32) (val_fn (cur:int32):int64) = (word 0:int32)` ASSUME_TAC THENL
      [UNDISCH_TAC `vderef_next kind_fn val_fn bind_fn capbind cur = word 0` THEN
       ASM_SIMP_TAC[vderef_next]; ALL_TAC] THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val (val_fn (cur:int32):int64))))) s3 = (word 0:int32)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[VAL_WORD_ZX_32_64; CMP64_CF_EQ; GSYM NOT_LT] THEN
      (* mov (%r10,%rax,4),%edx; test %edx,%edx; je .Lrf_vdone *)
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--6) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
      (* .Lrf_vdone: movzbl 1(%rcx),%r9d; test $0x11,%r9d; jne .Lrf_slow *)
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (7--9) THEN
      ASM_CASES_TAC `word_and (flags_fn (cur:int32)) (word 0x11:byte) = (word 0:byte)` THENL [
        ASM_REWRITE_TAC[] THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (10--15) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
        ASM_REWRITE_TAC[] THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (10--14) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
      ];
      (* Out of bounds: jae taken to .Lrf_vdone *)
      RESOLVE_RIP_TAC[VAL_WORD_ZX_32_64; CMP64_CF_EQ; GSYM NOT_LT] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--6) THEN
      ASM_CASES_TAC `word_and (flags_fn (cur:int32)) (word 0x11:byte) = (word 0:byte)` THENL [
        ASM_REWRITE_TAC[] THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (7--12) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
        ASM_REWRITE_TAC[] THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (7--11) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ];
    (* Inductive step dv = SUC dv: cur steps to nxt = vnext cur <> 0 *)
    STRIP_TAC THEN
    ABBREV_TAC `nxt:int32 = vderef_next kind_fn val_fn bind_fn capbind cur` THEN
    SUBGOAL_THEN `~(nxt:int32 = word 0)` ASSUME_TAC THENL
    [FIRST_ASSUM (fun th ->
       if is_forall (concl th) && can (find_term ((=) `SUC dv`)) (concl th) &&
          can (find_term ((=) `(<):num->num->bool`)) (concl th)
       then MP_TAC (MP (SPEC `0` th) (SPEC `dv:num` LT_0))
       else fail()) THEN
     ASM_REWRITE_TAC[deref_at]; ALL_TAC] THEN
    SUBGOAL_THEN `val (val_fn (cur:int32):int64) < val (capbind:int32) /\
                  (bind_fn:int64->int32) (val_fn cur) = (nxt:int32)`
      STRIP_ASSUME_TAC THENL
    [MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`; `bind_fn:int64->int32`;
                    `capbind:int32`; `cur:int32`; `nxt:int32`] VDEREF_NEXT_NZ) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `kind_fn (nxt:int32) = (word 3:byte)` THENL [
      (* nxt is also KIND_VAR -> loop back to pc + 0x7e and apply IH *)
      ENSURES_SEQUENCE_TAC `pc + 0x7e`
       `\s. read RSP s = word_sub stackpointer (word 24) /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read RBX s = vm /\
            read ESI s = nxt /\
            read RCX s = word_add nodes (word (40 * val (nxt:int32))) /\
            read R10 s = bind_p /\
            read R11 s = word_zx (capbind:int32) /\
            read (memory :> bytes64 vm) s = nodes /\
            (!i. i <= dv
                 ==> let ui = deref_at (vderef_next kind_fn val_fn bind_fn capbind) nxt i in
                     let ni = word_add nodes (word (40 * val ui)) in
                     read (memory :> bytes8 ni) s = kind_fn ui /\
                     read (memory :> bytes8 (word_add ni (word 1))) s = flags_fn ui /\
                     (kind_fn ui = word 3
                      ==> read (memory :> bytes64 (word_add ni (word 24))) s = val_fn ui) /\
                     (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
                      ==> read (memory :> bytes32 (word_add bind_p (word (4 * val (val_fn ui))))) s =
                            bind_fn (val_fn ui)))` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && can (find_term ((=) `deref_at`)) (concl th) &&
             can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes8")) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[deref_at; LET_DEF; LET_END_DEF]
                 (MP (SPEC `0` th) (ARITH_RULE `0 <= SUC dv`)))
          else fail()) THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && can (find_term ((=) `deref_at`)) (concl th) &&
             can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes8")) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[DEREF_AT_1; LET_DEF; LET_END_DEF;
                 ASSUME `vderef_next kind_fn val_fn bind_fn capbind cur = nxt`]
                 (MP (SPEC `1` th) (ARITH_RULE `1 <= SUC dv`)))
          else fail()) THEN
        ABBREV_TAC `node0:int64 = word_add nodes (word (40 * val (cur:int32)))` THEN
        ABBREV_TAC `node1:int64 = word_add nodes (word (40 * val (nxt:int32)))` THEN
        SUBGOAL_THEN `read (memory :> bytes64 (word_add node0 (word 24))) s0 = val_fn (cur:int32)` ASSUME_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val (val_fn (cur:int32):int64))))) s0 = nxt` ASSUME_TAC THENL
        [ASM_SIMP_TAC[]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[VAL_WORD_ZX_32_64; CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--6) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (7--11) THEN
        SUBGOAL_THEN `read RCX s11 = node1`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s11` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node1" THEN REFL_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (12--13) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; LET_DEF; LET_END_DEF] THEN
        REPEAT CONJ_TAC THENL [
          ASM_REWRITE_TAC[ESI; READ_COMPONENT_COMPOSE; bottom_32; bottomhalf; READ_SUBWORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          FIRST_ASSUM (fun th ->
            if is_forall (concl th) && can (find_term ((=) `deref_at`)) (concl th) &&
               can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes8")) (concl th)
            then ACCEPT_TAC (REWRITE_RULE[deref_at; LET_DEF; LET_END_DEF;
                   ASSUME `vderef_next kind_fn val_fn bind_fn capbind cur = (nxt:int32)`]
                   (MP (SPEC `SUC i` th) (ONCE_REWRITE_RULE[GSYM LE_SUC] (ASSUME `i <= dv`))))
            else fail())
        ];
        (* Apply IH at dv from nxt *)
        REWRITE_TAC[deref_at] THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `capbind:int32`;
           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `val_fn:int32->int64`; `bind_fn:int64->int32`;
           `nxt:int32`; `rbx0:int64`; `rbp0:int64`; `stackpointer:int64`; `returnaddress:int64`]) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        ANTS_TAC THENL [
          CONJ_TAC THENL [
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN
            FIRST_ASSUM (fun th ->
              if is_forall (concl th) && can (find_term ((=) `SUC dv`)) (concl th) &&
                 can (find_term ((=) `(<):num->num->bool`)) (concl th)
              then ACCEPT_TAC (REWRITE_RULE[deref_at;
                     ASSUME `vderef_next kind_fn val_fn bind_fn capbind cur = (nxt:int32)`]
                     (MP (SPEC `SUC i` th) (ONCE_REWRITE_RULE[GSYM LT_SUC] (ASSUME `i < dv`))))
              else fail());
            UNDISCH_TAC `vderef_next kind_fn val_fn bind_fn capbind (deref_at (vderef_next kind_fn val_fn bind_fn capbind) cur (SUC dv)) = word 0` THEN
            ASM_REWRITE_TAC[deref_at]
          ];
          DISCH_THEN ACCEPT_TAC
        ]
      ];
      (* nxt is NOT KIND_VAR -> dv MUST be 0 (since vnext nxt = 0) and loop falls through to .Lrf_vdone! *)
      SUBGOAL_THEN `dv = 0` SUBST_ALL_TAC THENL [
        DISJ_CASES_TAC (SPEC `dv:num` num_CASES) THENL [
          ASM_REWRITE_TAC[];
          FIRST_X_ASSUM (CHOOSE_THEN SUBST_ALL_TAC) THEN
          FIRST_ASSUM (MP_TAC o SPEC `1` o check (fun th ->
            is_forall (concl th) && can (find_term ((=) `(<):num->num->bool`)) (concl th))) THEN
          REWRITE_TAC[ARITH_RULE `1 < SUC (SUC n)`; ONE; deref_at] THEN
          ASM_REWRITE_TAC[vderef_next]
        ];
        ALL_TAC
      ] THEN
      REWRITE_TAC[deref_at] THEN ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun th ->
        if is_forall (concl th) && can (find_term ((=) `deref_at`)) (concl th) &&
           can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes8")) (concl th)
        then STRIP_ASSUME_TAC (REWRITE_RULE[deref_at; LET_DEF; LET_END_DEF]
               (MP (SPEC `0` th) (ARITH_RULE `0 <= SUC 0`)))
        else fail()) THEN
      FIRST_ASSUM (fun th ->
        if is_forall (concl th) && can (find_term ((=) `deref_at`)) (concl th) &&
           can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes8")) (concl th)
        then STRIP_ASSUME_TAC (REWRITE_RULE[DEREF_AT_1; LET_DEF; LET_END_DEF;
               ASSUME `vderef_next kind_fn val_fn bind_fn capbind cur = nxt`]
               (MP (SPEC `1` th) (ARITH_RULE `1 <= SUC 0`)))
        else fail()) THEN
      ABBREV_TAC `node0:int64 = word_add nodes (word (40 * val (cur:int32)))` THEN
      ABBREV_TAC `node1:int64 = word_add nodes (word (40 * val (nxt:int32)))` THEN
      SUBGOAL_THEN `read (memory :> bytes64 (word_add node0 (word 24))) s0 = val_fn (cur:int32)` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val (val_fn (cur:int32):int64))))) s0 = nxt` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[VAL_WORD_ZX_32_64; CMP64_CF_EQ; GSYM NOT_LT] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--6) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (7--11) THEN
      SUBGOAL_THEN `read RCX s11 = node1`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s11` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node1" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (12--13) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (14--16) THEN
      ASM_CASES_TAC `word_and (flags_fn (nxt:int32)) (word 0x11:byte) = (word 0:byte)` THENL [
        ASM_REWRITE_TAC[] THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (17--22) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32];
        ASM_REWRITE_TAC[] THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (17--21) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
      ]
    ]
  ]);;

(* Main Theorem: Full compositional correctness of tcalc_x86_resolve_fast
   over the unified 4,156-byte build/tcalc_x86_core.o .text section! *)
let TCALC_X86_RESOLVE_FAST_CORRECT = prove
 (`!pc vm nodes bind_p env_p capbind capenv
       kind_fn flags_fn val_fn bind_fn env_fn
       t resolve_env d dv rbx0 rbp0 stackpointer returnaddress.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     let vnext = vderef_next kind_fn val_fn bind_fn capbind in
     let u_all = deref_at next t d in
     let u_var = deref_at vnext t dv in
     let mask = if resolve_env = word 0 then word 0x11 else word 0x13 in
     (~(word_and (flags_fn t) mask = word 0) /\ ~(resolve_env = word 0) /\
      (kind_fn t = word 3 \/ kind_fn t = word 4)
      ==> (!i. i < d ==> ~(next (deref_at next t i) = word 0)) /\
          next u_all = word 0 /\
          nonoverlapping (word_add nodes (word (40 * val u_all)), 40) (word_sub stackpointer (word 32), 32) /\
          (!i. i <= d
               ==> let ui = deref_at next t i in
                   let ni = word_add nodes (word (40 * val ui)) in
                   nonoverlapping (ni, 40) (word_sub stackpointer (word 32), 32) /\
                   (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
                    ==> nonoverlapping (word_add bind_p (word (4 * val (val_fn ui))), 4)
                                       (word_sub stackpointer (word 32), 32)) /\
                   (kind_fn ui = word 4 /\ val (val_fn ui) < val capenv
                    ==> nonoverlapping (word_add env_p (word (4 * val (val_fn ui))), 4)
                                       (word_sub stackpointer (word 32), 32)))) /\
     (~(word_and (flags_fn t) mask = word 0) /\ resolve_env = word 0 /\ kind_fn t = word 3
      ==> (!i. i < dv ==> ~(vnext (deref_at vnext t i) = word 0)) /\
          vnext u_var = word 0 /\
          (!i. i <= dv
               ==> let ui = deref_at vnext t i in
                   let ni = word_add nodes (word (40 * val ui)) in
                   nonoverlapping (ni, 40) (word_sub stackpointer (word 32), 32) /\
                   (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
                    ==> nonoverlapping (word_add bind_p (word (4 * val (val_fn ui))), 4)
                                       (word_sub stackpointer (word 32), 32)))) /\
     nonoverlapping (word pc, 4793) (word_sub stackpointer (word 32), 32) /\
     nonoverlapping (vm, 232) (word_sub stackpointer (word 32), 32) /\
     nonoverlapping (word_add nodes (word (40 * val t)), 40) (word_sub stackpointer (word 32), 32)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RIP s = word (pc + 0xed6) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RBX s = rbx0 /\
                read RBP s = rbp0 /\
                read RDI s = vm /\
                read ESI s = t /\
                read EDX s = resolve_env /\
                read (memory :> bytes64 vm) s = nodes /\
                read (memory :> bytes8 (word_add nodes (word (40 * val t)))) s = kind_fn t /\
                read (memory :> bytes8 (word_add (word_add nodes (word (40 * val t))) (word 1))) s = flags_fn t /\
                (~(word_and (flags_fn t) mask = word 0) /\ ~(resolve_env = word 0) /\
                 (kind_fn t = word 3 \/ kind_fn t = word 4)
                 ==> deref_chain_mem vm nodes bind_p env_p capbind capenv
                                     kind_fn val_fn bind_fn env_fn t d s /\
                     read (memory :> bytes8 (word_add (word_add nodes (word (40 * val u_all))) (word 1))) s =
                       flags_fn u_all) /\
                (~(word_and (flags_fn t) mask = word 0) /\ resolve_env = word 0 /\ kind_fn t = word 3
                 ==> read (memory :> bytes64 (word_add vm (word 16))) s = bind_p /\
                     read (memory :> bytes32 (word_add vm (word 160))) s = capbind /\
                     (!i. i <= dv
                          ==> let ui = deref_at vnext t i in
                              let ni = word_add nodes (word (40 * val ui)) in
                              read (memory :> bytes8 ni) s = kind_fn ui /\
                              read (memory :> bytes8 (word_add ni (word 1))) s = flags_fn ui /\
                              (kind_fn ui = word 3
                               ==> read (memory :> bytes64 (word_add ni (word 24))) s = val_fn ui) /\
                              (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
                               ==> read (memory :> bytes32 (word_add bind_p (word (4 * val (val_fn ui))))) s =
                                     bind_fn (val_fn ui)))))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\
                read RBP s = rbp0 /\
                read RAX s = resolve_fast_spec flags_fn kind_fn resolve_env t u_all u_var)
           (MAYCHANGE [RSP; RIP; RAX; RBX; RBP; RDI; RSI; RDX; RCX; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 32), 32)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; resolve_fast_spec] THEN
  ABBREV_TAC `u_all:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t d` THEN
  ABBREV_TAC `u_var:int32 = deref_at (vderef_next kind_fn val_fn bind_fn capbind) t dv` THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_CASES_TAC `resolve_env:int32 = word 0` THENL [
    (* Case A: resolve_env = 0 (mask = 0x11) *)
    POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `word_and (flags_fn (t:int32)) (word 0x11:byte) = (word 0:byte)` THENL [
      (* A1: Already closed & apply-free -> return word_zx t immediately *)
      ABBREV_TAC `pc_rf = pc + 0xed6` THEN
      ABBREV_TAC `node_t:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
      ASM_REWRITE_TAC[] THEN
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
      FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xed6 = pc_rf`] (MATCH_MP BYTES_LOADED_CORE_RESOLVE_FAST h))) THEN
      SUBGOAL_THEN `read RIP s0 = word pc_rf`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_rf" THEN REFL_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc_rf:int64, 195) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add node_t (word 1):int64, 1) (word_sub stackpointer (word 24), 24)` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "pc_rf" THEN REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--3) THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--8) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (9--12) THEN
      SUBGOAL_THEN `read RCX s12 = node_t`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s12` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node_t" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (13--15) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE_COMM; WORD_AND_ZX_BYTE_REV; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256 /\ 0x13 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (16--21) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      TRY (STACK_MAYCHANGE_TAC `32`);
      (* A2: Not closed -> check kind(t) = 3 *)
      ASM_CASES_TAC `kind_fn (t:int32) = (word 3:byte)` THENL [
        (* A2a: kind(t) = 3 -> set up r10=bind_p, r11=capbind, jump to VLOOP at pc+0xf54 *)
        FIRST_ASSUM (fun th ->
          if is_imp (concl th) && can (find_term ((=) `vderef_next`)) (concl th)
          then MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]
          else fail()) THEN
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0xf54`
         `\s. read RSP s = word_sub stackpointer (word 24) /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read RBX s = vm /\
              read ESI s = t /\
              read RCX s = word_add nodes (word (40 * val (t:int32))) /\
              read R10 s = bind_p /\
              read R11 s = word_zx (capbind:int32) /\
              read (memory :> bytes64 vm) s = nodes /\
              (!i. i <= dv
                   ==> let ui = deref_at (vderef_next kind_fn val_fn bind_fn capbind) t i in
                       let ni = word_add nodes (word (40 * val ui)) in
                       read (memory :> bytes8 ni) s = kind_fn ui /\
                       read (memory :> bytes8 (word_add ni (word 1))) s = flags_fn ui /\
                       (kind_fn ui = word 3
                        ==> read (memory :> bytes64 (word_add ni (word 24))) s = val_fn ui) /\
                       (kind_fn ui = word 3 /\ val (val_fn ui) < val capbind
                        ==> read (memory :> bytes32 (word_add bind_p (word (4 * val (val_fn ui))))) s =
                              bind_fn (val_fn ui)))` THEN
        CONJ_TAC THENL [
          ABBREV_TAC `pc_rf = pc + 0xed6` THEN
          ABBREV_TAC `node_t:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
          GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
          GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
          ENSURES_INIT_TAC "s0" THEN
          EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
          EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
          FIRST_ASSUM (fun h_vchain ->
            if is_forall (concl h_vchain) && can (find_term ((=) `vderef_next`)) (concl h_vchain) &&
               can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) (concl h_vchain)
            then
              FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xed6 = pc_rf`] (MATCH_MP BYTES_LOADED_CORE_RESOLVE_FAST h))) THEN
              SUBGOAL_THEN `read RIP s0 = word pc_rf`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_rf" THEN REFL_TAC; ALL_TAC] THEN
              SUBGOAL_THEN
                `nonoverlapping (word pc_rf:int64, 195) (word_sub stackpointer (word 24), 24) /\
                 nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 24), 24) /\
                 nonoverlapping (word_add vm (word 16):int64, 8) (word_sub stackpointer (word 24), 24) /\
                 nonoverlapping (word_add vm (word 160):int64, 4) (word_sub stackpointer (word 24), 24) /\
                 nonoverlapping (node_t:int64, 1) (word_sub stackpointer (word 24), 24) /\
                 nonoverlapping (word_add node_t (word 1):int64, 1) (word_sub stackpointer (word 24), 24)` STRIP_ASSUME_TAC THENL
              [EXPAND_TAC "pc_rf" THEN REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--3) THEN
              X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--8) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
              X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (9--12) THEN
              SUBGOAL_THEN `read RCX s12 = node_t`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s12` then h else th)) THENL
              [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node_t" THEN REFL_TAC; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (13--15) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE_COMM; WORD_AND_ZX_BYTE_REV; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256 /\ 0x13 < 256`] THEN
              X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (16--18) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
              X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (19--20) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
              X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (21--22) THEN
              ENSURES_FINAL_STATE_TAC THEN ASSUME_TAC h_vchain THEN
              ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; WORD_SUBWORD_ZX32] THEN
              REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_rf" THEN WORD_PC_TAC) THEN
              TRY (EXPAND_TAC "node_t" THEN REFL_TAC) THEN
              TRY PRESERVE_CORE_BYTES_TAC THEN
              TRY (STACK_MAYCHANGE_TAC `32`) THEN
              TRY (PRESERVE_REG32_TAC ESI) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              X_GEN_TAC `i:num` THEN DISCH_TAC THEN
              INST_LE_ASSUM_TAC `i:num` `dv:num` (fun t ->
                can (find_term ((=) `vderef_next`)) t &&
                can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) t) THEN
              INST_LE_ASSUM_TAC `i:num` `dv:num` (fun t ->
                can (find_term ((=) `vderef_next`)) t &&
                can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
              REPEAT CONJ_TAC THENL [
                SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (deref_at (vderef_next kind_fn val_fn bind_fn capbind) t i))):int64, 1)
                                             (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
                [STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (vderef_next kind_fn val_fn bind_fn capbind) t i)))) (word 1):int64, 1)
                                             (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
                [STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                DISCH_TAC THEN
                SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (vderef_next kind_fn val_fn bind_fn capbind) t i)))) (word 24):int64, 8)
                                             (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
                [STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
                DISCH_THEN (fun h ->
                  FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
                  FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
                SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (vderef_next kind_fn val_fn bind_fn capbind) t i)))):int64, 4)
                                             (word_sub stackpointer (word 24), 24)` ASSUME_TAC THENL
                [STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN
                PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
              ]
            else fail());
          (* Invoke TCALC_X86_RESOLVE_FAST_VLOOP via ENSURES_SUBLEMMA_CALL *)
          MP_TAC (SPECL [`dv:num`; `pc + 0xed6`; `vm:int64`; `nodes:int64`; `bind_p:int64`;
                         `capbind:int32`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                         `val_fn:int32->int64`; `bind_fn:int64->int32`; `t:int32`;
                         `rbx0:int64`; `rbp0:int64`; `stackpointer:int64`; `returnaddress:int64`]
                        TCALC_X86_RESOLVE_FAST_VLOOP) THEN
          ASM_SIMP_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ARITH_RULE `(pc + 0xed6) + 0x7e = pc + 0xf54`] THEN
          DISCH_THEN (MATCH_MP_TAC o MATCH_MP ENSURES_SUBLEMMA_CALL) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
            ASM_SIMP_TAC[BYTES_LOADED_CORE_RESOLVE_FAST; LET_DEF; LET_END_DEF];
            SUBSUMED_MAYCHANGE_TAC;
            X_GEN_TAC `s:x86state` THEN X_GEN_TAC `s':x86state` THEN BETA_TAC THEN STRIP_TAC THEN
            ASM_REWRITE_TAC[]
          ]
        ];
        (* A2b: kind(t) <> 3 -> return -1 *)
        ABBREV_TAC `pc_rf = pc + 0xed6` THEN
        ABBREV_TAC `node_t:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
        ASM_REWRITE_TAC[] THEN
        GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
        GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
        ENSURES_INIT_TAC "s0" THEN
        EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
        EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
        FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xed6 = pc_rf`] (MATCH_MP BYTES_LOADED_CORE_RESOLVE_FAST h))) THEN
        SUBGOAL_THEN `read RIP s0 = word pc_rf`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_rf" THEN REFL_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `nonoverlapping (word pc_rf:int64, 195) (word_sub stackpointer (word 24), 24) /\
           nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 24), 24) /\
           nonoverlapping (node_t:int64, 1) (word_sub stackpointer (word 24), 24) /\
           nonoverlapping (word_add node_t (word 1):int64, 1) (word_sub stackpointer (word 24), 24)` STRIP_ASSUME_TAC THENL
        [EXPAND_TAC "pc_rf" THEN REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--3) THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--8) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (9--12) THEN
        SUBGOAL_THEN `read RCX s12 = node_t`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s12` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node_t" THEN REFL_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (13--15) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE_COMM; WORD_AND_ZX_BYTE_REV; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256 /\ 0x13 < 256`] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (16--18) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (19--20) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (21--25) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        TRY (STACK_MAYCHANGE_TAC `32`)
      ]
    ];
    (* Case B: resolve_env <> 0 (mask = 0x13) *)
    POP_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN ASSUME_TAC h) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `word_and (flags_fn (t:int32)) (word 0x13:byte) = (word 0:byte)` THENL [
      (* B1: Already closed & apply-free -> return word_zx t *)
      ABBREV_TAC `pc_rf = pc + 0xed6` THEN
      ABBREV_TAC `node_t:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
      ASM_REWRITE_TAC[] THEN
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
      FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xed6 = pc_rf`] (MATCH_MP BYTES_LOADED_CORE_RESOLVE_FAST h))) THEN
      SUBGOAL_THEN `read RIP s0 = word pc_rf`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_rf" THEN REFL_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc_rf:int64, 195) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 24), 24) /\
         nonoverlapping (word_add node_t (word 1):int64, 1) (word_sub stackpointer (word 24), 24)` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "pc_rf" THEN REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--3) THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--8) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (9--13) THEN
      SUBGOAL_THEN `read RCX s13 = node_t`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s13` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node_t" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (14--16) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE_COMM; WORD_AND_ZX_BYTE_REV; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256 /\ 0x13 < 256`] THEN
      X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (17--22) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      TRY (STACK_MAYCHANGE_TAC `32`);
      (* B2: Not closed -> check kind(t) = 3 \/ kind(t) = 4 *)
      ASM_CASES_TAC `kind_fn (t:int32) = (word 3:byte) \/ kind_fn (t:int32) = (word 4:byte)` THENL [
        (* B2a: VAR or LOCAL -> CALL proved Tier-0 tcalc_x86_deref at pc+0x0, then check flags(u_all) & 0x13 *)
        FIRST_ASSUM (fun th ->
          if is_imp (concl th) && can (find_term ((=) `deref_next`)) (concl th)
          then MP_TAC th THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]
          else fail()) THEN
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x0`
         `\s. read RSP s = word_sub stackpointer (word 32) /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0xf24) /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read RBX s = vm /\
              read RDI s = vm /\
              read ESI s = t /\
              read (memory :> bytes64 vm) s = nodes /\
              deref_chain_mem vm nodes bind_p env_p capbind capenv
                              kind_fn val_fn bind_fn env_fn t d s /\
              read (memory :> bytes8 (word_add (word_add nodes (word (40 * val (u_all:int32)))) (word 1))) s =
                flags_fn u_all` THEN
        CONJ_TAC THENL [
          ABBREV_TAC `pc_rf = pc + 0xed6` THEN
          ABBREV_TAC `node_t:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
          GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
          GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
          ENSURES_INIT_TAC "s0" THEN
          EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
          EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
          FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xed6 = pc_rf`] (MATCH_MP BYTES_LOADED_CORE_RESOLVE_FAST h))) THEN
          SUBGOAL_THEN `read RIP s0 = word pc_rf`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_rf" THEN REFL_TAC; ALL_TAC] THEN
          SUBGOAL_THEN
            `nonoverlapping (word pc_rf:int64, 195) (word_sub stackpointer (word 32), 32) /\
             nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 32), 32) /\
             nonoverlapping (word_add vm (word 16):int64, 8) (word_sub stackpointer (word 32), 32) /\
             nonoverlapping (word_add vm (word 24):int64, 8) (word_sub stackpointer (word 32), 32) /\
             nonoverlapping (word_add vm (word 160):int64, 4) (word_sub stackpointer (word 32), 32) /\
             nonoverlapping (word_add vm (word 164):int64, 4) (word_sub stackpointer (word 32), 32) /\
             nonoverlapping (node_t:int64, 1) (word_sub stackpointer (word 32), 32) /\
             nonoverlapping (word_add node_t (word 1):int64, 1) (word_sub stackpointer (word 32), 32) /\
             nonoverlapping (word_add (word_add nodes (word (40 * val (u_all:int32)))) (word 1):int64, 1)
                            (word_sub stackpointer (word 32), 32)` STRIP_ASSUME_TAC THENL
          [EXPAND_TAC "pc_rf" THEN REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN
          (let finish_to_deref =
            NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `deref_chain_mem`)) (concl th)
              then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem] th)
              else fail()) THEN
            REWRITE_TAC[deref_chain_mem] THEN
            ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; WORD_SUBWORD_ZX32] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_rf" THEN WORD_PC_TAC) THEN
            TRY PRESERVE_CORE_BYTES_TAC THEN
            TRY (STACK_MAYCHANGE_TAC `32`) THEN
            TRY (PRESERVE_REG32_TAC ESI) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN
            INST_LE_ASSUM_TAC `i:num` `d:num` (fun t ->
              can (find_term ((=) `deref_at`)) t &&
              can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes8")) t) THEN
            INST_LE_ASSUM_TAC `i:num` `d:num` (fun t ->
              can (find_term ((=) `deref_at`)) t &&
              can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) t) THEN
            REPEAT CONJ_TAC THENL [
              SUBGOAL_THEN `nonoverlapping (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i))):int64, 1)
                                           (word_sub stackpointer (word 32), 32)` ASSUME_TAC THENL
              [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
              DISCH_TAC THEN
              SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))) (word 24):int64, 8)
                                           (word_sub stackpointer (word 32), 32)` ASSUME_TAC THENL
              [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
              DISCH_THEN (fun h ->
                FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
                FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
              SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))):int64, 4)
                                           (word_sub stackpointer (word 32), 32)` ASSUME_TAC THENL
              [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
              DISCH_THEN (fun h ->
                FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
                FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
              SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (val_fn (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))):int64, 4)
                                           (word_sub stackpointer (word 32), 32)` ASSUME_TAC THENL
              [NONOVERLAPPING_TAC; ALL_TAC] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
            ] in
          X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--3) THEN
          X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--8) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
          X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (9--13) THEN
          SUBGOAL_THEN `read RCX s13 = node_t`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s13` then h else th)) THENL
          [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node_t" THEN REFL_TAC; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (14--16) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE_COMM; WORD_AND_ZX_BYTE_REV; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256 /\ 0x13 < 256`] THEN
          X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (17--19) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
          FIRST_ASSUM (DISJ_CASES_TAC o check (fun th -> is_disj (concl th) && concl th = `kind_fn (t:int32) = (word 3:byte) \/ kind_fn (t:int32) = (word 4:byte)`)) THENL [
            (* kind(t) = 3: je +0x46 taken -> mov %rbx,%rdi; call 0 *)
            X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (20--21) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (22--23) THEN
            finish_to_deref;
            (* kind(t) = 4: cmp $3 falls through, cmp $4 falls through -> mov %rbx,%rdi; call 0 *)
            SUBGOAL_THEN `~((word 4:byte) = word 3)` ASSUME_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (20--21) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (22--23) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `4 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (24--25) THEN
            finish_to_deref
          ]);
          (* Execute deref -> pc + 0xf24, then check flags(u_all) & 0x13 *)
          ENSURES_SEQUENCE_TAC `pc + 0xf24`
           `\s. read RSP s = word_sub stackpointer (word 24) /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read RBX s = vm /\
                read RAX s = word_zx (u_all:int32) /\
                read (memory :> bytes64 vm) s = nodes /\
                read (memory :> bytes8 (word_add (word_add nodes (word (40 * val (u_all:int32)))) (word 1))) s =
                  flags_fn u_all` THEN
          CONJ_TAC THENL [
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                           `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                           `bind_fn:int64->int32`; `env_fn:int64->int32`; `t:int32`; `d:num`;
                           `word_sub stackpointer (word 32):int64`; `word (pc + 0xf24):int64`]
                          TCALC_X86_DEREF_CORRECT) THEN
            ASM_SIMP_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
            DISCH_THEN (MATCH_MP_TAC o MATCH_MP ENSURES_SUBLEMMA_CALL) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
              MP_TAC (SPECL [`s:x86state`; `pc:num`] BYTES_LOADED_CORE_DEREF) THEN
              ASM_REWRITE_TAC[ADD_CLAUSES];
              SUBSUMED_MAYCHANGE_TAC;
              X_GEN_TAC `s:x86state` THEN X_GEN_TAC `s':x86state` THEN BETA_TAC THEN STRIP_TAC THEN
              SUBGOAL_THEN `read memory s' = read memory s /\ read RBX s' = read RBX s` STRIP_ASSUME_TAC THENL
              [CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
              SUBGOAL_THEN `word_add (word_sub stackpointer (word 32)) (word 8):int64 =
                            word_sub stackpointer (word 24)` ASSUME_TAC THENL
              [CONV_TAC WORD_RULE; ALL_TAC] THEN
              RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF]) THEN
              ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
              PRESERVE_BYTES_LOADED_MEM_EQ_TAC
            ];
            (* Check flags(u_all) & 0x13 at pc + 0xf24 *)
            ABBREV_TAC `pc_rf = pc + 0xed6` THEN
            ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u_all:int32)))` THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xed6 = pc_rf`] (MATCH_MP BYTES_LOADED_CORE_RESOLVE_FAST h))) THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_rf + 0x4e)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_rf" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--5) THEN
            SUBGOAL_THEN `read RCX s5 = node_u`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s5` then h else th)) THENL
            [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node_u" THEN REFL_TAC; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (6--8) THEN
            ASM_CASES_TAC `word_and (flags_fn (u_all:int32)) (word 0x13:byte) = (word 0:byte)` THENL [
              ASM_REWRITE_TAC[] THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE; ARITH_RULE `0x13 < 256`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (9--14) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32];
              ASM_REWRITE_TAC[] THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE; ARITH_RULE `0x13 < 256`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (9--14) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
            ]
          ]
        ];
        (* B2b: neither VAR nor LOCAL -> return -1 *)
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN STRIP_TAC THEN
        ABBREV_TAC `pc_rf = pc + 0xed6` THEN
        ABBREV_TAC `node_t:int64 = word_add nodes (word (40 * val (t:int32)))` THEN
        ASM_REWRITE_TAC[] THEN
        GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
        GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
        ENSURES_INIT_TAC "s0" THEN
        EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
        EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
        FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xed6 = pc_rf`] (MATCH_MP BYTES_LOADED_CORE_RESOLVE_FAST h))) THEN
        SUBGOAL_THEN `read RIP s0 = word pc_rf`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_rf" THEN REFL_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `nonoverlapping (word pc_rf:int64, 195) (word_sub stackpointer (word 24), 24) /\
           nonoverlapping (vm:int64, 8) (word_sub stackpointer (word 24), 24) /\
           nonoverlapping (node_t:int64, 1) (word_sub stackpointer (word 24), 24) /\
           nonoverlapping (word_add node_t (word 1):int64, 1) (word_sub stackpointer (word 24), 24)` STRIP_ASSUME_TAC THENL
        [EXPAND_TAC "pc_rf" THEN REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `32`; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (1--3) THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (4--8) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (9--13) THEN
        SUBGOAL_THEN `read RCX s13 = node_t`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s13` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node_t" THEN REFL_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (14--16) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_AND_ZX_BYTE_COMM; WORD_AND_ZX_BYTE_REV; WORD_AND_ZX_BYTE; ARITH_RULE `0x11 < 256 /\ 0x13 < 256`] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (17--19) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (20--21) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
        X86_STEPS_TAC TCALC_X86_RESOLVE_FAST_EXEC (22--23) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `4 < 256`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_RESOLVE_FAST_EXEC (24--28) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        TRY (STACK_MAYCHANGE_TAC `32`)
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_RESOLVE_FAST_CORRECT (off=0xed6, 195B, deref CALL + bind[] loop) + core ELF link\n";;
