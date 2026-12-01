(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_head_bucket              *)
(* Target: build/tcalc_x86_core.o, section .text slice [0xf99 .. 0xf99+231)  *)
(* Composes proved Tier-0 callees tcalc_x86_deref (off=0x0) and              *)
(* tcalc_x86_u64map_find (off=0xe49) over the unified 4,793B core ELF image. *)
(* ========================================================================= *)

let tcalc_x86_head_bucket_mc =
  assert_elf_slice "tcalc_x86_head_bucket_mc" tcalc_x86_core_object 0xf99
[
  0x53;                                     (* push   %rbx                   *)
  0x55;                                     (* push   %rbp                   *)
  0x48; 0x83; 0xec; 0x08;                   (* sub    $0x8,%rsp              *)
  0x48; 0x89; 0xfb;                         (* mov    %rdi,%rbx              *)
  0x48; 0x89; 0xd5;                         (* mov    %rdx,%rbp              *)
  0xe8; 0x56; 0xf0; 0xff; 0xff;             (* call   0x0 <tcalc_x86_deref>  *)
  0x89; 0xc2;                               (* mov    %eax,%edx              *)
  0x48; 0x8d; 0x0c; 0x92;                   (* lea    (%rdx,%rdx,4),%rcx     *)
  0x48; 0xc1; 0xe1; 0x03;                   (* shl    $0x3,%rcx              *)
  0x48; 0x03; 0x0b;                         (* add    (%rbx),%rcx            *)
  0x0f; 0xb6; 0x11;                         (* movzbl (%rcx),%edx            *)
  0x4c; 0x8b; 0x41; 0x18;                   (* mov    0x18(%rcx),%r8         *)
  0x83; 0xfa; 0x00;                         (* cmp    $0x0,%edx              *)
  0x74; 0x2c;                               (* je     +0x56 (.Lhb_app)       *)
  0x83; 0xfa; 0x01;                         (* cmp    $0x1,%edx              *)
  0x74; 0x2e;                               (* je     +0x5d (.Lhb_code)      *)
  0x83; 0xfa; 0x02;                         (* cmp    $0x2,%edx              *)
  0x74; 0x30;                               (* je     +0x64 (.Lhb_name)      *)
  0x83; 0xfa; 0x06;                         (* cmp    $0x6,%edx              *)
  0x74; 0x32;                               (* je     +0x6b (.Lhb_str)       *)
  0x83; 0xfa; 0x07;                         (* cmp    $0x7,%edx              *)
  0x74; 0x34;                               (* je     +0x72 (.Lhb_bvar)      *)
  0x83; 0xfa; 0x08;                         (* cmp    $0x8,%edx              *)
  0x74; 0x36;                               (* je     +0x79 (.Lhb_lam)       *)
  0x48; 0x85; 0xed;                         (* test   %rbp,%rbp              *)
  0x74; 0x07;                               (* je     +0x4f                  *)
  0xc7; 0x45; 0x00; 0x01; 0x00; 0x00; 0x00; (* movl   $0x1,0x0(%rbp)         *)
  0x31; 0xc0;                               (* xor    %eax,%eax              *)
  0xe9; 0x8a; 0x00; 0x00; 0x00;             (* jmp    +0xe0 (.Lhb_ret)       *)
  0xb8; 0x0b; 0x00; 0x00; 0x00;             (* mov    $0xb,%eax              *)
  0xeb; 0x24;                               (* jmp    +0x81 (.Lhb_hash)      *)
  0xb8; 0x0d; 0x00; 0x00; 0x00;             (* mov    $0xd,%eax              *)
  0xeb; 0x1d;                               (* jmp    +0x81 (.Lhb_hash)      *)
  0xb8; 0x11; 0x00; 0x00; 0x00;             (* mov    $0x11,%eax             *)
  0xeb; 0x16;                               (* jmp    +0x81 (.Lhb_hash)      *)
  0xb8; 0x13; 0x00; 0x00; 0x00;             (* mov    $0x13,%eax             *)
  0xeb; 0x0f;                               (* jmp    +0x81 (.Lhb_hash)      *)
  0xb8; 0x17; 0x00; 0x00; 0x00;             (* mov    $0x17,%eax             *)
  0xeb; 0x08;                               (* jmp    +0x81 (.Lhb_hash)      *)
  0xb8; 0x1d; 0x00; 0x00; 0x00;             (* mov    $0x1d,%eax             *)
  0x45; 0x31; 0xc0;                         (* xor    %r8d,%r8d              *)
  0x49; 0x89; 0xc1;                         (* mov    %rax,%r9               *)
  0x49; 0xc1; 0xe1; 0x06;                   (* shl    $0x6,%r9               *)
  0x49; 0x89; 0xc2;                         (* mov    %rax,%r10              *)
  0x49; 0xc1; 0xea; 0x02;                   (* shr    $0x2,%r10              *)
  0x4d; 0x01; 0xd1;                         (* add    %r10,%r9               *)
  0x49; 0xba; 0x15; 0x7c; 0x4a; 0x7f; 0xb9; 0x79; 0x37; 0x9e;
                                            (* movabs $0x9e3779b97f4a7c15,%r10 *)
  0x4d; 0x01; 0xd1;                         (* add    %r10,%r9               *)
  0x4d; 0x01; 0xc1;                         (* add    %r8,%r9                *)
  0x4c; 0x31; 0xc8;                         (* xor    %r9,%rax               *)
  0x49; 0xba; 0xcd; 0x8c; 0x55; 0xed; 0xd7; 0xaf; 0x51; 0xff;
                                            (* movabs $0xff51afd7ed558ccd,%r10 *)
  0x49; 0x0f; 0xaf; 0xc2;                   (* imul   %r10,%rax              *)
  0x48; 0x83; 0xc8; 0x01;                   (* or     $0x1,%rax              *)
  0x48; 0x85; 0xed;                         (* test   %rbp,%rbp              *)
  0x74; 0x07;                               (* je     +0xc3                  *)
  0xc7; 0x45; 0x00; 0x00; 0x00; 0x00; 0x00; (* movl   $0x0,0x0(%rbp)         *)
  0x48; 0x8b; 0xbb; 0xc0; 0x00; 0x00; 0x00; (* mov    0xc0(%rbx),%rdi        *)
  0x48; 0x8b; 0xb3; 0xc8; 0x00; 0x00; 0x00; (* mov    0xc8(%rbx),%rsi        *)
  0x48; 0x8b; 0x93; 0xd0; 0x00; 0x00; 0x00; (* mov    0xd0(%rbx),%rdx        *)
  0x48; 0x89; 0xc1;                         (* mov    %rax,%rcx              *)
  0xe8; 0xd0; 0xfd; 0xff; 0xff;             (* call   0xe49 <u64map_find>    *)
  0x48; 0x83; 0xc4; 0x08;                   (* add    $0x8,%rsp              *)
  0x5d;                                     (* pop    %rbp                   *)
  0x5b;                                     (* pop    %rbx                   *)
  0xc3                                      (* ret                           *)
];;

let TCALC_X86_HEAD_BUCKET_EXEC = X86_MK_EXEC_RULE tcalc_x86_head_bucket_mc;;
let BYTES_LOADED_CORE_HEAD_BUCKET =
  prove_core_slice_loaded 0xf99 tcalc_x86_head_bucket_mc;;

(* Pure mathematical specification of Transform Calculus head-key hashing.
   Matches C11 mix(tag, v) | 1 across all 6 concrete term kinds. *)
let tcalc_head_key = new_definition
 `tcalc_head_key (tag:int64) (v:int64) : int64 =
    let m = word_add (word_add (word_add (word_shl tag 6) (word_ushr tag 2))
                               (word 0x9e3779b97f4a7c15)) v in
    word_or (word_mul (word_xor tag m) (word 0xff51afd7ed558ccd)) (word 1)`;;

let head_is_concrete = new_definition
 `head_is_concrete (k:byte) <=>
    k = word 0 \/ k = word 1 \/ k = word 2 \/
    k = word 6 \/ k = word 7 \/ k = word 8`;;

let head_tag_of_kind = new_definition
 `head_tag_of_kind (k:byte) : int64 =
    if k = word 0 then word 11
    else if k = word 1 then word 13
    else if k = word 2 then word 17
    else if k = word 6 then word 19
    else if k = word 7 then word 23
    else word 29`;;

let head_val_of_kind = new_definition
 `head_val_of_kind (k:byte) (v:int64) : int64 =
    if k = word 8 then word 0 else v`;;

let head_bucket_lookup_spec = new_definition
 `head_bucket_lookup_spec (cap:int64) (key:int64) (d:num)
                          (keys_fn:int64->int64) (vals_fn:int64->int32) : int64 =
    if cap = word 0 then word 0xffffffff
    else
      let mask = word_sub cap (word 1) in
      let j0 = word_and (tcalc_u64map_hash key) mask in
      let last = u64map_probe_at mask j0 d in
      if keys_fn last = key then word_zx (vals_fn last)
      else word 0xffffffff`;;

(* Join-point lemma at pc + 0x101a (.Lhb_hash):
   Computes head_key(tag, v), clears *is_var_out if non-NULL,
   calls proved Tier-0 tcalc_x86_u64map_find at pc + 0xe49, restores frame, returns. *)
let TCALC_X86_HEAD_BUCKET_HASH_AND_LOOKUP = prove
 (`!pc vm is_var_out tag v heads_key heads_val heads_cap dm keys_fn vals_fn
       rbx0 rbp0 stackpointer returnaddress.
     let key = tcalc_head_key tag v in
     (~(heads_cap = word 0)
      ==> let mask = word_sub heads_cap (word 1) in
          let j0 = word_and (tcalc_u64map_hash key) mask in
          (!i. i < dm
               ==> let slot = u64map_probe_at mask j0 i in
                   ~(keys_fn slot = key) /\ ~(keys_fn slot = word 0)) /\
          (let last = u64map_probe_at mask j0 dm in
           keys_fn last = key \/ keys_fn last = word 0)) /\
     nonoverlapping (word pc, 4793) (word_sub stackpointer (word 32), 32) /\
     nonoverlapping (word_add vm (word 192), 24) (word_sub stackpointer (word 32), 32) /\
     (~(is_var_out = word 0)
      ==> nonoverlapping (word pc, 4793) (is_var_out, 4) /\
          nonoverlapping (word_sub stackpointer (word 32), 40) (is_var_out, 4) /\
          nonoverlapping (word_add vm (word 192), 24) (is_var_out, 4) /\
          (~(heads_cap = word 0)
           ==> let mask = word_sub heads_cap (word 1) in
               let j0 = word_and (tcalc_u64map_hash key) mask in
               !i. i <= dm
                   ==> let slot = u64map_probe_at mask j0 i in
                       nonoverlapping (word_add heads_key (word (8 * val slot)), 8) (is_var_out, 4) /\
                       nonoverlapping (word_add heads_val (word (4 * val slot)), 4) (is_var_out, 4))) /\
     (~(heads_cap = word 0)
      ==> let mask = word_sub heads_cap (word 1) in
          let j0 = word_and (tcalc_u64map_hash key) mask in
          !i. i <= dm
              ==> let slot = u64map_probe_at mask j0 i in
                  nonoverlapping (word_add heads_key (word (8 * val slot)), 8)
                                 (word_sub stackpointer (word 32), 8) /\
                  nonoverlapping (word_add heads_val (word (4 * val slot)), 4)
                                 (word_sub stackpointer (word 32), 8))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RIP s = word (pc + 0x101a) /\
                read RSP s = word_sub stackpointer (word 24) /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read RBX s = vm /\
                read RBP s = is_var_out /\
                read RAX s = tag /\
                read R8 s = v /\
                read (memory :> bytes64 (word_add vm (word 192))) s = heads_key /\
                read (memory :> bytes64 (word_add vm (word 200))) s = heads_val /\
                read (memory :> bytes64 (word_add vm (word 208))) s = heads_cap /\
                (~(heads_cap = word 0)
                 ==> let mask = word_sub heads_cap (word 1) in
                     let j0 = word_and (tcalc_u64map_hash key) mask in
                     !i. i <= dm
                         ==> let slot = u64map_probe_at mask j0 i in
                             read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s =
                               keys_fn slot /\
                             read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s =
                               vals_fn slot))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\
                read RBP s = rbp0 /\
                read RAX s = head_bucket_lookup_spec heads_cap key dm keys_fn vals_fn /\
                (~(is_var_out = word 0)
                 ==> read (memory :> bytes32 is_var_out) s = word 0))
           (MAYCHANGE [RSP; RIP; RAX; RBX; RBP; RDI; RSI; RDX; RCX; R8; R9; R10] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 32), 8)] ,,
            MAYCHANGE [memory :> bytes (is_var_out, if is_var_out = word 0 then 0 else 4)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; head_bucket_lookup_spec] THEN
  ABBREV_TAC `key:int64 = tcalc_head_key tag v` THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Sequence 1: pc+0x101a -> pc+0xe49 (hash, optional *is_var_out = 0, load map fields, CALL u64map_find) *)
  ENSURES_SEQUENCE_TAC `pc + 0xe49`
   `\s. read RSP s = word_sub stackpointer (word 32) /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0x1079) /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read RDI s = heads_key /\
        read RSI s = heads_val /\
        read RDX s = heads_cap /\
        read RCX s = key /\
        (~(is_var_out = word 0)
         ==> read (memory :> bytes32 is_var_out) s = word 0) /\
        (~(heads_cap = word 0)
         ==> let mask = word_sub heads_cap (word 1) in
             let j0 = word_and (tcalc_u64map_hash key) mask in
             !i. i <= dm
                 ==> let slot = u64map_probe_at mask j0 i in
                     read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s =
                       keys_fn slot /\
                     read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s =
                       vals_fn slot)` THEN
  CONJ_TAC THENL [
    (* Execute hash + optional *is_var_out = 0 + map loads + CALL u64map_find *)
    ABBREV_TAC `pc_hb = pc + 0xf99` THEN
    ASM_CASES_TAC `is_var_out:int64 = word 0` THENL [
      (* Subcase is_var_out = NULL *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      (* Anchor map reads to s0 before CALL stack push *)
      SUBGOAL_THEN
        `~(heads_cap:int64 = word 0)
         ==> !i. i <= dm
                 ==> let slot = u64map_probe_at (word_sub heads_cap (word 1))
                                  (word_and (tcalc_u64map_hash key) (word_sub heads_cap (word 1))) i in
                     keys_fn slot = read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s0 /\
                     vals_fn slot = read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s0`
        (fun th -> SIMP_TAC[LET_DEF; LET_END_DEF; REWRITE_RULE[LET_DEF; LET_END_DEF] th]) THENL
      [DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       FIRST_ASSUM (MP_TAC o C MATCH_MP (ASSUME `~(heads_cap:int64 = word 0)`)) THEN
       REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (MP_TAC o SPEC `i:num`) THEN
       ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xf99 = pc_hb`] (MATCH_MP BYTES_LOADED_CORE_HEAD_BUCKET h))) THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_hb + 0x81)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_hb" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc_hb:int64, 231) (word_sub stackpointer (word 32), 8)` ASSUME_TAC THENL
      [EXPAND_TAC "pc_hb" THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
      (* 12 hash instructions + test %rbp,%rbp + je +0xc3 (14 steps) *)
      X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (1--14) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      (* 4 loads + call 0xe49 (5 steps: 15..19) *)
      X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (15--19) THEN
      NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_hb" THEN WORD_PC_TAC) THEN
      TRY PRESERVE_CORE_BYTES_TAC THENL [
        EXPAND_TAC "key" THEN REWRITE_TAC[tcalc_head_key; LET_DEF; LET_END_DEF] THEN CONV_TAC WORD_BLAST;
        DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add heads_key (word (8 * val (u64map_probe_at (word_sub heads_cap (word 1)) (word_and (tcalc_u64map_hash key) (word_sub heads_cap (word 1))) i))):int64, 8) (word_sub stackpointer (word 32), 8) /\
                      nonoverlapping (word_add heads_val (word (4 * val (u64map_probe_at (word_sub heads_cap (word 1)) (word_and (tcalc_u64map_hash key) (word_sub heads_cap (word 1))) i))):int64, 4) (word_sub stackpointer (word 32), 8)`
          STRIP_ASSUME_TAC THENL
        [FIRST_ASSUM (MP_TAC o C MATCH_MP (ASSUME `~(heads_cap:int64 = word 0)`)) THEN
         REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
         ALL_TAC] THEN
        CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
      ];
      (* Subcase is_var_out <> NULL *)
      FIRST_ASSUM (MP_TAC o C MATCH_MP (ASSUME `~(is_var_out:int64 = word 0)`)) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      (* Anchor map reads to s0 before the *is_var_out = 0 store *)
      SUBGOAL_THEN
        `~(heads_cap:int64 = word 0)
         ==> !i. i <= dm
                 ==> let slot = u64map_probe_at (word_sub heads_cap (word 1))
                                  (word_and (tcalc_u64map_hash key) (word_sub heads_cap (word 1))) i in
                     keys_fn slot = read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s0 /\
                     vals_fn slot = read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s0`
        (fun th -> SIMP_TAC[LET_DEF; LET_END_DEF; REWRITE_RULE[LET_DEF; LET_END_DEF] th]) THENL
      [DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       FIRST_ASSUM (MP_TAC o C MATCH_MP (ASSUME `~(heads_cap:int64 = word 0)`)) THEN
       REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (MP_TAC o SPEC `i:num`) THEN
       ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xf99 = pc_hb`] (MATCH_MP BYTES_LOADED_CORE_HEAD_BUCKET h))) THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_hb + 0x81)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_hb" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc_hb:int64, 231) (word_sub stackpointer (word 32), 8) /\
         nonoverlapping (word pc_hb:int64, 231) (is_var_out, 4)` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "pc_hb" THEN CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (1--14) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
      (* movl $0, (%rbp) + 4 loads + call 0xe49 (6 steps: 15..20) *)
      X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (15--20) THEN
      NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_hb" THEN WORD_PC_TAC) THEN
      TRY PRESERVE_CORE_BYTES_TAC THENL [
        EXPAND_TAC "key" THEN REWRITE_TAC[tcalc_head_key; LET_DEF; LET_END_DEF] THEN CONV_TAC WORD_BLAST;
        DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add heads_key (word (8 * val (u64map_probe_at (word_sub heads_cap (word 1)) (word_and (tcalc_u64map_hash key) (word_sub heads_cap (word 1))) i))):int64, 8) (word_sub stackpointer (word 32), 8) /\
                      nonoverlapping (word_add heads_val (word (4 * val (u64map_probe_at (word_sub heads_cap (word 1)) (word_and (tcalc_u64map_hash key) (word_sub heads_cap (word 1))) i))):int64, 4) (word_sub stackpointer (word 32), 8) /\
                      nonoverlapping (word_add heads_key (word (8 * val (u64map_probe_at (word_sub heads_cap (word 1)) (word_and (tcalc_u64map_hash key) (word_sub heads_cap (word 1))) i))):int64, 8) (is_var_out, 4) /\
                      nonoverlapping (word_add heads_val (word (4 * val (u64map_probe_at (word_sub heads_cap (word 1)) (word_and (tcalc_u64map_hash key) (word_sub heads_cap (word 1))) i))):int64, 4) (is_var_out, 4)`
          STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THEN
         FIRST_ASSUM (MP_TAC o C MATCH_MP (ASSUME `~(heads_cap:int64 = word 0)`)) THEN
         REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (MP_TAC o SPEC `i:num`) THEN ASM_SIMP_TAC[];
         ALL_TAC] THEN
        CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
      ]
    ];
    (* Sequence 2: CALL tcalc_x86_u64map_find (pc+0xe49 -> pc+0x1079), then epilogue (pc+0x1079 -> returnaddress) *)
    ENSURES_SEQUENCE_TAC `pc + 0x1079`
     `\s. read RSP s = word_sub stackpointer (word 24) /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read RAX s =
            (if heads_cap = word 0 then word 0xffffffff
             else let mask = word_sub heads_cap (word 1) in
                  let j0 = word_and (tcalc_u64map_hash key) mask in
                  let last = u64map_probe_at mask j0 dm in
                  if keys_fn last = key then word_zx (vals_fn last : int32) else word 0xffffffff) /\
          (~(is_var_out = word 0)
           ==> read (memory :> bytes32 is_var_out) s = word 0)` THEN
    CONJ_TAC THENL [
      (* Compositional CALL to proved Tier-0 TCALC_X86_U64MAP_FIND_CORRECT via ENSURES_SUBLEMMA_THM! *)
      MP_TAC (SPECL [`pc + 0xe49`; `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                     `key:int64`; `dm:num`; `keys_fn:int64->int64`; `vals_fn:int64->int32`;
                     `word_sub stackpointer (word 32):int64`; `word (pc + 0x1079):int64`]
                    TCALC_X86_U64MAP_FIND_CORRECT) THEN
      ASM_SIMP_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (MATCH_MP_TAC o MATCH_MP ENSURES_SUBLEMMA_CALL) THEN
      REPEAT CONJ_TAC THENL [
        (* P s ==> P' s: extract bytes_loaded for u64map_find from unified core_mc *)
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_SIMP_TAC[BYTES_LOADED_CORE_U64MAP_FIND; LET_DEF; LET_END_DEF];
        (* R' subsumed R: u64map_find modifies only scratch registers, flags, events *)
        SUBSUMED_MAYCHANGE_TAC;
        (* P s /\ Q' s' /\ R' s s' ==> Q s': preserve bytes_loaded, stack, *is_var_out across call *)
        X_GEN_TAC `s:x86state` THEN X_GEN_TAC `s':x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
        SUBGOAL_THEN `word_add (word_sub stackpointer (word 32)) (word 8):int64 =
                      word_sub stackpointer (word 24)` (fun th -> REWRITE_TAC[th]) THENL
        [CONV_TAC WORD_RULE; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL [
          (* bytes_loaded preserved since u64map_find does not write memory *)
          SUBGOAL_THEN `read memory s' = read memory s` ASSUME_TAC THENL
          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
          PRESERVE_BYTES_LOADED_MEM_EQ_TAC;
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
          DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
        ]
      ];
      (* Epilogue: add $8,%rsp; pop %rbp; pop %rbx; ret (4 steps at pc_hb + 0xe0) *)
      ABBREV_TAC `pc_hb = pc + 0xf99` THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xf99 = pc_hb`] (MATCH_MP BYTES_LOADED_CORE_HEAD_BUCKET h))) THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_hb + 0xe0)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_hb" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_HEAD_BUCKET_EXEC (1--4) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
    ]
  ]);;

(* Main Theorem: Full compositional correctness of tcalc_x86_head_bucket
   over the unified 4,793-byte build/tcalc_x86_core.o .text section! *)
let TCALC_X86_HEAD_BUCKET_CORRECT = prove
 (`!pc vm nodes bind_p env_p capbind capenv kind_fn val_fn bind_fn env_fn
       t d is_var_out heads_key heads_val heads_cap dm keys_fn vals_fn
       rbx0 rbp0 stackpointer returnaddress.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     let u = deref_at next t d in
     let k = kind_fn u in
     let key = tcalc_head_key (head_tag_of_kind k) (head_val_of_kind k (val_fn u)) in
     (!i. i < d ==> ~(next (deref_at next t i) = word 0)) /\
     next u = word 0 /\
     (head_is_concrete k /\ ~(heads_cap = word 0)
      ==> let mask = word_sub heads_cap (word 1) in
          let j0 = word_and (tcalc_u64map_hash key) mask in
          (!i. i < dm
               ==> let slot = u64map_probe_at mask j0 i in
                   ~(keys_fn slot = key) /\ ~(keys_fn slot = word 0)) /\
          (let last = u64map_probe_at mask j0 dm in
           keys_fn last = key \/ keys_fn last = word 0)) /\
     nonoverlapping (word pc, 4793) (word_sub stackpointer (word 32), 32) /\
     nonoverlapping (stackpointer, 8) (word_sub stackpointer (word 32), 32) /\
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
                                  (word_sub stackpointer (word 32), 32))) /\
     (~(is_var_out = word 0)
      ==> nonoverlapping (word pc, 4793) (is_var_out, 4) /\
          nonoverlapping (word_sub stackpointer (word 32), 40) (is_var_out, 4) /\
          nonoverlapping (vm, 232) (is_var_out, 4) /\
          (head_is_concrete k /\ ~(heads_cap = word 0)
           ==> let mask = word_sub heads_cap (word 1) in
               let j0 = word_and (tcalc_u64map_hash key) mask in
               !i. i <= dm
                   ==> let slot = u64map_probe_at mask j0 i in
                       nonoverlapping (word_add heads_key (word (8 * val slot)), 8) (is_var_out, 4) /\
                       nonoverlapping (word_add heads_val (word (4 * val slot)), 4) (is_var_out, 4))) /\
     (head_is_concrete k /\ ~(heads_cap = word 0)
      ==> let mask = word_sub heads_cap (word 1) in
          let j0 = word_and (tcalc_u64map_hash key) mask in
          !i. i <= dm
              ==> let slot = u64map_probe_at mask j0 i in
                  nonoverlapping (word_add heads_key (word (8 * val slot)), 8)
                                 (word_sub stackpointer (word 32), 32) /\
                  nonoverlapping (word_add heads_val (word (4 * val slot)), 4)
                                 (word_sub stackpointer (word 32), 32))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RIP s = word (pc + 0xf99) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RBX s = rbx0 /\
                read RBP s = rbp0 /\
                read RDI s = vm /\
                read ESI s = t /\
                read RDX s = is_var_out /\
                read (memory :> bytes64 vm) s = nodes /\
                deref_chain_mem vm nodes bind_p env_p capbind capenv
                                kind_fn val_fn bind_fn env_fn t d s /\
                read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s =
                  val_fn u /\
                read (memory :> bytes64 (word_add vm (word 192))) s = heads_key /\
                read (memory :> bytes64 (word_add vm (word 200))) s = heads_val /\
                read (memory :> bytes64 (word_add vm (word 208))) s = heads_cap /\
                (head_is_concrete k /\ ~(heads_cap = word 0)
                 ==> let mask = word_sub heads_cap (word 1) in
                     let j0 = word_and (tcalc_u64map_hash key) mask in
                     !i. i <= dm
                         ==> let slot = u64map_probe_at mask j0 i in
                             read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s =
                               keys_fn slot /\
                             read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s =
                               vals_fn slot))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RBX s = rbx0 /\
                read RBP s = rbp0 /\
                read RAX s =
                  (if head_is_concrete k
                   then head_bucket_lookup_spec heads_cap key dm keys_fn vals_fn
                   else word 0) /\
                (~(is_var_out = word 0)
                 ==> read (memory :> bytes32 is_var_out) s =
                       if head_is_concrete k then word 0 else word 1))
           (MAYCHANGE [RSP; RIP; RAX; RBX; RBP; RDI; RSI; RDX; RCX; R8; R9; R10] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 32), 32)] ,,
            MAYCHANGE [memory :> bytes (is_var_out, if is_var_out = word 0 then 0 else 4)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `u:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t d` THEN
  ABBREV_TAC `k:byte = kind_fn (u:int32)` THEN
  ABBREV_TAC `key:int64 = tcalc_head_key (head_tag_of_kind k) (head_val_of_kind k (val_fn (u:int32)))` THEN
  DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* Sequence 1: Prologue + CALL tcalc_x86_deref (pc+0xf99 -> pc+0x0) *)
  ENSURES_SEQUENCE_TAC `pc + 0x0`
   `\s. read RSP s = word_sub stackpointer (word 32) /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0xfaa) /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read RBX s = vm /\
        read RBP s = is_var_out /\
        read RDI s = vm /\
        read ESI s = t /\
        read (memory :> bytes64 vm) s = nodes /\
        deref_chain_mem vm nodes bind_p env_p capbind capenv
                        kind_fn val_fn bind_fn env_fn t d s /\
        read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s =
          val_fn u /\
        read (memory :> bytes64 (word_add vm (word 192))) s = heads_key /\
        read (memory :> bytes64 (word_add vm (word 200))) s = heads_val /\
        read (memory :> bytes64 (word_add vm (word 208))) s = heads_cap /\
        (head_is_concrete k /\ ~(heads_cap = word 0)
         ==> let mask = word_sub heads_cap (word 1) in
             let j0 = word_and (tcalc_u64map_hash key) mask in
             !i. i <= dm
                 ==> let slot = u64map_probe_at mask j0 i in
                     read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s =
                       keys_fn slot /\
                     read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s =
                       vals_fn slot)` THEN
  CONJ_TAC THENL [
    (* Execute prologue: push %rbx; push %rbp; sub $8,%rsp; mov %rdi,%rbx; mov %rdx,%rbp; call 0 *)
    (* Keep deref_chain_mem folded across X86_STEPS_TAC so stack pushes never erase its quantifiers! *)
    ABBREV_TAC `pc_hb = pc + 0xf99` THEN
    ENSURES_INIT_TAC "s0" THEN
    (* Anchor quantified heads map reads to s0 before stack pushes *)
    SUBGOAL_THEN
      `head_is_concrete k /\ ~(heads_cap = word 0)
       ==> !i. i <= dm
               ==> let slot = u64map_probe_at (word_sub heads_cap (word 1))
                                (word_and (tcalc_u64map_hash key) (word_sub heads_cap (word 1))) i in
                   keys_fn slot = read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s0 /\
                   vals_fn slot = read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s0`
      (fun th -> SIMP_TAC[LET_DEF; LET_END_DEF; REWRITE_RULE[LET_DEF; LET_END_DEF] th]) THENL [
      STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      FIRST_ASSUM (MP_TAC o C MATCH_MP (CONJ (ASSUME `head_is_concrete k`) (ASSUME `~(heads_cap:int64 = word 0)`)) o
        check (fun th -> can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes64")) (concl th))) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN (MP_TAC o SPEC `i:num`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC
    ] THEN
    FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xf99 = pc_hb`] (MATCH_MP BYTES_LOADED_CORE_HEAD_BUCKET h))) THEN
    SUBGOAL_THEN `read RIP s0 = word pc_hb`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_hb" THEN REFL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
      `nonoverlapping (word pc_hb:int64, 231) (word_sub stackpointer (word 32), 32) /\
       nonoverlapping (word_add vm (word 16):int64, 8) (word_sub stackpointer (word 32), 32) /\
       nonoverlapping (word_add vm (word 24):int64, 8) (word_sub stackpointer (word 32), 32) /\
       nonoverlapping (word_add vm (word 160):int64, 4) (word_sub stackpointer (word 32), 32) /\
       nonoverlapping (word_add vm (word 164):int64, 4) (word_sub stackpointer (word 32), 32) /\
       nonoverlapping (word_add vm (word 192):int64, 8) (word_sub stackpointer (word 32), 32) /\
       nonoverlapping (word_add vm (word 200):int64, 8) (word_sub stackpointer (word 32), 32) /\
       nonoverlapping (word_add vm (word 208):int64, 8) (word_sub stackpointer (word 32), 32) /\
       nonoverlapping (vm, 8) (word_sub stackpointer (word 32), 32) /\
       nonoverlapping (word_add (word_add nodes (word (40 * val (u:int32)))) (word 24):int64, 8)
                      (word_sub stackpointer (word 32), 32)` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "pc_hb" THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (1--6) THEN
    NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN
    FIRST_ASSUM (fun th ->
      if can (find_term ((=) `deref_chain_mem`)) (concl th)
      then STRIP_ASSUME_TAC (REWRITE_RULE[deref_chain_mem] th)
      else fail()) THEN
    REWRITE_TAC[deref_chain_mem] THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
    REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_hb" THEN WORD_PC_TAC) THEN
    TRY PRESERVE_CORE_BYTES_TAC THEN
    TRY (STACK_MAYCHANGE_TAC `32`) THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]) THENL [
      (* Deref chain preserved across stack pushes *)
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
        [NONOVERLAPPING_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add (word_add nodes (word (40 * val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i)))) (word 24):int64, 8)
                                     (word_sub stackpointer (word 32), 32)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
        DISCH_THEN (fun h ->
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN (fun h ->
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail()) THEN
          FIRST_ASSUM (fun th -> if can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes32")) (concl th) then ASSUME_TAC (MATCH_MP th h) else fail())) THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]
      ];
      (* Heads map preserved across stack pushes *)
      STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM (fun th ->
        if is_imp (concl th) && can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) &&
           can (find_term ((=) `u64map_probe_at`)) (concl th)
        then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
               (MP (SPEC `i:num` (REWRITE_RULE[LET_DEF; LET_END_DEF]
                     (MATCH_MP th (CONJ (ASSUME `head_is_concrete k`) (ASSUME `~(heads_cap:int64 = word 0)`)))))
                   (ASSUME `i <= dm`)))
        else fail()) THEN
      CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
    ];
    (* Sequence 2: CALL tcalc_x86_deref (pc+0x0 -> pc+0xfaa), then tag switch + hash/lookup *)
    ENSURES_SEQUENCE_TAC `pc + 0xfaa`
     `\s. read RSP s = word_sub stackpointer (word 24) /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read RBX s = vm /\
          read RBP s = is_var_out /\
          read RAX s = word_zx (u:int32) /\
          read (memory :> bytes64 vm) s = nodes /\
          read (memory :> bytes8 (word_add nodes (word (40 * val u)))) s = k /\
          read (memory :> bytes64 (word_add (word_add nodes (word (40 * val u))) (word 24))) s =
            val_fn u /\
          read (memory :> bytes64 (word_add vm (word 192))) s = heads_key /\
          read (memory :> bytes64 (word_add vm (word 200))) s = heads_val /\
          read (memory :> bytes64 (word_add vm (word 208))) s = heads_cap /\
          (head_is_concrete k /\ ~(heads_cap = word 0)
           ==> let mask = word_sub heads_cap (word 1) in
               let j0 = word_and (tcalc_u64map_hash key) mask in
               !i. i <= dm
                   ==> let slot = u64map_probe_at mask j0 i in
                       read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s =
                         keys_fn slot /\
                       read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s =
                         vals_fn slot)` THEN
    CONJ_TAC THENL [
      (* Compositional CALL to proved Tier-0 TCALC_X86_DEREF_CORRECT via ENSURES_SUBLEMMA_THM! *)
      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                     `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`; `t:int32`; `d:num`;
                     `word_sub stackpointer (word 32):int64`; `word (pc + 0xfaa):int64`]
                    TCALC_X86_DEREF_CORRECT) THEN
      ASM_SIMP_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      DISCH_THEN (MATCH_MP_TAC o MATCH_MP ENSURES_SUBLEMMA_CALL) THEN
      REPEAT CONJ_TAC THENL [
        (* P s ==> P' s *)
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        MP_TAC (SPECL [`s:x86state`; `pc:num`] BYTES_LOADED_CORE_DEREF) THEN
        ASM_REWRITE_TAC[ADD_CLAUSES];
        (* R' subsumed R *)
        SUBSUMED_MAYCHANGE_TAC;
        (* P s /\ Q' s' /\ R' s s' ==> Q s': deref does not modify memory, RBX, or RBP! *)
        X_GEN_TAC `s:x86state` THEN X_GEN_TAC `s':x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `read memory s' = read memory s /\ read RBX s' = read RBX s /\ read RBP s' = read RBP s`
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
        EXPAND_TAC "k" THEN EXPAND_TAC "u" THEN ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE]
      ];
      (* Sequence 3: Tag switch at pc+0xfaa -> either join at pc+0x101a (concrete) or return 0 (var/local/fresh) *)
      ASM_CASES_TAC `head_is_concrete k` THENL [
        (* Concrete head (APP/CODE/NAME/STRING/BVAR/LAM): route to pc+0x101a and call HASH_AND_LOOKUP! *)
        ENSURES_SEQUENCE_TAC `pc + 0x101a`
         `\s. read RSP s = word_sub stackpointer (word 24) /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read RBX s = vm /\
              read RBP s = is_var_out /\
              read RAX s = head_tag_of_kind k /\
              read R8 s = head_val_of_kind k (val_fn (u:int32)) /\
              read (memory :> bytes64 (word_add vm (word 192))) s = heads_key /\
              read (memory :> bytes64 (word_add vm (word 200))) s = heads_val /\
              read (memory :> bytes64 (word_add vm (word 208))) s = heads_cap /\
              (~(heads_cap = word 0)
               ==> let mask = word_sub heads_cap (word 1) in
                   let j0 = word_and (tcalc_u64map_hash key) mask in
                   !i. i <= dm
                       ==> let slot = u64map_probe_at mask j0 i in
                           read (memory :> bytes64 (word_add heads_key (word (8 * val slot)))) s =
                             keys_fn slot /\
                           read (memory :> bytes32 (word_add heads_val (word (4 * val slot)))) s =
                             vals_fn slot)` THEN
        CONJ_TAC THENL [
          (* Straight-line node load + 6-way tag switch to pc + 0x101a *)
          ABBREV_TAC `pc_hb = pc + 0xf99` THEN
          ABBREV_TAC `node:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xf99 = pc_hb`] (MATCH_MP BYTES_LOADED_CORE_HEAD_BUCKET h))) THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_hb + 0x11)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_hb" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (1--4) THEN
          SUBGOAL_THEN `read RCX s4 = node`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s4` then h else th)) THENL
          [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node" THEN REFL_TAC; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (5--6) THEN
          UNDISCH_TAC `head_is_concrete k` THEN
          REWRITE_TAC[head_is_concrete; head_tag_of_kind; head_val_of_kind] THEN
          STRIP_TAC THENL [
            (* k = 0 (TR_APP): tag 11 *)
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (7--8) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (9--10) THEN
            NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_hb" THEN WORD_PC_TAC) THEN
            TRY PRESERVE_CORE_BYTES_TAC THEN
            TRY (STACK_MAYCHANGE_TAC `32`) THEN
            TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                 FIRST_ASSUM (fun th ->
                   if is_imp (concl th) && can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes64")) (concl th) &&
                      can (find_term ((=) `u64map_probe_at`)) (concl th)
                   then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                          (MP (SPEC `i:num` (REWRITE_RULE[LET_DEF; LET_END_DEF]
                                (MATCH_MP th (CONJ (ASSUME `head_is_concrete k`) (ASSUME `~(heads_cap:int64 = word 0)`)))))
                              (ASSUME `i <= dm`)))
                   else fail()) THEN
                 ASM_REWRITE_TAC[]);
            (* k = 1 (TR_CODE): tag 13 *)
            SUBGOAL_THEN `~((word 1:byte) = word 0)` ASSUME_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (7--8) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (9--10) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `1 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (11--12) THEN
            NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_hb" THEN WORD_PC_TAC) THEN
            TRY PRESERVE_CORE_BYTES_TAC THEN
            TRY (STACK_MAYCHANGE_TAC `32`) THEN
            TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                 FIRST_ASSUM (fun th ->
                   if is_imp (concl th) && can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes64")) (concl th) &&
                      can (find_term ((=) `u64map_probe_at`)) (concl th)
                   then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                          (MP (SPEC `i:num` (REWRITE_RULE[LET_DEF; LET_END_DEF]
                                (MATCH_MP th (CONJ (ASSUME `head_is_concrete k`) (ASSUME `~(heads_cap:int64 = word 0)`)))))
                              (ASSUME `i <= dm`)))
                   else fail()) THEN
                 ASM_REWRITE_TAC[]);
            (* k = 2 (TR_NAME): tag 17 *)
            SUBGOAL_THEN `~((word 2:byte) = word 0) /\ ~((word 2:byte) = word 1)` STRIP_ASSUME_TAC THENL
            [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (7--8) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (9--10) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `1 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (11--12) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `2 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (13--14) THEN
            NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_hb" THEN WORD_PC_TAC) THEN
            TRY PRESERVE_CORE_BYTES_TAC THEN
            TRY (STACK_MAYCHANGE_TAC `32`) THEN
            TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                 FIRST_ASSUM (fun th ->
                   if is_imp (concl th) && can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes64")) (concl th) &&
                      can (find_term ((=) `u64map_probe_at`)) (concl th)
                   then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                          (MP (SPEC `i:num` (REWRITE_RULE[LET_DEF; LET_END_DEF]
                                (MATCH_MP th (CONJ (ASSUME `head_is_concrete k`) (ASSUME `~(heads_cap:int64 = word 0)`)))))
                              (ASSUME `i <= dm`)))
                   else fail()) THEN
                 ASM_REWRITE_TAC[]);
            (* k = 6 (TR_STRING): tag 19 *)
            SUBGOAL_THEN `~((word 6:byte) = word 0) /\ ~((word 6:byte) = word 1) /\ ~((word 6:byte) = word 2)` STRIP_ASSUME_TAC THENL
            [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (7--8) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (9--10) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `1 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (11--12) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `2 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (13--14) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `6 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (15--16) THEN
            NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_hb" THEN WORD_PC_TAC) THEN
            TRY PRESERVE_CORE_BYTES_TAC THEN
            TRY (STACK_MAYCHANGE_TAC `32`) THEN
            TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                 FIRST_ASSUM (fun th ->
                   if is_imp (concl th) && can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes64")) (concl th) &&
                      can (find_term ((=) `u64map_probe_at`)) (concl th)
                   then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                          (MP (SPEC `i:num` (REWRITE_RULE[LET_DEF; LET_END_DEF]
                                (MATCH_MP th (CONJ (ASSUME `head_is_concrete k`) (ASSUME `~(heads_cap:int64 = word 0)`)))))
                              (ASSUME `i <= dm`)))
                   else fail()) THEN
                 ASM_REWRITE_TAC[]);
            (* k = 7 (TR_BVAR): tag 23 *)
            SUBGOAL_THEN `~((word 7:byte) = word 0) /\ ~((word 7:byte) = word 1) /\ ~((word 7:byte) = word 2) /\ ~((word 7:byte) = word 6)` STRIP_ASSUME_TAC THENL
            [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (7--8) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (9--10) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `1 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (11--12) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `2 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (13--14) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `6 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (15--16) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `7 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (17--18) THEN
            NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_hb" THEN WORD_PC_TAC) THEN
            TRY PRESERVE_CORE_BYTES_TAC THEN
            TRY (STACK_MAYCHANGE_TAC `32`) THEN
            TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                 FIRST_ASSUM (fun th ->
                   if is_imp (concl th) && can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes64")) (concl th) &&
                      can (find_term ((=) `u64map_probe_at`)) (concl th)
                   then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                          (MP (SPEC `i:num` (REWRITE_RULE[LET_DEF; LET_END_DEF]
                                (MATCH_MP th (CONJ (ASSUME `head_is_concrete k`) (ASSUME `~(heads_cap:int64 = word 0)`)))))
                              (ASSUME `i <= dm`)))
                   else fail()) THEN
                 ASM_REWRITE_TAC[]);
            (* k = 8 (TR_LAM): tag 29, val = 0 *)
            SUBGOAL_THEN `~((word 8:byte) = word 0) /\ ~((word 8:byte) = word 1) /\ ~((word 8:byte) = word 2) /\ ~((word 8:byte) = word 6) /\ ~((word 8:byte) = word 7)` STRIP_ASSUME_TAC THENL
            [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (7--8) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (9--10) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `1 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (11--12) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `2 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (13--14) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `6 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (15--16) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `7 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (17--18) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `8 < 256`] THEN
            X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (19--20) THEN
            NORM_STACK_ASSUMS_TAC THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
            REPEAT CONJ_TAC THEN TRY (EXPAND_TAC "pc_hb" THEN WORD_PC_TAC) THEN
            TRY PRESERVE_CORE_BYTES_TAC THEN
            TRY (STACK_MAYCHANGE_TAC `32`) THEN
            TRY (DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                 FIRST_ASSUM (fun th ->
                   if is_imp (concl th) && can (find_term (fun c -> is_const c && fst (dest_const c) = "bytes64")) (concl th) &&
                      can (find_term ((=) `u64map_probe_at`)) (concl th)
                   then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                          (MP (SPEC `i:num` (REWRITE_RULE[LET_DEF; LET_END_DEF]
                                (MATCH_MP th (CONJ (ASSUME `head_is_concrete k`) (ASSUME `~(heads_cap:int64 = word 0)`)))))
                              (ASSUME `i <= dm`)))
                   else fail()) THEN
                 ASM_REWRITE_TAC[])
          ];
          (* Invoke join-point lemma TCALC_X86_HEAD_BUCKET_HASH_AND_LOOKUP! *)
          MP_TAC (SPECL [`pc:num`; `vm:int64`; `is_var_out:int64`;
                         `head_tag_of_kind k`; `head_val_of_kind k (val_fn (u:int32):int64)`;
                         `heads_key:int64`; `heads_val:int64`; `heads_cap:int64`;
                         `dm:num`; `keys_fn:int64->int64`; `vals_fn:int64->int32`;
                         `rbx0:int64`; `rbp0:int64`; `stackpointer:int64`; `returnaddress:int64`]
                        TCALC_X86_HEAD_BUCKET_HASH_AND_LOOKUP) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          ANTS_TAC THENL [
            REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (NONOVERLAPPING_TAC) THENL [
              DISCH_TAC THEN
              FIRST_ASSUM (MP_TAC o C MATCH_MP (ASSUME `~(is_var_out:int64 = word 0)`)) THEN
              REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
              REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (NONOVERLAPPING_TAC);
              DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
              FIRST_ASSUM (fun th ->
                if is_imp (concl th) && can (find_term (fun c -> is_const c && fst (dest_const c) = "nonoverlapping")) (concl th) &&
                   can (find_term ((=) `u64map_probe_at`)) (concl th)
                then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
                       (MP (SPEC `i:num` (REWRITE_RULE[LET_DEF; LET_END_DEF]
                             (MATCH_MP th (CONJ (ASSUME `head_is_concrete k`) (ASSUME `~(heads_cap:int64 = word 0)`)))))
                           (ASSUME `i <= dm`)))
                else fail()) THEN
              CONJ_TAC THEN NONOVERLAPPING_TAC
            ];
            REWRITE_TAC[CONJ_ASSOC] THEN DISCH_THEN WEAKEN_FRAME_TAC
          ]
        ];
        (* Non-concrete head (VAR/LOCAL/FRESH): set *is_var_out = 1, return 0 *)
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[head_is_concrete; DE_MORGAN_THM]) THEN
        STRIP_TAC THEN
        ABBREV_TAC `pc_hb = pc + 0xf99` THEN
        ABBREV_TAC `node:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
        ASM_REWRITE_TAC[] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (fun h -> ASSUME_TAC (REWRITE_RULE[ASSUME `pc + 0xf99 = pc_hb`] (MATCH_MP BYTES_LOADED_CORE_HEAD_BUCKET h))) THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_hb + 0x11)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_hb" THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (1--4) THEN
        SUBGOAL_THEN `read RCX s4 = node`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX] THEN EXPAND_TAC "node" THEN REFL_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (5--8) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
        X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (9--10) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `1 < 256`] THEN
        X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (11--12) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `2 < 256`] THEN
        X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (13--14) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `6 < 256`] THEN
        X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (15--16) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `7 < 256`] THEN
        X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (17--18) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `8 < 256`] THEN
        ASM_CASES_TAC `is_var_out:int64 = word 0` THENL [
          ASM_REWRITE_TAC[] THEN
          X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (19--20) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HEAD_BUCKET_EXEC (21--26) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
          FIRST_ASSUM (MP_TAC o C MATCH_MP (ASSUME `~(is_var_out:int64 = word 0)`)) THEN
          REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
          SUBGOAL_THEN `nonoverlapping (word pc_hb:int64, 231) (is_var_out, 4)` ASSUME_TAC THENL
          [EXPAND_TAC "pc_hb" THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          X86_STEPS_TAC TCALC_X86_HEAD_BUCKET_EXEC (19--20) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_HEAD_BUCKET_EXEC (21--27) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
        ]
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_HEAD_BUCKET_CORRECT (off=0xf99, 231B, compositional CALLs to deref + u64map_find) + core ELF link\n";;
