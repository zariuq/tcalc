(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_undo                     *)
(* Target: build/tcalc_x86_core.o, section .text slice [0x61 .. 0x61 + 80)   *)
(* Unwinds 8-byte value-trail entries (slot, old_val) from                   *)
(* trail[mark .. ntrail), restoring bind[]/env[] to their prior values       *)
(* (0 for fresh binds, previous link for reversible path compression), and   *)
(* clamps vm->sep_mark <= MIN mark ntrail.                                   *)
(* ========================================================================= *)

let tcalc_x86_undo_mc =
  assert_elf_slice "tcalc_x86_undo_mc" tcalc_x86_core_object 0x61
[
  0x48; 0x8b; 0x47; 0x70;                   (* 61 (+0x00): mov    0x70(%rdi),%rax       *)
  0x48; 0x8b; 0x57; 0x20;                   (* 65 (+0x04): mov    0x20(%rdi),%rdx       *)
  0x4c; 0x8b; 0x47; 0x10;                   (* 69 (+0x08): mov    0x10(%rdi),%r8        *)
  0x4c; 0x8b; 0x4f; 0x18;                   (* 6d (+0x0c): mov    0x18(%rdi),%r9        *)
  0x48; 0x39; 0xf0;                         (* 71 (+0x10): cmp    %rsi,%rax             *)
  0x76; 0x25;                               (* 74 (+0x13): jbe    9b (.Lundo_done)      *)
  0x48; 0xff; 0xc8;                         (* 76 (+0x15): dec    %rax                  *)
  0x8b; 0x0c; 0xc2;                         (* 79 (+0x18): mov    (%rdx,%rax,8),%ecx    *)
  0x44; 0x8b; 0x54; 0xc2; 0x04;             (* 7c (+0x1b): mov    0x4(%rdx,%rax,8),%r10d*)
  0xf7; 0xc1; 0x00; 0x00; 0x00; 0x80;       (* 81 (+0x20): test   $0x80000000,%ecx      *)
  0x75; 0x06;                               (* 87 (+0x26): jne    8f (.Lundo_local)     *)
  0x45; 0x89; 0x14; 0x88;                   (* 89 (+0x28): mov    %r10d,(%r8,%rcx,4)    *)
  0xeb; 0xe2;                               (* 8d (+0x2c): jmp    71 (.Lundo_loop)      *)
  0x81; 0xe1; 0xff; 0xff; 0xff; 0x7f;       (* 8f (+0x2e): and    $0x7fffffff,%ecx      *)
  0x45; 0x89; 0x14; 0x89;                   (* 95 (+0x34): mov    %r10d,(%r9,%rcx,4)    *)
  0xeb; 0xd6;                               (* 99 (+0x38): jmp    71 (.Lundo_loop)      *)
  0x48; 0x89; 0x47; 0x70;                   (* 9b (+0x3a): mov    %rax,0x70(%rdi)       *)
  0x8b; 0x8f; 0xdc; 0x00; 0x00; 0x00;       (* 9f (+0x3e): mov    0xdc(%rdi),%ecx       *)
  0x48; 0x39; 0xc8;                         (* a5 (+0x44): cmp    %rcx,%rax             *)
  0x73; 0x06;                               (* a8 (+0x47): jae    b0 (.Lundo_ret)       *)
  0x89; 0x87; 0xdc; 0x00; 0x00; 0x00;       (* aa (+0x49): mov    %eax,0xdc(%rdi)       *)
  0xc3                                      (* b0 (+0x4f): ret                          *)
];;

let TCALC_X86_UNDO_EXEC = X86_MK_EXEC_RULE tcalc_x86_undo_mc;;

(* Pure recursive mathematical specification of 8-byte value-trail unwinding
   on bind[] and env[], plus sep_mark clamping. *)
let undo_bind_rec = new_recursive_definition num_RECURSION
 `(undo_bind_rec (trail_slot:num->int32) (trail_old:num->int32) (mark:num) 0 (bind_fn:num->int32) v =
     bind_fn v) /\
  (undo_bind_rec trail_slot trail_old mark (SUC k) bind_fn v =
     let e = trail_slot (mark + k) in
     let bind_fn' =
       if ~bit 31 e then (\u. if u = val e then trail_old (mark + k) else bind_fn u)
       else bind_fn in
     undo_bind_rec trail_slot trail_old mark k bind_fn' v)`;;

let undo_env_rec = new_recursive_definition num_RECURSION
 `(undo_env_rec (trail_slot:num->int32) (trail_old:num->int32) (mark:num) 0 (env_fn:num->int32) v =
     env_fn v) /\
  (undo_env_rec trail_slot trail_old mark (SUC k) env_fn v =
     let e = trail_slot (mark + k) in
     let env_fn' =
       if bit 31 e then
         (\u. if u = val (word_and e (word 0x7fffffff)) then trail_old (mark + k) else env_fn u)
       else env_fn in
     undo_env_rec trail_slot trail_old mark k env_fn' v)`;;

let undo_bind_spec = new_definition
 `undo_bind_spec (trail_slot:num->int32) (trail_old:num->int32) mark ntrail (bind_fn:num->int32) v =
    undo_bind_rec trail_slot trail_old mark (ntrail - mark) bind_fn v`;;

let undo_env_spec = new_definition
 `undo_env_spec (trail_slot:num->int32) (trail_old:num->int32) mark ntrail (env_fn:num->int32) v =
    undo_env_rec trail_slot trail_old mark (ntrail - mark) env_fn v`;;

let undo_sep_mark = new_definition
 `undo_sep_mark (sep_mark:int32) (new_ntrail:num) : int32 =
    if val sep_mark <= new_ntrail then sep_mark else word new_ntrail`;;

let TESTL_BIT31 = prove
 (`!e:int32. (val (word_and e (word 0x80000000)) = 0) <=> ~bit 31 e`,
  GEN_TAC THEN MP_TAC (SPECL [`e:int32`; `31`] TESTL_BIT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let UNDO_BIND_EMPTY = prove
 (`!trail_slot trail_old mark ntrail bind_fn v.
     ntrail <= mark ==> undo_bind_spec trail_slot trail_old mark ntrail bind_fn v = bind_fn v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[undo_bind_spec] THEN
  SUBGOAL_THEN `ntrail - mark = 0` SUBST1_TAC THENL
  [ASM_ARITH_TAC; REWRITE_TAC[undo_bind_rec]]);;

let UNDO_ENV_EMPTY = prove
 (`!trail_slot trail_old mark ntrail env_fn v.
     ntrail <= mark ==> undo_env_spec trail_slot trail_old mark ntrail env_fn v = env_fn v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[undo_env_spec] THEN
  SUBGOAL_THEN `ntrail - mark = 0` SUBST1_TAC THENL
  [ASM_ARITH_TAC; REWRITE_TAC[undo_env_rec]]);;

let UNDO_BIND_SUC = prove
 (`!trail_slot trail_old mark k bind_fn v.
     undo_bind_spec trail_slot trail_old mark (mark + SUC k) bind_fn v =
     undo_bind_spec trail_slot trail_old mark (mark + k)
       (if ~bit 31 (trail_slot (mark + k))
        then (\u. if u = val (trail_slot (mark + k)) then trail_old (mark + k) else bind_fn u)
        else bind_fn) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[undo_bind_spec; ADD_SUB2; undo_bind_rec; LET_DEF; LET_END_DEF]);;

let UNDO_ENV_SUC = prove
 (`!trail_slot trail_old mark k env_fn v.
     undo_env_spec trail_slot trail_old mark (mark + SUC k) env_fn v =
     undo_env_spec trail_slot trail_old mark (mark + k)
       (if bit 31 (trail_slot (mark + k))
        then (\u. if u = val (word_and (trail_slot (mark + k)) (word 0x7fffffff))
                  then trail_old (mark + k) else env_fn u)
        else env_fn) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[undo_env_spec; ADD_SUB2; undo_env_rec; LET_DEF; LET_END_DEF]);;

let UNDO_BIND_REC_EXT = prove
 (`!k ts1 to1 ts2 to2 mark b1 b2 v.
     (!i. mark <= i /\ i < mark + k ==> ts1 i = ts2 i /\ to1 i = to2 i) /\
     b1 v = b2 v
     ==> undo_bind_rec ts1 to1 mark k b1 v = undo_bind_rec ts2 to2 mark k b2 v`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[undo_bind_rec; LET_DEF; LET_END_DEF] THENL
  [STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ts1 (mark + k) = (ts2:num->int32) (mark + k) /\
                to1 (mark + k) = (to2:num->int32) (mark + k)` STRIP_ASSUME_TAC THENL
  [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
  [X_GEN_TAC `i:num` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
   BOOL_CASES_TAC `bit 31 ((ts2:num->int32) (mark + k))` THEN
   REWRITE_TAC[COND_RATOR] THEN BETA_TAC THEN TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let UNDO_ENV_REC_EXT = prove
 (`!k ts1 to1 ts2 to2 mark e1 e2 v.
     (!i. mark <= i /\ i < mark + k ==> ts1 i = ts2 i /\ to1 i = to2 i) /\
     e1 v = e2 v
     ==> undo_env_rec ts1 to1 mark k e1 v = undo_env_rec ts2 to2 mark k e2 v`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[undo_env_rec; LET_DEF; LET_END_DEF] THENL
  [STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ts1 (mark + k) = (ts2:num->int32) (mark + k) /\
                to1 (mark + k) = (to2:num->int32) (mark + k)` STRIP_ASSUME_TAC THENL
  [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
  [X_GEN_TAC `i:num` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
   BOOL_CASES_TAC `bit 31 ((ts2:num->int32) (mark + k))` THEN
   REWRITE_TAC[COND_RATOR] THEN BETA_TAC THEN TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* Exact reversibility lemmas: recording (idx, bind_fn idx) or (idx|LOCAL_BIT, env_fn idx)
   on the value trail before mutating bind/env is cancelled identically by undo. *)
let UNDO_BIND_CANCEL_FRAME = prove
 (`!ts to mark k bind_fn (idx:num) new_v.
     idx < 2 EXP 31
     ==> let ts' = (\i. if i = mark + k then (word idx:int32) else ts i) in
         let to' = (\i. if i = mark + k then bind_fn idx else to i) in
         let b'  = (\u. if u = idx then new_v else bind_fn u) in
         !v. undo_bind_spec ts' to' mark (mark + SUC k) b' v =
             undo_bind_spec ts to mark (mark + k) bind_fn v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; UNDO_BIND_SUC] THEN
  X_GEN_TAC `v:num` THEN
  SUBGOAL_THEN `~bit 31 (word idx:int32) /\ val (word idx:int32) = idx` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [REWRITE_TAC[BIT_VAL; VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `idx MOD 2 EXP 32 = idx` SUBST1_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `idx DIV 2 EXP 31 = 0` SUBST1_TAC THENL
    [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]];
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
   ALL_TAC] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[undo_bind_spec; ADD_SUB2] THEN
  MATCH_MP_TAC UNDO_BIND_REC_EXT THEN CONJ_TAC THENL
  [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
   SUBGOAL_THEN `~(i = mark + k)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
   REWRITE_TAC[COND_RATOR] THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let UNDO_ENV_CANCEL_FRAME = prove
 (`!ts to mark k env_fn (idx:num) new_v.
     idx < 2 EXP 31
     ==> let ts' = (\i. if i = mark + k then (word idx:int32) else ts i) in
         let to' = (\i. if i = mark + k then new_v else to i) in
         !v. undo_env_spec ts' to' mark (mark + SUC k) env_fn v =
             undo_env_spec ts to mark (mark + k) env_fn v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; UNDO_ENV_SUC] THEN
  X_GEN_TAC `v:num` THEN
  SUBGOAL_THEN `~bit 31 (word idx:int32)` ASSUME_TAC THENL
  [REWRITE_TAC[BIT_VAL; VAL_WORD; DIMINDEX_32] THEN
   SUBGOAL_THEN `idx MOD 2 EXP 32 = idx` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `idx DIV 2 EXP 31 = 0` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]];
   ALL_TAC] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[undo_env_spec; ADD_SUB2] THEN
  MATCH_MP_TAC UNDO_ENV_REC_EXT THEN CONJ_TAC THENL
  [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
   SUBGOAL_THEN `~(i = mark + k)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
   REFL_TAC]);;

let UNDO_ENV_CANCEL_LOCAL = prove
 (`!ts to mark k env_fn (idx:num) new_v.
     idx < 2 EXP 31
     ==> let loc_w = word_or (word idx:int32) (word 0x80000000) in
         let ts' = (\i. if i = mark + k then loc_w else ts i) in
         let to' = (\i. if i = mark + k then env_fn idx else to i) in
         let e'  = (\u. if u = idx then new_v else env_fn u) in
         !v. undo_env_spec ts' to' mark (mark + SUC k) e' v =
             undo_env_spec ts to mark (mark + k) env_fn v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; UNDO_ENV_SUC] THEN
  X_GEN_TAC `v:num` THEN
  SUBGOAL_THEN `bit 31 (word_or (word idx:int32) (word 0x80000000)) /\
                val (word_and (word_or (word idx:int32) (word 0x80000000)) (word 0x7fffffff)) = idx`
    STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [BITBLAST_TAC;
    SUBGOAL_THEN `~bit 31 (word idx:int32)` ASSUME_TAC THENL
    [REWRITE_TAC[BIT_VAL; VAL_WORD; DIMINDEX_32] THEN
     SUBGOAL_THEN `idx MOD 2 EXP 32 = idx` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
     SUBGOAL_THEN `idx DIV 2 EXP 31 = 0` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]]; ALL_TAC] THEN
    SUBGOAL_THEN `word_and (word_or (word idx:int32) (word 0x80000000)) (word 0x7fffffff) = word idx`
      SUBST1_TAC THENL
    [UNDISCH_TAC `~bit 31 (word idx:int32)` THEN
     SPEC_TAC (`word idx:int32`, `w:int32`) THEN BITBLAST_TAC;
     REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]];
   ALL_TAC] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[undo_env_spec; ADD_SUB2] THEN
  MATCH_MP_TAC UNDO_ENV_REC_EXT THEN CONJ_TAC THENL
  [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
   SUBGOAL_THEN `~(i = mark + k)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
   REWRITE_TAC[COND_RATOR] THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let UNDO_BIND_CANCEL_LOCAL = prove
 (`!ts to mark k bind_fn (idx:num) new_v.
     idx < 2 EXP 31
     ==> let loc_w = word_or (word idx:int32) (word 0x80000000) in
         let ts' = (\i. if i = mark + k then loc_w else ts i) in
         let to' = (\i. if i = mark + k then new_v else to i) in
         !v. undo_bind_spec ts' to' mark (mark + SUC k) bind_fn v =
             undo_bind_spec ts to mark (mark + k) bind_fn v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; UNDO_BIND_SUC] THEN
  X_GEN_TAC `v:num` THEN
  SUBGOAL_THEN `bit 31 (word_or (word idx:int32) (word 0x80000000))` ASSUME_TAC THENL
  [BITBLAST_TAC; ALL_TAC] THEN
  BETA_TAC THEN ASM_REWRITE_TAC[undo_bind_spec; ADD_SUB2] THEN
  MATCH_MP_TAC UNDO_BIND_REC_EXT THEN CONJ_TAC THENL
  [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
   SUBGOAL_THEN `~(i = mark + k)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
   REFL_TAC]);;

let WORD_ZX_WORD_64_32 = prove
 (`!n. (word_zx (word n:int64):int32) = word n`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;

(* Core loop theorem for .Lundo_loop at pc + 0x10. *)
let TCALC_X86_UNDO_LOOP_CORRECT = prove
 (`!k pc vm trail_p bind_p env_p mark bind_cap env_cap
      trail_slot trail_old bind_fn env_fn sep_mark stackpointer returnaddress.
     mark + k < 2 EXP 64 /\
     8 * (mark + k) < 2 EXP 64 /\
     4 * bind_cap < 2 EXP 64 /\
     4 * env_cap < 2 EXP 64 /\
     (!i. mark <= i /\ i < mark + k
          ==> (~bit 31 (trail_slot i) ==> val (trail_slot i) < bind_cap) /\
              (bit 31 (trail_slot i) ==> val (word_and (trail_slot i) (word 0x7fffffff)) < env_cap)) /\
     nonoverlapping (word pc, 80) (word_add vm (word 112), 8) /\
     nonoverlapping (word pc, 80) (word_add vm (word 220), 4) /\
     nonoverlapping (word pc, 80) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word pc, 80) (env_p, 4 * env_cap) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 112), 8) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 220), 4) /\
     nonoverlapping (stackpointer, 8) (bind_p, 4 * bind_cap) /\
     nonoverlapping (stackpointer, 8) (env_p, 4 * env_cap) /\
     nonoverlapping (trail_p, 8 * (mark + k)) (word_add vm (word 112), 8) /\
     nonoverlapping (trail_p, 8 * (mark + k)) (word_add vm (word 220), 4) /\
     nonoverlapping (trail_p, 8 * (mark + k)) (bind_p, 4 * bind_cap) /\
     nonoverlapping (trail_p, 8 * (mark + k)) (env_p, 4 * env_cap) /\
     nonoverlapping (word_add vm (word 112), 8) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word_add vm (word 112), 8) (env_p, 4 * env_cap) /\
     nonoverlapping (word_add vm (word 220), 4) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word_add vm (word 220), 4) (env_p, 4 * env_cap) /\
     nonoverlapping (bind_p, 4 * bind_cap) (env_p, 4 * env_cap)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_undo_mc /\
                read RIP s = word (pc + 0x10) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\
                read RSI s = word mark /\
                read RAX s = word (mark + k) /\
                read RDX s = trail_p /\
                read R8 s = bind_p /\
                read R9 s = env_p /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                (!i. mark <= i /\ i < mark + k
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                (!v. v < bind_cap
                     ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s = bind_fn v) /\
                (!v. v < env_cap
                     ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s = env_fn v))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word mark /\
                read (memory :> bytes32 (word_add vm (word 220))) s = undo_sep_mark sep_mark mark /\
                (!v. v < bind_cap
                     ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s =
                           undo_bind_spec trail_slot trail_old mark (mark + k) bind_fn v) /\
                (!v. v < env_cap
                     ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s =
                           undo_env_spec trail_slot trail_old mark (mark + k) env_fn v))
           (MAYCHANGE [RSP; RIP; RAX; RCX; R10] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add vm (word 112))] ,,
            MAYCHANGE [memory :> bytes32 (word_add vm (word 220))] ,,
            MAYCHANGE [memory :> bytes (bind_p, 4 * bind_cap);
                       memory :> bytes (env_p, 4 * env_cap)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THENL [
    (* Base case k = 0: ntrail = mark -> jbe taken, write vm->ntrail = mark, clamp sep_mark, ret *)
    REWRITE_TAC[ADD_CLAUSES] THEN
    SIMP_TAC[UNDO_BIND_EMPTY; UNDO_ENV_EMPTY; LE_REFL] THEN
    SUBGOAL_THEN `val (word mark:int64) = mark` ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
      `(!v. v < bind_cap ==> (bind_fn:num->int32) v = read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s0) /\
       (!v. v < env_cap  ==> (env_fn:num->int32) v  = read (memory :> bytes32 (word_add env_p  (word (4 * v)))) s0)`
      (fun th -> SIMP_TAC[th]) THENL
    [CONJ_TAC THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
     ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_UNDO_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP; LE_REFL] THEN
    SUBGOAL_THEN `nonoverlapping (word_add vm (word 220):int64, 4)
                                 (word_add vm (word 112):int64, 8)` ASSUME_TAC THENL
    [NONOVERLAPPING_TAC; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_UNDO_EXEC (3--6) THEN
    ASM_CASES_TAC `val (sep_mark:int32) <= mark` THENL [
      (* sep_mark <= mark -> jae taken -> ret without writing sep_mark *)
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
      X86_STEPS_TAC TCALC_X86_UNDO_EXEC [7] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[undo_sep_mark] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 112):int64, 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC];
        X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 112):int64, 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC]
      ];
      (* sep_mark > mark -> write vm->sep_mark = word mark, ret *)
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
      X86_STEPS_TAC TCALC_X86_UNDO_EXEC (7--8) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[undo_sep_mark; WORD_ZX_WORD_64_32] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 112):int64, 8) /\
                      nonoverlapping (word_add bind_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 220):int64, 4)` STRIP_ASSUME_TAC THENL
        [CONJ_TAC THEN NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC];
        X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 112):int64, 8) /\
                      nonoverlapping (word_add env_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 220):int64, 4)` STRIP_ASSUME_TAC THENL
        [CONJ_TAC THEN NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC]
      ]
    ];
    (* Inductive step k = SUC k *)
    ABBREV_TAC `e:int32 = trail_slot (mark + k)` THEN
    ABBREV_TAC `ov:int32 = trail_old (mark + k)` THEN
    ABBREV_TAC `bind_fn':num->int32 =
      if ~bit 31 (e:int32) then (\u. if u = val (e:int32) then ov else bind_fn u) else bind_fn` THEN
    ABBREV_TAC `env_fn':num->int32 =
      if bit 31 (e:int32) then (\u. if u = val (word_and (e:int32) (word 0x7fffffff)) then ov else env_fn u) else env_fn` THEN
    ENSURES_SEQUENCE_TAC `pc + 0x10`
     `\s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = vm /\
          read RSI s = word mark /\
          read RAX s = word (mark + k) /\
          read RDX s = trail_p /\
          read R8 s = bind_p /\
          read R9 s = env_p /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          (!i. mark <= i /\ i < mark + k
               ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                   read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
          (!v. v < bind_cap
               ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s = bind_fn' v) /\
          (!v. v < env_cap
               ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s = env_fn' v)` THEN
    CONJ_TAC THENL [
      SUBGOAL_THEN `mark < 2 EXP 64 /\
                    val (word (mark + SUC k):int64) = mark + SUC k /\
                    val (word mark:int64) = mark /\
                    val (word (mark + k):int64) = mark + k` STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN
       TRY (ASM_ARITH_TAC) THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ENSURES_INIT_TAC "s0" THEN
      EXPAND_TAC "bind_fn'" THEN EXPAND_TAC "env_fn'" THEN
      REWRITE_TAC[COND_RATOR] THEN BETA_TAC THEN
      SUBGOAL_THEN
        `(!i. mark <= i /\ i < mark + k
              ==> (trail_slot:num->int32) i = read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s0 /\
                  (trail_old:num->int32) i  = read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s0) /\
         (!v. v < bind_cap
              ==> (bind_fn:num->int32) v = read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s0) /\
         (!v. v < env_cap
              ==> (env_fn:num->int32) v = read (memory :> bytes32 (word_add env_p (word (4 * v)))) s0)`
        (fun th -> SIMP_TAC[th]) THENL
      [REPEAT CONJ_TAC THENL [
         X_GEN_TAC `i:num` THEN STRIP_TAC THEN
         FIRST_ASSUM (MP_TAC o SPEC `i:num` o check (fun th ->
           is_forall (concl th) && can (find_term ((=) `trail_p:int64`)) (concl th))) THEN
         ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
         X_GEN_TAC `v:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
         X_GEN_TAC `v:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]
       ]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNDO_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; CMP64_WORD_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP;
                      ARITH_RULE `!m k. ~(m + SUC k <= m)`] THEN
      X86_STEPS_TAC TCALC_X86_UNDO_EXEC [3] THEN
      SUBGOAL_THEN `read RAX s3 = word (mark + k)`
        (fun h_new -> RULE_ASSUM_TAC (fun th ->
          if is_eq (concl th) && lhs (concl th) = `read RAX s3` then h_new else th)) THENL
      [ASM_REWRITE_TAC[ADD_CLAUSES] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
      SUBGOAL_THEN
        `read (memory :> bytes32 (word_add trail_p (word (8 * (mark + k))))) s3 = e /\
         read (memory :> bytes32 (word_add trail_p (word (8 * (mark + k) + 4)))) s3 = ov /\
         read (memory :> bytes32 (word_add trail_p (word_add (word (8 * (mark + k))) (word 4)))) s3 = ov`
        STRIP_ASSUME_TAC THENL
      [FIRST_ASSUM (MP_TAC o SPEC `mark + k` o check (fun th ->
         is_forall (concl th) && can (find_term ((=) `trail_p:int64`)) (concl th))) THEN
       ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
       ASM_SIMP_TAC[GSYM WORD_ADD]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_UNDO_EXEC (4--7) THEN
      ASM_CASES_TAC `bit 31 (e:int32)` THENL [
        (* Branch B: bit 31 e -> restore env[e & 0x7fffffff] = ov *)
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; TESTL_BIT31] THEN
        ABBREV_TAC `idx = val (word_and (e:int32) (word 0x7fffffff))` THEN
        SUBGOAL_THEN `idx < env_cap` ASSUME_TAC THENL
        [FIRST_ASSUM (MP_TAC o SPEC `mark + k` o check (fun th ->
           is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "bit")) (concl th))) THEN
         ANTS_TAC THENL [ARITH_TAC; EXPAND_TAC "idx" THEN ASM_SIMP_TAC[]]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_UNDO_EXEC [8] THEN
        SUBGOAL_THEN `read RCX s8 = (word idx:int64)`
          (fun h_new -> RULE_ASSUM_TAC (fun th ->
            if is_eq (concl th) && lhs (concl th) = `read RCX s8` then h_new else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_32; word_zx]; ALL_TAC] THEN
        SUBGOAL_THEN `val (word idx:int64) = idx` ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
         UNDISCH_TAC `idx < env_cap` THEN UNDISCH_TAC `4 * env_cap < 2 EXP 64` THEN ARITH_TAC;
         ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_UNDO_EXEC (9--10) THEN
        ENSURES_FINAL_STATE_TAC THEN
        EXPAND_TAC "bind_fn'" THEN EXPAND_TAC "env_fn'" THEN
        ASM_REWRITE_TAC[WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN BETA_TAC THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `i:num` THEN STRIP_TAC THEN CONJ_TAC THENL [
            SUBGOAL_THEN `nonoverlapping (word_add trail_p (word (8 * i)):int64, 4)
                                         (word_add env_p (word (4 * idx)):int64, 4)` ASSUME_TAC THENL
            [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC];
            SUBGOAL_THEN `nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4)
                                         (word_add env_p (word (4 * idx)):int64, 4)` ASSUME_TAC THENL
            [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC]
          ];
          X_GEN_TAC `v:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4)
                                       (word_add env_p (word (4 * idx)):int64, 4)` ASSUME_TAC THENL
          [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC];
          X_GEN_TAC `v:num` THEN DISCH_TAC THEN
          ASM_CASES_TAC `v:num = idx` THENL [
            ASM_REWRITE_TAC[WORD_ZX_32_64_32];
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4)
                                         (word_add env_p (word (4 * idx)):int64, 4)` ASSUME_TAC THENL
            [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC]
          ]
        ];
        (* Branch A: ~bit 31 e -> restore bind[val e] = ov *)
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; TESTL_BIT31] THEN
        ABBREV_TAC `idx = val (e:int32)` THEN
        SUBGOAL_THEN `idx < bind_cap` ASSUME_TAC THENL
        [FIRST_ASSUM (MP_TAC o SPEC `mark + k` o check (fun th ->
           is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "bit")) (concl th))) THEN
         ANTS_TAC THENL [ARITH_TAC; EXPAND_TAC "idx" THEN ASM_SIMP_TAC[]]; ALL_TAC] THEN
        SUBGOAL_THEN `read RCX s7 = (word idx:int64)`
          (fun h_new -> RULE_ASSUM_TAC (fun th ->
            if is_eq (concl th) && lhs (concl th) = `read RCX s7` then h_new else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_32; word_zx]; ALL_TAC] THEN
        SUBGOAL_THEN `val (word idx:int64) = idx` ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
         UNDISCH_TAC `idx < bind_cap` THEN UNDISCH_TAC `4 * bind_cap < 2 EXP 64` THEN ARITH_TAC;
         ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_UNDO_EXEC (8--9) THEN
        ENSURES_FINAL_STATE_TAC THEN
        EXPAND_TAC "bind_fn'" THEN EXPAND_TAC "env_fn'" THEN
        ASM_REWRITE_TAC[WORD_ZX_32_64_32; VAL_WORD_ZX_32_64] THEN BETA_TAC THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `i:num` THEN STRIP_TAC THEN CONJ_TAC THENL [
            SUBGOAL_THEN `nonoverlapping (word_add trail_p (word (8 * i)):int64, 4)
                                         (word_add bind_p (word (4 * idx)):int64, 4)` ASSUME_TAC THENL
            [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC];
            SUBGOAL_THEN `nonoverlapping (word_add trail_p (word (8 * i + 4)):int64, 4)
                                         (word_add bind_p (word (4 * idx)):int64, 4)` ASSUME_TAC THENL
            [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC]
          ];
          X_GEN_TAC `v:num` THEN DISCH_TAC THEN
          ASM_CASES_TAC `v:num = idx` THENL [
            ASM_REWRITE_TAC[WORD_ZX_32_64_32];
            ASM_REWRITE_TAC[] THEN
            SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4)
                                         (word_add bind_p (word (4 * idx)):int64, 4)` ASSUME_TAC THENL
            [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC]
          ];
          X_GEN_TAC `v:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4)
                                       (word_add bind_p (word (4 * idx)):int64, 4)` ASSUME_TAC THENL
          [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC]
        ]
      ];
      (* Induction hypothesis at k with updated bind_fn' / env_fn' *)
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `trail_p:int64`; `bind_p:int64`; `env_p:int64`;
         `mark:num`; `bind_cap:num`; `env_cap:num`;
         `trail_slot:num->int32`; `trail_old:num->int32`;
         `bind_fn':num->int32`; `env_fn':num->int32`; `sep_mark:int32`;
         `stackpointer:int64`; `returnaddress:int64`]) THEN
      REWRITE_TAC[SOME_FLAGS; CONJ_ASSOC] THEN
      ANTS_TAC THENL [
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
        TRY (ASM_ARITH_TAC) THEN TRY (NONOVERLAPPING_TAC) THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC `i:num` o check (fun th ->
          is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "bit")) (concl th))) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
        DISCH_THEN (fun th ->
          MATCH_MP_TAC (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_POSTCONDITION_THM)
                                 (REWRITE_RULE[CONJ_ASSOC] th))) THEN
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[UNDO_BIND_SUC; UNDO_ENV_SUC; LET_DEF; LET_END_DEF] THEN
        EXPAND_TAC "bind_fn'" THEN EXPAND_TAC "env_fn'" THEN
        EXPAND_TAC "e" THEN EXPAND_TAC "ov" THEN REFL_TAC
      ]
    ]
  ]);;

let TCALC_X86_UNDO_CORRECT = prove
 (`!pc vm trail_p bind_p env_p mark ntrail bind_cap env_cap
       trail_slot trail_old bind_fn env_fn sep_mark stackpointer returnaddress.
     mark < 2 EXP 64 /\ ntrail < 2 EXP 64 /\
     8 * ntrail < 2 EXP 64 /\ 4 * bind_cap < 2 EXP 64 /\ 4 * env_cap < 2 EXP 64 /\
     (!i. mark <= i /\ i < ntrail
          ==> (~bit 31 (trail_slot i) ==> val (trail_slot i) < bind_cap) /\
              (bit 31 (trail_slot i) ==> val (word_and (trail_slot i) (word 0x7fffffff)) < env_cap)) /\
     nonoverlapping (word pc, 80) (word_add vm (word 112), 8) /\
     nonoverlapping (word pc, 80) (word_add vm (word 220), 4) /\
     nonoverlapping (word pc, 80) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word pc, 80) (env_p, 4 * env_cap) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 112), 8) /\
     nonoverlapping (stackpointer, 8) (word_add vm (word 220), 4) /\
     nonoverlapping (stackpointer, 8) (bind_p, 4 * bind_cap) /\
     nonoverlapping (stackpointer, 8) (env_p, 4 * env_cap) /\
     nonoverlapping (trail_p, 8 * ntrail) (word_add vm (word 112), 8) /\
     nonoverlapping (trail_p, 8 * ntrail) (word_add vm (word 220), 4) /\
     nonoverlapping (trail_p, 8 * ntrail) (bind_p, 4 * bind_cap) /\
     nonoverlapping (trail_p, 8 * ntrail) (env_p, 4 * env_cap) /\
     nonoverlapping (word_add vm (word 112), 8) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word_add vm (word 112), 8) (env_p, 4 * env_cap) /\
     nonoverlapping (word_add vm (word 220), 4) (bind_p, 4 * bind_cap) /\
     nonoverlapping (word_add vm (word 220), 4) (env_p, 4 * env_cap) /\
     nonoverlapping (bind_p, 4 * bind_cap) (env_p, 4 * env_cap)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_undo_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\
                read RSI s = word mark /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail_p /\
                read (memory :> bytes64 (word_add vm (word 16))) s = bind_p /\
                read (memory :> bytes64 (word_add vm (word 24))) s = env_p /\
                (!i. mark <= i /\ i < ntrail
                     ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                         read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
                (!v. v < bind_cap
                     ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s = bind_fn v) /\
                (!v. v < env_cap
                     ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s = env_fn v))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word (MIN mark ntrail) /\
                read (memory :> bytes32 (word_add vm (word 220))) s = undo_sep_mark sep_mark (MIN mark ntrail) /\
                (!v. v < bind_cap
                     ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s =
                           undo_bind_spec trail_slot trail_old mark ntrail bind_fn v) /\
                (!v. v < env_cap
                     ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s =
                           undo_env_spec trail_slot trail_old mark ntrail env_fn v))
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; R8; R9; R10] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add vm (word 112))] ,,
            MAYCHANGE [memory :> bytes32 (word_add vm (word 220))] ,,
            MAYCHANGE [memory :> bytes (bind_p, 4 * bind_cap);
                       memory :> bytes (env_p, 4 * env_cap)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ntrail:num <= mark` THENL [
    (* Case ntrail <= mark: 0 loop iterations, writes back ntrail = MIN mark ntrail and clamps sep_mark *)
    SUBGOAL_THEN `MIN mark ntrail = ntrail` (fun th -> REWRITE_TAC[th]) THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[UNDO_BIND_EMPTY; UNDO_ENV_EMPTY] THEN
    SUBGOAL_THEN `val (word ntrail:int64) = ntrail /\ val (word mark:int64) = mark`
      STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
     ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN
      `(!v. v < bind_cap ==> (bind_fn:num->int32) v = read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s0) /\
       (!v. v < env_cap  ==> (env_fn:num->int32) v  = read (memory :> bytes32 (word_add env_p  (word (4 * v)))) s0)`
      (fun th -> SIMP_TAC[th]) THENL
    [CONJ_TAC THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
     ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_UNDO_EXEC (1--6) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; CMP64_WORD_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP] THEN
    SUBGOAL_THEN `nonoverlapping (word_add vm (word 220):int64, 4)
                                 (word_add vm (word 112):int64, 8)` ASSUME_TAC THENL
    [NONOVERLAPPING_TAC; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_UNDO_EXEC (7--10) THEN
    ASM_CASES_TAC `val (sep_mark:int32) <= ntrail` THENL [
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
      X86_STEPS_TAC TCALC_X86_UNDO_EXEC [11] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[undo_sep_mark] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 112):int64, 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC];
        X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 112):int64, 8)` ASSUME_TAC THENL
        [NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC]
      ];
      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_ZX_32_64] THEN
      X86_STEPS_TAC TCALC_X86_UNDO_EXEC (11--12) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[undo_sep_mark; WORD_ZX_WORD_64_32] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 112):int64, 8) /\
                      nonoverlapping (word_add bind_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 220):int64, 4)` STRIP_ASSUME_TAC THENL
        [CONJ_TAC THEN NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC];
        X_GEN_TAC `v:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 112):int64, 8) /\
                      nonoverlapping (word_add env_p (word (4 * v)):int64, 4)
                                     (word_add vm (word 220):int64, 4)` STRIP_ASSUME_TAC THENL
        [CONJ_TAC THEN NONOVERLAPPING_TAC; PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC]
      ]
    ];
    (* Case mark < ntrail: let k = ntrail - mark and invoke loop theorem *)
    SUBGOAL_THEN `MIN mark ntrail = mark` (fun th -> REWRITE_TAC[th]) THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `k = ntrail - mark` THEN
    SUBGOAL_THEN `mark + k = ntrail` (fun th -> SUBST_ALL_TAC (SYM th)) THENL
    [ASM_ARITH_TAC; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x10`
     `\s. read RSP s = stackpointer /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RDI s = vm /\
          read RSI s = word mark /\
          read RAX s = word (mark + k) /\
          read RDX s = trail_p /\
          read R8 s = bind_p /\
          read R9 s = env_p /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          (!i. mark <= i /\ i < mark + k
               ==> read (memory :> bytes32 (word_add trail_p (word (8 * i)))) s = trail_slot i /\
                   read (memory :> bytes32 (word_add trail_p (word (8 * i + 4)))) s = trail_old i) /\
          (!v. v < bind_cap
               ==> read (memory :> bytes32 (word_add bind_p (word (4 * v)))) s = bind_fn v) /\
          (!v. v < env_cap
               ==> read (memory :> bytes32 (word_add env_p (word (4 * v)))) s = env_fn v)` THEN
    CONJ_TAC THENL [
      X86_SIM_TAC TCALC_X86_UNDO_EXEC (1--4);
      MP_TAC (SPECL [`k:num`; `pc:num`; `vm:int64`; `trail_p:int64`; `bind_p:int64`; `env_p:int64`;
                     `mark:num`; `bind_cap:num`; `env_cap:num`;
                     `trail_slot:num->int32`; `trail_old:num->int32`;
                     `bind_fn:num->int32`; `env_fn:num->int32`; `sep_mark:int32`;
                     `stackpointer:int64`; `returnaddress:int64`]
                    TCALC_X86_UNDO_LOOP_CORRECT) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; CONJ_ASSOC] THEN
      DISCH_THEN WEAKEN_FRAME_TAC
    ]
  ]);;

let BYTES_LOADED_CORE_UNDO =
  prove_core_slice_loaded 0x61 tcalc_x86_undo_mc;;

Printf.printf "[PROVED] TCALC_X86_UNDO_CORRECT (off=0x61, 80B, 8B value-trail + sep_mark clamp) + core ELF link\n";;
