(* ========================================================================= *)
(* HOL Light machine-code verification of .Lderef_compress &                 *)
(* tcalc_x86_acyclic (Huet 1976 reversible path compression + single         *)
(* end-of-unification 3-color DFS acyclicity check).                         *)
(* Targets in build/tcalc_x86_core.o:                                        *)
(*   - .Lderef_compress:  [0x135 .. 0x135 + 224)                             *)
(*   - tcalc_x86_acyclic: [0x215 .. 0x215 + 549)                             *)
(* ========================================================================= *)

(* ---- Shared 8-byte value-trail memory & reversibility predicates -------- *)

let trail_mem = new_definition
 `trail_mem (trail:int64) (ntrail:num)
            (trail_slot:num->int32) (trail_old:num->int32) (s:x86state) <=>
    !i. i < ntrail
        ==> read (memory :> bytes32 (word_add trail (word (8 * i)))) s = trail_slot i /\
            read (memory :> bytes32 (word_add trail (word (8 * i + 4)))) s = trail_old i`;;

let TRAIL_MEM_EQ_MEM = prove
 (`!trail ntrail ts to s s'.
     read memory s' = read memory s /\ trail_mem trail ntrail ts to s
     ==> trail_mem trail ntrail ts to s'`,
  REWRITE_TAC[trail_mem; READ_COMPONENT_COMPOSE] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let TRAIL_MEM_PRESERVED = prove
 (`!trail ntrail ts to s s'.
     trail_mem trail ntrail ts to s /\
     (!i. i < ntrail
          ==> read (memory :> bytes32 (word_add trail (word (8 * i)))) s' =
                read (memory :> bytes32 (word_add trail (word (8 * i)))) s /\
              read (memory :> bytes32 (word_add trail (word (8 * i + 4)))) s' =
                read (memory :> bytes32 (word_add trail (word (8 * i + 4)))) s)
     ==> trail_mem trail ntrail ts to s'`,
  REWRITE_TAC[trail_mem] THEN MESON_TAC[]);;

let TRAIL_MEM_APPEND = prove
 (`!trail ntrail ts to slot_v old_v s s'.
     trail_mem trail ntrail ts to s /\
     read (memory :> bytes32 (word_add trail (word (8 * ntrail)))) s' = slot_v /\
     read (memory :> bytes32 (word_add trail (word (8 * ntrail + 4)))) s' = old_v /\
     (!i. i < ntrail
          ==> read (memory :> bytes32 (word_add trail (word (8 * i)))) s' =
                read (memory :> bytes32 (word_add trail (word (8 * i)))) s /\
              read (memory :> bytes32 (word_add trail (word (8 * i + 4)))) s' =
                read (memory :> bytes32 (word_add trail (word (8 * i + 4)))) s)
     ==> trail_mem trail (SUC ntrail)
           (\i. if i = ntrail then slot_v else ts i)
           (\i. if i = ntrail then old_v else to i) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[trail_mem] THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `i:num = ntrail` THENL
  [ASM_REWRITE_TAC[];
   SUBGOAL_THEN `i < ntrail` ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]);;

let trail_restores = new_definition
 `trail_restores (capbind:int32) (capenv:int32) (mark:num) (ntrail:num)
                 (trail_slot:num->int32) (trail_old:num->int32)
                 (bind0:int64->int32) (env0:int64->int32)
                 (bind_fn:int64->int32) (env_fn:int64->int32) <=>
    mark <= ntrail /\
    (!i. mark <= i /\ i < ntrail
         ==> (~bit 31 (trail_slot i) ==> val (trail_slot i) < val capbind) /\
             (bit 31 (trail_slot i) ==> val (word_and (trail_slot i) (word 0x7fffffff)) < val capenv)) /\
    (!k:int64. val k < val capbind
         ==> undo_bind_spec trail_slot trail_old mark ntrail (\v. bind_fn (word v)) (val k) = bind0 k) /\
    (!k:int64. val k < val capenv
         ==> undo_env_spec trail_slot trail_old mark ntrail (\v. env_fn (word v)) (val k) = env0 k)`;;

let TRAIL_RESTORES_REFL = prove
 (`!capbind capenv mark ts to bind0 env0.
     trail_restores capbind capenv mark mark ts to bind0 env0 bind0 env0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[trail_restores; LE_REFL] THEN
  REPEAT CONJ_TAC THENL
  [REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
   X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
   SIMP_TAC[UNDO_BIND_EMPTY; LE_REFL] THEN BETA_TAC THEN REWRITE_TAC[WORD_VAL];
   X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
   SIMP_TAC[UNDO_ENV_EMPTY; LE_REFL] THEN BETA_TAC THEN REWRITE_TAC[WORD_VAL]]);;

let WORD_ZX_LT_2_31_BIT31 = prove
 (`!s:int64. val s < 2 EXP 31 ==> ~bit 31 (word_zx s:int32) /\ val (word_zx s:int32) = val s`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [
    REWRITE_TAC[BIT_VAL; VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
    SUBGOAL_THEN `val (s:int64) MOD 2 EXP 32 = val s` SUBST1_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val (s:int64) DIV 2 EXP 31 = 0` SUBST1_TAC THENL
    [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC; REWRITE_TAC[ODD]];
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC
  ]);;

let WORD_OR_BIT31_PROPS = prove
 (`!s:int64. val s < 2 EXP 31
     ==> bit 31 (word_or (word_zx s:int32) (word 0x80000000)) /\
         val (word_and (word_or (word_zx s:int32) (word 0x80000000)) (word 0x7fffffff)) = val s`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (SPEC `s:int64` WORD_ZX_LT_2_31_BIT31) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [
    BITBLAST_TAC;
    SUBGOAL_THEN `word_and (word_or (word_zx (s:int64):int32) (word 0x80000000)) (word 0x7fffffff) = word_zx s`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `~bit 31 (word_zx (s:int64):int32)` THEN
    SPEC_TAC (`word_zx (s:int64):int32`, `w:int32`) THEN BITBLAST_TAC
  ]);;

let WORD_ZX_EQ_WORD_VAL = prove
 (`!s:int64. (word_zx s:int32) = word (val s)`,
  GEN_TAC THEN REWRITE_TAC[word_zx]);;

(* Pushing a frame-var update (idx, bind_fn idx) onto the value trail preserves trail_restores. *)
let TRAIL_RESTORES_STEP_FRAME = prove
 (`!capbind capenv mark ntrail ts to bind0 env0 bind_fn env_fn (idx:int64) (new_v:int32).
     val capbind < 2 EXP 31 /\ val idx < val capbind /\
     trail_restores capbind capenv mark ntrail ts to bind0 env0 bind_fn env_fn
     ==> trail_restores capbind capenv mark (SUC ntrail)
           (\i. if i = ntrail then word_zx idx else ts i)
           (\i. if i = ntrail then bind_fn idx else to i)
           bind0 env0
           (\k. if k = idx then new_v else bind_fn k) env_fn`,
  REPEAT GEN_TAC THEN REWRITE_TAC[trail_restores] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val (idx:int64) < 2 EXP 31` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC (SPEC `idx:int64` WORD_ZX_LT_2_31_BIT31) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `d = ntrail - mark` THEN
  SUBGOAL_THEN `mark + d = ntrail /\ SUC ntrail = mark + SUC d` STRIP_ASSUME_TAC THENL
  [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [
    ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_CASES_TAC `i:num = ntrail` THENL
    [ASM_REWRITE_TAC[];
     FIRST_ASSUM (MP_TAC o SPEC `i:num` o check (fun th ->
       is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "bit")) (concl th))) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]];
    X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
      `undo_bind_spec (\i. if i = mark + d then word (val (idx:int64)) else ts i)
                      (\i. if i = mark + d then bind_fn idx else to i)
                      mark (mark + SUC d)
                      (\u. if u = val idx then new_v else bind_fn (word u)) (val (k:int64))` THEN
    CONJ_TAC THENL [
      REWRITE_TAC[undo_bind_spec; ADD_SUB2] THEN MATCH_MP_TAC UNDO_BIND_REC_EXT THEN
      CONJ_TAC THENL
      [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
       ASM_REWRITE_TAC[GSYM WORD_ZX_EQ_WORD_VAL];
       CONV_TAC (DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[WORD_VAL; GSYM VAL_EQ]];
      MP_TAC (SPECL [`ts:num->int32`; `to:num->int32`; `mark:num`; `d:num`;
                     `\v. (bind_fn:int64->int32) (word v)`; `val (idx:int64)`; `new_v:int32`]
                    UNDO_BIND_CANCEL_FRAME) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[WORD_VAL] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[]
    ];
    X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC (SPECL [`ts:num->int32`; `to:num->int32`; `mark:num`; `d:num`;
                   `\v. (env_fn:int64->int32) (word v)`; `val (idx:int64)`; `(bind_fn:int64->int32) idx`]
                  UNDO_ENV_CANCEL_FRAME) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM WORD_ZX_EQ_WORD_VAL] THEN
    DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[]
  ]);;

(* Pushing a local-var update (idx|LOCAL_BIT, env_fn idx) onto the value trail preserves trail_restores. *)
let TRAIL_RESTORES_STEP_LOCAL = prove
 (`!capbind capenv mark ntrail ts to bind0 env0 bind_fn env_fn (idx:int64) (new_v:int32).
     val capenv < 2 EXP 31 /\ val idx < val capenv /\
     trail_restores capbind capenv mark ntrail ts to bind0 env0 bind_fn env_fn
     ==> trail_restores capbind capenv mark (SUC ntrail)
           (\i. if i = ntrail then word_or (word_zx idx) (word 0x80000000) else ts i)
           (\i. if i = ntrail then env_fn idx else to i)
           bind0 env0
           bind_fn (\k. if k = idx then new_v else env_fn k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[trail_restores] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val (idx:int64) < 2 EXP 31` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC (SPEC `idx:int64` WORD_OR_BIT31_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `d = ntrail - mark` THEN
  SUBGOAL_THEN `mark + d = ntrail /\ SUC ntrail = mark + SUC d` STRIP_ASSUME_TAC THENL
  [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [
    ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    ASM_CASES_TAC `i:num = ntrail` THENL
    [ASM_REWRITE_TAC[];
     FIRST_ASSUM (MP_TAC o SPEC `i:num` o check (fun th ->
       is_forall (concl th) && can (find_term (fun t -> is_const t && fst (dest_const t) = "bit")) (concl th))) THEN
     ANTS_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]];
    X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC (SPECL [`ts:num->int32`; `to:num->int32`; `mark:num`; `d:num`;
                   `\v. (bind_fn:int64->int32) (word v)`; `val (idx:int64)`; `(env_fn:int64->int32) idx`]
                  UNDO_BIND_CANCEL_LOCAL) THEN
    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM WORD_ZX_EQ_WORD_VAL] THEN
    DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
      `undo_env_spec (\i. if i = mark + d then word_or (word (val (idx:int64))) (word 0x80000000) else ts i)
                     (\i. if i = mark + d then env_fn idx else to i)
                     mark (mark + SUC d)
                     (\u. if u = val idx then new_v else env_fn (word u)) (val (k:int64))` THEN
    CONJ_TAC THENL [
      REWRITE_TAC[undo_env_spec; ADD_SUB2] THEN MATCH_MP_TAC UNDO_ENV_REC_EXT THEN
      CONJ_TAC THENL
      [X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
       ASM_REWRITE_TAC[GSYM WORD_ZX_EQ_WORD_VAL];
       CONV_TAC (DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[WORD_VAL; GSYM VAL_EQ]];
      MP_TAC (SPECL [`ts:num->int32`; `to:num->int32`; `mark:num`; `d:num`;
                     `\v. (env_fn:int64->int32) (word v)`; `val (idx:int64)`; `new_v:int32`]
                    UNDO_ENV_CANCEL_LOCAL) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[WORD_VAL] THEN
      DISCH_THEN (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[]
    ]
  ]);;

(* ---- Pure deref-chain acyclicity & path-compression theory -------------- *)

let DEREF_AT_SUC = prove
 (`!n next (t:int32). deref_at next t (SUC n) = next (deref_at next t n)`,
  INDUCT_TAC THEN REWRITE_TAC[deref_at] THEN
  REPEAT GEN_TAC THEN FIRST_X_ASSUM (fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[deref_at]);;

let DEREF_AT_ADD = prove
 (`!m n next (t:int32). deref_at next t (m + n) = deref_at next (deref_at next t m) n`,
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; deref_at] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[]);;

(* Any finite deref chain cannot revisit a step with the same `next` output. *)
let DEREF_CHAIN_NO_SAME_NEXT = prove
 (`!next (t:int32) d j.
     (!i. i < d ==> ~(next (deref_at next t i) = word 0)) /\
     next (deref_at next t d) = word 0 /\
     0 < j /\ j <= d
     ==> ~(next (deref_at next t j) = next t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m. deref_at (next:int32->int32) (t:int32) (j + SUC m) = deref_at next t (1 + m)` ASSUME_TAC THENL [
    INDUCT_TAC THENL [
      REWRITE_TAC[ADD_CLAUSES; ONE] THEN ONCE_REWRITE_TAC[DEREF_AT_SUC] THEN
      REWRITE_TAC[deref_at] THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[ADD_SUC] THEN ONCE_REWRITE_TAC[DEREF_AT_SUC] THEN ASM_REWRITE_TAC[]
    ];
    ALL_TAC
  ] THEN
  SUBGOAL_THEN `!n. ~(next (deref_at (next:int32->int32) (t:int32) n) = word 0)` MP_TAC THENL [
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `n < j` THENL [
      FIRST_ASSUM (MP_TAC o SPEC `n:num` o check (fun th ->
        is_forall (concl th) && can (find_term ((=) `d:num`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
      ASM_CASES_TAC `n:num = j` THENL [
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
          is_forall (concl th) && can (find_term ((=) `d:num`)) (concl th))) THEN
        REWRITE_TAC[deref_at] THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
        ABBREV_TAC `k = n - j - 1` THEN
        SUBGOAL_THEN `n = j + SUC k /\ 1 + k < n` STRIP_ASSUME_TAC THENL
        [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM (MATCH_MP_TAC o check (fun th ->
          is_forall (concl th) && can (find_term ((=) `n:num`)) (concl th))) THEN
        ASM_REWRITE_TAC[]
      ]
    ];
    DISCH_THEN (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[]
  ]);;

let DEREF_CHAIN_TAIL_UNCHANGED_VAR = prove
 (`!kind_fn val_fn bind_fn env_fn capbind capenv (t:int32) d root.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     let idx = val_fn t in
     let bind_fn' = (\k. if k = idx then root else bind_fn k) in
     let next' = deref_next kind_fn val_fn bind_fn' env_fn capbind capenv in
     (!i. i < d ==> ~(next (deref_at next t i) = word 0)) /\
     next (deref_at next t d) = word 0 /\
     kind_fn t = word 3 /\ val idx < val capbind /\ 0 < d
     ==> (!j. 0 < j /\ j <= d ==> next' (deref_at next t j) = next (deref_at next t j)) /\
         (!i. i <= d - 1 ==> deref_at next' (next t) i = deref_at next t (SUC i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
  ABBREV_TAC `bind_fn' = (\k:int64. if k = (val_fn:int32->int64) (t:int32) then (root:int32) else bind_fn k)` THEN
  ABBREV_TAC `next' = deref_next kind_fn val_fn bind_fn' env_fn capbind capenv` THEN
  SUBGOAL_THEN `!j. 0 < j /\ j <= d ==> (next':int32->int32) (deref_at next (t:int32) j) = next (deref_at next t j)`
    ASSUME_TAC THENL [
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ABBREV_TAC `u = deref_at (next:int32->int32) (t:int32) j` THEN
    SUBGOAL_THEN `~(kind_fn (u:int32) = (word 3:byte) /\ (val_fn:int32->int64) u = val_fn (t:int32))` ASSUME_TAC THENL [
      STRIP_TAC THEN
      MP_TAC (SPECL [`next:int32->int32`; `t:int32`; `d:num`; `j:num`] DEREF_CHAIN_NO_SAME_NEXT) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "next" THEN REWRITE_TAC[deref_next] THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "next'" THEN EXPAND_TAC "next" THEN REWRITE_TAC[deref_next] THEN
      EXPAND_TAC "bind_fn'" THEN BETA_TAC THEN
      ASM_CASES_TAC `kind_fn (u:int32) = (word 3:byte)` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((val_fn:int32->int64) (u:int32) = val_fn (t:int32))` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `~(kind_fn (u:int32) = (word 3:byte) /\ (val_fn:int32->int64) u = val_fn (t:int32))` THEN
      ASM_REWRITE_TAC[]
    ];
    ASM_REWRITE_TAC[] THEN
    INDUCT_TAC THENL [
      REWRITE_TAC[deref_at];
      DISCH_TAC THEN
      ONCE_REWRITE_TAC[DEREF_AT_SUC] THEN
      SUBGOAL_THEN `deref_at (next':int32->int32) (next (t:int32)) i = deref_at next t (SUC i)` SUBST1_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM (MP_TAC o SPEC `SUC i`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]
    ]
  ]);;

let DEREF_CHAIN_TAIL_UNCHANGED_LOCAL = prove
 (`!kind_fn val_fn bind_fn env_fn capbind capenv (t:int32) d root.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     let idx = val_fn t in
     let env_fn' = (\k. if k = idx then root else env_fn k) in
     let next' = deref_next kind_fn val_fn bind_fn env_fn' capbind capenv in
     (!i. i < d ==> ~(next (deref_at next t i) = word 0)) /\
     next (deref_at next t d) = word 0 /\
     kind_fn t = word 4 /\ val idx < val capenv /\ 0 < d
     ==> (!j. 0 < j /\ j <= d ==> next' (deref_at next t j) = next (deref_at next t j)) /\
         (!i. i <= d - 1 ==> deref_at next' (next t) i = deref_at next t (SUC i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
  ABBREV_TAC `env_fn' = (\k:int64. if k = (val_fn:int32->int64) (t:int32) then (root:int32) else env_fn k)` THEN
  ABBREV_TAC `next' = deref_next kind_fn val_fn bind_fn env_fn' capbind capenv` THEN
  SUBGOAL_THEN `!j. 0 < j /\ j <= d ==> (next':int32->int32) (deref_at next (t:int32) j) = next (deref_at next t j)`
    ASSUME_TAC THENL [
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ABBREV_TAC `u = deref_at (next:int32->int32) (t:int32) j` THEN
    SUBGOAL_THEN `~(kind_fn (u:int32) = (word 4:byte) /\ (val_fn:int32->int64) u = val_fn (t:int32))` ASSUME_TAC THENL [
      STRIP_TAC THEN
      MP_TAC (SPECL [`next:int32->int32`; `t:int32`; `d:num`; `j:num`] DEREF_CHAIN_NO_SAME_NEXT) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "next" THEN REWRITE_TAC[deref_next] THEN
      SUBGOAL_THEN `~((word 4:byte) = word 3)` (fun th -> ASM_REWRITE_TAC[th]) THEN
      CONV_TAC WORD_REDUCE_CONV;
      EXPAND_TAC "next'" THEN EXPAND_TAC "next" THEN REWRITE_TAC[deref_next] THEN
      EXPAND_TAC "env_fn'" THEN BETA_TAC THEN
      ASM_CASES_TAC `kind_fn (u:int32) = (word 3:byte)` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `kind_fn (u:int32) = (word 4:byte)` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((val_fn:int32->int64) (u:int32) = val_fn (t:int32))` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `~(kind_fn (u:int32) = (word 4:byte) /\ (val_fn:int32->int64) u = val_fn (t:int32))` THEN
      ASM_REWRITE_TAC[]
    ];
    ASM_REWRITE_TAC[] THEN
    INDUCT_TAC THENL [
      REWRITE_TAC[deref_at];
      DISCH_TAC THEN
      ONCE_REWRITE_TAC[DEREF_AT_SUC] THEN
      SUBGOAL_THEN `deref_at (next':int32->int32) (next (t:int32)) i = deref_at next t (SUC i)` SUBST1_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM (MP_TAC o SPEC `SUC i`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]
    ]
  ]);;

(* Computable depth updater for a single path-compression shortcut next' = shortcut(next, root). *)
let compress_depth_aux = new_recursive_definition num_RECURSION
 `(compress_depth_aux (next':int32->int32) 0 (x:int32) = 0) /\
  (compress_depth_aux next' (SUC k) x =
     if next' x = word 0 then 0 else SUC (compress_depth_aux next' k (next' x)))`;;

let COMPRESS_DEPTH_PRESERVES = prove
 (`!k next next' (root:int32) (nnodes:num) x.
     ~(root = word 0) /\ val root < nnodes /\ next' root = word 0 /\
     (!u:int32. next' u = next u \/ next' u = root) /\
     (!i. i < k ==> ~(next (deref_at next x i) = word 0)) /\
     next (deref_at next x k) = word 0 /\
     (!i. i <= k ==> val (deref_at next x i) < nnodes) /\
     (!u:int32. next' u = root /\ ~(next' u = next u) ==> ~(next u = word 0))
     ==> let d' = compress_depth_aux next' k x in
         (!i. i < d' ==> ~(next' (deref_at next' x i) = word 0)) /\
         next' (deref_at next' x d') = word 0 /\
         (!i. i <= d' ==> val (deref_at next' x i) < nnodes) /\
         d' <= k`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[compress_depth_aux; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    (* k = 0: next x = 0, so next' x = next x = 0 *)
    SUBGOAL_THEN `(next:int32->int32) (x:int32) = (word 0:int32)` ASSUME_TAC THENL
    [FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[deref_at] o
       check (fun th -> can (find_term ((=) `deref_at`)) (concl th) &&
         not (is_forall (concl th)))); ALL_TAC] THEN
    SUBGOAL_THEN `(next':int32->int32) (x:int32) = (word 0:int32)` ASSUME_TAC THENL
    [DISJ_CASES_TAC (SPEC `x:int32` (ASSUME `!u:int32. (next':int32->int32) u = next u \/ next' u = (root:int32)`)) THENL
     [ASM_REWRITE_TAC[];
      FIRST_X_ASSUM (MP_TAC o SPEC `x:int32` o check (fun th ->
        is_forall (concl th) && can (find_term ((=) `root:int32`)) (concl th) &&
        can (find_term ((=) `word 0:int32`)) (concl th))) THEN
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    ASM_REWRITE_TAC[deref_at; LE_REFL] THEN REPEAT CONJ_TAC THENL
    [REWRITE_TAC[LT];
     X_GEN_TAC `i:num` THEN REWRITE_TAC[LE] THEN DISCH_THEN SUBST1_TAC THEN
     FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
       is_forall (concl th) && can (find_term ((=) `nnodes:num`)) (concl th))) THEN
     SIMP_TAC[LE_0; deref_at]];
    (* k = SUC k *)
    SUBGOAL_THEN `~((next:int32->int32) (x:int32) = (word 0:int32))` ASSUME_TAC THENL
    [FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
       is_forall (concl th) && can (find_term ((=) `word 0:int32`)) (concl th) &&
       can (find_term ((=) `(<):num->num->bool`)) (concl th))) THEN
     SIMP_TAC[LT_0; deref_at]; ALL_TAC] THEN
    SUBGOAL_THEN `val (x:int32) < nnodes` ASSUME_TAC THENL
    [FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
       is_forall (concl th) && can (find_term ((=) `nnodes:num`)) (concl th))) THEN
     SIMP_TAC[LE_0; deref_at]; ALL_TAC] THEN
    DISJ_CASES_TAC (SPECL [`x:int32`] (ASSUME `!u:int32. (next':int32->int32) u = next u \/ next' u = (root:int32)`)) THENL [
      (* next' x = next x <> 0: recurse on k with next x *)
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL [`next:int32->int32`; `next':int32->int32`; `root:int32`; `nnodes:num`; `next (x:int32):int32`]) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          FIRST_ASSUM (MP_TAC o SPEC `SUC i` o check (fun th ->
            is_forall (concl th) && can (find_term ((=) `word 0:int32`)) (concl th) &&
            can (find_term ((=) `(<):num->num->bool`)) (concl th))) THEN
          REWRITE_TAC[LT_SUC; deref_at] THEN ASM_SIMP_TAC[];
          FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[deref_at] o
            check (fun th -> can (find_term ((=) `deref_at`)) (concl th) &&
              not (is_forall (concl th))));
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          FIRST_ASSUM (MP_TAC o SPEC `SUC i` o check (fun th ->
            is_forall (concl th) && can (find_term ((=) `nnodes:num`)) (concl th))) THEN
          REWRITE_TAC[LE_SUC; deref_at] THEN ASM_SIMP_TAC[]
        ];
        STRIP_TAC THEN REPEAT CONJ_TAC THENL [
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          DISJ_CASES_TAC (SPEC `i:num` num_CASES) THENL
          [ASM_REWRITE_TAC[deref_at];
           FIRST_X_ASSUM (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
           RULE_ASSUM_TAC (REWRITE_RULE[LT_SUC]) THEN ASM_SIMP_TAC[deref_at]];
          ASM_REWRITE_TAC[deref_at];
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          DISJ_CASES_TAC (SPEC `i:num` num_CASES) THENL
          [ASM_REWRITE_TAC[deref_at];
           FIRST_X_ASSUM (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
           RULE_ASSUM_TAC (REWRITE_RULE[LE_SUC]) THEN ASM_SIMP_TAC[deref_at]];
          ASM_ARITH_TAC
        ]
      ];
      (* next' x = root <> 0, and next' root = 0 => compress_depth_aux = 1 *)
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `compress_depth_aux next' k (root:int32) = 0` SUBST1_TAC THENL
      [DISJ_CASES_TAC (SPEC `k:num` num_CASES) THENL
       [ASM_REWRITE_TAC[compress_depth_aux];
        FIRST_X_ASSUM (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
        ASM_REWRITE_TAC[compress_depth_aux]]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `i:num` THEN REWRITE_TAC[LT_SUC; LT] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[deref_at];
        ASM_REWRITE_TAC[deref_at];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        DISJ_CASES_TAC (SPEC `i:num` num_CASES) THENL
        [ASM_REWRITE_TAC[deref_at];
         FIRST_X_ASSUM (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
         SUBGOAL_THEN `j = 0` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[deref_at]]];
        ARITH_TAC
      ]
    ]
  ]);;

(* ---- Machine code & spec for .Lderef_compress (off=0x135, 224B) --------- *)

let tcalc_x86_deref_compress_mc =
  assert_elf_slice "tcalc_x86_deref_compress_mc" tcalc_x86_core_object 0x135
[
  0x53;                                      (* 135 (+0x0): push   %rbx *)
  0x41; 0x54;                                (* 136 (+0x1): push   %r12 *)
  0x41; 0x55;                                (* 138 (+0x3): push   %r13 *)
  0x48; 0x89; 0xfb;                          (* 13a (+0x5): mov    %rdi,%rbx *)
  0x41; 0x89; 0xf4;                          (* 13d (+0x8): mov    %esi,%r12d *)
  0xe8; 0xbb; 0xfe; 0xff; 0xff;              (* 140 (+0xb): call   0 <tcalc_x86_deref> *)
  0x41; 0x89; 0xc5;                          (* 145 (+0x10): mov    %eax,%r13d *)
  0x45; 0x39; 0xe5;                          (* 148 (+0x13): cmp    %r12d,%r13d *)
  0x0f; 0x84; 0xbb; 0x00; 0x00; 0x00;        (* 14b (+0x16): je     20c (.Ldc_ok) *)
  0x4c; 0x8b; 0x03;                          (* 151 (+0x1c): mov    (%rbx),%r8 *)
  0x44; 0x89; 0xe6;                          (* 154 (+0x1f): mov    %r12d,%esi *)
  0x44; 0x39; 0xee;                          (* 157 (+0x22): cmp    %r13d,%esi *)
  0x0f; 0x84; 0xac; 0x00; 0x00; 0x00;        (* 15a (+0x25): je     20c (.Ldc_ok) *)
  0x89; 0xf1;                                (* 160 (+0x2b): mov    %esi,%ecx *)
  0x48; 0x8d; 0x14; 0x89;                    (* 162 (+0x2d): lea    (%rcx,%rcx,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                    (* 166 (+0x31): shl    $0x3,%rdx *)
  0x4c; 0x01; 0xc2;                          (* 16a (+0x35): add    %r8,%rdx *)
  0x0f; 0xb6; 0x0a;                          (* 16d (+0x38): movzbl (%rdx),%ecx *)
  0x83; 0xf9; 0x03;                          (* 170 (+0x3b): cmp    $0x3,%ecx *)
  0x74; 0x4e;                                (* 173 (+0x3e): je     1c3 (.Ldc_step_var) *)
  0x83; 0xf9; 0x04;                          (* 175 (+0x40): cmp    $0x4,%ecx *)
  0x0f; 0x85; 0x8e; 0x00; 0x00; 0x00;        (* 178 (+0x43): jne    20c (.Ldc_ok) *)
  0x48; 0x8b; 0x4a; 0x18;                    (* 17e (+0x49): mov    0x18(%rdx),%rcx *)
  0x4c; 0x8b; 0x4b; 0x18;                    (* 182 (+0x4d): mov    0x18(%rbx),%r9 *)
  0x45; 0x8b; 0x14; 0x89;                    (* 186 (+0x51): mov    (%r9,%rcx,4),%r10d *)
  0x45; 0x85; 0xd2;                          (* 18a (+0x55): test   %r10d,%r10d *)
  0x74; 0x7d;                                (* 18d (+0x58): je     20c (.Ldc_ok) *)
  0x45; 0x39; 0xea;                          (* 18f (+0x5a): cmp    %r13d,%r10d *)
  0x74; 0x78;                                (* 192 (+0x5d): je     20c (.Ldc_ok) *)
  0x48; 0x8b; 0x43; 0x70;                    (* 194 (+0x5f): mov    0x70(%rbx),%rax *)
  0x48; 0x3b; 0x43; 0x78;                    (* 198 (+0x63): cmp    0x78(%rbx),%rax *)
  0x73; 0x65;                                (* 19c (+0x67): jae    203 (.Ldc_need_trail) *)
  0x4c; 0x8b; 0x5b; 0x20;                    (* 19e (+0x69): mov    0x20(%rbx),%r11 *)
  0x89; 0xca;                                (* 1a2 (+0x6d): mov    %ecx,%edx *)
  0x81; 0xca; 0x00; 0x00; 0x00; 0x80;        (* 1a4 (+0x6f): or     $0x80000000,%edx *)
  0x41; 0x89; 0x14; 0xc3;                    (* 1aa (+0x75): mov    %edx,(%r11,%rax,8) *)
  0x45; 0x89; 0x54; 0xc3; 0x04;              (* 1ae (+0x79): mov    %r10d,0x4(%r11,%rax,8) *)
  0x48; 0xff; 0xc0;                          (* 1b3 (+0x7e): inc    %rax *)
  0x48; 0x89; 0x43; 0x70;                    (* 1b6 (+0x81): mov    %rax,0x70(%rbx) *)
  0x45; 0x89; 0x2c; 0x89;                    (* 1ba (+0x85): mov    %r13d,(%r9,%rcx,4) *)
  0x44; 0x89; 0xd6;                          (* 1be (+0x89): mov    %r10d,%esi *)
  0xeb; 0x94;                                (* 1c1 (+0x8c): jmp    157 (.Ldc_loop) *)
  0x48; 0x8b; 0x4a; 0x18;                    (* 1c3 (+0x8e): mov    0x18(%rdx),%rcx *)
  0x4c; 0x8b; 0x4b; 0x10;                    (* 1c7 (+0x92): mov    0x10(%rbx),%r9 *)
  0x45; 0x8b; 0x14; 0x89;                    (* 1cb (+0x96): mov    (%r9,%rcx,4),%r10d *)
  0x45; 0x85; 0xd2;                          (* 1cf (+0x9a): test   %r10d,%r10d *)
  0x74; 0x38;                                (* 1d2 (+0x9d): je     20c (.Ldc_ok) *)
  0x45; 0x39; 0xea;                          (* 1d4 (+0x9f): cmp    %r13d,%r10d *)
  0x74; 0x33;                                (* 1d7 (+0xa2): je     20c (.Ldc_ok) *)
  0x48; 0x8b; 0x43; 0x70;                    (* 1d9 (+0xa4): mov    0x70(%rbx),%rax *)
  0x48; 0x3b; 0x43; 0x78;                    (* 1dd (+0xa8): cmp    0x78(%rbx),%rax *)
  0x73; 0x20;                                (* 1e1 (+0xac): jae    203 (.Ldc_need_trail) *)
  0x4c; 0x8b; 0x5b; 0x20;                    (* 1e3 (+0xae): mov    0x20(%rbx),%r11 *)
  0x41; 0x89; 0x0c; 0xc3;                    (* 1e7 (+0xb2): mov    %ecx,(%r11,%rax,8) *)
  0x45; 0x89; 0x54; 0xc3; 0x04;              (* 1eb (+0xb6): mov    %r10d,0x4(%r11,%rax,8) *)
  0x48; 0xff; 0xc0;                          (* 1f0 (+0xbb): inc    %rax *)
  0x48; 0x89; 0x43; 0x70;                    (* 1f3 (+0xbe): mov    %rax,0x70(%rbx) *)
  0x45; 0x89; 0x2c; 0x89;                    (* 1f7 (+0xc2): mov    %r13d,(%r9,%rcx,4) *)
  0x44; 0x89; 0xd6;                          (* 1fb (+0xc6): mov    %r10d,%esi *)
  0xe9; 0x54; 0xff; 0xff; 0xff;              (* 1fe (+0xc9): jmp    157 (.Ldc_loop) *)
  0x48; 0xc7; 0xc0; 0xfc; 0xff; 0xff; 0xff;  (* 203 (+0xce): mov    $-4,%rax *)
  0xeb; 0x03;                                (* 20a (+0xd5): jmp    20f (.Ldc_ret) *)
  0x44; 0x89; 0xe8;                          (* 20c (+0xd7): mov    %r13d,%eax *)
  0x41; 0x5d;                                (* 20f (+0xda): pop    %r13 *)
  0x41; 0x5c;                                (* 211 (+0xdc): pop    %r12 *)
  0x5b;                                      (* 213 (+0xde): pop    %rbx *)
  0xc3                                       (* 214 (+0xdf): ret *)
];;

let TCALC_X86_DEREF_COMPRESS_EXEC = X86_MK_EXEC_RULE tcalc_x86_deref_compress_mc;;
let BYTES_LOADED_CORE_DEREF_COMPRESS =
  prove_core_slice_loaded 0x135 tcalc_x86_deref_compress_mc;;

(* Pure recursive specification of .Ldc_loop:
   returns (rc, bind_fn', env_fn', ntrail', ts', to'). *)
let deref_compress_aux = new_recursive_definition num_RECURSION
 `(deref_compress_aux 0 (kind_fn:int32->byte) (val_fn:int32->int64)
                      (capbind:int32) (capenv:int32) (captrail:int64)
                      (root:int32) (cur:int32)
                      (bind_fn:int64->int32) (env_fn:int64->int32)
                      (ntrail:num) (ts:num->int32) (to:num->int32) =
     (word_zx root:int64, bind_fn, env_fn, ntrail, ts, to)) /\
  (deref_compress_aux (SUC k) kind_fn val_fn capbind capenv captrail root cur
                      bind_fn env_fn ntrail ts to =
     if cur = root then
       (word_zx root:int64, bind_fn, env_fn, ntrail, ts, to)
     else if kind_fn cur = word 3 then
       let idx = val_fn cur in
       let nxt = bind_fn idx in
       if nxt = word 0 \/ nxt = root then
         (word_zx root:int64, bind_fn, env_fn, ntrail, ts, to)
       else if val captrail <= ntrail then
         (word 0xfffffffffffffffc:int64, bind_fn, env_fn, ntrail, ts, to)
       else
         let ts' = (\i. if i = ntrail then word_zx idx else ts i) in
         let to' = (\i. if i = ntrail then nxt else to i) in
         let bind_fn' = (\u. if u = idx then root else bind_fn u) in
         deref_compress_aux k kind_fn val_fn capbind capenv captrail root nxt
                            bind_fn' env_fn (SUC ntrail) ts' to'
     else if kind_fn cur = word 4 then
       let idx = val_fn cur in
       let nxt = env_fn idx in
       if nxt = word 0 \/ nxt = root then
         (word_zx root:int64, bind_fn, env_fn, ntrail, ts, to)
       else if val captrail <= ntrail then
         (word 0xfffffffffffffffc:int64, bind_fn, env_fn, ntrail, ts, to)
       else
         let ts' = (\i. if i = ntrail then word_or (word_zx idx) (word 0x80000000) else ts i) in
         let to' = (\i. if i = ntrail then nxt else to i) in
         let env_fn' = (\u. if u = idx then root else env_fn u) in
         deref_compress_aux k kind_fn val_fn capbind capenv captrail root nxt
                            bind_fn env_fn' (SUC ntrail) ts' to'
     else
       (word_zx root:int64, bind_fn, env_fn, ntrail, ts, to))`;;

let deref_compress_spec = new_definition
 `deref_compress_spec kind_fn val_fn capbind capenv captrail deref_d term
                      bind_fn env_fn ntrail ts to =
    let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
    let d = deref_d term in
    let root = deref_at next term d in
    if term = root then
      (word_zx root:int64, bind_fn, env_fn, ntrail, ts, to)
    else
      deref_compress_aux d kind_fn val_fn capbind capenv captrail root term
                         bind_fn env_fn ntrail ts to`;;

(* Algebraic properties of deref_compress_aux:
   1. Preserves trail_restores and ntrail <= ntrail' <= val captrail.
   2. Preserves vm_dag_wf with an explicit new depth function.
   3. When rc >= 0 (i.e. ~(ival rc < &0)), rc = word_zx root. *)
let DEREF_COMPRESS_AUX_PROPS = prove
 (`!k kind_fn nargs_fn args_fn val_fn argv_fn nnodes nargv capbind capenv captrail
      mark root cur bind0 env0 bind_fn env_fn ntrail ts to deref_d.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     val capbind < 2 EXP 31 /\ val capenv < 2 EXP 31 /\
     ntrail <= val captrail /\
     val cur < nnodes /\ val root < nnodes /\
     (!i. i < k ==> ~(next (deref_at next cur i) = word 0)) /\
     next (deref_at next cur k) = word 0 /\
     deref_at next cur k = root /\
     (!i. i <= k ==> val (deref_at next cur i) < nnodes) /\
     trail_restores capbind capenv mark ntrail ts to bind0 env0 bind_fn env_fn
     ==> let res = deref_compress_aux k kind_fn val_fn capbind capenv captrail root cur
                                      bind_fn env_fn ntrail ts to in
         let rc = FST res in
         let bind' = FST (SND res) in
         let env' = FST (SND (SND res)) in
         let ntrail' = FST (SND (SND (SND res))) in
         let ts' = FST (SND (SND (SND (SND res)))) in
         let to' = SND (SND (SND (SND (SND res)))) in
         (rc = word_zx root \/ rc = word 0xfffffffffffffffc) /\
         ntrail <= ntrail' /\ ntrail' <= val captrail /\
         trail_restores capbind capenv mark ntrail' ts' to' bind0 env0 bind' env' /\
         (!j. j < ntrail ==> ts' j = ts j /\ to' j = to j) /\
         (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
         (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
         (!k:int64. bind_fn k = word 0 ==> bind' k = word 0) /\
         (!k:int64. env_fn k = word 0 ==> env' k = word 0) /\
         (?deref_d'. vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                               bind' env' argv_fn deref_d')`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[deref_compress_aux; LET_DEF; LET_END_DEF; FST; SND] THEN
  STRIP_TAC THENL [
    ASM_SIMP_TAC[LE_REFL] THEN EXISTS_TAC `deref_d:int32->num` THEN ASM_REWRITE_TAC[];
    ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
    ASM_CASES_TAC `cur:int32 = root` THENL
    [ASM_SIMP_TAC[LE_REFL; FST; SND] THEN EXISTS_TAC `deref_d:int32->num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((next:int32->int32) (cur:int32) = (word 0:int32))` ASSUME_TAC THENL
    [FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
       is_forall (concl th) && is_imp (snd (dest_forall (concl th))) &&
       can (find_term ((=) `word 0:int32`)) (concl th) &&
       can (find_term ((=) `(<):num->num->bool`)) (concl th))) THEN
     SIMP_TAC[LT_0; deref_at]; ALL_TAC] THEN
    SUBGOAL_THEN `~(root:int32 = word 0)` ASSUME_TAC THENL
    [FIRST_ASSUM (MP_TAC o SPEC `k:num` o check (fun th ->
       is_forall (concl th) && can (find_term ((=) `word 0:int32`)) (concl th) &&
       can (find_term ((=) `(<):num->num->bool`)) (concl th))) THEN
     ANTS_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
     MP_TAC (SPECL [`k:num`; `next:int32->int32`; `cur:int32`] DEREF_AT_SUC) THEN
     DISCH_THEN (fun th -> ASM_SIMP_TAC[GSYM th]); ALL_TAC] THEN
    ASM_CASES_TAC `kind_fn (cur:int32) = (word 3:byte)` THENL [
      (* KIND_VAR *)
      ASM_REWRITE_TAC[] THEN
      MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`;
                     `capbind:int32`; `capenv:int32`; `cur:int32`; `next (cur:int32):int32`]
                    DEREF_NEXT_NZ_VAR) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(next:int32->int32) (cur:int32) = root` THENL
      [ASM_SIMP_TAC[LE_REFL; FST; SND] THEN EXISTS_TAC `deref_d:int32->num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `val (captrail:int64) <= ntrail` THENL
      [ASM_SIMP_TAC[LE_REFL; FST; SND] THEN EXISTS_TAC `deref_d:int32->num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `idx = (val_fn:int32->int64) (cur:int32)` THEN
      ABBREV_TAC `nxt = (next:int32->int32) (cur:int32)` THEN
      ABBREV_TAC `ts1 = (\i:num. if i = ntrail then (word_zx (idx:int64):int32) else ts i)` THEN
      ABBREV_TAC `to1 = (\i:num. if i = ntrail then (nxt:int32) else to i)` THEN
      ABBREV_TAC `bind1 = (\u:int64. if u = idx then (root:int32) else bind_fn u)` THEN
      ABBREV_TAC `next1 = deref_next kind_fn val_fn bind1 env_fn capbind capenv` THEN
      SUBGOAL_THEN `(bind_fn:int64->int32) idx = nxt /\ ~(nxt:int32 = word 0)` STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["idx"; "nxt"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`;
                     `capbind:int32`; `capenv:int32`; `cur:int32`; `SUC k`; `root:int32`]
                    DEREF_CHAIN_TAIL_UNCHANGED_VAR) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF; SUC_SUB1] THEN
      ANTS_TAC THENL [
        ASM_REWRITE_TAC[LT_0] THEN
        UNDISCH_TAC `(next:int32->int32) (deref_at next cur (SUC k)) = word 0` THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[ASSUME `(val_fn:int32->int64) cur = idx`] THEN
        SUBST1_TAC (ASSUME `(\u:int64. if u = idx then (root:int32) else bind_fn u) = bind1`) THEN
        REWRITE_TAC[ASSUME `deref_next kind_fn val_fn bind_fn env_fn capbind capenv = next`;
                    ASSUME `deref_next kind_fn val_fn bind1 env_fn capbind capenv = next1`;
                    ASSUME `(next:int32->int32) cur = nxt`] THEN
        DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "h_tail_next") (LABEL_TAC "h_tail_at"))
      ] THEN
      SUBGOAL_THEN `(next1:int32->int32) (root:int32) = (word 0:int32)` ASSUME_TAC THENL
      [USE_THEN "h_tail_next" (MP_TAC o SPEC `SUC k`) THEN
       ANTS_TAC THENL [REWRITE_TAC[LT_0; LE_REFL]; ALL_TAC] THEN
       ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       UNDISCH_TAC `(next:int32->int32) (deref_at next cur (SUC k)) = word 0` THEN
       ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                              bind1 env_fn argv_fn (\x. compress_depth_aux next1 (deref_d x) x)`
        ASSUME_TAC THENL [
        REWRITE_TAC[vm_dag_wf; LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN
        X_GEN_TAC `x:int32` THEN DISCH_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC `x:int32` o
          CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC (SPECL [`(deref_d:int32->num) x`; `next:int32->int32`; `next1:int32->int32`;
                       `root:int32`; `nnodes:num`; `x:int32`] COMPRESS_DEPTH_PRESERVES) THEN
        REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
        ANTS_TAC THENL [
          CONJ_TAC THEN X_GEN_TAC `u:int32` THENL [
            EXPAND_TAC "next1" THEN EXPAND_TAC "next" THEN REWRITE_TAC[deref_next] THEN
            EXPAND_TAC "bind1" THEN BETA_TAC THEN
            ASM_CASES_TAC `kind_fn (u:int32) = (word 3:byte)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `val ((val_fn:int32->int64) u) < val (capbind:int32)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `(val_fn:int32->int64) (u:int32) = idx` THEN ASM_REWRITE_TAC[];
            EXPAND_TAC "next1" THEN EXPAND_TAC "next" THEN REWRITE_TAC[deref_next] THEN
            EXPAND_TAC "bind1" THEN BETA_TAC THEN
            ASM_CASES_TAC `kind_fn (u:int32) = (word 3:byte)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `val ((val_fn:int32->int64) u) < val (capbind:int32)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `(val_fn:int32->int64) (u:int32) = idx` THEN ASM_REWRITE_TAC[]
          ];
          STRIP_TAC THEN ASM_REWRITE_TAC[]
        ];
        ALL_TAC
      ] THEN
      SUBGOAL_THEN `trail_restores capbind capenv mark (SUC ntrail) ts1 to1 bind0 env0 bind1 env_fn`
        ASSUME_TAC THENL [
        MP_TAC (SPECL [`capbind:int32`; `capenv:int32`; `mark:num`; `ntrail:num`;
                       `ts:num->int32`; `to:num->int32`;
                       `bind0:int64->int32`; `env0:int64->int32`;
                       `bind_fn:int64->int32`; `env_fn:int64->int32`;
                       `idx:int64`; `root:int32`]
                      TRAIL_RESTORES_STEP_FRAME) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
        ALL_TAC
      ] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`; `nnodes:num`; `nargv:num`;
         `capbind:int32`; `capenv:int32`; `captrail:int64`; `mark:num`;
         `root:int32`; `nxt:int32`; `bind0:int64->int32`; `env0:int64->int32`;
         `bind1:int64->int32`; `env_fn:int64->int32`; `SUC ntrail`; `ts1:num->int32`; `to1:num->int32`;
         `\x:int32. compress_depth_aux next1 (deref_d x) x`]) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `w:int64` THEN EXPAND_TAC "bind1" THEN BETA_TAC THEN
          ASM_CASES_TAC `w:int64 = idx` THEN ASM_SIMP_TAC[];
          ASM_ARITH_TAC;
          FIRST_X_ASSUM (MP_TAC o SPEC `idx:int64` o check (fun th ->
            is_forall (concl th) && can (find_term ((=) `bind_fn:int64->int32`)) (concl th) &&
            can (find_term ((=) `nnodes:num`)) (concl th))) THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN `deref_at (next1:int32->int32) nxt i = deref_at next cur (SUC i)` SUBST1_TAC THENL
          [USE_THEN "h_tail_at" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `(next1:int32->int32) (deref_at next cur (SUC i)) = next (deref_at next cur (SUC i))` SUBST1_TAC THENL
          [USE_THEN "h_tail_next" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          SUBGOAL_THEN `deref_at (next1:int32->int32) nxt k = deref_at next cur (SUC k)` SUBST1_TAC THENL
          [USE_THEN "h_tail_at" MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ASM_REWRITE_TAC[]];
          USE_THEN "h_tail_at" (MP_TAC o SPEC `k:num`) THEN
          ASM_SIMP_TAC[LE_REFL];
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN `deref_at (next1:int32->int32) nxt i = deref_at next cur (SUC i)` SUBST1_TAC THENL
          [USE_THEN "h_tail_at" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC
        ];
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [
          ASM_ARITH_TAC;
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN `j < SUC ntrail /\ ~(j:num = ntrail)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          ASM_SIMP_TAC[] THEN EXPAND_TAC "ts1" THEN EXPAND_TAC "to1" THEN BETA_TAC THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `w:int64` THEN DISCH_TAC THEN
          SUBGOAL_THEN `~(w:int64 = idx)` ASSUME_TAC THENL
          [STRIP_TAC THEN UNDISCH_TAC `(bind_fn:int64->int32) w = word 0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `(bind1:int64->int32) w = word 0` ASSUME_TAC THENL
          [EXPAND_TAC "bind1" THEN BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[]
        ]
      ];
      (* KIND_LOCAL (since next cur <> 0 and kind <> 3) *)
      ASM_REWRITE_TAC[] THEN
      MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`;
                     `capbind:int32`; `capenv:int32`; `cur:int32`; `next (cur:int32):int32`]
                    DEREF_NEXT_NZ_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(next:int32->int32) (cur:int32) = root` THENL
      [ASM_SIMP_TAC[LE_REFL; FST; SND] THEN EXISTS_TAC `deref_d:int32->num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `val (captrail:int64) <= ntrail` THENL
      [ASM_SIMP_TAC[LE_REFL; FST; SND] THEN EXISTS_TAC `deref_d:int32->num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `idx = (val_fn:int32->int64) (cur:int32)` THEN
      ABBREV_TAC `nxt = (next:int32->int32) (cur:int32)` THEN
      ABBREV_TAC `ts1 = (\i:num. if i = ntrail then word_or (word_zx (idx:int64):int32) (word 0x80000000) else ts i)` THEN
      ABBREV_TAC `to1 = (\i:num. if i = ntrail then (nxt:int32) else to i)` THEN
      ABBREV_TAC `env1 = (\u:int64. if u = idx then (root:int32) else env_fn u)` THEN
      ABBREV_TAC `next1 = deref_next kind_fn val_fn bind_fn env1 capbind capenv` THEN
      SUBGOAL_THEN `(env_fn:int64->int32) idx = nxt /\ ~(nxt:int32 = word 0)` STRIP_ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["idx"; "nxt"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`;
                     `capbind:int32`; `capenv:int32`; `cur:int32`; `SUC k`; `root:int32`]
                    DEREF_CHAIN_TAIL_UNCHANGED_LOCAL) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF; SUC_SUB1] THEN
      ANTS_TAC THENL [
        ASM_REWRITE_TAC[LT_0] THEN
        UNDISCH_TAC `(next:int32->int32) (deref_at next cur (SUC k)) = word 0` THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[ASSUME `(val_fn:int32->int64) cur = idx`] THEN
        SUBST1_TAC (ASSUME `(\u:int64. if u = idx then (root:int32) else env_fn u) = env1`) THEN
        REWRITE_TAC[ASSUME `deref_next kind_fn val_fn bind_fn env_fn capbind capenv = next`;
                    ASSUME `deref_next kind_fn val_fn bind_fn env1 capbind capenv = next1`;
                    ASSUME `(next:int32->int32) cur = nxt`] THEN
        DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "h_tail_next") (LABEL_TAC "h_tail_at"))
      ] THEN
      SUBGOAL_THEN `(next1:int32->int32) (root:int32) = (word 0:int32)` ASSUME_TAC THENL
      [USE_THEN "h_tail_next" (MP_TAC o SPEC `SUC k`) THEN
       ANTS_TAC THENL [REWRITE_TAC[LT_0; LE_REFL]; ALL_TAC] THEN
       ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       UNDISCH_TAC `(next:int32->int32) (deref_at next cur (SUC k)) = word 0` THEN
       ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                              bind_fn env1 argv_fn (\x. compress_depth_aux next1 (deref_d x) x)`
        ASSUME_TAC THENL [
        REWRITE_TAC[vm_dag_wf; LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN
        X_GEN_TAC `x:int32` THEN DISCH_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC `x:int32` o
          CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC (SPECL [`(deref_d:int32->num) x`; `next:int32->int32`; `next1:int32->int32`;
                       `root:int32`; `nnodes:num`; `x:int32`] COMPRESS_DEPTH_PRESERVES) THEN
        REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
        ANTS_TAC THENL [
          CONJ_TAC THEN X_GEN_TAC `u:int32` THENL [
            EXPAND_TAC "next1" THEN EXPAND_TAC "next" THEN REWRITE_TAC[deref_next] THEN
            EXPAND_TAC "env1" THEN BETA_TAC THEN
            ASM_CASES_TAC `kind_fn (u:int32) = (word 3:byte)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `kind_fn (u:int32) = (word 4:byte)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `val ((val_fn:int32->int64) u) < val (capenv:int32)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `(val_fn:int32->int64) (u:int32) = idx` THEN ASM_REWRITE_TAC[];
            EXPAND_TAC "next1" THEN EXPAND_TAC "next" THEN REWRITE_TAC[deref_next] THEN
            EXPAND_TAC "env1" THEN BETA_TAC THEN
            ASM_CASES_TAC `kind_fn (u:int32) = (word 3:byte)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `kind_fn (u:int32) = (word 4:byte)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `val ((val_fn:int32->int64) u) < val (capenv:int32)` THEN ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `(val_fn:int32->int64) (u:int32) = idx` THEN ASM_REWRITE_TAC[]
          ];
          STRIP_TAC THEN ASM_REWRITE_TAC[]
        ];
        ALL_TAC
      ] THEN
      SUBGOAL_THEN `trail_restores capbind capenv mark (SUC ntrail) ts1 to1 bind0 env0 bind_fn env1`
        ASSUME_TAC THENL [
        MP_TAC (SPECL [`capbind:int32`; `capenv:int32`; `mark:num`; `ntrail:num`;
                       `ts:num->int32`; `to:num->int32`;
                       `bind0:int64->int32`; `env0:int64->int32`;
                       `bind_fn:int64->int32`; `env_fn:int64->int32`;
                       `idx:int64`; `root:int32`]
                      TRAIL_RESTORES_STEP_LOCAL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
        ALL_TAC
      ] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `argv_fn:int32->int32`; `nnodes:num`; `nargv:num`;
         `capbind:int32`; `capenv:int32`; `captrail:int64`; `mark:num`;
         `root:int32`; `nxt:int32`; `bind0:int64->int32`; `env0:int64->int32`;
         `bind_fn:int64->int32`; `env1:int64->int32`; `SUC ntrail`; `ts1:num->int32`; `to1:num->int32`;
         `\x:int32. compress_depth_aux next1 (deref_d x) x`]) THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `w:int64` THEN EXPAND_TAC "env1" THEN BETA_TAC THEN
          ASM_CASES_TAC `w:int64 = idx` THEN ASM_SIMP_TAC[];
          ASM_ARITH_TAC;
          FIRST_X_ASSUM (MP_TAC o SPEC `idx:int64` o check (fun th ->
            is_forall (concl th) && can (find_term ((=) `env_fn:int64->int32`)) (concl th) &&
            can (find_term ((=) `nnodes:num`)) (concl th))) THEN
          ASM_REWRITE_TAC[];
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN `deref_at (next1:int32->int32) nxt i = deref_at next cur (SUC i)` SUBST1_TAC THENL
          [USE_THEN "h_tail_at" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `(next1:int32->int32) (deref_at next cur (SUC i)) = next (deref_at next cur (SUC i))` SUBST1_TAC THENL
          [USE_THEN "h_tail_next" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          SUBGOAL_THEN `deref_at (next1:int32->int32) nxt k = deref_at next cur (SUC k)` SUBST1_TAC THENL
          [USE_THEN "h_tail_at" MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ASM_REWRITE_TAC[]];
          USE_THEN "h_tail_at" (MP_TAC o SPEC `k:num`) THEN
          ASM_SIMP_TAC[LE_REFL];
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN `deref_at (next1:int32->int32) nxt i = deref_at next cur (SUC i)` SUBST1_TAC THENL
          [USE_THEN "h_tail_at" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC
        ];
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [
          ASM_ARITH_TAC;
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN `j < SUC ntrail /\ ~(j:num = ntrail)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
          ASM_SIMP_TAC[] THEN EXPAND_TAC "ts1" THEN EXPAND_TAC "to1" THEN BETA_TAC THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `w:int64` THEN DISCH_TAC THEN
          SUBGOAL_THEN `~(w:int64 = idx)` ASSUME_TAC THENL
          [STRIP_TAC THEN UNDISCH_TAC `(env_fn:int64->int32) w = word 0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `(env1:int64->int32) w = word 0` ASSUME_TAC THENL
          [EXPAND_TAC "env1" THEN BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[]
        ]
      ]
    ]
  ]);;

let DEREF_COMPRESS_SPEC_PROPS = prove
 (`!kind_fn nargs_fn args_fn val_fn argv_fn nnodes nargv capbind capenv captrail
    mark deref_d term bind0 env0 bind_fn env_fn ntrail ts to.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     trail_restores capbind capenv mark ntrail ts to bind0 env0 bind_fn env_fn /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     ntrail <= val captrail /\
     val capbind < 2 EXP 31 /\ val capenv < 2 EXP 31 /\
     val (term:int32) < nnodes
     ==> let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
         let root = deref_at next term (deref_d term) in
         let res = deref_compress_spec kind_fn val_fn capbind capenv captrail deref_d term
                                       bind_fn env_fn ntrail ts to in
         let rc = FST res in
         let bind' = FST (SND res) in
         let env' = FST (SND (SND res)) in
         let ntrail' = FST (SND (SND (SND res))) in
         let ts' = FST (SND (SND (SND (SND res)))) in
         let to' = SND (SND (SND (SND (SND res)))) in
         (rc = word_zx root \/ rc = word 0xfffffffffffffffc) /\
         ntrail <= ntrail' /\ ntrail' <= val captrail /\
         trail_restores capbind capenv mark ntrail' ts' to' bind0 env0 bind' env' /\
         (!j. j < ntrail ==> ts' j = ts j /\ to' j = to j) /\
         (!k:int64. val k < val capbind /\ ~(bind' k = word 0) ==> val (bind' k) < nnodes) /\
         (!k:int64. val k < val capenv /\ ~(env' k = word 0) ==> val (env' k) < nnodes) /\
         (!k:int64. bind_fn k = word 0 ==> bind' k = word 0) /\
         (!k:int64. env_fn k = word 0 ==> env' k = word 0) /\
         val root < nnodes /\ next root = word 0 /\
         (?deref_d'. vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                               bind' env' argv_fn deref_d')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[deref_compress_spec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
  ABBREV_TAC `d = (deref_d:int32->num) term` THEN
  ABBREV_TAC `root = deref_at next term d` THEN
  FIRST_ASSUM (MP_TAC o SPEC `term:int32` o
    CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val (root:int32) < nnodes /\ (next:int32->int32) root = word 0` STRIP_ASSUME_TAC THENL
  [EXPAND_TAC "root" THEN CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  ASM_CASES_TAC `term:int32 = root` THENL [
    ASM_SIMP_TAC[LE_REFL; FST; SND] THEN EXISTS_TAC `deref_d:int32->num` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC (SPECL [`d:num`; `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                   `val_fn:int32->int64`; `argv_fn:int32->int32`; `nnodes:num`; `nargv:num`;
                   `capbind:int32`; `capenv:int32`; `captrail:int64`; `mark:num`;
                   `root:int32`; `term:int32`; `bind0:int64->int32`; `env0:int64->int32`;
                   `bind_fn:int64->int32`; `env_fn:int64->int32`; `ntrail:num`;
                   `ts:num->int32`; `to:num->int32`; `deref_d:int32->num`]
                  DEREF_COMPRESS_AUX_PROPS) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[]
  ]);;

let deref_compress_nonoverlap = new_definition
 `deref_compress_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                            (bind_p:int64) (env_p:int64) (trail:int64)
                            (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
                            (captrail:int64) (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 32), 32) in
    let sp_all = (word_sub stackpointer (word 32), 40) in
    let ntrail_slot = (word_add vm (word 112), 8) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let trail_r = (trail, 8 * val captrail) in
    let nodes_r = (nodes, 40 * nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let code_r = (word pc, 4793) in
    let vm_r = (vm, 232) in
    nonoverlapping code_r sp_frame /\ nonoverlapping code_r ntrail_slot /\
    nonoverlapping code_r bind_r /\ nonoverlapping code_r env_r /\
    nonoverlapping code_r trail_r /\
    nonoverlapping vm_r sp_frame /\ nonoverlapping vm_r bind_r /\
    nonoverlapping vm_r env_r /\ nonoverlapping vm_r trail_r /\
    nonoverlapping sp_all ntrail_slot /\ nonoverlapping sp_all bind_r /\
    nonoverlapping sp_all env_r /\ nonoverlapping sp_all trail_r /\
    nonoverlapping sp_all nodes_r /\ nonoverlapping sp_all argv_r /\
    nonoverlapping nodes_r ntrail_slot /\ nonoverlapping nodes_r bind_r /\
    nonoverlapping nodes_r env_r /\ nonoverlapping nodes_r trail_r /\
    nonoverlapping argv_r ntrail_slot /\ nonoverlapping argv_r bind_r /\
    nonoverlapping argv_r env_r /\ nonoverlapping argv_r trail_r /\
    nonoverlapping bind_r env_r /\ nonoverlapping bind_r trail_r /\
    nonoverlapping env_r trail_r`;;

let DEREF_COMPRESS_NONOVERLAP_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0x135):int64, 224) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let VM_DAG_MEM_UPDATE_BIND = prove
 (`!vm nodes argv bind_p env_p nnodes nargv capbind capenv
    kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    (idx:int64) (new_v:int32) s s'.
     val idx < val capbind /\
     vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
     read (memory :> bytes64 vm) s' = read (memory :> bytes64 vm) s /\
     read (memory :> bytes64 (word_add vm (word 8))) s' = read (memory :> bytes64 (word_add vm (word 8))) s /\
     read (memory :> bytes64 (word_add vm (word 16))) s' = read (memory :> bytes64 (word_add vm (word 16))) s /\
     read (memory :> bytes64 (word_add vm (word 24))) s' = read (memory :> bytes64 (word_add vm (word 24))) s /\
     read (memory :> bytes32 (word_add vm (word 160))) s' = read (memory :> bytes32 (word_add vm (word 160))) s /\
     read (memory :> bytes32 (word_add vm (word 164))) s' = read (memory :> bytes32 (word_add vm (word 164))) s /\
     (!u:int32. val u < nnodes
       ==> let node = word_add nodes (word (40 * val u)) in
           read (memory :> bytes8 node) s' = read (memory :> bytes8 node) s /\
           read (memory :> bytes8 (word_add node (word 1))) s' = read (memory :> bytes8 (word_add node (word 1))) s /\
           read (memory :> bytes32 (word_add node (word 4))) s' = read (memory :> bytes32 (word_add node (word 4))) s /\
           read (memory :> bytes32 (word_add node (word 8))) s' = read (memory :> bytes32 (word_add node (word 8))) s /\
           read (memory :> bytes64 (word_add node (word 24))) s' = read (memory :> bytes64 (word_add node (word 24))) s) /\
     read (memory :> bytes32 (word_add bind_p (word (4 * val idx)))) s' = new_v /\
     (!k:int64. val k < val capbind /\ ~(k = idx)
       ==> read (memory :> bytes32 (word_add bind_p (word (4 * val k)))) s' =
             read (memory :> bytes32 (word_add bind_p (word (4 * val k)))) s) /\
     (!k:int64. val k < val capenv
       ==> read (memory :> bytes32 (word_add env_p (word (4 * val k)))) s' =
             read (memory :> bytes32 (word_add env_p (word (4 * val k)))) s) /\
     (!j:int32. val j < nargv
       ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s' =
             read (memory :> bytes32 (word_add argv (word (4 * val j)))) s)
     ==> vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                    kind_fn flags_fn nargs_fn args_fn val_fn
                    (\k. if k = idx then new_v else bind_fn k) env_fn argv_fn s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
  [X_GEN_TAC `u:int32` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
   X_GEN_TAC `k:int64` THEN DISCH_TAC THEN BETA_TAC THEN
   ASM_CASES_TAC `k:int64 = idx` THEN ASM_SIMP_TAC[];
   X_GEN_TAC `k:int64` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
   X_GEN_TAC `j:int32` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

let VM_DAG_MEM_UPDATE_ENV = prove
 (`!vm nodes argv bind_p env_p nnodes nargv capbind capenv
    kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    (idx:int64) (new_v:int32) s s'.
     val idx < val capenv /\
     vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
     read (memory :> bytes64 vm) s' = read (memory :> bytes64 vm) s /\
     read (memory :> bytes64 (word_add vm (word 8))) s' = read (memory :> bytes64 (word_add vm (word 8))) s /\
     read (memory :> bytes64 (word_add vm (word 16))) s' = read (memory :> bytes64 (word_add vm (word 16))) s /\
     read (memory :> bytes64 (word_add vm (word 24))) s' = read (memory :> bytes64 (word_add vm (word 24))) s /\
     read (memory :> bytes32 (word_add vm (word 160))) s' = read (memory :> bytes32 (word_add vm (word 160))) s /\
     read (memory :> bytes32 (word_add vm (word 164))) s' = read (memory :> bytes32 (word_add vm (word 164))) s /\
     (!u:int32. val u < nnodes
       ==> let node = word_add nodes (word (40 * val u)) in
           read (memory :> bytes8 node) s' = read (memory :> bytes8 node) s /\
           read (memory :> bytes8 (word_add node (word 1))) s' = read (memory :> bytes8 (word_add node (word 1))) s /\
           read (memory :> bytes32 (word_add node (word 4))) s' = read (memory :> bytes32 (word_add node (word 4))) s /\
           read (memory :> bytes32 (word_add node (word 8))) s' = read (memory :> bytes32 (word_add node (word 8))) s /\
           read (memory :> bytes64 (word_add node (word 24))) s' = read (memory :> bytes64 (word_add node (word 24))) s) /\
     (!k:int64. val k < val capbind
       ==> read (memory :> bytes32 (word_add bind_p (word (4 * val k)))) s' =
             read (memory :> bytes32 (word_add bind_p (word (4 * val k)))) s) /\
     read (memory :> bytes32 (word_add env_p (word (4 * val idx)))) s' = new_v /\
     (!k:int64. val k < val capenv /\ ~(k = idx)
       ==> read (memory :> bytes32 (word_add env_p (word (4 * val k)))) s' =
             read (memory :> bytes32 (word_add env_p (word (4 * val k)))) s) /\
     (!j:int32. val j < nargv
       ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s' =
             read (memory :> bytes32 (word_add argv (word (4 * val j)))) s)
     ==> vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                    kind_fn flags_fn nargs_fn args_fn val_fn
                    bind_fn (\k. if k = idx then new_v else env_fn k) argv_fn s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
  [X_GEN_TAC `u:int32` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
   X_GEN_TAC `k:int64` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
   X_GEN_TAC `k:int64` THEN DISCH_TAC THEN BETA_TAC THEN
   ASM_CASES_TAC `k:int64 = idx` THEN ASM_SIMP_TAC[];
   X_GEN_TAC `j:int32` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

let DC_PRESERVE_MEM_TAC : tactic =
  fun (asl, w as gl) ->
    let hd = try fst (dest_const (fst (strip_comb w))) with _ -> "" in
    if hd = "bytes_loaded" then
      (TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN PRESERVE_CORE_BYTES_TAC) gl
    else if hd = "=" then
      (TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
       TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
       ASM_REWRITE_TAC[]) gl
    else
      let sN = rand w in
      let mc_th = tryfind (fun (_, th) ->
        let c = concl th in
        if is_comb c && rand c = sN &&
           can (find_term (fun t -> is_const t && fst (dest_const t) = "MAYCHANGE")) c
        then th else fail()) asl in
      let s0 = rand (rator (concl mc_th)) in
      (SUBGOAL_THEN (mk_eq (mk_comb (`read memory`, sN), mk_comb (`read memory`, s0)))
         ASSUME_TAC THENL
       [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
        FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM] THEN
        EXISTS_TAC s0 THEN ASM_REWRITE_TAC[]]) gl;;

(* Loop theorem for .Ldc_loop (pc + 0x157 -> returnaddress). *)
let TCALC_X86_DEREF_COMPRESS_LOOP = prove
 (`!k pc vm nodes argv bind_p env_p trail nnodes nargv capbind capenv captrail
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    root cur bind_fn env_fn ntrail ts to
    saved_rbx saved_r12 saved_r13 stackpointer returnaddress.
     let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
     ntrail <= val captrail /\
     8 * val captrail < 2 EXP 64 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     val capbind < 2 EXP 31 /\ val capenv < 2 EXP 31 /\
     val cur < nnodes /\ val root < nnodes /\
     (!i. i < k ==> ~(next (deref_at next cur i) = word 0)) /\
     next (deref_at next cur k) = word 0 /\
     deref_at next cur k = root /\
     (!i. i <= k ==> val (deref_at next cur i) < nnodes) /\
     deref_compress_nonoverlap pc vm nodes argv bind_p env_p trail
                               nnodes nargv capbind capenv captrail stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x157) /\
               read RSP s = word_sub stackpointer (word 24) /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read (memory :> bytes64 (word_sub stackpointer (word 8))) s = saved_rbx /\
               read (memory :> bytes64 (word_sub stackpointer (word 16))) s = saved_r12 /\
               read (memory :> bytes64 (word_sub stackpointer (word 24))) s = saved_r13 /\
               read RBX s = vm /\
               read R8 s = nodes /\
               read RSI s = word_zx cur /\
               read R13 s = word_zx root /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail ntrail ts to s)
          (\s. let res = deref_compress_aux k kind_fn val_fn capbind capenv captrail root cur
                                            bind_fn env_fn ntrail ts to in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RBX s = saved_rbx /\
               read R12 s = saved_r12 /\
               read R13 s = saved_r13 /\
               read RAX s = FST res /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (FST (SND (SND (SND res)))) /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn
                          (FST (SND res)) (FST (SND (SND res))) argv_fn s /\
               trail_mem trail (FST (SND (SND (SND res))))
                         (FST (SND (SND (SND (SND res)))))
                         (SND (SND (SND (SND (SND res))))) s)
          (MAYCHANGE [RSP; RIP; RAX; RBX; RCX; RDX; RSI; R9; R10; R11; R12; R13] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes64 (word_add vm (word 112))] ,,
           MAYCHANGE [memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv);
                      memory :> bytes (trail, 8 * val captrail)] ,,
           MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN STRIP_TAC THENL [
    (* Base case k = 0: cur = root -> je 20c (.Ldc_ok) -> ret *)
    RULE_ASSUM_TAC (REWRITE_RULE[deref_at]) THEN
    REWRITE_TAC[deref_compress_aux; FST; SND] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
    ABBREV_TAC `pc_dc = pc + 0x135` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_dc + 0x22)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
    X86_STEPS_NORM_TAC TCALC_X86_DEREF_COMPRESS_EXEC (3--7) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
    REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
    DC_PRESERVE_MEM_TAC;
    (* Inductive step k = SUC k *)
    ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
    SUBGOAL_THEN `~((next:int32->int32) (cur:int32) = (word 0:int32))` ASSUME_TAC THENL
    [FIRST_ASSUM (MP_TAC o SPEC `0` o check (fun th ->
       is_forall (concl th) && is_imp (snd (dest_forall (concl th))) &&
       can (find_term ((=) `word 0:int32`)) (concl th) &&
       can (find_term ((=) `(<):num->num->bool`)) (concl th))) THEN
     SIMP_TAC[LT_0; deref_at]; ALL_TAC] THEN
    SUBGOAL_THEN `~(cur:int32 = root)` ASSUME_TAC THENL
    [DISCH_THEN (fun h ->
       UNDISCH_TAC `(next:int32->int32) (deref_at next (cur:int32) (SUC k)) = word 0` THEN
       ASM_REWRITE_TAC[GSYM h]); ALL_TAC] THEN
    SUBGOAL_THEN `val (word ntrail:int64) = ntrail` ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    (* Case split on KIND_VAR (3) vs KIND_LOCAL (4) *)
    ASM_CASES_TAC `kind_fn (cur:int32) = (word 3:byte)` THENL [
      (* KIND_VAR *)
      MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`;
                     `capbind:int32`; `capenv:int32`; `cur:int32`; `next (cur:int32):int32`]
                    DEREF_NEXT_NZ_VAR) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ABBREV_TAC `idx = (val_fn:int32->int64) (cur:int32)` THEN
      ABBREV_TAC `nxt = (next:int32->int32) (cur:int32)` THEN
      SUBGOAL_THEN `(bind_fn:int64->int32) (idx:int64) = (nxt:int32)` ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["idx"; "nxt"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `nxt:int32 = root` THENL [
        (* nxt = root (length-1 remaining hop): 0 trail writes, exit to .Ldc_ok *)
        SUBGOAL_THEN `~(root:int32 = word 0)` ASSUME_TAC THENL
        [UNDISCH_TAC `~(nxt:int32 = word 0)` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[deref_compress_aux; LET_DEF; LET_END_DEF] THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
        ABBREV_TAC `pc_dc = pc + 0x135` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dc + 0x22)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`]; ALL_TAC] THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
        STRIP_TAC THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && can (find_term ((=) `40`)) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `(val_fn:int32->int64) (cur:int32) = idx`]
                 (MP (SPEC `cur:int32` th) (ASSUME `val (cur:int32) < nnodes`)))
          else fail()) THEN
        ABBREV_TAC `node_c:int64 = word_add nodes (word (40 * val (cur:int32)))` THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th)
          then ASSUME_TAC (REWRITE_RULE[ASSUME `(bind_fn:int64->int32) (idx:int64) = nxt`]
                 (MP (SPEC `idx:int64` th) (ASSUME `val (idx:int64) < val (capbind:int32)`)))
          else fail()) THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (3--6) THEN
        NORMALIZE_REG_TAC `read RDX s6` [WORD_ZX_32_64_32; WORD_40_MUL_ZX; ASSUME `word_add nodes (word (40 * val (cur:int32))) = (node_c:int64)`] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (7--9) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (10--14) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (15--16) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DEREF_COMPRESS_EXEC (17--21) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
        REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
        DC_PRESERVE_MEM_TAC;
        (* ~(nxt = root): check trail capacity *)
        ASM_CASES_TAC `val (captrail:int64) <= ntrail` THENL [
          (* Trail full -> return TC_NEED_TRAIL (-4) *)
          REWRITE_TAC[deref_compress_aux; LET_DEF; LET_END_DEF] THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
          ABBREV_TAC `pc_dc = pc + 0x135` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dc + 0x22)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`]; ALL_TAC] THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN STRIP_TAC THEN
          FIRST_ASSUM (fun th ->
            if is_forall (concl th) && can (find_term ((=) `40`)) (concl th)
            then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `(val_fn:int32->int64) (cur:int32) = idx`]
                   (MP (SPEC `cur:int32` th) (ASSUME `val (cur:int32) < nnodes`)))
            else fail()) THEN
          ABBREV_TAC `node_c:int64 = word_add nodes (word (40 * val (cur:int32)))` THEN
          FIRST_ASSUM (fun th ->
            if is_forall (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th)
            then ASSUME_TAC (REWRITE_RULE[ASSUME `(bind_fn:int64->int32) (idx:int64) = nxt`]
                   (MP (SPEC `idx:int64` th) (ASSUME `val (idx:int64) < val (capbind:int32)`)))
            else fail()) THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (3--6) THEN
          NORMALIZE_REG_TAC `read RDX s6` [WORD_ZX_32_64_32; WORD_40_MUL_ZX; ASSUME `word_add nodes (word (40 * val (cur:int32))) = (node_c:int64)`] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (7--9) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (10--14) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (15--16) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (17--19) THEN
          SUBGOAL_THEN `val (word ntrail:int64) = ntrail` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
           MP_TAC (ISPEC `captrail:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LE] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DEREF_COMPRESS_EXEC (20--25) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
          REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
          DC_PRESERVE_MEM_TAC;
          (* Trail has space: write trail[ntrail] = (idx, nxt), ntrail++, bind[idx] = root, loop to nxt *)
          ABBREV_TAC `ts1 = (\i:num. if i = ntrail then (word_zx (idx:int64):int32) else ts i)` THEN
          ABBREV_TAC `to1 = (\i:num. if i = ntrail then (nxt:int32) else to i)` THEN
          ABBREV_TAC `bind1 = (\u:int64. if u = idx then (root:int32) else bind_fn u)` THEN
          REWRITE_TAC[deref_compress_aux; LET_DEF; LET_END_DEF] THEN
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x157`
           `\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RSP s = word_sub stackpointer (word 24) /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = saved_rbx /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = saved_r12 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = saved_r13 /\
                read RBX s = vm /\
                read R8 s = nodes /\
                read RSI s = word_zx (nxt:int32) /\
                read R13 s = word_zx (root:int32) /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word (SUC ntrail) /\
                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind1 env_fn argv_fn s /\
                trail_mem trail (SUC ntrail) ts1 to1 s` THEN
          CONJ_TAC THENL [
            FIRST_ASSUM (STRIP_ASSUME_TAC o
              REWRITE_RULE[deref_compress_nonoverlap; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `deref_compress_nonoverlap`)) (concl th))) THEN
            EVERY_ASSUM (fun th ->
              if can (MATCH_MP DEREF_COMPRESS_NONOVERLAP_SLICE) th
              then ASSUME_TAC (MATCH_MP DEREF_COMPRESS_NONOVERLAP_SLICE th)
              else ALL_TAC) THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
            ABBREV_TAC `pc_dc = pc + 0x135` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_dc + 0x22)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`]; ALL_TAC] THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN STRIP_TAC THEN
            FIRST_ASSUM (fun th ->
              if is_forall (concl th) && can (find_term ((=) `40`)) (concl th)
              then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `(val_fn:int32->int64) (cur:int32) = idx`]
                     (MP (SPEC `cur:int32` th) (ASSUME `val (cur:int32) < nnodes`)))
              else fail()) THEN
            ABBREV_TAC `node_c:int64 = word_add nodes (word (40 * val (cur:int32)))` THEN
            FIRST_ASSUM (fun th ->
              if is_forall (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th)
              then ASSUME_TAC (REWRITE_RULE[ASSUME `(bind_fn:int64->int32) (idx:int64) = nxt`]
                     (MP (SPEC `idx:int64` th) (ASSUME `val (idx:int64) < val (capbind:int32)`)))
              else fail()) THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (3--6) THEN
            NORMALIZE_REG_TAC `read RDX s6` [WORD_ZX_32_64_32; WORD_40_MUL_ZX; ASSUME `word_add nodes (word (40 * val (cur:int32))) = (node_c:int64)`] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (7--9) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (10--14) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (15--16) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (17--19) THEN
            SUBGOAL_THEN `val (word ntrail:int64) = ntrail` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
           MP_TAC (ISPEC `captrail:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LE] THEN
            SUBGOAL_THEN `4 * val (idx:int64) + 4 <= 4 * val (capbind:int32) /\
                          8 * ntrail + 4 <= 8 * val (captrail:int64) /\
                          (8 * ntrail + 4) + 4 <= 8 * val captrail /\
                          nonoverlapping (word (pc_dc):int64, 224) (word_add trail (word (8 * ntrail)):int64, 4) /\
                          nonoverlapping (word (pc_dc):int64, 224) (word_add trail (word (8 * ntrail + 4)):int64, 4) /\
                          nonoverlapping (word (pc_dc):int64, 224) (word_add bind_p (word (4 * val (idx:int64))):int64, 4) /\
                          nonoverlapping (word_add trail (word (8 * ntrail)):int64, 4) (word_add trail (word (8 * ntrail + 4)):int64, 4)`
              STRIP_ASSUME_TAC THENL
            [EXPAND_TAC "pc_dc" THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (20--27) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32;
                            WORD_ZX_32_64_32; GSYM WORD_ADD; WORD_ADD_ADD_NORM] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[GSYM WORD_ADD; ADD1] THEN REFL_TAC THEN NO_TAC) THEN
            TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (EXPAND_TAC "bind1" THEN MATCH_MP_TAC VM_DAG_MEM_UPDATE_BIND THEN
                 EXISTS_TAC `s0:x86state` THEN
                 REPEAT CONJ_TAC THEN
                 TRY (ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                 TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THENL [
                   X_GEN_TAC `u:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
                   SUBGOAL_THEN `40 * val (u:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                   X_GEN_TAC `k2:int64` THEN STRIP_TAC THEN
                   SUBGOAL_THEN `nonoverlapping (word_add bind_p (word (4 * val (k2:int64))):int64, 4)
                                                (word_add bind_p (word (4 * val (idx:int64))):int64, 4)`
                     ASSUME_TAC THENL
                   [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capbind:int32)` THEN
                    ASM_REWRITE_TAC[VAL_EQ] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                   SUBGOAL_THEN `4 * val (k2:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                   X_GEN_TAC `k2:int64` THEN DISCH_TAC THEN
                   SUBGOAL_THEN `4 * val (k2:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                   X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
                   SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
                 ] THEN NO_TAC) THEN
            TRY (EXPAND_TAC "ts1" THEN EXPAND_TAC "to1" THEN
                 MATCH_MP_TAC TRAIL_MEM_APPEND THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32;
                                 WORD_ZX_32_64_32; GSYM WORD_ADD; WORD_ADD_ADD_NORM] THEN
                 REPEAT CONJ_TAC THEN
                 TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                 X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                 SUBGOAL_THEN `nonoverlapping (word_add trail (word (8 * i)):int64, 4)
                                              (word_add trail (word (8 * ntrail)):int64, 4) /\
                               nonoverlapping (word_add trail (word (8 * i)):int64, 4)
                                              (word_add trail (word (8 * ntrail + 4)):int64, 4) /\
                               nonoverlapping (word_add trail (word (8 * i + 4)):int64, 4)
                                              (word_add trail (word (8 * ntrail)):int64, 4) /\
                               nonoverlapping (word_add trail (word (8 * i + 4)):int64, 4)
                                              (word_add trail (word (8 * ntrail + 4)):int64, 4) /\
                               8 * i + 4 <= 8 * val (captrail:int64) /\
                               (8 * i + 4) + 4 <= 8 * val captrail`
                   STRIP_ASSUME_TAC THENL
                 [REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                 CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
            TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);
            (* Invoke IH at k with nxt, bind1, SUC ntrail, ts1, to1 *)
            ABBREV_TAC `next1 = deref_next kind_fn val_fn bind1 env_fn capbind capenv` THEN
            MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                           `bind_fn:int64->int32`; `env_fn:int64->int32`;
                           `capbind:int32`; `capenv:int32`; `cur:int32`; `SUC k`; `root:int32`]
                          DEREF_CHAIN_TAIL_UNCHANGED_VAR) THEN
            REWRITE_TAC[LET_DEF; LET_END_DEF; SUC_SUB1] THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[LT_0] THEN
              UNDISCH_TAC `(next:int32->int32) (deref_at next cur (SUC k)) = word 0` THEN
              ASM_SIMP_TAC[];
              REWRITE_TAC[ASSUME `(val_fn:int32->int64) cur = idx`] THEN
              SUBST1_TAC (ASSUME `(\u:int64. if u = idx then (root:int32) else bind_fn u) = bind1`) THEN
              REWRITE_TAC[ASSUME `deref_next kind_fn val_fn bind_fn env_fn capbind capenv = next`;
                          ASSUME `deref_next kind_fn val_fn bind1 env_fn capbind capenv = next1`;
                          ASSUME `(next:int32->int32) cur = nxt`] THEN
              DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "h_tail_next") (LABEL_TAC "h_tail_at"))
            ] THEN
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`; `trail:int64`;
               `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
               `root:int32`; `nxt:int32`; `bind1:int64->int32`; `env_fn:int64->int32`;
               `SUC ntrail`; `ts1:num->int32`; `to1:num->int32`;
               `saved_rbx:int64`; `saved_r12:int64`; `saved_r13:int64`;
               `stackpointer:int64`; `returnaddress:int64`]) THEN
            REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
            REWRITE_TAC[ASSUME `deref_next kind_fn val_fn bind1 env_fn capbind capenv = next1`] THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [
                ASM_ARITH_TAC;
                FIRST_X_ASSUM (MP_TAC o SPEC `1` o check (fun th ->
                  is_forall (concl th) && is_imp (snd (dest_forall (concl th))) &&
                  can (find_term ((=) `nnodes:num`)) (concl th))) THEN
                REWRITE_TAC[ONE; LE_SUC; LE_0; deref_at] THEN ASM_SIMP_TAC[];
                X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                SUBGOAL_THEN `deref_at (next1:int32->int32) nxt i = deref_at next cur (SUC i)` SUBST1_TAC THENL
                [USE_THEN "h_tail_at" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
                SUBGOAL_THEN `(next1:int32->int32) (deref_at next cur (SUC i)) = next (deref_at next cur (SUC i))` SUBST1_TAC THENL
                [USE_THEN "h_tail_next" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
                FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
                SUBGOAL_THEN `deref_at (next1:int32->int32) nxt k = deref_at next cur (SUC k)` SUBST1_TAC THENL
                [USE_THEN "h_tail_at" MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
                SUBGOAL_THEN `(next1:int32->int32) (deref_at next cur (SUC k)) = next (deref_at next cur (SUC k))` SUBST1_TAC THENL
                [USE_THEN "h_tail_next" MATCH_MP_TAC THEN ARITH_TAC; ASM_REWRITE_TAC[]];
                USE_THEN "h_tail_at" (MP_TAC o SPEC `k:num`) THEN
                ASM_SIMP_TAC[LE_REFL];
                X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                SUBGOAL_THEN `deref_at (next1:int32->int32) nxt i = deref_at next cur (SUC i)` SUBST1_TAC THENL
                [USE_THEN "h_tail_at" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC
              ];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
              ]
            ]
          ]
        ]
      ];
      (* KIND_LOCAL *)
      MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`;
                     `capbind:int32`; `capenv:int32`; `cur:int32`; `next (cur:int32):int32`]
                    DEREF_NEXT_NZ_LOCAL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ABBREV_TAC `idx = (val_fn:int32->int64) (cur:int32)` THEN
      ABBREV_TAC `nxt = (next:int32->int32) (cur:int32)` THEN
      SUBGOAL_THEN `(env_fn:int64->int32) (idx:int64) = (nxt:int32)` ASSUME_TAC THENL
      [MAP_EVERY EXPAND_TAC ["idx"; "nxt"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `nxt:int32 = root` THENL [
        (* nxt = root (length-1 remaining hop): 0 trail writes, exit to .Ldc_ok *)
        SUBGOAL_THEN `~(root:int32 = word 0)` ASSUME_TAC THENL
        [UNDISCH_TAC `~(nxt:int32 = word 0)` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[deref_compress_aux; LET_DEF; LET_END_DEF] THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
        ABBREV_TAC `pc_dc = pc + 0x135` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dc + 0x22)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`]; ALL_TAC] THEN
        FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN STRIP_TAC THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && can (find_term ((=) `40`)) (concl th)
          then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `(val_fn:int32->int64) (cur:int32) = idx`]
                 (MP (SPEC `cur:int32` th) (ASSUME `val (cur:int32) < nnodes`)))
          else fail()) THEN
        ABBREV_TAC `node_c:int64 = word_add nodes (word (40 * val (cur:int32)))` THEN
        FIRST_ASSUM (fun th ->
          if is_forall (concl th) && can (find_term ((=) `env_p:int64`)) (concl th)
          then ASSUME_TAC (REWRITE_RULE[ASSUME `(env_fn:int64->int32) (idx:int64) = nxt`]
                 (MP (SPEC `idx:int64` th) (ASSUME `val (idx:int64) < val (capenv:int32)`)))
          else fail()) THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (3--6) THEN
        NORMALIZE_REG_TAC `read RDX s6` [WORD_ZX_32_64_32; WORD_40_MUL_ZX; ASSUME `word_add nodes (word (40 * val (cur:int32))) = (node_c:int64)`] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (7--9) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (10--11) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_4] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (12--16) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (17--18) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DEREF_COMPRESS_EXEC (19--23) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
        REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
        DC_PRESERVE_MEM_TAC;
        (* ~(nxt = root): check trail capacity *)
        ASM_CASES_TAC `val (captrail:int64) <= ntrail` THENL [
          REWRITE_TAC[deref_compress_aux; LET_DEF; LET_END_DEF] THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
          ABBREV_TAC `pc_dc = pc + 0x135` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dc + 0x22)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`]; ALL_TAC] THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN STRIP_TAC THEN
          FIRST_ASSUM (fun th ->
            if is_forall (concl th) && can (find_term ((=) `40`)) (concl th)
            then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `(val_fn:int32->int64) (cur:int32) = idx`]
                   (MP (SPEC `cur:int32` th) (ASSUME `val (cur:int32) < nnodes`)))
            else fail()) THEN
          ABBREV_TAC `node_c:int64 = word_add nodes (word (40 * val (cur:int32)))` THEN
          FIRST_ASSUM (fun th ->
            if is_forall (concl th) && can (find_term ((=) `env_p:int64`)) (concl th)
            then ASSUME_TAC (REWRITE_RULE[ASSUME `(env_fn:int64->int32) (idx:int64) = nxt`]
                   (MP (SPEC `idx:int64` th) (ASSUME `val (idx:int64) < val (capenv:int32)`)))
            else fail()) THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (3--6) THEN
          NORMALIZE_REG_TAC `read RDX s6` [WORD_ZX_32_64_32; WORD_40_MUL_ZX; ASSUME `word_add nodes (word (40 * val (cur:int32))) = (node_c:int64)`] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (7--9) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (10--11) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_4] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (12--16) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (17--18) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (19--21) THEN
          SUBGOAL_THEN `val (word ntrail:int64) = ntrail` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
           MP_TAC (ISPEC `captrail:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LE] THEN
          X86_STEPS_NORM_TAC TCALC_X86_DEREF_COMPRESS_EXEC (22--27) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
          REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
          DC_PRESERVE_MEM_TAC;
          (* Trail has space: write trail[ntrail] = (idx | 0x80000000, nxt), ntrail++, env[idx] = root, loop *)
          ABBREV_TAC `ts1 = (\i:num. if i = ntrail then word_or (word_zx (idx:int64):int32) (word 0x80000000) else ts i)` THEN
          ABBREV_TAC `to1 = (\i:num. if i = ntrail then (nxt:int32) else to i)` THEN
          ABBREV_TAC `env1 = (\u:int64. if u = idx then (root:int32) else env_fn u)` THEN
          REWRITE_TAC[deref_compress_aux; LET_DEF; LET_END_DEF] THEN
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x157`
           `\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RSP s = word_sub stackpointer (word 24) /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = saved_rbx /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = saved_r12 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = saved_r13 /\
                read RBX s = vm /\
                read R8 s = nodes /\
                read RSI s = word_zx (nxt:int32) /\
                read R13 s = word_zx (root:int32) /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word (SUC ntrail) /\
                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env1 argv_fn s /\
                trail_mem trail (SUC ntrail) ts1 to1 s` THEN
          CONJ_TAC THENL [
            FIRST_ASSUM (STRIP_ASSUME_TAC o
              REWRITE_RULE[deref_compress_nonoverlap; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `deref_compress_nonoverlap`)) (concl th))) THEN
            EVERY_ASSUM (fun th ->
              if can (MATCH_MP DEREF_COMPRESS_NONOVERLAP_SLICE) th
              then ASSUME_TAC (MATCH_MP DEREF_COMPRESS_NONOVERLAP_SLICE th)
              else ALL_TAC) THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
            ABBREV_TAC `pc_dc = pc + 0x135` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_dc + 0x22)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`]; ALL_TAC] THEN
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN STRIP_TAC THEN
            FIRST_ASSUM (fun th ->
              if is_forall (concl th) && can (find_term ((=) `40`)) (concl th)
              then STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `(val_fn:int32->int64) (cur:int32) = idx`]
                     (MP (SPEC `cur:int32` th) (ASSUME `val (cur:int32) < nnodes`)))
              else fail()) THEN
            ABBREV_TAC `node_c:int64 = word_add nodes (word (40 * val (cur:int32)))` THEN
            FIRST_ASSUM (fun th ->
              if is_forall (concl th) && can (find_term ((=) `env_p:int64`)) (concl th)
              then ASSUME_TAC (REWRITE_RULE[ASSUME `(env_fn:int64->int32) (idx:int64) = nxt`]
                     (MP (SPEC `idx:int64` th) (ASSUME `val (idx:int64) < val (capenv:int32)`)))
              else fail()) THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (3--6) THEN
            NORMALIZE_REG_TAC `read RDX s6` [WORD_ZX_32_64_32; WORD_40_MUL_ZX; ASSUME `word_add nodes (word (40 * val (cur:int32))) = (node_c:int64)`] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (7--9) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_3] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (10--11) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_SUB_ZX_BYTE_4] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (12--16) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (17--18) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (19--21) THEN
            SUBGOAL_THEN `val (word ntrail:int64) = ntrail` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
           MP_TAC (ISPEC `captrail:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LE] THEN
            SUBGOAL_THEN `4 * val (idx:int64) + 4 <= 4 * val (capenv:int32) /\
                          8 * ntrail + 4 <= 8 * val (captrail:int64) /\
                          (8 * ntrail + 4) + 4 <= 8 * val captrail /\
                          nonoverlapping (word (pc_dc):int64, 224) (word_add trail (word (8 * ntrail)):int64, 4) /\
                          nonoverlapping (word (pc_dc):int64, 224) (word_add trail (word (8 * ntrail + 4)):int64, 4) /\
                          nonoverlapping (word (pc_dc):int64, 224) (word_add env_p (word (4 * val (idx:int64))):int64, 4) /\
                          nonoverlapping (word_add trail (word (8 * ntrail)):int64, 4) (word_add trail (word (8 * ntrail + 4)):int64, 4)`
              STRIP_ASSUME_TAC THENL
            [EXPAND_TAC "pc_dc" THEN REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (22--31) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32;
                            WORD_ZX_32_64_32; GSYM WORD_ADD; WORD_ADD_ADD_NORM] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`] THEN NO_TAC) THEN
            TRY (REWRITE_TAC[GSYM WORD_ADD; ADD1] THEN REFL_TAC THEN NO_TAC) THEN
            TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (EXPAND_TAC "env1" THEN MATCH_MP_TAC VM_DAG_MEM_UPDATE_ENV THEN
                 EXISTS_TAC `s0:x86state` THEN
                 REPEAT CONJ_TAC THEN
                 TRY (ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                 TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THENL [
                   X_GEN_TAC `u:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
                   SUBGOAL_THEN `40 * val (u:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                   X_GEN_TAC `k2:int64` THEN DISCH_TAC THEN
                   SUBGOAL_THEN `4 * val (k2:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                   X_GEN_TAC `k2:int64` THEN STRIP_TAC THEN
                   SUBGOAL_THEN `nonoverlapping (word_add env_p (word (4 * val (k2:int64))):int64, 4)
                                                (word_add env_p (word (4 * val (idx:int64))):int64, 4)`
                     ASSUME_TAC THENL
                   [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capenv:int32)` THEN
                    ASM_REWRITE_TAC[VAL_EQ] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                   SUBGOAL_THEN `4 * val (k2:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                   X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
                   SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
                 ] THEN NO_TAC) THEN
            TRY (EXPAND_TAC "ts1" THEN EXPAND_TAC "to1" THEN
                 MATCH_MP_TAC TRAIL_MEM_APPEND THEN EXISTS_TAC `s0:x86state` THEN
                 ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32;
                                 WORD_ZX_32_64_32; GSYM WORD_ADD; WORD_ADD_ADD_NORM] THEN
                 REPEAT CONJ_TAC THEN
                 TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                 X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                 SUBGOAL_THEN `nonoverlapping (word_add trail (word (8 * i)):int64, 4)
                                              (word_add trail (word (8 * ntrail)):int64, 4) /\
                               nonoverlapping (word_add trail (word (8 * i)):int64, 4)
                                              (word_add trail (word (8 * ntrail + 4)):int64, 4) /\
                               nonoverlapping (word_add trail (word (8 * i + 4)):int64, 4)
                                              (word_add trail (word (8 * ntrail)):int64, 4) /\
                               nonoverlapping (word_add trail (word (8 * i + 4)):int64, 4)
                                              (word_add trail (word (8 * ntrail + 4)):int64, 4) /\
                               8 * i + 4 <= 8 * val (captrail:int64) /\
                               (8 * i + 4) + 4 <= 8 * val captrail`
                   STRIP_ASSUME_TAC THENL
                 [REPEAT CONJ_TAC THEN TRY NONOVERLAPPING_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                 CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
            TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);
            (* Invoke IH at k with nxt, env1, SUC ntrail, ts1, to1 *)
            ABBREV_TAC `next1 = deref_next kind_fn val_fn bind_fn env1 capbind capenv` THEN
            MP_TAC (SPECL [`kind_fn:int32->byte`; `val_fn:int32->int64`;
                           `bind_fn:int64->int32`; `env_fn:int64->int32`;
                           `capbind:int32`; `capenv:int32`; `cur:int32`; `SUC k`; `root:int32`]
                          DEREF_CHAIN_TAIL_UNCHANGED_LOCAL) THEN
            REWRITE_TAC[LET_DEF; LET_END_DEF; SUC_SUB1] THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[LT_0] THEN
              UNDISCH_TAC `(next:int32->int32) (deref_at next cur (SUC k)) = word 0` THEN
              ASM_SIMP_TAC[];
              REWRITE_TAC[ASSUME `(val_fn:int32->int64) cur = idx`] THEN
              SUBST1_TAC (ASSUME `(\u:int64. if u = idx then (root:int32) else env_fn u) = env1`) THEN
              REWRITE_TAC[ASSUME `deref_next kind_fn val_fn bind_fn env_fn capbind capenv = next`;
                          ASSUME `deref_next kind_fn val_fn bind_fn env1 capbind capenv = next1`;
                          ASSUME `(next:int32->int32) cur = nxt`] THEN
              DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "h_tail_next") (LABEL_TAC "h_tail_at"))
            ] THEN
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`; `trail:int64`;
               `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
               `root:int32`; `nxt:int32`; `bind_fn:int64->int32`; `env1:int64->int32`;
               `SUC ntrail`; `ts1:num->int32`; `to1:num->int32`;
               `saved_rbx:int64`; `saved_r12:int64`; `saved_r13:int64`;
               `stackpointer:int64`; `returnaddress:int64`]) THEN
            REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
            REWRITE_TAC[ASSUME `deref_next kind_fn val_fn bind_fn env1 capbind capenv = next1`] THEN
            ANTS_TAC THENL [
              ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL [
                ASM_ARITH_TAC;
                FIRST_X_ASSUM (MP_TAC o SPEC `1` o check (fun th ->
                  is_forall (concl th) && is_imp (snd (dest_forall (concl th))) &&
                  can (find_term ((=) `nnodes:num`)) (concl th))) THEN
                REWRITE_TAC[ONE; LE_SUC; LE_0; deref_at] THEN ASM_SIMP_TAC[];
                X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                SUBGOAL_THEN `deref_at (next1:int32->int32) nxt i = deref_at next cur (SUC i)` SUBST1_TAC THENL
                [USE_THEN "h_tail_at" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
                SUBGOAL_THEN `(next1:int32->int32) (deref_at next cur (SUC i)) = next (deref_at next cur (SUC i))` SUBST1_TAC THENL
                [USE_THEN "h_tail_next" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
                FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
                SUBGOAL_THEN `deref_at (next1:int32->int32) nxt k = deref_at next cur (SUC k)` SUBST1_TAC THENL
                [USE_THEN "h_tail_at" MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
                SUBGOAL_THEN `(next1:int32->int32) (deref_at next cur (SUC k)) = next (deref_at next cur (SUC k))` SUBST1_TAC THENL
                [USE_THEN "h_tail_next" MATCH_MP_TAC THEN ARITH_TAC; ASM_REWRITE_TAC[]];
                USE_THEN "h_tail_at" (MP_TAC o SPEC `k:num`) THEN
                ASM_SIMP_TAC[LE_REFL];
                X_GEN_TAC `i:num` THEN DISCH_TAC THEN
                SUBGOAL_THEN `deref_at (next1:int32->int32) nxt i = deref_at next cur (SUC i)` SUBST1_TAC THENL
                [USE_THEN "h_tail_at" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC
              ];
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

(* Main theorem for .Lderef_compress at pc + 0x135 (224B). *)
let TCALC_X86_DEREF_COMPRESS_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p trail nnodes nargv capbind capenv captrail
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn deref_d
    term bind_fn env_fn ntrail ts to stackpointer returnaddress.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     ntrail <= val captrail /\
     8 * val captrail < 2 EXP 64 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     val capbind < 2 EXP 31 /\ val capenv < 2 EXP 31 /\
     val (term:int32) < nnodes /\
     deref_compress_nonoverlap pc vm nodes argv bind_p env_p trail
                               nnodes nargv capbind capenv captrail stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x135) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = vm /\
               read ESI s = term /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail ntrail ts to s)
          (\s. let res = deref_compress_spec kind_fn val_fn capbind capenv captrail deref_d term
                                             bind_fn env_fn ntrail ts to in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RAX s = FST res /\
               read (memory :> bytes64 (word_add vm (word 112))) s = word (FST (SND (SND (SND res)))) /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn
                          (FST (SND res)) (FST (SND (SND res))) argv_fn s /\
               trail_mem trail (FST (SND (SND (SND res))))
                         (FST (SND (SND (SND (SND res)))))
                         (SND (SND (SND (SND (SND res))))) s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes64 (word_add vm (word 112))] ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 32), 32);
                      memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv);
                      memory :> bytes (trail, 8 * val captrail)] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; deref_compress_spec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
  ABBREV_TAC `d = (deref_d:int32->num) term` THEN
  ABBREV_TAC `root = deref_at next term d` THEN
  FIRST_ASSUM (MP_TAC o SPEC `term:int32` o
    CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val (root:int32) < nnodes` ASSUME_TAC THENL
  [EXPAND_TAC "root" THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  GHOST_INTRO_TAC `saved_rbx:int64` `read RBX` THEN
  GHOST_INTRO_TAC `saved_r12:int64` `read R12` THEN
  GHOST_INTRO_TAC `saved_r13:int64` `read R13` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBX` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R12` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R13` THEN
  (* Sequence 1: prologue + CALL tcalc_x86_deref (pc+0x135 -> pc+0x0) *)
  ENSURES_SEQUENCE_TAC `pc + 0x0`
   `\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
        read RSP s = word_sub stackpointer (word 32) /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0x145) /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = saved_rbx /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = saved_r12 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = saved_r13 /\
        read RBX s = vm /\
        read R12 s = word_zx (term:int32) /\
        read RDI s = vm /\
        read ESI s = term /\
        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
        trail_mem trail ntrail ts to s` THEN
  CONJ_TAC THENL [
    FIRST_ASSUM (STRIP_ASSUME_TAC o
      REWRITE_RULE[deref_compress_nonoverlap; LET_DEF; LET_END_DEF] o
      check (fun th -> can (find_term ((=) `deref_compress_nonoverlap`)) (concl th))) THEN
    EVERY_ASSUM (fun th ->
      if can (MATCH_MP DEREF_COMPRESS_NONOVERLAP_SLICE) th
      then ASSUME_TAC (MATCH_MP DEREF_COMPRESS_NONOVERLAP_SLICE th)
      else ALL_TAC) THEN
    GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
    ENSURES_INIT_TAC "s0" THEN
    EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
    ABBREV_TAC `pc_dc = pc + 0x135` THEN
    SUBGOAL_THEN `read RIP s0 = word pc_dc`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--6) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_ZX_32_64_32; ESI; READ_COMPONENT_COMPOSE; bottom_32; bottomhalf; READ_SUBWORD; WORD_SUBWORD_ZX32] THEN
    REWRITE_TAC (stack_frame_rews `32`) THEN
    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `32`)) THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_dc" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
         REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
         REPEAT CONJ_TAC THEN
         TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
         TRY (X_GEN_TAC `u:int32` THEN DISCH_TAC THEN
              SUBGOAL_THEN `40 * val (u:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
              REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
         TRY (X_GEN_TAC `k_dc:int64` THEN DISCH_TAC THEN
              SUBGOAL_THEN `4 * val (k_dc:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
         TRY (X_GEN_TAC `k_dc:int64` THEN DISCH_TAC THEN
              SUBGOAL_THEN `4 * val (k_dc:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
         TRY (X_GEN_TAC `j_dc:int32` THEN DISCH_TAC THEN
              SUBGOAL_THEN `4 * val (j_dc:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
              PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC TRAIL_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         X_GEN_TAC `i_dc:num` THEN DISCH_TAC THEN
         SUBGOAL_THEN `8 * i_dc + 4 <= 8 * val (captrail:int64) /\ (8 * i_dc + 4) + 4 <= 8 * val (captrail:int64)`
           STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
    TRY (STACK_MAYCHANGE_TAC `32` THEN NO_TAC) THEN
    TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);
    (* Sequence 2: execute tcalc_x86_deref (pc+0x0 -> pc+0x145) *)
    ENSURES_SEQUENCE_TAC `pc + 0x145`
     `\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
          read RSP s = word_sub stackpointer (word 24) /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = saved_rbx /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = saved_r12 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = saved_r13 /\
          read RBX s = vm /\
          read R12 s = word_zx (term:int32) /\
          read RAX s = word_zx (root:int32) /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          trail_mem trail ntrail ts to s` THEN
    CONJ_TAC THENL [
      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                     `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`; `term:int32`; `d:num`;
                     `word_sub stackpointer (word 32):int64`; `word (pc + 0x145):int64`]
                    TCALC_X86_DEREF_CORRECT) THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THENL [
          FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
          EXPAND_TAC "d" THEN MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
          MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
          ASM_REWRITE_TAC[]
        ];
        SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
        TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
        TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC TRAIL_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
      ];
      (* Sequence 3: compare term vs root, either exit or enter .Ldc_loop *)
      ASM_CASES_TAC `term:int32 = root` THENL [
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
        ABBREV_TAC `pc_dc = pc + 0x135` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_dc + 0x10)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 16 = pc + 325`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--3) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_DEREF_COMPRESS_EXEC (4--8) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
        REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_RULE) THEN
        DC_PRESERVE_MEM_TAC;
        ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x157`
         `\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
              read RSP s = word_sub stackpointer (word 24) /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = saved_rbx /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = saved_r12 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = saved_r13 /\
              read RBX s = vm /\
              read R8 s = nodes /\
              read RSI s = word_zx (term:int32) /\
              read R13 s = word_zx (root:int32) /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail ntrail ts to s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_DEREF_COMPRESS) THEN
          ABBREV_TAC `pc_dc = pc + 0x135` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_dc + 0x10)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 16 = pc + 325`]; ALL_TAC] THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN STRIP_TAC THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (1--3) THEN
          SUBGOAL_THEN `~(root:int32 = term)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_DEREF_COMPRESS_EXEC (4--5) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
          REPEAT CONJ_TAC THEN
          TRY (EXPAND_TAC "pc_dc" THEN REWRITE_TAC[ARITH_RULE `(pc + 309) + 34 = pc + 343`] THEN NO_TAC) THEN
          DC_PRESERVE_MEM_TAC;
          MP_TAC (SPECL [`d:num`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                         `trail:int64`; `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
                         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                         `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                         `root:int32`; `term:int32`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
                         `ntrail:num`; `ts:num->int32`; `to:num->int32`;
                         `saved_rbx:int64`; `saved_r12:int64`; `saved_r13:int64`;
                         `stackpointer:int64`; `returnaddress:int64`]
                        TCALC_X86_DEREF_COMPRESS_LOOP) THEN
          ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          ]
        ]
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_DEREF_COMPRESS_CORRECT (off=0x135, 224B, reversible path compression + DAG_WF preservation) + core ELF link\n";;

(* ========================================================================= *)
(* Part B: tcalc_x86_acyclic at core offset 0x215 (549B)                     *)
(* End-of-unification 3-color DFS cycle check over fresh trail[mark..ntrail) *)
(* ========================================================================= *)

let WORD_LT_2_31_NOBIT31 = prove
 (`!x:int32. val x < 2 EXP 31 ==> ~bit 31 x`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `bit 31 (x:int32)` THEN
  REWRITE_TAC[BIT_VAL; DIMINDEX_32; ARITH_RULE `31 < 32`] THEN
  SUBGOAL_THEN `val (x:int32) DIV 2 EXP 31 = 0` (fun h -> REWRITE_TAC[h; ODD]) THEN
  MATCH_MP_TAC DIV_LT THEN ASM_REWRITE_TAC[]);;

let WORD_AND_7FFFFFFF_NOBIT31 = prove
 (`!x:int32. ~bit 31 x ==> word_and x (word 0x7fffffff) = x`,
  BITBLAST_TAC);;

let WORD_AND_OR_BIT31_32 = prove
 (`!x:int32. word_and (word_or x (word 0x80000000)) (word 0x7fffffff) =
             word_and x (word 0x7fffffff)`,
  BITBLAST_TAC);;

let BIT31_WORD_OR_80000000 = prove
 (`!x:int32. bit 31 (word_or x (word 0x80000000))`,
  BITBLAST_TAC);;

let WORD_ZX_8_32_WORD = prove
 (`!(a:byte) n. n < 256 ==> ((word_zx a:int32 = word n) <=> (a = word n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  MP_TAC (ISPEC `a:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val (a:byte) MOD 2 EXP 32 = val a /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 8 = n`
    (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC);;

let ALL_PUSH_CHILDREN_REC = prove
 (`!cnt argv_fn args k stk P.
     ALL P stk /\ (!i. k <= i /\ i < k + cnt ==> P (argv_fn (word_add args (word i))))
     ==> ALL P (push_children_rec argv_fn args k cnt stk)`,
  INDUCT_TAC THEN REWRITE_TAC[push_children_rec] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  CONJ_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC;
   X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC]);;

let tcalc_x86_acyclic_mc =
  assert_elf_slice "tcalc_x86_acyclic_mc" tcalc_x86_core_object 0x215
[
  0x53;                                     (* 0215 (+  0x0): push   %rbx *)
  0x55;                                     (* 0216 (+  0x1): push   %rbp *)
  0x41; 0x54;                               (* 0217 (+  0x2): push   %r12 *)
  0x41; 0x55;                               (* 0219 (+  0x4): push   %r13 *)
  0x41; 0x56;                               (* 021b (+  0x6): push   %r14 *)
  0x41; 0x57;                               (* 021d (+  0x8): push   %r15 *)
  0x48; 0x83; 0xec; 0x08;                   (* 021f (+  0xa): sub    $0x8,%rsp *)
  0x48; 0x89; 0xfb;                         (* 0223 (+  0xe): mov    %rdi,%rbx *)
  0x49; 0x89; 0xf4;                         (* 0226 (+ 0x11): mov    %rsi,%r12 *)
  0x4c; 0x8b; 0x6b; 0x70;                   (* 0229 (+ 0x14): mov    0x70(%rbx),%r13 *)
  0x4d; 0x39; 0xec;                         (* 022d (+ 0x18): cmp    %r13,%r12 *)
  0x0f; 0x83; 0xd1; 0x01; 0x00; 0x00;       (* 0230 (+ 0x1b): jae    407 *)
  0x8b; 0x83; 0xa8; 0x00; 0x00; 0x00;       (* 0236 (+ 0x21): mov    0xa8(%rbx),%eax *)
  0x83; 0xf8; 0xfd;                         (* 023c (+ 0x27): cmp    $0xfffffffd,%eax *)
  0x0f; 0x83; 0xdf; 0x01; 0x00; 0x00;       (* 023f (+ 0x2a): jae    424 *)
  0x8d; 0x68; 0x01;                         (* 0245 (+ 0x30): lea    0x1(%rax),%ebp *)
  0x83; 0xc0; 0x02;                         (* 0248 (+ 0x33): add    $0x2,%eax *)
  0x89; 0x83; 0xa8; 0x00; 0x00; 0x00;       (* 024b (+ 0x36): mov    %eax,0xa8(%rbx) *)
  0x4c; 0x8b; 0x3b;                         (* 0251 (+ 0x3c): mov    (%rbx),%r15 *)
  0x4d; 0x39; 0xec;                         (* 0254 (+ 0x3f): cmp    %r13,%r12 *)
  0x0f; 0x83; 0xaa; 0x01; 0x00; 0x00;       (* 0257 (+ 0x42): jae    407 *)
  0x48; 0x8b; 0x43; 0x20;                   (* 025d (+ 0x48): mov    0x20(%rbx),%rax *)
  0x42; 0x83; 0x7c; 0xe0; 0x04; 0x00;       (* 0261 (+ 0x4c): cmpl   $0x0,0x4(%rax,%r12,8) *)
  0x0f; 0x85; 0x92; 0x01; 0x00; 0x00;       (* 0267 (+ 0x52): jne    3ff *)
  0x42; 0x8b; 0x0c; 0xe0;                   (* 026d (+ 0x58): mov    (%rax,%r12,8),%ecx *)
  0xf7; 0xc1; 0x00; 0x00; 0x00; 0x80;       (* 0271 (+ 0x5c): test   $0x80000000,%ecx *)
  0x75; 0x09;                               (* 0277 (+ 0x62): jne    282 *)
  0x48; 0x8b; 0x43; 0x10;                   (* 0279 (+ 0x64): mov    0x10(%rbx),%rax *)
  0x8b; 0x34; 0x88;                         (* 027d (+ 0x68): mov    (%rax,%rcx,4),%esi *)
  0xeb; 0x0d;                               (* 0280 (+ 0x6b): jmp    28f *)
  0x81; 0xe1; 0xff; 0xff; 0xff; 0x7f;       (* 0282 (+ 0x6d): and    $0x7fffffff,%ecx *)
  0x48; 0x8b; 0x43; 0x18;                   (* 0288 (+ 0x73): mov    0x18(%rbx),%rax *)
  0x8b; 0x34; 0x88;                         (* 028c (+ 0x77): mov    (%rax,%rcx,4),%esi *)
  0x85; 0xf6;                               (* 028f (+ 0x7a): test   %esi,%esi *)
  0x0f; 0x84; 0x68; 0x01; 0x00; 0x00;       (* 0291 (+ 0x7c): je     3ff *)
  0x48; 0x89; 0xdf;                         (* 0297 (+ 0x82): mov    %rbx,%rdi *)
  0xe8; 0x61; 0xfd; 0xff; 0xff;             (* 029a (+ 0x85): call   0 <tcalc_x86_deref> *)
  0x89; 0xc1;                               (* 029f (+ 0x8a): mov    %eax,%ecx *)
  0x48; 0x8d; 0x14; 0x89;                   (* 02a1 (+ 0x8c): lea    (%rcx,%rcx,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                   (* 02a5 (+ 0x90): shl    $0x3,%rdx *)
  0x4c; 0x01; 0xfa;                         (* 02a9 (+ 0x94): add    %r15,%rdx *)
  0xf6; 0x42; 0x01; 0x03;                   (* 02ac (+ 0x97): testb  $0x3,0x1(%rdx) *)
  0x0f; 0x84; 0x49; 0x01; 0x00; 0x00;       (* 02b0 (+ 0x9b): je     3ff *)
  0x44; 0x8b; 0x83; 0xa8; 0x00; 0x00; 0x00; (* 02b6 (+ 0xa1): mov    0xa8(%rbx),%r8d *)
  0x4c; 0x8b; 0x4b; 0x28;                   (* 02bd (+ 0xa8): mov    0x28(%rbx),%r9 *)
  0x45; 0x39; 0x04; 0x89;                   (* 02c1 (+ 0xac): cmp    %r8d,(%r9,%rcx,4) *)
  0x0f; 0x84; 0x34; 0x01; 0x00; 0x00;       (* 02c5 (+ 0xb0): je     3ff *)
  0x44; 0x0f; 0xb6; 0x02;                   (* 02cb (+ 0xb6): movzbl (%rdx),%r8d *)
  0x41; 0x83; 0xf8; 0x00;                   (* 02cf (+ 0xba): cmp    $0x0,%r8d *)
  0x74; 0x0a;                               (* 02d3 (+ 0xbe): je     2df *)
  0x41; 0x83; 0xf8; 0x08;                   (* 02d5 (+ 0xc0): cmp    $0x8,%r8d *)
  0x0f; 0x85; 0x20; 0x01; 0x00; 0x00;       (* 02d9 (+ 0xc4): jne    3ff *)
  0x48; 0x83; 0xbb; 0x80; 0x00; 0x00; 0x00; 0x01; (* 02df (+ 0xca): cmpq $0x1,0x80(%rbx) *)
  0x0f; 0x82; 0x2e; 0x01; 0x00; 0x00;       (* 02e7 (+ 0xd2): jb     41b *)
  0x48; 0x8b; 0x43; 0x30;                   (* 02ed (+ 0xd8): mov    0x30(%rbx),%rax *)
  0x89; 0x08;                               (* 02f1 (+ 0xdc): mov    %ecx,(%rax) *)
  0x49; 0xc7; 0xc6; 0x01; 0x00; 0x00; 0x00; (* 02f3 (+ 0xde): mov    $0x1,%r14 *)
  0x4d; 0x85; 0xf6;                         (* 02fa (+ 0xe5): test   %r14,%r14 *)
  0x0f; 0x84; 0xfc; 0x00; 0x00; 0x00;       (* 02fd (+ 0xe8): je     3ff *)
  0x83; 0xbb; 0xb0; 0x00; 0x00; 0x00; 0x00; (* 0303 (+ 0xee): cmpl   $0x0,0xb0(%rbx) *)
  0x74; 0x1a;                               (* 030a (+ 0xf5): je     326 *)
  0x48; 0x8b; 0x83; 0x90; 0x00; 0x00; 0x00; (* 030c (+ 0xf7): mov    0x90(%rbx),%rax *)
  0x48; 0x85; 0xc0;                         (* 0313 (+ 0xfe): test   %rax,%rax *)
  0x0f; 0x84; 0xf6; 0x00; 0x00; 0x00;       (* 0316 (+0x101): je     412 *)
  0x48; 0xff; 0xc8;                         (* 031c (+0x107): dec    %rax *)
  0x48; 0x89; 0x83; 0x90; 0x00; 0x00; 0x00; (* 031f (+0x10a): mov    %rax,0x90(%rbx) *)
  0x49; 0xff; 0xce;                         (* 0326 (+0x111): dec    %r14 *)
  0x48; 0x8b; 0x43; 0x30;                   (* 0329 (+0x114): mov    0x30(%rbx),%rax *)
  0x42; 0x8b; 0x34; 0xb0;                   (* 032d (+0x118): mov    (%rax,%r14,4),%esi *)
  0xf7; 0xc6; 0x00; 0x00; 0x00; 0x80;       (* 0331 (+0x11c): test   $0x80000000,%esi *)
  0x74; 0x16;                               (* 0337 (+0x122): je     34f *)
  0x81; 0xe6; 0xff; 0xff; 0xff; 0x7f;       (* 0339 (+0x124): and    $0x7fffffff,%esi *)
  0x8b; 0x83; 0xa8; 0x00; 0x00; 0x00;       (* 033f (+0x12a): mov    0xa8(%rbx),%eax *)
  0x4c; 0x8b; 0x43; 0x28;                   (* 0345 (+0x130): mov    0x28(%rbx),%r8 *)
  0x41; 0x89; 0x04; 0xb0;                   (* 0349 (+0x134): mov    %eax,(%r8,%rsi,4) *)
  0xeb; 0xab;                               (* 034d (+0x138): jmp    2fa *)
  0x48; 0x89; 0xdf;                         (* 034f (+0x13a): mov    %rbx,%rdi *)
  0xe8; 0xa9; 0xfc; 0xff; 0xff;             (* 0352 (+0x13d): call   0 <tcalc_x86_deref> *)
  0x89; 0xc1;                               (* 0357 (+0x142): mov    %eax,%ecx *)
  0x48; 0x8d; 0x14; 0x89;                   (* 0359 (+0x144): lea    (%rcx,%rcx,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                   (* 035d (+0x148): shl    $0x3,%rdx *)
  0x4c; 0x01; 0xfa;                         (* 0361 (+0x14c): add    %r15,%rdx *)
  0xf6; 0x42; 0x01; 0x03;                   (* 0364 (+0x14f): testb  $0x3,0x1(%rdx) *)
  0x74; 0x90;                               (* 0368 (+0x153): je     2fa *)
  0x4c; 0x8b; 0x43; 0x28;                   (* 036a (+0x155): mov    0x28(%rbx),%r8 *)
  0x45; 0x8b; 0x0c; 0x88;                   (* 036e (+0x159): mov    (%r8,%rcx,4),%r9d *)
  0x44; 0x3b; 0x8b; 0xa8; 0x00; 0x00; 0x00; (* 0372 (+0x15d): cmp    0xa8(%rbx),%r9d *)
  0x0f; 0x84; 0x7b; 0xff; 0xff; 0xff;       (* 0379 (+0x164): je     2fa *)
  0x41; 0x39; 0xe9;                         (* 037f (+0x16a): cmp    %ebp,%r9d *)
  0x0f; 0x84; 0x86; 0x00; 0x00; 0x00;       (* 0382 (+0x16d): je     40e *)
  0x44; 0x0f; 0xb6; 0x0a;                   (* 0388 (+0x173): movzbl (%rdx),%r9d *)
  0x41; 0x83; 0xf9; 0x00;                   (* 038c (+0x177): cmp    $0x0,%r9d *)
  0x74; 0x15;                               (* 0390 (+0x17b): je     3a7 *)
  0x41; 0x83; 0xf9; 0x08;                   (* 0392 (+0x17d): cmp    $0x8,%r9d *)
  0x74; 0x0f;                               (* 0396 (+0x181): je     3a7 *)
  0x8b; 0x83; 0xa8; 0x00; 0x00; 0x00;       (* 0398 (+0x183): mov    0xa8(%rbx),%eax *)
  0x41; 0x89; 0x04; 0x88;                   (* 039e (+0x189): mov    %eax,(%r8,%rcx,4) *)
  0xe9; 0x53; 0xff; 0xff; 0xff;             (* 03a2 (+0x18d): jmp    2fa *)
  0x44; 0x8b; 0x4a; 0x04;                   (* 03a7 (+0x192): mov    0x4(%rdx),%r9d *)
  0x4b; 0x8d; 0x44; 0x0e; 0x01;             (* 03ab (+0x196): lea    0x1(%r14,%r9,1),%rax *)
  0x48; 0x3b; 0x83; 0x80; 0x00; 0x00; 0x00; (* 03b0 (+0x19b): cmp    0x80(%rbx),%rax *)
  0x77; 0x62;                               (* 03b7 (+0x1a2): ja     41b *)
  0x41; 0x89; 0x2c; 0x88;                   (* 03b9 (+0x1a4): mov    %ebp,(%r8,%rcx,4) *)
  0x4c; 0x8b; 0x5b; 0x30;                   (* 03bd (+0x1a8): mov    0x30(%rbx),%r11 *)
  0x81; 0xc9; 0x00; 0x00; 0x00; 0x80;       (* 03c1 (+0x1ac): or     $0x80000000,%ecx *)
  0x43; 0x89; 0x0c; 0xb3;                   (* 03c7 (+0x1b2): mov    %ecx,(%r11,%r14,4) *)
  0x49; 0xff; 0xc6;                         (* 03cb (+0x1b6): inc    %r14 *)
  0x45; 0x85; 0xc9;                         (* 03ce (+0x1b9): test   %r9d,%r9d *)
  0x0f; 0x84; 0x23; 0xff; 0xff; 0xff;       (* 03d1 (+0x1bc): je     2fa *)
  0x45; 0x89; 0xc8;                         (* 03d7 (+0x1c2): mov    %r9d,%r8d *)
  0x44; 0x8b; 0x4a; 0x08;                   (* 03da (+0x1c5): mov    0x8(%rdx),%r9d *)
  0x4c; 0x8b; 0x53; 0x08;                   (* 03de (+0x1c9): mov    0x8(%rbx),%r10 *)
  0x31; 0xc9;                               (* 03e2 (+0x1cd): xor    %ecx,%ecx *)
  0x41; 0x8d; 0x04; 0x09;                   (* 03e4 (+0x1cf): lea    (%r9,%rcx,1),%eax *)
  0x41; 0x8b; 0x04; 0x82;                   (* 03e8 (+0x1d3): mov    (%r10,%rax,4),%eax *)
  0x43; 0x89; 0x04; 0xb3;                   (* 03ec (+0x1d7): mov    %eax,(%r11,%r14,4) *)
  0x49; 0xff; 0xc6;                         (* 03f0 (+0x1db): inc    %r14 *)
  0xff; 0xc1;                               (* 03f3 (+0x1de): inc    %ecx *)
  0x44; 0x39; 0xc1;                         (* 03f5 (+0x1e0): cmp    %r8d,%ecx *)
  0x72; 0xea;                               (* 03f8 (+0x1e3): jb     3e4 *)
  0xe9; 0xfb; 0xfe; 0xff; 0xff;             (* 03fa (+0x1e5): jmp    2fa *)
  0x49; 0xff; 0xc4;                         (* 03ff (+0x1ea): inc    %r12 *)
  0xe9; 0x4d; 0xfe; 0xff; 0xff;             (* 0402 (+0x1ed): jmp    254 *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 0407 (+0x1f2): mov    $0x1,%eax *)
  0xeb; 0x1d;                               (* 040c (+0x1f7): jmp    42b *)
  0x31; 0xc0;                               (* 040e (+0x1f9): xor    %eax,%eax *)
  0xeb; 0x19;                               (* 0410 (+0x1fb): jmp    42b *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* 0412 (+0x1fd): mov    $-2,%rax *)
  0xeb; 0x10;                               (* 0419 (+0x204): jmp    42b *)
  0x48; 0xc7; 0xc0; 0xfd; 0xff; 0xff; 0xff; (* 041b (+0x206): mov    $-3,%rax *)
  0xeb; 0x07;                               (* 0422 (+0x20d): jmp    42b *)
  0x48; 0xc7; 0xc0; 0xfa; 0xff; 0xff; 0xff; (* 0424 (+0x20f): mov    $-6,%rax *)
  0x48; 0x83; 0xc4; 0x08;                   (* 042b (+0x216): add    $0x8,%rsp *)
  0x41; 0x5f;                               (* 042f (+0x21a): pop    %r15 *)
  0x41; 0x5e;                               (* 0431 (+0x21c): pop    %r14 *)
  0x41; 0x5d;                               (* 0433 (+0x21e): pop    %r13 *)
  0x41; 0x5c;                               (* 0435 (+0x220): pop    %r12 *)
  0x5d;                                     (* 0437 (+0x222): pop    %rbp *)
  0x5b;                                     (* 0438 (+0x223): pop    %rbx *)
  0xc3                                      (* 0439 (+0x224): ret *)
];;

let TCALC_X86_ACYCLIC_EXEC = X86_MK_EXEC_RULE tcalc_x86_acyclic_mc;;
let BYTES_LOADED_CORE_ACYCLIC =
  prove_core_slice_loaded 0x215 tcalc_x86_acyclic_mc;;

(* Non-overlap predicate for tcalc_x86_acyclic (matches unify_nonoverlap at sp - 80). *)
let acyclic_nonoverlap = new_definition
 `acyclic_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                     (bind_p:int64) (env_p:int64) (trail:int64)
                     (seen:int64) (work:int64)
                     (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
                     (captrail:int64) (capwork:int64) (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 64), 64) in
    let sp_all = (word_sub stackpointer (word 64), 72) in
    let fuel_slot = (word_add vm (word 144), 8) in
    let sgen_slot = (word_add vm (word 168), 4) in
    let code_r = (word pc, 4793) in
    let vm_r = (vm, 232) in
    let nodes_r = (nodes, 40 * nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let trail_r = (trail, 8 * val captrail) in
    let seen_r = (seen, 4 * nnodes) in
    let work_r = (work, 4 * val capwork) in
    nonoverlapping code_r sp_frame /\ nonoverlapping code_r fuel_slot /\
    nonoverlapping code_r sgen_slot /\ nonoverlapping code_r seen_r /\
    nonoverlapping code_r work_r /\
    nonoverlapping sp_all vm_r /\ nonoverlapping sp_all nodes_r /\
    nonoverlapping sp_all argv_r /\ nonoverlapping sp_all bind_r /\
    nonoverlapping sp_all env_r /\ nonoverlapping sp_all trail_r /\
    nonoverlapping sp_all seen_r /\ nonoverlapping sp_all work_r /\
    nonoverlapping vm_r nodes_r /\ nonoverlapping vm_r argv_r /\
    nonoverlapping vm_r bind_r /\ nonoverlapping vm_r env_r /\
    nonoverlapping vm_r trail_r /\ nonoverlapping vm_r seen_r /\
    nonoverlapping vm_r work_r /\
    nonoverlapping nodes_r seen_r /\ nonoverlapping nodes_r work_r /\
    nonoverlapping argv_r seen_r /\ nonoverlapping argv_r work_r /\
    nonoverlapping bind_r seen_r /\ nonoverlapping bind_r work_r /\
    nonoverlapping env_r seen_r /\ nonoverlapping env_r work_r /\
    nonoverlapping trail_r seen_r /\ nonoverlapping trail_r work_r /\
    nonoverlapping seen_r work_r`;;

let ACYCLIC_NONOVERLAP_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0x215):int64, 549) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

(* Pure recursive specification of the inner 3-color DFS loop at .Lac_dfs (0x2fa):
   returns (rc, seen', fuel') where rc = 1 (acyclic), 0 (cycle), -2 (budget), -3 (work full). *)
let acyclic_dfs_aux = new_recursive_definition num_RECURSION
 `(acyclic_dfs_aux 0
     (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32)
     (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
     (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
     (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
     (grey:int32) (black:int32) (stk:int32 list)
     (seen_fn:int32->int32) (fuel:int64) =
     (word 0xfffffffffffffffe:int64, seen_fn, fuel)) /\
  (acyclic_dfs_aux (SUC nsteps)
     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
     capbind capenv deref_d fuel_en capwork grey black stk seen_fn fuel =
     if stk = [] then
       (word 1:int64, seen_fn, fuel)
     else if ~(fuel_en = word 0) /\ fuel = word 0 then
       (word 0xfffffffffffffffe:int64, seen_fn, fuel)
     else
       let fuel' = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
       let cur = HD stk in
       let rest = TL stk in
       if bit 31 cur then
         let u = word_and cur (word 0x7fffffff) in
         let seen' = (\v. if v = u then black else seen_fn v) in
         acyclic_dfs_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                         capbind capenv deref_d fuel_en capwork grey black rest seen' fuel'
       else
         let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
         let u = deref_at next cur (deref_d cur) in
         if word_and (flags_fn u) (word 3) = word 0 then
           acyclic_dfs_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork grey black rest seen_fn fuel'
         else if seen_fn u = black then
           acyclic_dfs_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork grey black rest seen_fn fuel'
         else if seen_fn u = grey then
           (word 0:int64, seen_fn, fuel')
         else if ~(kind_fn u = word 0) /\ ~(kind_fn u = word 8) then
           let seen' = (\v. if v = u then black else seen_fn v) in
           acyclic_dfs_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork grey black rest seen' fuel'
         else if val capwork < LENGTH rest + val (nargs_fn u) + 1 then
           (word 0xfffffffffffffffd:int64, seen_fn, fuel')
         else
           let seen' = (\v. if v = u then grey else seen_fn v) in
           let exit_u = word_or u (word 0x80000000) in
           let stk1 = CONS exit_u rest in
           let stk' = if nargs_fn u = word 0 then stk1
                      else push_children_rec argv_fn (args_fn u) 0 (val (nargs_fn u)) stk1 in
           acyclic_dfs_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork grey black stk' seen' fuel')`;;

let acyclic_dfs_halts = new_recursive_definition num_RECURSION
 `(acyclic_dfs_halts 0
     (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32)
     (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
     (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
     (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
     (grey:int32) (black:int32) (stk:int32 list)
     (seen_fn:int32->int32) (fuel:int64) <=> F) /\
  (acyclic_dfs_halts (SUC nsteps)
     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
     capbind capenv deref_d fuel_en capwork grey black stk seen_fn fuel <=>
     if stk = [] then T
     else if ~(fuel_en = word 0) /\ fuel = word 0 then T
     else
       let fuel' = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
       let cur = HD stk in
       let rest = TL stk in
       if bit 31 cur then
         let u = word_and cur (word 0x7fffffff) in
         let seen' = (\v. if v = u then black else seen_fn v) in
         acyclic_dfs_halts nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork grey black rest seen' fuel'
       else
         let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
         let u = deref_at next cur (deref_d cur) in
         if word_and (flags_fn u) (word 3) = word 0 then
           acyclic_dfs_halts nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork grey black rest seen_fn fuel'
         else if seen_fn u = black then
           acyclic_dfs_halts nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork grey black rest seen_fn fuel'
         else if seen_fn u = grey then T
         else if ~(kind_fn u = word 0) /\ ~(kind_fn u = word 8) then
           let seen' = (\v. if v = u then black else seen_fn v) in
           acyclic_dfs_halts nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork grey black rest seen' fuel'
         else if val capwork < LENGTH rest + val (nargs_fn u) + 1 then T
         else
           let seen' = (\v. if v = u then grey else seen_fn v) in
           let exit_u = word_or u (word 0x80000000) in
           let stk1 = CONS exit_u rest in
           let stk' = if nargs_fn u = word 0 then stk1
                      else push_children_rec argv_fn (args_fn u) 0 (val (nargs_fn u)) stk1 in
           acyclic_dfs_halts nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork grey black stk' seen' fuel')`;;

(* Outer trail-scan loop over trail[i .. i + cnt): returns (rc, seen', fuel'). *)
let acyclic_trail_aux = new_recursive_definition num_RECURSION
 `(acyclic_trail_aux 0
     (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32)
     (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
     (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
     (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
     (trail_slot:num->int32) (trail_old:num->int32) (acyc_d:num->num)
     (grey:int32) (black:int32) (i:num)
     (seen_fn:int32->int32) (fuel:int64) =
     (word 1:int64, seen_fn, fuel)) /\
  (acyclic_trail_aux (SUC cnt)
     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
     capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
     grey black i seen_fn fuel =
     if ~(trail_old i = word 0) then
       acyclic_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                         capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
                         grey black (SUC i) seen_fn fuel
     else
       let e = trail_slot i in
       let rhs = if ~bit 31 e then bind_fn (word_zx e)
                 else env_fn (word_zx (word_and e (word 0x7fffffff))) in
       if rhs = word 0 then
         acyclic_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
                           grey black (SUC i) seen_fn fuel
       else
         let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
         let r = deref_at next rhs (deref_d rhs) in
         if word_and (flags_fn r) (word 3) = word 0 \/
            seen_fn r = black \/
            (~(kind_fn r = word 0) /\ ~(kind_fn r = word 8)) then
           acyclic_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
                             grey black (SUC i) seen_fn fuel
         else if val capwork < 1 then
           (word 0xfffffffffffffffd:int64, seen_fn, fuel)
         else
           let dres = acyclic_dfs_aux (acyc_d i) kind_fn flags_fn nargs_fn args_fn val_fn
                                      bind_fn env_fn argv_fn capbind capenv deref_d fuel_en
                                      capwork grey black [r] seen_fn fuel in
           let drc = FST dres in
           let seen1 = FST (SND dres) in
           let fuel1 = SND (SND dres) in
           if drc = word 1 then
             acyclic_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                               capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
                               grey black (SUC i) seen1 fuel1
           else
             (drc, seen1, fuel1))`;;

let acyclic_trail_halts = new_recursive_definition num_RECURSION
 `(acyclic_trail_halts 0
     (kind_fn:int32->byte) (flags_fn:int32->byte)
     (nargs_fn:int32->int32) (args_fn:int32->int32)
     (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
     (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
     (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
     (trail_slot:num->int32) (trail_old:num->int32) (acyc_d:num->num)
     (grey:int32) (black:int32) (i:num)
     (seen_fn:int32->int32) (fuel:int64) <=> T) /\
  (acyclic_trail_halts (SUC cnt)
     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
     capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
     grey black i seen_fn fuel <=>
     if ~(trail_old i = word 0) then
       acyclic_trail_halts cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
                           grey black (SUC i) seen_fn fuel
     else
       let e = trail_slot i in
       let rhs = if ~bit 31 e then bind_fn (word_zx e)
                 else env_fn (word_zx (word_and e (word 0x7fffffff))) in
       if rhs = word 0 then
         acyclic_trail_halts cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
                             grey black (SUC i) seen_fn fuel
       else
         let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
         let r = deref_at next rhs (deref_d rhs) in
         if word_and (flags_fn r) (word 3) = word 0 \/
            seen_fn r = black \/
            (~(kind_fn r = word 0) /\ ~(kind_fn r = word 8)) then
           acyclic_trail_halts cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                               capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
                               grey black (SUC i) seen_fn fuel
         else if val capwork < 1 then T
         else
           acyclic_dfs_halts (acyc_d i) kind_fn flags_fn nargs_fn args_fn val_fn
                             bind_fn env_fn argv_fn capbind capenv deref_d fuel_en
                             capwork grey black [r] seen_fn fuel /\
           let dres = acyclic_dfs_aux (acyc_d i) kind_fn flags_fn nargs_fn args_fn val_fn
                                      bind_fn env_fn argv_fn capbind capenv deref_d fuel_en
                                      capwork grey black [r] seen_fn fuel in
           let drc = FST dres in
           let seen1 = FST (SND dres) in
           let fuel1 = SND (SND dres) in
           if drc = word 1 then
             acyclic_trail_halts cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                 capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
                                 grey black (SUC i) seen1 fuel1
           else T)`;;

(* Top-level specification of tcalc_x86_acyclic: returns 4-tuple (rc, seengen', seen', fuel'). *)
let acyclic_spec = new_definition
 `acyclic_spec (kind_fn:int32->byte) (flags_fn:int32->byte)
               (nargs_fn:int32->int32) (args_fn:int32->int32)
               (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
               (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
               (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
               (mark:num) (ntrail:num) (trail_slot:num->int32) (trail_old:num->int32)
               (acyc_d:num->num) (seengen:int32) (seen_fn:int32->int32) (fuel:int64) =
    if ntrail <= mark then
      (word 1:int64, seengen, seen_fn, fuel)
    else if 4294967293 <= val seengen then
      (word 0xfffffffffffffffa:int64, seengen, seen_fn, fuel)
    else
      let grey = word_add seengen (word 1) in
      let black = word_add seengen (word 2) in
      let tr = acyclic_trail_aux (ntrail - mark) kind_fn flags_fn nargs_fn args_fn val_fn
                                 bind_fn env_fn argv_fn capbind capenv deref_d fuel_en capwork
                                 trail_slot trail_old acyc_d grey black mark seen_fn fuel in
      (FST tr, black, FST (SND tr), SND (SND tr))`;;

let acyclic_halts = new_definition
 `acyclic_halts (kind_fn:int32->byte) (flags_fn:int32->byte)
                (nargs_fn:int32->int32) (args_fn:int32->int32)
                (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
                (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
                (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
                (mark:num) (ntrail:num) (trail_slot:num->int32) (trail_old:num->int32)
                (acyc_d:num->num) (seengen:int32) (seen_fn:int32->int32) (fuel:int64) <=>
    if ntrail <= mark \/ 4294967293 <= val seengen then T
    else
      acyclic_trail_halts (ntrail - mark) kind_fn flags_fn nargs_fn args_fn val_fn
                          bind_fn env_fn argv_fn capbind capenv deref_d fuel_en capwork
                          trail_slot trail_old acyc_d
                          (word_add seengen (word 1)) (word_add seengen (word 2))
                          mark seen_fn fuel`;;

(* Reusable tactics for tcalc_x86_acyclic *)
let UNPACK_ACYCLIC_NONOVERLAP_TAC : tactic =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[acyclic_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `acyclic_nonoverlap`)) (concl th))) THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP ACYCLIC_NONOVERLAP_SLICE) th
    then ASSUME_TAC (MATCH_MP ACYCLIC_NONOVERLAP_SLICE th)
    else ALL_TAC) THEN
  TRY (FIRST_ASSUM (fun hp ->
    if is_eq (concl hp) && lhs (concl hp) = `pc + 0x215`
    then RULE_ASSUM_TAC (fun th -> if concl th = concl hp then th else REWRITE_RULE[hp] th)
    else fail()));;

let ACYCLIC_PRESERVE_MEM_PRED_EQ_TAC : tactic =
  fun (asl, w as gl) ->
    let sN = rand w in
    let mc_th = tryfind (fun (_, th) ->
      let c = concl th in
      if is_comb c && rand c = sN &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "MAYCHANGE")) c
      then th else fail()) asl in
    let s0 = rand (rator (concl mc_th)) in
    (SUBGOAL_THEN (mk_eq (mk_comb (`read memory`, sN), mk_comb (`read memory`, s0)))
       ASSUME_TAC THENL
     [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC SEEN_MEM_EQ_MEM;
             MATCH_MP_TAC WORK_STACK_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM] THEN
      EXISTS_TAC s0 THEN ASM_REWRITE_TAC[]]) gl;;

let ACYCLIC_RO_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; ADD1; GSYM WORD_ADD] THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY ACYCLIC_PRESERVE_MEM_PRED_EQ_TAC THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

let ACYCLIC_PRESERVE_ALL_TAC =
  REWRITE_TAC (stack_frame_rews `64`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_ac" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY (ASM_REWRITE_TAC[ESI; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX; bottom_32; bottomhalf; READ_SUBWORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
         check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
       REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
       REPEAT CONJ_TAC THEN
       TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL [
         X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
         SUBGOAL_THEN `40 * val (w:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
         X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
         SUBGOAL_THEN `4 * val (k:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
         X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
         SUBGOAL_THEN `4 * val (k:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
         X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
         SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
       ] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC TRAIL_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `j:num` THEN DISCH_TAC THEN
       SUBGOAL_THEN `8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
         STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
         check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
       REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
       SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC WORK_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `j:num` THEN DISCH_TAC THEN
       SUBGOAL_THEN `4 * j + 4 <= 4 * val (capwork:int64)` ASSUME_TAC THENL
       [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN SAFE_ARITH_TAC; ALL_TAC] THEN
       REWRITE_TAC[ADD_CLAUSES] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (STACK_MAYCHANGE_TAC `64` THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

(* Inner child-push loop at slice offset 0x1cf (pc + 0x3e4) -> arrives at .Lac_dfs (pc + 0x2fa). *)
let TCALC_X86_ACYCLIC_PUSH_CHILDREN = prove
 (`!cnt pc argv work argv_fn nargv capwork args nargs k stk.
     1 <= cnt /\
     k + cnt = val (nargs:int32) /\
     val (args:int32) + val nargs <= nargv /\
     nargv < 2 EXP 32 /\
     LENGTH (stk:int32 list) + cnt <= val (capwork:int64) /\
     4 * val capwork <= 2 EXP 64 /\
     nonoverlapping (word pc, 549) (work, 4 * val capwork) /\
     nonoverlapping (argv, 4 * nargv) (work, 4 * val capwork)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_acyclic_mc /\
                read RIP s = word (pc + 0x1cf) /\
                read R8 s = word_zx (nargs:int32) /\
                read R9 s = word_zx (args:int32) /\
                read R10 s = argv /\
                read R11 s = work /\
                read RCX s = word k /\
                read R14 s = word (LENGTH stk) /\
                (!j:int32. val j < nargv
                  ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
                work_stack_mem work 0 stk s)
           (\s. read RIP s = word (pc + 0xe5) /\
                read R14 s = word (LENGTH stk + cnt) /\
                work_stack_mem work 0 (push_children_rec argv_fn args k cnt stk) s)
           (MAYCHANGE [RIP; RAX; RCX; R14] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (work, 4 * val capwork)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    ARITH_TAC;
    STRIP_TAC THEN
    ABBREV_TAC `arg_idx:int32 = word_add (args:int32) (word k)` THEN
    SUBGOAL_THEN `val (args:int32) + k = val (arg_idx:int32) /\ val arg_idx < nargv` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "arg_idx" THEN
     SUBGOAL_THEN `val (args:int32) + k < 2 EXP 32` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
     ASM_SIMP_TAC[VAL_WORD_ADD_32_LT] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `cnt = 0` THENL [
      UNDISCH_TAC `cnt = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[push_children_rec] THEN
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (arg_idx:int32))))) s0 = argv_fn arg_idx`
        ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `4 * LENGTH (stk:int32 list) + 4 <= 4 * val (capwork:int64)` ASSUME_TAC THENL
      [SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `nonoverlapping (word pc:int64, 549) (word_add work (word (4 * LENGTH (stk:int32 list))), 4)`
        ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC [1] THEN
      SUBGOAL_THEN `read RAX s1 = word_zx (arg_idx:int32)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "arg_idx" THEN AP_TERM_TAC THEN
       MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `read RAX s1 = word (val (arg_idx:int32)):int64`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
      SUBGOAL_THEN `val (word (val (arg_idx:int32)):int64) = val arg_idx /\
                    val (word (LENGTH (stk:int32 list)):int64) = LENGTH stk`
        STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (2--7) THEN
      SUBGOAL_THEN `val (word_add (word_subword (word k:int64) (0, 32):int32) (word 1)) = val (nargs:int32) /\
                    val (word_add (word_zx (word k:int64):int32) (word 1)) = val (nargs:int32)`
        STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1`
         (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; LE_REFL] THEN
      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC [8] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL [
        REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
        MATCH_MP_TAC WORK_STACK_MEM_PUSH THEN
        EXISTS_TAC `val (capwork:int64)` THEN
        ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; ADD_CLAUSES] THEN
        CONJ_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC WORK_STACK_MEM_PRESERVED THEN
        EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
        SUBGOAL_THEN
          `nonoverlapping (word_add (work:int64) (word (4 * j)), 4)
                          (word_add work (word (4 * LENGTH (stk:int32 list))), 4)`
          ASSUME_TAC THENL
        [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
         ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      REWRITE_TAC[push_children_rec] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x1cf`
       `\s. read R8 s = word_zx (nargs:int32) /\
            read R9 s = word_zx (args:int32) /\
            read R10 s = argv /\
            read R11 s = work /\
            read RCX s = word (SUC k) /\
            read R14 s = word (LENGTH (CONS (argv_fn arg_idx) stk)) /\
            (!j:int32. val j < nargv
              ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
            work_stack_mem work 0 (CONS (argv_fn arg_idx) stk) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (arg_idx:int32))))) s0 = argv_fn arg_idx`
          ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `4 * LENGTH (stk:int32 list) + 4 <= 4 * val (capwork:int64)` ASSUME_TAC THENL
        [SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `nonoverlapping (word pc:int64, 549) (word_add work (word (4 * LENGTH (stk:int32 list))), 4)`
          ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC [1] THEN
        SUBGOAL_THEN `read RAX s1 = word_zx (arg_idx:int32)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "arg_idx" THEN AP_TERM_TAC THEN
         MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `read RAX s1 = word (val (arg_idx:int32)):int64`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
        SUBGOAL_THEN `val (word (val (arg_idx:int32)):int64) = val arg_idx /\
                      val (word (LENGTH (stk:int32 list)):int64) = LENGTH stk`
          STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (2--7) THEN
        SUBGOAL_THEN `val (word_add (word_subword (word k:int64) (0, 32):int32) (word 1)) = k + 1 /\
                      val (word_add (word_zx (word k:int64):int32) (word 1)) = k + 1 /\
                      ~(val (nargs:int32) <= k + 1)`
          STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
         SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1`
           (fun th -> REWRITE_TAC[th]) THENL
         [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN
        REPEAT CONJ_TAC THENL [
          REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_64] THEN
          ASM_REWRITE_TAC[ARITH_RULE `SUC k = k + 1`] THEN
          SUBGOAL_THEN `(k + 1) MOD 2 EXP 64 = k + 1` (fun th -> REWRITE_TAC[th]) THEN
          MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
          REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
          MATCH_MP_TAC WORK_STACK_MEM_PUSH THEN
          EXISTS_TAC `val (capwork:int64)` THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; ADD_CLAUSES] THEN
          CONJ_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC WORK_STACK_MEM_PRESERVED THEN
          EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add (work:int64) (word (4 * j)), 4)
                            (word_add work (word (4 * LENGTH (stk:int32 list))), 4)`
            ASSUME_TAC THENL
          [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
           ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
          SAFE_MONOTONE_MAYCHANGE_TAC
        ];
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `argv:int64`; `work:int64`; `argv_fn:int32->int32`;
           `nargv:num`; `capwork:int64`; `args:int32`; `nargs:int32`;
           `SUC k`; `CONS ((argv_fn:int32->int32) (arg_idx:int32)) stk`]) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; LENGTH;
                        ARITH_RULE `SUC l + cnt = l + SUC cnt`] THEN
        ANTS_TAC THENL [SAFE_ARITH_TAC; DISCH_THEN ACCEPT_TAC]
      ]
    ]
  ]);;

(* Inner 3-color DFS loop at .Lac_dfs (pc + 0x2fa):
   if drc = 1 exits to .Lac_trail_next (pc + 0x3ff);
   otherwise exits directly to .Lac_ret (pc + 0x42b) with RAX = drc. *)
let TCALC_X86_ACYCLIC_DFS_LOOP = prove
 (`!nsteps pc vm nodes argv bind_p env_p trail seen work
    nnodes nargv capbind capenv captrail capwork
    kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    deref_d fuel_en grey black stk seen_fn fuel stackpointer.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     acyclic_dfs_halts nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                       capbind capenv deref_d fuel_en capwork grey black stk seen_fn fuel /\
     ALL (\e:int32. val (word_and e (word 0x7fffffff)) < nnodes) stk /\
     LENGTH stk <= val capwork /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capwork <= 2 EXP 64 /\
     acyclic_nonoverlap pc vm nodes argv bind_p env_p trail seen work
                        nnodes nargv capbind capenv captrail capwork stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RIP s = word (pc + 0x2fa) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\
                read RBP s = word_zx (grey:int32) /\
                read R14 s = word (LENGTH stk) /\
                read R15 s = nodes /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                seen_mem seen nnodes seen_fn s /\
                work_stack_mem work 0 stk s)
           (\s. let dres = acyclic_dfs_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn
                                           bind_fn env_fn argv_fn capbind capenv deref_d fuel_en
                                           capwork grey black stk seen_fn fuel in
                let drc = FST dres in
                let seen' = FST (SND dres) in
                let fuel' = SND (SND dres) in
                read RSP s = word_sub stackpointer (word 56) /\
                seen_mem seen nnodes seen' s /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                (if drc = word 1 then
                   read RIP s = word (pc + 0x3ff)
                 else
                   read RIP s = word (pc + 0x42b) /\ read RAX s = drc))
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R14] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 64), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (seen, 4 * nnodes);
                       memory :> bytes (work, 4 * val capwork)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    REWRITE_TAC[acyclic_dfs_halts];
    STRIP_TAC THEN
    DISJ_CASES_TAC (ISPEC `stk:int32 list` list_CASES) THENL [
      (* Empty DFS stack -> je 3ff *)
      UNDISCH_TAC `stk:int32 list = []` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[acyclic_dfs_aux; LENGTH; FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
      ABBREV_TAC `pc_ac = pc + 0x215` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0xe5)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 229 = pc + 762`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      ACYCLIC_RO_FINISH_TAC;
      (* Non-empty DFS stack: CONS cur rest *)
      FIRST_X_ASSUM (X_CHOOSE_THEN `cur:int32` (X_CHOOSE_THEN `rest:int32 list` SUBST_ALL_TAC)) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN
      SUBGOAL_THEN `val (word_and (cur:int32) (word 0x7fffffff)) < nnodes /\
                    ALL (\e:int32. val (word_and e (word 0x7fffffff)) < nnodes) rest`
        STRIP_ASSUME_TAC THENL
      [FIRST_ASSUM (MP_TAC o REWRITE_RULE[ALL] o
         check (fun th -> can (find_term (fun c -> is_const c && fst (dest_const c) = "ALL")) (concl th))) THEN
       BETA_TAC THEN SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(word (LENGTH (CONS (cur:int32) rest)):int64 = word 0)` ASSUME_TAC THENL
      [REWRITE_TAC[LENGTH; GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `SUC (LENGTH (rest:int32 list)) MOD 2 EXP 64 = SUC (LENGTH rest)` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
      (* Case 1: fuel exhausted -> -2 *)
      ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ fuel:int64 = word 0` THENL [
        REWRITE_TAC[acyclic_dfs_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL] THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        SUBGOAL_THEN `~((word 0xfffffffffffffffe:int64) = word 1)` (fun h -> REWRITE_TAC[h]) THENL
        [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
        ABBREV_TAC `pc_ac = pc + 0x215` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0xe5)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 229 = pc + 762`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--7) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (8--9) THEN
        ACYCLIC_RO_FINISH_TAC;
        (* Case 2: fuel OK -> factor fuel update at pc + 0x326 *)
        ABBREV_TAC `fuel':int64 = if ~(fuel_en:int32 = word 0) then word_sub fuel (word 1) else fuel` THEN
        ENSURES_SEQUENCE_TAC `pc + 0x326`
         `\s. read RSP s = word_sub stackpointer (word 56) /\
              read RBX s = vm /\
              read RBP s = word_zx (grey:int32) /\
              read R14 s = word (LENGTH (CONS cur rest)) /\
              read R15 s = nodes /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
              read (memory :> bytes32 (word_add vm (word 168))) s = black /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              seen_mem seen nnodes seen_fn s /\
              work_stack_mem work 0 (CONS cur rest) s` THEN
        CONJ_TAC THENL [
          ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
            SUBGOAL_THEN `fuel':int64 = fuel` ASSUME_TAC THENL
            [UNABBREV_TAC "fuel'" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
            ABBREV_TAC `pc_ac = pc + 0x215` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0xe5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 229 = pc + 762`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            ACYCLIC_RO_FINISH_TAC;
            SUBGOAL_THEN `~(fuel:int64 = word 0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN `fuel':int64 = word_sub fuel (word 1)` ASSUME_TAC THENL
            [UNABBREV_TAC "fuel'" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
            UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
            ABBREV_TAC `pc_ac = pc + 0x215` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0xe5)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 229 = pc + 762`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--7) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (8--9) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            ACYCLIC_PRESERVE_ALL_TAC
          ];
          (* At pc + 0x326: pop cur; check bit 31 cur *)
          ASM_CASES_TAC `bit 31 (cur:int32)` THENL [
            (* Exit marker -> paint seen[cur & 0x7fffffff] = black -> jmp .Lac_dfs -> IH *)
            ABBREV_TAC `u_ex:int32 = word_and (cur:int32) (word 0x7fffffff)` THEN
            ABBREV_TAC `seen':int32->int32 = (\v:int32. if v = u_ex then (black:int32) else (seen_fn:int32->int32) v)` THEN
            REWRITE_TAC[acyclic_dfs_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] THEN
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x2fa`
             `\s. read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\
                  read RBP s = word_zx (grey:int32) /\
                  read R14 s = word (LENGTH rest) /\
                  read R15 s = nodes /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  seen_mem seen nnodes seen' s /\
                  work_stack_mem work 0 rest s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
              FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES] o MATCH_MP WORK_STACK_MEM_TOP) THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP WORK_STACK_MEM_POP) THEN
              UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
              ABBREV_TAC `pc_ac = pc + 0x215` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x111)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 273 = pc + 806`]; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC [1] THEN
              SUBGOAL_THEN `read R14 s1 = word (LENGTH (rest:int32 list))`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R14 s1` then h else th)) THENL
              [ASM_REWRITE_TAC[LENGTH; ADD1; WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
              SUBGOAL_THEN `val (word (LENGTH (rest:int32 list)):int64) = LENGTH rest` ASSUME_TAC THENL
              [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (2--5) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; TESTL_BIT31] THEN
              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (6--8) THEN
              SUBGOAL_THEN `read RSI s8 = word_zx (u_ex:int32)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RSI s8` then h else th)) THENL
              [EXPAND_TAC "u_ex" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
              SUBGOAL_THEN `val (word_zx (u_ex:int32):int64) = val u_ex /\
                            4 * val u_ex + 4 <= 4 * nnodes` STRIP_ASSUME_TAC THENL
              [REWRITE_TAC[VAL_WORD_ZX_32_64] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (9--10) THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
              REPEAT CONJ_TAC THEN
              TRY (EXPAND_TAC "seen'" THEN MATCH_MP_TAC SEEN_MEM_UPDATE THEN
                   EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                   CONJ_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   X_GEN_TAC `v:int32` THEN STRIP_TAC THEN
                   SUBGOAL_THEN `nonoverlapping (word_add (seen:int64) (word (4 * val (v:int32))), 4)
                                                (word_add seen (word (4 * val (u_ex:int32))), 4)` ASSUME_TAC THENL
                   [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `nnodes:num` THEN
                    ASM_REWRITE_TAC[VAL_EQ] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
              ACYCLIC_PRESERVE_ALL_TAC;
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `trail:int64`; `seen:int64`; `work:int64`;
                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                 `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                 `deref_d:int32->num`; `fuel_en:int32`; `grey:int32`; `black:int32`;
                 `rest:int32 list`; `seen':int32->int32`; `fuel':int64`; `stackpointer:int64`]) THEN
              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              ANTS_TAC THENL [
                CONJ_TAC THENL [
                  FIRST_ASSUM (MP_TAC o REWRITE_RULE[acyclic_dfs_halts; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] o
                    check (fun th -> can (find_term ((=) `acyclic_dfs_halts`)) (concl th))) THEN
                  ASM_REWRITE_TAC[];
                  SAFE_ARITH_TAC
                ];
                DISCH_THEN ACCEPT_TAC
              ]
            ];
            (* Normal node (~bit 31 cur): cur & 0x7fffffff = cur -> val cur < nnodes -> call deref *)
            SUBGOAL_THEN `val (cur:int32) < nnodes` ASSUME_TAC THENL
            [UNDISCH_TAC `val (word_and (cur:int32) (word 0x7fffffff)) < nnodes` THEN
             ASM_SIMP_TAC[WORD_AND_7FFFFFFF_NOBIT31]; ALL_TAC] THEN
            ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
            ABBREV_TAC `u:int32 = deref_at next cur (deref_d cur)` THEN
            SUBGOAL_THEN
              `(!i. i < (deref_d:int32->num) (cur:int32) ==> ~((next:int32->int32) (deref_at next cur i) = word 0)) /\
               (next:int32->int32) (u:int32) = word 0 /\
               val (u:int32) < nnodes /\
               val ((args_fn:int32->int32) u) + val ((nargs_fn:int32->int32) u) <= nargv /\
               (!k. k < val ((nargs_fn:int32->int32) u) ==> val ((argv_fn:int32->int32) (word_add (args_fn u) (word k))) < nnodes)`
              STRIP_ASSUME_TAC THENL
            [FIRST_ASSUM (fun th ->
               if can (find_term ((=) `vm_dag_wf`)) (concl th)
               then let wf = CONV_RULE (DEPTH_CONV BETA_CONV) (REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th) in
                    MP_TAC (MP (SPEC `cur:int32` wf) (ASSUME `val (cur:int32) < nnodes`))
               else fail()) THEN
             ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
             SUBGOAL_THEN `val (u:int32) < nnodes` ASSUME_TAC THENL
             [EXPAND_TAC "u" THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
             FIRST_ASSUM (fun th ->
               if can (find_term ((=) `vm_dag_wf`)) (concl th)
               then let wf = CONV_RULE (DEPTH_CONV BETA_CONV) (REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th) in
                    MP_TAC (MP (SPEC `u:int32` wf) (ASSUME `val (u:int32) < nnodes`))
               else fail()) THEN
             STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
            (* Sequence at pc + 0x357 after CALL tcalc_x86_deref *)
            ENSURES_SEQUENCE_TAC `pc + 0x357`
             `\s. read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\
                  read RBP s = word_zx (grey:int32) /\
                  read R14 s = word (LENGTH rest) /\
                  read R15 s = nodes /\
                  read RAX s = word_zx (u:int32) /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  seen_mem seen nnodes seen_fn s /\
                  work_stack_mem work 0 rest s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc:num`
               `\s. read RSP s = word_sub stackpointer (word 64) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x357) /\
                    read RDI s = vm /\
                    read ESI s = cur /\
                    read RBX s = vm /\
                    read RBP s = word_zx (grey:int32) /\
                    read R14 s = word (LENGTH rest) /\
                    read R15 s = nodes /\
                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                    read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    seen_mem seen nnodes seen_fn s /\
                    work_stack_mem work 0 rest s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES] o MATCH_MP WORK_STACK_MEM_TOP) THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP WORK_STACK_MEM_POP) THEN
                UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
                ABBREV_TAC `pc_ac = pc + 0x215` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x111)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 273 = pc + 806`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC [1] THEN
                SUBGOAL_THEN `read R14 s1 = word (LENGTH (rest:int32 list))`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R14 s1` then h else th)) THENL
                [ASM_REWRITE_TAC[LENGTH; ADD1; WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
                SUBGOAL_THEN `val (word (LENGTH (rest:int32 list)):int64) = LENGTH rest` ASSUME_TAC THENL
                [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (2--5) THEN
                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; TESTL_BIT31] THEN
                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC [6] THEN
                X86_STEP_NORM_TAC TCALC_X86_ACYCLIC_EXEC 7 THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                ACYCLIC_PRESERVE_ALL_TAC;
                MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                               `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                               `bind_fn:int64->int32`; `env_fn:int64->int32`; `cur:int32`; `(deref_d:int32->num) (cur:int32)`;
                               `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x357):int64`]
                              TCALC_X86_DEREF_CORRECT) THEN
                REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                ANTS_TAC THENL [
                  ASM_REWRITE_TAC[];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THENL [
                      FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem] o
                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                      MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                      MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`;
                        `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                        `argv_fn:int32->int32`] THEN ASM_REWRITE_TAC[]
                    ];
                    SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                    TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC SEEN_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC WORK_STACK_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                  ]
                ]
              ];
              (* At pc + 0x357: inspect flags[u], seen[u] == black, seen[u] == grey, kind[u] *)
              ASM_CASES_TAC `word_and (flags_fn (u:int32)) (word 3:byte) = (word 0:byte)` THENL [
                (* Ground term -> je 2fa -> IH *)
                REWRITE_TAC[acyclic_dfs_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] THEN
                ASM_REWRITE_TAC[] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x2fa`
                 `\s. read RSP s = word_sub stackpointer (word 56) /\
                      read RBX s = vm /\
                      read RBP s = word_zx (grey:int32) /\
                      read R14 s = word (LENGTH rest) /\
                      read R15 s = nodes /\
                      read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                      read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                      seen_mem seen nnodes seen_fn s /\
                      work_stack_mem work 0 rest s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                  INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                  ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                  ABBREV_TAC `pc_ac = pc + 0x215` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x142)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 322 = pc + 855`]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                  SUBGOAL_THEN `read RDX s4 = node_u`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                  [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_0] THEN
                  ACYCLIC_RO_FINISH_TAC;
                  FIRST_X_ASSUM (MP_TAC o SPECL
                    [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                     `trail:int64`; `seen:int64`; `work:int64`;
                     `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
                     `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                     `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                     `deref_d:int32->num`; `fuel_en:int32`; `grey:int32`; `black:int32`;
                     `rest:int32 list`; `seen_fn:int32->int32`; `fuel':int64`; `stackpointer:int64`]) THEN
                  ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                  ANTS_TAC THENL [
                    CONJ_TAC THENL [
                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[acyclic_dfs_halts; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] o
                        check (fun th -> can (find_term ((=) `acyclic_dfs_halts`)) (concl th))) THEN
                      ASM_REWRITE_TAC[];
                      SAFE_ARITH_TAC
                    ];
                    DISCH_THEN ACCEPT_TAC
                  ]
                ];
                ASM_CASES_TAC `seen_fn (u:int32) = (black:int32)` THENL [
                  (* Already finished (black) -> je 2fa -> IH *)
                  REWRITE_TAC[acyclic_dfs_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] THEN
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x2fa`
                   `\s. read RSP s = word_sub stackpointer (word 56) /\
                        read RBX s = vm /\
                        read RBP s = word_zx (grey:int32) /\
                        read R14 s = word (LENGTH rest) /\
                        read R15 s = nodes /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        seen_mem seen nnodes seen_fn s /\
                        work_stack_mem work 0 rest s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                    INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                    FIRST_ASSUM (fun th -> if can (find_term ((=) `seen_mem`)) (concl th) then ASSUME_TAC (MP (SPEC `u:int32` (REWRITE_RULE[seen_mem] th)) (ASSUME `val (u:int32) < nnodes`)) else fail()) THEN
                    ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                    ABBREV_TAC `pc_ac = pc + 0x215` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x142)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 322 = pc + 855`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                    SUBGOAL_THEN `read RDX s4 = node_u`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                    [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                    RESOLVE_RIP_TAC[VAL_EQ_0] THEN
                    SUBGOAL_THEN `read RCX s6 = word_zx (u:int32)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                    [ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
                    SUBGOAL_THEN `val (word_zx (u:int32):int64) = val u` ASSUME_TAC THENL
                    [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--10) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    ACYCLIC_RO_FINISH_TAC;
                    FIRST_X_ASSUM (MP_TAC o SPECL
                      [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                       `trail:int64`; `seen:int64`; `work:int64`;
                       `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                       `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                       `deref_d:int32->num`; `fuel_en:int32`; `grey:int32`; `black:int32`;
                       `rest:int32 list`; `seen_fn:int32->int32`; `fuel':int64`; `stackpointer:int64`]) THEN
                    ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                    ANTS_TAC THENL [
                      CONJ_TAC THENL [
                        FIRST_ASSUM (MP_TAC o REWRITE_RULE[acyclic_dfs_halts; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] o
                          check (fun th -> can (find_term ((=) `acyclic_dfs_halts`)) (concl th))) THEN
                        ASM_REWRITE_TAC[];
                        SAFE_ARITH_TAC
                      ];
                      DISCH_THEN ACCEPT_TAC
                    ]
                  ];
                  ASM_CASES_TAC `seen_fn (u:int32) = (grey:int32)` THENL [
                    (* Cycle detected (grey) -> je 40e -> xor eax,eax; jmp 42b *)
                    SUBGOAL_THEN `~(grey:int32 = black)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                    REWRITE_TAC[acyclic_dfs_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] THEN
                    ASM_REWRITE_TAC[FST; SND] THEN
                    SUBGOAL_THEN `~((word 0:int64) = word 1)` (fun h -> REWRITE_TAC[h]) THENL
                    [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                    INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                    FIRST_ASSUM (fun th -> if can (find_term ((=) `seen_mem`)) (concl th) then ASSUME_TAC (MP (SPEC `u:int32` (REWRITE_RULE[seen_mem] th)) (ASSUME `val (u:int32) < nnodes`)) else fail()) THEN
                    ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                    ABBREV_TAC `pc_ac = pc + 0x215` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x142)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 322 = pc + 855`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                    SUBGOAL_THEN `read RDX s4 = node_u`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                    [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                    RESOLVE_RIP_TAC[VAL_EQ_0] THEN
                    SUBGOAL_THEN `read RCX s6 = word_zx (u:int32)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                    [ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
                    SUBGOAL_THEN `val (word_zx (u:int32):int64) = val u` ASSUME_TAC THENL
                    [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--10) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (11--12) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (13--14) THEN
                    ACYCLIC_RO_FINISH_TAC;
                    (* White node: check kind[u] == 0 \/ kind[u] == 8 *)
                    ASM_CASES_TAC `~(kind_fn (u:int32) = (word 0:byte)) /\ ~(kind_fn (u:int32) = (word 8:byte))` THENL [
                      (* Non-compound leaf: paint seen[u] = black -> jmp 2fa -> IH *)
                      ABBREV_TAC `seen':int32->int32 = (\v:int32. if v = u then (black:int32) else (seen_fn:int32->int32) v)` THEN
                      REWRITE_TAC[acyclic_dfs_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] THEN
                      ASM_REWRITE_TAC[] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x2fa`
                       `\s. read RSP s = word_sub stackpointer (word 56) /\
                            read RBX s = vm /\
                            read RBP s = word_zx (grey:int32) /\
                            read R14 s = word (LENGTH rest) /\
                            read R15 s = nodes /\
                            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                            seen_mem seen nnodes seen' s /\
                            work_stack_mem work 0 rest s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                        UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
                        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                        INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                        FIRST_ASSUM (fun th -> if can (find_term ((=) `seen_mem`)) (concl th) then ASSUME_TAC (MP (SPEC `u:int32` (REWRITE_RULE[seen_mem] th)) (ASSUME `val (u:int32) < nnodes`)) else fail()) THEN
                        ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                        ABBREV_TAC `pc_ac = pc + 0x215` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x142)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 322 = pc + 855`]; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                        SUBGOAL_THEN `read RDX s4 = node_u`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                        [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                        RESOLVE_RIP_TAC[VAL_EQ_0] THEN
                        SUBGOAL_THEN `read RCX s6 = word_zx (u:int32)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                        [ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
                        SUBGOAL_THEN `val (word_zx (u:int32):int64) = val u /\
                                      4 * val u + 4 <= 4 * nnodes` STRIP_ASSUME_TAC THENL
                        [REWRITE_TAC[VAL_WORD_ZX_32_64] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--10) THEN
                        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (11--12) THEN
                        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (13--15) THEN
                        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `0 < 256`] THEN
                        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (16--17) THEN
                        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `8 < 256`] THEN
                        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (18--20) THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (EXPAND_TAC "seen'" THEN MATCH_MP_TAC SEEN_MEM_UPDATE THEN
                             EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                             CONJ_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                             X_GEN_TAC `v:int32` THEN STRIP_TAC THEN
                             SUBGOAL_THEN `nonoverlapping (word_add (seen:int64) (word (4 * val (v:int32))), 4)
                                                          (word_add seen (word (4 * val (u:int32))), 4)` ASSUME_TAC THENL
                             [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `nnodes:num` THEN
                              ASM_REWRITE_TAC[VAL_EQ] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                             PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                        ACYCLIC_PRESERVE_ALL_TAC;
                        FIRST_X_ASSUM (MP_TAC o SPECL
                          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                           `trail:int64`; `seen:int64`; `work:int64`;
                           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
                           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                           `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                           `deref_d:int32->num`; `fuel_en:int32`; `grey:int32`; `black:int32`;
                           `rest:int32 list`; `seen':int32->int32`; `fuel':int64`; `stackpointer:int64`]) THEN
                        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                        ANTS_TAC THENL [
                          CONJ_TAC THENL [
                            FIRST_ASSUM (MP_TAC o REWRITE_RULE[acyclic_dfs_halts; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] o
                              check (fun th -> can (find_term ((=) `acyclic_dfs_halts`)) (concl th))) THEN
                            ASM_REWRITE_TAC[];
                            SAFE_ARITH_TAC
                          ];
                          DISCH_THEN ACCEPT_TAC
                        ]
                      ];
                      (* Compound node (kind = 0 \/ kind = 8): factor arrival at pc + 0x3a7 *)
                      ENSURES_SEQUENCE_TAC `pc + 0x3a7`
                       `\s. read RSP s = word_sub stackpointer (word 56) /\
                            read RBX s = vm /\
                            read RBP s = word_zx (grey:int32) /\
                            read RCX s = word_zx (u:int32) /\
                            read RDX s = word_add nodes (word (40 * val u)) /\
                            read R8 s = seen /\
                            read R14 s = word (LENGTH rest) /\
                            read R15 s = nodes /\
                            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                            seen_mem seen nnodes seen_fn s /\
                            work_stack_mem work 0 rest s` THEN
                      CONJ_TAC THENL [
                        ASM_CASES_TAC `kind_fn (u:int32) = (word 0:byte)` THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                          INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                          FIRST_ASSUM (fun th -> if can (find_term ((=) `seen_mem`)) (concl th) then ASSUME_TAC (MP (SPEC `u:int32` (REWRITE_RULE[seen_mem] th)) (ASSUME `val (u:int32) < nnodes`)) else fail()) THEN
                          ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                          ABBREV_TAC `pc_ac = pc + 0x215` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x142)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 322 = pc + 855`]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                          SUBGOAL_THEN `read RDX s4 = node_u`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                          [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                          RESOLVE_RIP_TAC[VAL_EQ_0] THEN
                          SUBGOAL_THEN `read RCX s6 = word_zx (u:int32)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                          [ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
                          SUBGOAL_THEN `val (word_zx (u:int32):int64) = val u` ASSUME_TAC THENL
                          [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--10) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (11--12) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (13--15) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `0 < 256`] THEN
                          ACYCLIC_RO_FINISH_TAC;
                          SUBGOAL_THEN `kind_fn (u:int32) = (word 8:byte) /\ ~((word 8:byte) = word 0)` STRIP_ASSUME_TAC THENL
                          [CONJ_TAC THENL [ASM_MESON_TAC[]; CONV_TAC WORD_REDUCE_CONV]; ALL_TAC] THEN
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                          INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                          FIRST_ASSUM (fun th -> if can (find_term ((=) `seen_mem`)) (concl th) then ASSUME_TAC (MP (SPEC `u:int32` (REWRITE_RULE[seen_mem] th)) (ASSUME `val (u:int32) < nnodes`)) else fail()) THEN
                          ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                          ABBREV_TAC `pc_ac = pc + 0x215` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x142)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 322 = pc + 855`]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                          SUBGOAL_THEN `read RDX s4 = node_u`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                          [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                          RESOLVE_RIP_TAC[VAL_EQ_0] THEN
                          SUBGOAL_THEN `read RCX s6 = word_zx (u:int32)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                          [ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
                          SUBGOAL_THEN `val (word_zx (u:int32):int64) = val u` ASSUME_TAC THENL
                          [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--10) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (11--12) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (13--15) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `0 < 256`] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (16--17) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `8 < 256`] THEN
                          ACYCLIC_RO_FINISH_TAC
                        ];
                        (* At pc + 0x3a7: check LENGTH rest + val (nargs_fn u) + 1 <= val capwork *)
                        SUBGOAL_THEN `LENGTH (rest:int32 list) + val ((nargs_fn:int32->int32) (u:int32)) + 1 < 2 EXP 64`
                          ASSUME_TAC THENL
                        [MP_TAC (ISPEC `(nargs_fn:int32->int32) (u:int32)` VAL_BOUND) THEN
                         REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                        ASM_CASES_TAC `val (capwork:int64) < LENGTH (rest:int32 list) + val ((nargs_fn:int32->int32) (u:int32)) + 1` THENL [
                          (* Work overflow -> -3 *)
                          REWRITE_TAC[acyclic_dfs_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] THEN
                          ASM_REWRITE_TAC[FST; SND] THEN
                          SUBGOAL_THEN `~((word 0xfffffffffffffffd:int64) = word 1)` (fun h -> REWRITE_TAC[h]) THENL
                          [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                          INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                          ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                          ABBREV_TAC `pc_ac = pc + 0x215` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x192)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 402 = pc + 935`]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
                          SUBGOAL_THEN `read RAX s2 = word (LENGTH (rest:int32 list) + val ((nargs_fn:int32->int32) (u:int32)) + 1)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s2` then h else th)) THENL
                          [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64; MULT_CLAUSES; WORD_ZX_32_64_EQ_WORD; GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--4) THEN
                          SUBGOAL_THEN `val (word (LENGTH (rest:int32 list) + val ((nargs_fn:int32->int32) (u:int32)) + 1):int64) =
                                        LENGTH rest + val ((nargs_fn:int32->int32) u) + 1` ASSUME_TAC THENL
                          [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP; NOT_LE] THEN
                          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                          ACYCLIC_RO_FINISH_TAC;
                          (* Capacity fits: mark grey, push exit_u, optionally push children -> IH *)
                          ABBREV_TAC `seen':int32->int32 = (\v:int32. if v = u then (grey:int32) else (seen_fn:int32->int32) v)` THEN
                          ABBREV_TAC `exit_u:int32 = word_or (u:int32) (word 0x80000000)` THEN
                          ABBREV_TAC `stk1:int32 list = CONS exit_u rest` THEN
                          SUBGOAL_THEN `val (word_and (exit_u:int32) (word 0x7fffffff)) < nnodes` ASSUME_TAC THENL
                          [EXPAND_TAC "exit_u" THEN REWRITE_TAC[WORD_AND_OR_BIT31_32] THEN
                           SUBGOAL_THEN `~bit 31 (u:int32)` ASSUME_TAC THENL
                           [MATCH_MP_TAC WORD_LT_2_31_NOBIT31 THEN SAFE_ARITH_TAC;
                            ASM_SIMP_TAC[WORD_AND_7FFFFFFF_NOBIT31]]; ALL_TAC] THEN
                          ASM_CASES_TAC `(nargs_fn:int32->int32) (u:int32) = word 0` THENL [
                            (* 0-arity compound: push exit_u only -> je 2fa -> IH *)
                            SUBGOAL_THEN `~(val (capwork:int64) < LENGTH (rest:int32 list) + val (word 0:int32) + 1)` ASSUME_TAC THENL
                            [UNDISCH_TAC `~(val (capwork:int64) < LENGTH (rest:int32 list) + val ((nargs_fn:int32->int32) (u:int32)) + 1)` THEN
                             ASM_REWRITE_TAC[]; ALL_TAC] THEN
                            REWRITE_TAC[acyclic_dfs_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] THEN
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x2fa`
                             `\s. read RSP s = word_sub stackpointer (word 56) /\
                                  read RBX s = vm /\
                                  read RBP s = word_zx (grey:int32) /\
                                  read R14 s = word (LENGTH stk1) /\
                                  read R15 s = nodes /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                  seen_mem seen nnodes seen' s /\
                                  work_stack_mem work 0 stk1 s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                              UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
                              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                              INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                              ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                              ABBREV_TAC `pc_ac = pc + 0x215` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x192)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 402 = pc + 935`]; ALL_TAC] THEN
                              SUBGOAL_THEN `val (word_zx (u:int32):int64) = val u /\
                                            val (word (LENGTH (rest:int32 list)):int64) = LENGTH rest /\
                                            4 * val u + 4 <= 4 * nnodes /\
                                            4 * LENGTH rest + 4 <= 4 * val (capwork:int64)` STRIP_ASSUME_TAC THENL
                              [REWRITE_TAC[VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_64] THEN
                               REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
                              SUBGOAL_THEN `read RAX s2 = word (LENGTH (rest:int32 list) + 1)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s2` then h else th)) THENL
                              [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64; VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES; WORD_ZX_32_64_EQ_WORD; GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
                              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--4) THEN
                              SUBGOAL_THEN `val (word (LENGTH (rest:int32 list) + 1):int64) = LENGTH rest + 1 /\
                                            ~(val (capwork:int64) < LENGTH rest + 1)` STRIP_ASSUME_TAC THENL
                              [CONJ_TAC THENL
                               [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
                                UNDISCH_TAC `~(val (capwork:int64) < LENGTH (rest:int32 list) + val ((nargs_fn:int32->int32) (u:int32)) + 1)` THEN
                                ASM_REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES]]; ALL_TAC] THEN
                              RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP; NOT_LE] THEN
                              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--11) THEN
                              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (EXPAND_TAC "stk1" THEN REWRITE_TAC[LENGTH; ADD1; GSYM WORD_ADD] THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "seen'" THEN MATCH_MP_TAC SEEN_MEM_UPDATE THEN
                                   EXISTS_TAC `s0:x86state` THEN
                                   ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                                   REPEAT CONJ_TAC THEN
                                   TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
                                   TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                                   X_GEN_TAC `v:int32` THEN STRIP_TAC THEN
                                   SUBGOAL_THEN `nonoverlapping (word_add (seen:int64) (word (4 * val (v:int32))), 4)
                                                                (word_add seen (word (4 * val (u:int32))), 4)` ASSUME_TAC THENL
                                   [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `nnodes:num` THEN
                                    ASM_REWRITE_TAC[VAL_EQ] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                   SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                              TRY (EXPAND_TAC "stk1" THEN MATCH_MP_TAC WORK_STACK_MEM_PUSH THEN
                                   EXISTS_TAC `val (capwork:int64)` THEN
                                   ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; ADD_CLAUSES] THEN
                                   REPEAT CONJ_TAC THEN
                                   TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
                                   TRY (EXPAND_TAC "exit_u" THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                                   MATCH_MP_TAC WORK_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                                   X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
                                   SUBGOAL_THEN `4 * j + 4 <= 4 * val (capwork:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                                   SUBGOAL_THEN `nonoverlapping (word_add (work:int64) (word (4 * j)), 4)
                                                                (word_add work (word (4 * LENGTH (rest:int32 list))), 4)` ASSUME_TAC THENL
                                   [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
                                    ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                              ACYCLIC_PRESERVE_ALL_TAC;
                              FIRST_X_ASSUM (MP_TAC o SPECL
                                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                 `trail:int64`; `seen:int64`; `work:int64`;
                                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
                                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                                 `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                                 `deref_d:int32->num`; `fuel_en:int32`; `grey:int32`; `black:int32`;
                                 `stk1:int32 list`; `seen':int32->int32`; `fuel':int64`; `stackpointer:int64`]) THEN
                              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                              ANTS_TAC THENL [
                                REPEAT CONJ_TAC THENL [
                                  FIRST_ASSUM (MP_TAC o REWRITE_RULE[acyclic_dfs_halts; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] o
                                    check (fun th -> can (find_term ((=) `acyclic_dfs_halts`)) (concl th))) THEN
                                  ASM_REWRITE_TAC[];
                                  EXPAND_TAC "stk1" THEN REWRITE_TAC[ALL] THEN BETA_TAC THEN ASM_REWRITE_TAC[];
                                  EXPAND_TAC "stk1" THEN REWRITE_TAC[LENGTH] THEN SAFE_ARITH_TAC
                                ];
                                DISCH_THEN ACCEPT_TAC
                              ]
                            ];
                            (* nargs > 0: push exit_u, setup push loop -> TCALC_X86_ACYCLIC_PUSH_CHILDREN -> IH *)
                            SUBGOAL_THEN
                              `val ((args_fn:int32->int32) (u:int32)) + val ((nargs_fn:int32->int32) u) <= nargv /\
                               (!k. k < val (nargs_fn u)
                                    ==> val ((argv_fn:int32->int32) (word_add (args_fn u) (word k))) < nnodes)`
                              STRIP_ASSUME_TAC THENL
                            [FIRST_ASSUM (fun th ->
                               if can (find_term ((=) `vm_dag_wf`)) (concl th)
                               then let wf = CONV_RULE (DEPTH_CONV BETA_CONV) (REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th) in
                                    MP_TAC (MP (SPEC `u:int32` wf) (ASSUME `val (u:int32) < nnodes`))
                               else fail()) THEN SIMP_TAC[]; ALL_TAC] THEN
                            ABBREV_TAC `stk':int32 list = push_children_rec argv_fn ((args_fn:int32->int32) (u:int32)) 0 (val ((nargs_fn:int32->int32) u)) stk1` THEN
                            REWRITE_TAC[acyclic_dfs_aux; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] THEN
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x2fa`
                             `\s. read RSP s = word_sub stackpointer (word 56) /\
                                  read RBX s = vm /\
                                  read RBP s = word_zx (grey:int32) /\
                                  read R14 s = word (LENGTH stk') /\
                                  read R15 s = nodes /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                  seen_mem seen nnodes seen' s /\
                                  work_stack_mem work 0 stk' s` THEN
                            CONJ_TAC THENL [
                              ENSURES_SEQUENCE_TAC `pc + 0x3e4`
                               `\s. read RSP s = word_sub stackpointer (word 56) /\
                                    read RBX s = vm /\
                                    read RBP s = word_zx (grey:int32) /\
                                    read R8 s = word_zx ((nargs_fn:int32->int32) u) /\
                                    read R9 s = word_zx ((args_fn:int32->int32) u) /\
                                    read R10 s = argv /\
                                    read R11 s = work /\
                                    read RCX s = word 0 /\
                                    read R14 s = word (LENGTH stk1) /\
                                    read R15 s = nodes /\
                                    read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                                    read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                    seen_mem seen nnodes seen' s /\
                                    work_stack_mem work 0 stk1 s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                                UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
                                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                  check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                ABBREV_TAC `pc_ac = pc + 0x215` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x192)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 402 = pc + 935`]; ALL_TAC] THEN
                                SUBGOAL_THEN `val (word_zx (u:int32):int64) = val u /\
                                              val (word (LENGTH (rest:int32 list)):int64) = LENGTH rest /\
                                              40 * val u + 40 <= 40 * nnodes /\
                                              4 * val u + 4 <= 4 * nnodes /\
                                              4 * LENGTH rest + 4 <= 4 * val (capwork:int64) /\
                                              nonoverlapping (word_add node_u (word 8):int64, 4) (word_add seen (word (4 * val (u:int32))), 4) /\
                                              nonoverlapping (word_add node_u (word 8):int64, 4) (word_add work (word (4 * LENGTH (rest:int32 list))), 4)` STRIP_ASSUME_TAC THENL
                                [EXPAND_TAC "node_u" THEN REWRITE_TAC[VAL_WORD_ZX_32_64; VAL_WORD; DIMINDEX_64; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
                                 SUBGOAL_THEN `(40 * val (u:int32) + 8) + 4 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                                 REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
                                 TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
                                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
                                SUBGOAL_THEN `read RAX s2 = word (LENGTH (rest:int32 list) + val ((nargs_fn:int32->int32) (u:int32)) + 1)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s2` then h else th)) THENL
                                [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64; VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES; WORD_ZX_32_64_EQ_WORD; GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
                                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--4) THEN
                                SUBGOAL_THEN `val (word (LENGTH (rest:int32 list) + val ((nargs_fn:int32->int32) (u:int32)) + 1):int64) =
                                              LENGTH rest + val ((nargs_fn:int32->int32) u) + 1` ASSUME_TAC THENL
                                [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP; NOT_LE] THEN
                                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--11) THEN
                                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (12--15) THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (EXPAND_TAC "stk1" THEN REWRITE_TAC[LENGTH; ADD1; GSYM WORD_ADD] THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "seen'" THEN MATCH_MP_TAC SEEN_MEM_UPDATE THEN
                                     EXISTS_TAC `s0:x86state` THEN
                                     ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                                     REPEAT CONJ_TAC THEN
                                     TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
                                     TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                                     X_GEN_TAC `v:int32` THEN STRIP_TAC THEN
                                     SUBGOAL_THEN `nonoverlapping (word_add (seen:int64) (word (4 * val (v:int32))), 4)
                                                                  (word_add seen (word (4 * val (u:int32))), 4)` ASSUME_TAC THENL
                                     [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `nnodes:num` THEN
                                      ASM_REWRITE_TAC[VAL_EQ] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                     SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "stk1" THEN MATCH_MP_TAC WORK_STACK_MEM_PUSH THEN
                                     EXISTS_TAC `val (capwork:int64)` THEN
                                     ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; ADD_CLAUSES] THEN
                                     REPEAT CONJ_TAC THEN
                                     TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
                                     TRY (EXPAND_TAC "exit_u" THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                                     MATCH_MP_TAC WORK_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                                     X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
                                     SUBGOAL_THEN `4 * j + 4 <= 4 * val (capwork:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                                     SUBGOAL_THEN `nonoverlapping (word_add (work:int64) (word (4 * j)), 4)
                                                                  (word_add work (word (4 * LENGTH (rest:int32 list))), 4)` ASSUME_TAC THENL
                                     [MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
                                      ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                                ACYCLIC_PRESERVE_ALL_TAC;
                                (* Compositional TCALC_X86_ACYCLIC_PUSH_CHILDREN *)
                                MP_TAC (SPECL [`val ((nargs_fn:int32->int32) (u:int32))`; `pc + 0x215`; `argv:int64`;
                                               `work:int64`; `argv_fn:int32->int32`; `nargv:num`;
                                               `capwork:int64`; `(args_fn:int32->int32) (u:int32)`;
                                               `(nargs_fn:int32->int32) (u:int32)`; `0`; `stk1:int32 list`]
                                              TCALC_X86_ACYCLIC_PUSH_CHILDREN) THEN
                                REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES] THEN
                                ANTS_TAC THENL [
                                  UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
                                  SUBGOAL_THEN `~(val ((nargs_fn:int32->int32) (u:int32)) = 0)` ASSUME_TAC THENL
                                  [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
                                  EXPAND_TAC "stk1" THEN REWRITE_TAC[LENGTH] THEN
                                  REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                  TRY SAFE_ARITH_TAC THEN NONOVERLAPPING_TAC;
                                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                  UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
                                  REPEAT CONJ_TAC THENL [
                                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THENL [
                                      FIRST_ASSUM (ACCEPT_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC);
                                      REWRITE_TAC[ARITH_RULE `(pc + 533) + 463 = pc + 996`];
                                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem] o
                                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[]
                                    ];
                                    SAFE_SUBSUMED_MAYCHANGE_TAC;
                                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                    ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (REWRITE_TAC[ARITH_RULE `(pc + 533) + 229 = pc + 762`] THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "stk'" THEN REWRITE_TAC[LENGTH_PUSH_CHILDREN_REC] THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "stk'" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    ACYCLIC_PRESERVE_ALL_TAC
                                  ]
                                ]
                              ];
                              FIRST_X_ASSUM (MP_TAC o SPECL
                                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                 `trail:int64`; `seen:int64`; `work:int64`;
                                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
                                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                                 `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                                 `deref_d:int32->num`; `fuel_en:int32`; `grey:int32`; `black:int32`;
                                 `stk':int32 list`; `seen':int32->int32`; `fuel':int64`; `stackpointer:int64`]) THEN
                              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                              ANTS_TAC THENL [
                                REPEAT CONJ_TAC THENL [
                                  FIRST_ASSUM (MP_TAC o REWRITE_RULE[acyclic_dfs_halts; LET_DEF; LET_END_DEF; NOT_CONS_NIL; HD; TL] o
                                    check (fun th -> can (find_term ((=) `acyclic_dfs_halts`)) (concl th))) THEN
                                  ASM_REWRITE_TAC[];
                                  EXPAND_TAC "stk'" THEN MATCH_MP_TAC ALL_PUSH_CHILDREN_REC THEN
                                  CONJ_TAC THENL [
                                    EXPAND_TAC "stk1" THEN REWRITE_TAC[ALL] THEN BETA_TAC THEN ASM_REWRITE_TAC[];
                                    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
                                    SUBGOAL_THEN `val ((argv_fn:int32->int32) (word_add ((args_fn:int32->int32) (u:int32)) (word i))) < nnodes` ASSUME_TAC THENL
                                    [FIRST_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                    SUBGOAL_THEN `~bit 31 ((argv_fn:int32->int32) (word_add ((args_fn:int32->int32) (u:int32)) (word i)))` ASSUME_TAC THENL
                                    [MATCH_MP_TAC WORD_LT_2_31_NOBIT31 THEN SAFE_ARITH_TAC;
                                     ASM_SIMP_TAC[WORD_AND_7FFFFFFF_NOBIT31]]
                                  ];
                                  EXPAND_TAC "stk'" THEN EXPAND_TAC "stk1" THEN REWRITE_TAC[LENGTH_PUSH_CHILDREN_REC; LENGTH] THEN SAFE_ARITH_TAC
                                ];
                                DISCH_THEN ACCEPT_TAC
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

(* Outer trail-scan loop at .Lac_trail (pc + 0x254 -> pc + 0x42b). *)
let TCALC_X86_ACYCLIC_TRAIL_LOOP = prove
 (`!cnt pc vm nodes argv bind_p env_p trail seen work
    nnodes nargv capbind capenv captrail capwork
    kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    deref_d fuel_en ntrail trail_slot trail_old acyc_d
    grey black i seen_fn fuel stackpointer.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     acyclic_trail_halts cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                         capbind capenv deref_d fuel_en capwork trail_slot trail_old acyc_d
                         grey black i seen_fn fuel /\
     i + cnt = ntrail /\
     (!j. i <= j /\ j < ntrail
          ==> (~bit 31 (trail_slot j) ==> val (trail_slot j) < val capbind) /\
              (bit 31 (trail_slot j) ==> val (word_and (trail_slot j) (word 0x7fffffff)) < val capenv)) /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     ntrail <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     acyclic_nonoverlap pc vm nodes argv bind_p env_p trail seen work
                        nnodes nargv capbind capenv captrail capwork stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RIP s = word (pc + 0x254) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\
                read RBP s = word_zx (grey:int32) /\
                read R12 s = word i /\
                read R13 s = word ntrail /\
                read R15 s = nodes /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                trail_mem trail ntrail trail_slot trail_old s /\
                seen_mem seen nnodes seen_fn s)
           (\s. let tr = acyclic_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn
                                           bind_fn env_fn argv_fn capbind capenv deref_d fuel_en capwork
                                           trail_slot trail_old acyc_d grey black i seen_fn fuel in
                read RIP s = word (pc + 0x42b) /\
                read RSP s = word_sub stackpointer (word 56) /\
                read RAX s = FST tr /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                seen_mem seen nnodes (FST (SND tr)) s /\
                read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND tr))
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R14] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 64), 8);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (seen, 4 * nnodes);
                       memory :> bytes (work, 4 * val capwork)] ,,
            MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THENL [
    (* cnt = 0: i = ntrail -> jae 407 -> mov $1,%eax; jmp 42b *)
    SUBGOAL_THEN `i:num = ntrail` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[acyclic_trail_aux; FST; SND] THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
    ABBREV_TAC `pc_ac = pc + 0x215` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x3f)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 63 = pc + 596`]; ALL_TAC] THEN
    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; LE_REFL] THEN
    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--4) THEN
    ACYCLIC_RO_FINISH_TAC;
    (* cnt = SUC cnt: i < ntrail *)
    SUBGOAL_THEN `i < ntrail /\
                  val (word i:int64) = i /\
                  val (word ntrail:int64) = ntrail` STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN TRY (MATCH_MP_TAC MOD_LT) THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    (* Reusable IH step helper from pc + 0x254 with SUC i *)
    let trail_ih_tac seen_tm fuel_tm =
      FIRST_X_ASSUM (MP_TAC o SPECL
        [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `trail:int64`; `seen:int64`; `work:int64`;
         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
         `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
         `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
         `deref_d:int32->num`; `fuel_en:int32`; `ntrail:num`; `trail_slot:num->int32`; `trail_old:num->int32`;
         `acyc_d:num->num`; `grey:int32`; `black:int32`; `SUC i`; seen_tm; fuel_tm; `stackpointer:int64`]) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        REPEAT CONJ_TAC THENL [
          FIRST_ASSUM (MP_TAC o CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE[acyclic_trail_halts; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `acyclic_trail_halts`)) (concl th))) THEN
          ASM_REWRITE_TAC[];
          ASM_ARITH_TAC;
          X_GEN_TAC `j:num` THEN STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC
        ];
        DISCH_THEN ACCEPT_TAC
      ] in
    ASM_CASES_TAC `~((trail_old:num->int32) i = word 0)` THENL [
      (* Compression trail entry (old_val <> 0) -> skip via 3ff -> 254 -> IH *)
      REWRITE_TAC[acyclic_trail_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x254`
       `\s. read RSP s = word_sub stackpointer (word 56) /\
            read RBX s = vm /\
            read RBP s = word_zx (grey:int32) /\
            read R12 s = word (SUC i) /\
            read R13 s = word ntrail /\
            read R15 s = nodes /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
            trail_mem trail ntrail trail_slot trail_old s /\
            seen_mem seen nnodes seen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
        FIRST_ASSUM (fun th -> if can (find_term ((=) `trail_mem`)) (concl th) then STRIP_ASSUME_TAC (MP (SPEC `i:num` (REWRITE_RULE[trail_mem] th)) (ASSUME `i < ntrail`)) else fail()) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) THEN
        ABBREV_TAC `pc_ac = pc + 0x215` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x3f)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 63 = pc + 596`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--5) THEN
        RESOLVE_RIP_TAC[WORD_SUB_0; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (6--7) THEN
        ACYCLIC_RO_FINISH_TAC;
        trail_ih_tac `seen_fn:int32->int32` `fuel:int64`
      ];
      (* Fresh bind entry (old_val = 0): load rhs into ESI at pc + 0x28f *)
      SUBGOAL_THEN `(trail_old:num->int32) i = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `e:int32 = trail_slot (i:num)` THEN
      ABBREV_TAC `rhs:int32 = if ~bit 31 (e:int32) then (bind_fn:int64->int32) (word_zx e)
                              else (env_fn:int64->int32) (word_zx (word_and e (word 0x7fffffff)))` THEN
      SUBGOAL_THEN `(~bit 31 (e:int32) ==> val e < val (capbind:int32)) /\
                    (bit 31 e ==> val (word_and e (word 0x7fffffff)) < val (capenv:int32))`
        STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "e" THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x28f`
       `\s. read RSP s = word_sub stackpointer (word 56) /\
            read RBX s = vm /\
            read RBP s = word_zx (grey:int32) /\
            read R12 s = word i /\
            read R13 s = word ntrail /\
            read R15 s = nodes /\
            read RSI s = word_zx (rhs:int32) /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
            trail_mem trail ntrail trail_slot trail_old s /\
            seen_mem seen nnodes seen_fn s` THEN
      CONJ_TAC THENL [
        ASM_CASES_TAC `bit 31 (e:int32)` THENL [
          (* bit 31 e -> env_fn (e & 0x7fffffff) *)
          ABBREV_TAC `sl:int32 = word_and (e:int32) (word 0x7fffffff)` THEN
          SUBGOAL_THEN `val (sl:int32) < val (capenv:int32) /\ rhs:int32 = (env_fn:int64->int32) (word_zx sl)` STRIP_ASSUME_TAC THENL
          [CONJ_TAC THENL [ASM_SIMP_TAC[]; UNABBREV_TAC "rhs" THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
          FIRST_ASSUM (fun th -> if can (find_term ((=) `trail_mem`)) (concl th) then STRIP_ASSUME_TAC (MP (SPEC `i:num` (REWRITE_RULE[trail_mem] th)) (ASSUME `i < ntrail`)) else fail()) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add env_p (word (4 * val (sl:int32))))) s0 = rhs` ASSUME_TAC THENL
          [FIRST_ASSUM (fun th ->
             if is_forall (concl th) && can (find_term ((=) `env_p:int64`)) (concl th)
             then MP_TAC (REWRITE_RULE[VAL_WORD_ZX_32_64] (SPEC `word_zx (sl:int32):int64` th)) else fail()) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN (fun h -> ASM_REWRITE_TAC[h])]; ALL_TAC] THEN
          ABBREV_TAC `pc_ac = pc + 0x215` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x3f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 63 = pc + 596`]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_0] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (6--8) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; TESTL_BIT31] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (9--10) THEN
          SUBGOAL_THEN `read RCX s10 = word_zx (sl:int32)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s10` then h else th)) THENL
          [EXPAND_TAC "sl" THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]; ALL_TAC] THEN
          SUBGOAL_THEN `val (word_zx (sl:int32):int64) = val sl` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC [11] THEN
          ACYCLIC_RO_FINISH_TAC;
          (* ~bit 31 e -> bind_fn e *)
          SUBGOAL_THEN `val (e:int32) < val (capbind:int32) /\ rhs:int32 = (bind_fn:int64->int32) (word_zx e)` STRIP_ASSUME_TAC THENL
          [CONJ_TAC THENL [ASM_SIMP_TAC[]; UNABBREV_TAC "rhs" THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
          FIRST_ASSUM (fun th -> if can (find_term ((=) `trail_mem`)) (concl th) then STRIP_ASSUME_TAC (MP (SPEC `i:num` (REWRITE_RULE[trail_mem] th)) (ASSUME `i < ntrail`)) else fail()) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add bind_p (word (4 * val (e:int32))))) s0 = rhs` ASSUME_TAC THENL
          [FIRST_ASSUM (fun th ->
             if is_forall (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th)
             then MP_TAC (REWRITE_RULE[VAL_WORD_ZX_32_64] (SPEC `word_zx (e:int32):int64` th)) else fail()) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN (fun h -> ASM_REWRITE_TAC[h])]; ALL_TAC] THEN
          ABBREV_TAC `pc_ac = pc + 0x215` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x3f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 63 = pc + 596`]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_0] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (6--8) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; TESTL_BIT31] THEN
          SUBGOAL_THEN `val (word_zx (e:int32):int64) = val e` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (9--11) THEN
          ACYCLIC_RO_FINISH_TAC
        ];
        (* At pc + 0x28f: test %esi, %esi *)
        ASM_CASES_TAC `rhs:int32 = word 0` THENL [
          REWRITE_TAC[acyclic_trail_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x254`
           `\s. read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\
                read RBP s = word_zx (grey:int32) /\
                read R12 s = word (SUC i) /\
                read R13 s = word ntrail /\
                read R15 s = nodes /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                trail_mem trail ntrail trail_slot trail_old s /\
                seen_mem seen nnodes seen_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
            ABBREV_TAC `pc_ac = pc + 0x215` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x7a)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 122 = pc + 655`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
            X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--4) THEN
            ACYCLIC_RO_FINISH_TAC;
            trail_ih_tac `seen_fn:int32->int32` `fuel:int64`
          ];
          (* rhs <> 0 -> val rhs < nnodes -> call tcalc_x86_deref *)
          SUBGOAL_THEN `val (rhs:int32) < nnodes` ASSUME_TAC THENL
          [ASM_CASES_TAC `bit 31 (e:int32)` THENL [
             UNDISCH_TAC `~((rhs:int32) = word 0)` THEN UNABBREV_TAC "rhs" THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
             FIRST_ASSUM (fun th ->
               if is_forall (concl th) && can (find_term ((=) `env_fn:int64->int32`)) (concl th) &&
                  can (find_term ((=) `nnodes:num`)) (concl th)
               then MATCH_MP_TAC th else fail()) THEN
             REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_SIMP_TAC[];
             UNDISCH_TAC `~((rhs:int32) = word 0)` THEN UNABBREV_TAC "rhs" THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
             FIRST_ASSUM (fun th ->
               if is_forall (concl th) && can (find_term ((=) `bind_fn:int64->int32`)) (concl th) &&
                  can (find_term ((=) `nnodes:num`)) (concl th)
               then MATCH_MP_TAC th else fail()) THEN
             REWRITE_TAC[VAL_WORD_ZX_32_64] THEN ASM_SIMP_TAC[]
           ]; ALL_TAC] THEN
          ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
          ABBREV_TAC `r:int32 = deref_at next rhs (deref_d rhs)` THEN
          SUBGOAL_THEN
            `(!j. j < (deref_d:int32->num) (rhs:int32) ==> ~((next:int32->int32) (deref_at next rhs j) = word 0)) /\
             (next:int32->int32) (r:int32) = word 0 /\
             val (r:int32) < nnodes` STRIP_ASSUME_TAC THENL
          [FIRST_ASSUM (fun th ->
             if can (find_term ((=) `vm_dag_wf`)) (concl th)
             then let wf = CONV_RULE (DEPTH_CONV BETA_CONV) (REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th) in
                  MP_TAC (MP (SPEC `rhs:int32` wf) (ASSUME `val (rhs:int32) < nnodes`))
             else fail()) THEN
           ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
           EXPAND_TAC "r" THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x29f`
           `\s. read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\
                read RBP s = word_zx (grey:int32) /\
                read R12 s = word i /\
                read R13 s = word ntrail /\
                read R15 s = nodes /\
                read RAX s = word_zx (r:int32) /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                trail_mem trail ntrail trail_slot trail_old s /\
                seen_mem seen nnodes seen_fn s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc:num`
             `\s. read RSP s = word_sub stackpointer (word 64) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x29f) /\
                  read RDI s = vm /\
                  read ESI s = rhs /\
                  read RBX s = vm /\
                  read RBP s = word_zx (grey:int32) /\
                  read R12 s = word i /\
                  read R13 s = word ntrail /\
                  read R15 s = nodes /\
                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  trail_mem trail ntrail trail_slot trail_old s /\
                  seen_mem seen nnodes seen_fn s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
              UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
              ABBREV_TAC `pc_ac = pc + 0x215` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x7a)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 122 = pc + 655`]; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC [3] THEN
              X86_STEP_NORM_TAC TCALC_X86_ACYCLIC_EXEC 4 THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              ACYCLIC_PRESERVE_ALL_TAC;
              MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                             `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                             `bind_fn:int64->int32`; `env_fn:int64->int32`; `rhs:int32`; `(deref_d:int32->num) (rhs:int32)`;
                             `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x29f):int64`]
                            TCALC_X86_DEREF_CORRECT) THEN
              REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
              ANTS_TAC THENL [
                ASM_REWRITE_TAC[];
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THENL [
                    FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                    FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem] o
                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                    MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                    MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`;
                      `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                      `argv_fn:int32->int32`] THEN ASM_REWRITE_TAC[]
                  ];
                  SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                  [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                  ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (MATCH_MP_TAC TRAIL_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (MATCH_MP_TAC SEEN_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                ]
              ]
            ];
            (* At pc + 0x29f: skip if ground, seen=black, or non-compound; else run DFS *)
            let trail_skip_to_254_pre =
              `\s. read RSP s = word_sub stackpointer (word 56) /\
                   read RBX s = vm /\
                   read RBP s = word_zx (grey:int32) /\
                   read R12 s = word (SUC i) /\
                   read R13 s = word ntrail /\
                   read R15 s = nodes /\
                   read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                   read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                   read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                   read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                   read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                   read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                   read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                   vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                              kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                   trail_mem trail ntrail trail_slot trail_old s /\
                   seen_mem seen nnodes seen_fn s` in
            ASM_CASES_TAC `word_and (flags_fn (r:int32)) (word 3:byte) = (word 0:byte)` THENL [
              REWRITE_TAC[acyclic_trail_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x254` trail_skip_to_254_pre THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                INST_ASSUM_TAC `r:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                ABBREV_TAC `node_r:int64 = word_add nodes (word (40 * val (r:int32)))` THEN
                ABBREV_TAC `pc_ac = pc + 0x215` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x8a)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 138 = pc + 671`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                SUBGOAL_THEN `read RDX s4 = node_r`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                [EXPAND_TAC "node_r" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                RESOLVE_RIP_TAC[VAL_WORD_0] THEN
                X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--8) THEN
                ACYCLIC_RO_FINISH_TAC;
                trail_ih_tac `seen_fn:int32->int32` `fuel:int64`
              ];
              ASM_CASES_TAC `seen_fn (r:int32) = (black:int32)` THENL [
                REWRITE_TAC[acyclic_trail_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x254` trail_skip_to_254_pre THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                  INST_ASSUM_TAC `r:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                  FIRST_ASSUM (fun th -> if can (find_term ((=) `seen_mem`)) (concl th) then ASSUME_TAC (MP (SPEC `r:int32` (REWRITE_RULE[seen_mem] th)) (ASSUME `val (r:int32) < nnodes`)) else fail()) THEN
                  ABBREV_TAC `node_r:int64 = word_add nodes (word (40 * val (r:int32)))` THEN
                  ABBREV_TAC `pc_ac = pc + 0x215` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x8a)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 138 = pc + 671`]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                  SUBGOAL_THEN `read RDX s4 = node_r`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                  [EXPAND_TAC "node_r" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                  RESOLVE_RIP_TAC[VAL_EQ_0] THEN
                  SUBGOAL_THEN `read RCX s6 = word_zx (r:int32)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                  [ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
                  SUBGOAL_THEN `val (word_zx (r:int32):int64) = val r` ASSUME_TAC THENL
                  [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--10) THEN
                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (11--12) THEN
                  ACYCLIC_RO_FINISH_TAC;
                  trail_ih_tac `seen_fn:int32->int32` `fuel:int64`
                ];
                ASM_CASES_TAC `~(kind_fn (r:int32) = (word 0:byte)) /\ ~(kind_fn (r:int32) = (word 8:byte))` THENL [
                  REWRITE_TAC[acyclic_trail_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x254` trail_skip_to_254_pre THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                    INST_ASSUM_TAC `r:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                    FIRST_ASSUM (fun th -> if can (find_term ((=) `seen_mem`)) (concl th) then ASSUME_TAC (MP (SPEC `r:int32` (REWRITE_RULE[seen_mem] th)) (ASSUME `val (r:int32) < nnodes`)) else fail()) THEN
                    ABBREV_TAC `node_r:int64 = word_add nodes (word (40 * val (r:int32)))` THEN
                    ABBREV_TAC `pc_ac = pc + 0x215` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x8a)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 138 = pc + 671`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                    SUBGOAL_THEN `read RDX s4 = node_r`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                    [EXPAND_TAC "node_r" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                    RESOLVE_RIP_TAC[VAL_EQ_0] THEN
                    SUBGOAL_THEN `read RCX s6 = word_zx (r:int32)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                    [ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
                    SUBGOAL_THEN `val (word_zx (r:int32):int64) = val r` ASSUME_TAC THENL
                    [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--10) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (11--13) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `0 < 256`] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (14--15) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `8 < 256`] THEN
                    X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (16--17) THEN
                    ACYCLIC_RO_FINISH_TAC;
                    trail_ih_tac `seen_fn:int32->int32` `fuel:int64`
                  ];
                  (* Compound root r: factor arrival at pc + 0x2df *)
                  ENSURES_SEQUENCE_TAC `pc + 0x2df`
                   `\s. read RSP s = word_sub stackpointer (word 56) /\
                        read RBX s = vm /\
                        read RBP s = word_zx (grey:int32) /\
                        read RCX s = word_zx (r:int32) /\
                        read R12 s = word i /\
                        read R13 s = word ntrail /\
                        read R15 s = nodes /\
                        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                        read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        trail_mem trail ntrail trail_slot trail_old s /\
                        seen_mem seen nnodes seen_fn s` THEN
                  CONJ_TAC THENL [
                    ASM_CASES_TAC `kind_fn (r:int32) = (word 0:byte)` THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                      INST_ASSUM_TAC `r:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                      FIRST_ASSUM (fun th -> if can (find_term ((=) `seen_mem`)) (concl th) then ASSUME_TAC (MP (SPEC `r:int32` (REWRITE_RULE[seen_mem] th)) (ASSUME `val (r:int32) < nnodes`)) else fail()) THEN
                      ABBREV_TAC `node_r:int64 = word_add nodes (word (40 * val (r:int32)))` THEN
                      ABBREV_TAC `pc_ac = pc + 0x215` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x8a)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 138 = pc + 671`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                      SUBGOAL_THEN `read RDX s4 = node_r`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                      [EXPAND_TAC "node_r" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                      RESOLVE_RIP_TAC[VAL_EQ_0] THEN
                      SUBGOAL_THEN `read RCX s6 = word_zx (r:int32)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                      [ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
                      SUBGOAL_THEN `val (word_zx (r:int32):int64) = val r` ASSUME_TAC THENL
                      [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--10) THEN
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (11--13) THEN
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `0 < 256`] THEN
                      ACYCLIC_RO_FINISH_TAC;
                      SUBGOAL_THEN `kind_fn (r:int32) = (word 8:byte) /\ ~((word 8:byte) = word 0)` STRIP_ASSUME_TAC THENL
                      [CONJ_TAC THENL [ASM_MESON_TAC[]; CONV_TAC WORD_REDUCE_CONV]; ALL_TAC] THEN
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                      INST_ASSUM_TAC `r:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                      FIRST_ASSUM (fun th -> if can (find_term ((=) `seen_mem`)) (concl th) then ASSUME_TAC (MP (SPEC `r:int32` (REWRITE_RULE[seen_mem] th)) (ASSUME `val (r:int32) < nnodes`)) else fail()) THEN
                      ABBREV_TAC `node_r:int64 = word_add nodes (word (40 * val (r:int32)))` THEN
                      ABBREV_TAC `pc_ac = pc + 0x215` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x8a)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 138 = pc + 671`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--4) THEN
                      SUBGOAL_THEN `read RDX s4 = node_r`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s4` then h else th)) THENL
                      [EXPAND_TAC "node_r" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (5--6) THEN
                      RESOLVE_RIP_TAC[VAL_EQ_0] THEN
                      SUBGOAL_THEN `read RCX s6 = word_zx (r:int32)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s6` then h else th)) THENL
                      [ASM_REWRITE_TAC[WORD_ZX_32_64_32]; ALL_TAC] THEN
                      SUBGOAL_THEN `val (word_zx (r:int32):int64) = val r` ASSUME_TAC THENL
                      [REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (7--10) THEN
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (11--13) THEN
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `0 < 256`] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (14--15) THEN
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD; ARITH_RULE `8 < 256`] THEN
                      ACYCLIC_RO_FINISH_TAC
                    ];
                    (* At pc + 0x2df: check capwork < 1 *)
                    ASM_CASES_TAC `val (capwork:int64) < 1` THENL [
                      REWRITE_TAC[acyclic_trail_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                      ABBREV_TAC `pc_ac = pc + 0x215` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0xca)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 202 = pc + 735`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `1 MOD 2 EXP 64 = 1`] THEN
                      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--4) THEN
                      ACYCLIC_RO_FINISH_TAC;
                      (* 1 <= val capwork -> push [r] -> TCALC_X86_ACYCLIC_DFS_LOOP *)
                      ABBREV_TAC `dres = acyclic_dfs_aux ((acyc_d:num->num) (i:num)) kind_fn flags_fn nargs_fn args_fn val_fn
                                                         bind_fn env_fn argv_fn capbind capenv deref_d fuel_en
                                                         capwork grey black [r] seen_fn fuel` THEN
                      ABBREV_TUPLE_TAC "dres" ["drc"; "seen1"; "fuel1"] THEN
                      SUBGOAL_THEN `acyclic_dfs_halts ((acyc_d:num->num) (i:num)) kind_fn flags_fn nargs_fn args_fn val_fn
                                                      bind_fn env_fn argv_fn capbind capenv deref_d fuel_en
                                                      capwork grey black [r] seen_fn fuel` ASSUME_TAC THENL
                      [FIRST_ASSUM (MP_TAC o CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE[acyclic_trail_halts; LET_DEF; LET_END_DEF] o
                         check (fun th -> can (find_term ((=) `acyclic_trail_halts`)) (concl th))) THEN
                       ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x2fa`
                       `\s. read RSP s = word_sub stackpointer (word 56) /\
                            read RBX s = vm /\
                            read RBP s = word_zx (grey:int32) /\
                            read R12 s = word i /\
                            read R13 s = word ntrail /\
                            read R14 s = word (LENGTH [r]) /\
                            read R15 s = nodes /\
                            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                            read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                            trail_mem trail ntrail trail_slot trail_old s /\
                            seen_mem seen nnodes seen_fn s /\
                            work_stack_mem work 0 [r] s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                        UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
                        ABBREV_TAC `pc_ac = pc + 0x215` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0xca)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 202 = pc + 735`]; ALL_TAC] THEN
                        SUBGOAL_THEN `4 <= 4 * val (capwork:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `1 MOD 2 EXP 64 = 1`] THEN
                        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (3--5) THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; LENGTH; ONE] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (REWRITE_TAC[work_stack_mem; LENGTH; REVERSE; APPEND; ARITH_RULE `j < SUC 0 <=> j = 0`] THEN
                             GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_0; MULT_CLAUSES; WORD_ADD_0; EL; HD] THEN
                             ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
                        ACYCLIC_PRESERVE_ALL_TAC;
                        (* Branch on drc = word 1 *)
                        ASM_CASES_TAC `drc:int64 = word 1` THENL [
                          REWRITE_TAC[acyclic_trail_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x3ff`
                           `\s. read RSP s = word_sub stackpointer (word 56) /\
                                read RBX s = vm /\
                                read RBP s = word_zx (grey:int32) /\
                                read R12 s = word i /\
                                read R13 s = word ntrail /\
                                read R15 s = nodes /\
                                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                trail_mem trail ntrail trail_slot trail_old s /\
                                seen_mem seen nnodes seen1 s` THEN
                          CONJ_TAC THENL [
                            MP_TAC (SPECL
                              [`(acyc_d:num->num) i`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
                               `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen:int64`; `work:int64`;
                               `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
                               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                               `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                               `deref_d:int32->num`; `fuel_en:int32`; `grey:int32`; `black:int32`;
                               `[r:int32]`; `seen_fn:int32->int32`; `fuel:int64`; `stackpointer:int64`]
                              TCALC_X86_ACYCLIC_DFS_LOOP) THEN
                            ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ALL; LENGTH] THEN
                            BETA_TAC THEN
                            ANTS_TAC THENL [
                              CONJ_TAC THENL [
                                SUBGOAL_THEN `~bit 31 (r:int32)` ASSUME_TAC THENL
                                [MATCH_MP_TAC WORD_LT_2_31_NOBIT31 THEN SAFE_ARITH_TAC;
                                 ASM_SIMP_TAC[WORD_AND_7FFFFFFF_NOBIT31]];
                                SAFE_ARITH_TAC
                              ];
                              DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                                let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                                MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                              UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
                              REPEAT CONJ_TAC THENL [
                                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH];
                                SAFE_SUBSUMED_MAYCHANGE_TAC;
                                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                ASM_REWRITE_TAC[] THEN ACYCLIC_PRESERVE_ALL_TAC
                              ]
                            ];
                            ENSURES_SEQUENCE_TAC `pc + 0x254`
                             `\s. read RSP s = word_sub stackpointer (word 56) /\
                                  read RBX s = vm /\
                                  read RBP s = word_zx (grey:int32) /\
                                  read R12 s = word (SUC i) /\
                                  read R13 s = word ntrail /\
                                  read R15 s = nodes /\
                                  read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                                  read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                                  read (memory :> bytes32 (word_add vm (word 168))) s = black /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                  trail_mem trail ntrail trail_slot trail_old s /\
                                  seen_mem seen nnodes seen1 s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
                              ABBREV_TAC `pc_ac = pc + 0x215` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x1ea)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 490 = pc + 1023`]; ALL_TAC] THEN
                              X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (1--2) THEN
                              ACYCLIC_RO_FINISH_TAC;
                              trail_ih_tac `seen1:int32->int32` `fuel1:int64`
                            ]
                          ];
                          (* drc <> 1 -> TCALC_X86_ACYCLIC_DFS_LOOP directly hits pc + 0x42b! *)
                          REWRITE_TAC[acyclic_trail_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                          MP_TAC (SPECL
                            [`(acyc_d:num->num) i`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
                             `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen:int64`; `work:int64`;
                             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
                             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                             `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                             `deref_d:int32->num`; `fuel_en:int32`; `grey:int32`; `black:int32`;
                             `[r:int32]`; `seen_fn:int32->int32`; `fuel:int64`; `stackpointer:int64`]
                            TCALC_X86_ACYCLIC_DFS_LOOP) THEN
                          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ALL; LENGTH] THEN
                          BETA_TAC THEN
                          ANTS_TAC THENL [
                            CONJ_TAC THENL [
                              SUBGOAL_THEN `~bit 31 (r:int32)` ASSUME_TAC THENL
                              [MATCH_MP_TAC WORD_LT_2_31_NOBIT31 THEN SAFE_ARITH_TAC;
                               ASM_SIMP_TAC[WORD_AND_7FFFFFFF_NOBIT31]];
                              SAFE_ARITH_TAC
                            ];
                            DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                              let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                            UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
                            REPEAT CONJ_TAC THENL [
                              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH];
                              SAFE_SUBSUMED_MAYCHANGE_TAC;
                              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                              ASM_REWRITE_TAC[] THEN ACYCLIC_PRESERVE_ALL_TAC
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

(* Main theorem: tcalc_x86_acyclic at core offset 0x215 (549B). *)
let TCALC_X86_ACYCLIC_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p trail seen work
    nnodes nargv capbind capenv captrail capwork
    kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    deref_d fuel_en mark ntrail trail_slot trail_old acyc_d
    seengen seen_fn fuel stackpointer returnaddress.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     acyclic_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                   capbind capenv deref_d fuel_en capwork mark ntrail trail_slot trail_old
                   acyc_d seengen seen_fn fuel /\
     mark <= ntrail /\
     (!i. mark <= i /\ i < ntrail
          ==> (~bit 31 (trail_slot i) ==> val (trail_slot i) < val capbind) /\
              (bit 31 (trail_slot i) ==> val (word_and (trail_slot i) (word 0x7fffffff)) < val capenv)) /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     ntrail <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     acyclic_nonoverlap pc vm nodes argv bind_p env_p trail seen work
                        nnodes nargv capbind capenv captrail capwork stackpointer
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
                read RIP s = word (pc + 0x215) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\
                read RSI s = word mark /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                trail_mem trail ntrail trail_slot trail_old s /\
                seen_mem seen nnodes seen_fn s)
           (\s. let ares = acyclic_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                        capbind capenv deref_d fuel_en capwork mark ntrail trail_slot trail_old
                                        acyc_d seengen seen_fn fuel in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST ares /\
                read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND ares) /\
                seen_mem seen nnodes (FST (SND (SND ares))) s /\
                read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND ares)))
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 64), 64);
                       memory :> bytes (word_add vm (word 144), 8);
                       memory :> bytes (word_add vm (word 168), 4);
                       memory :> bytes (seen, 4 * nnodes);
                       memory :> bytes (work, 4 * val capwork)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; acyclic_spec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `rbx_0:int64` `read RBX` THEN
  GHOST_INTRO_TAC `rbp_0:int64` `read RBP` THEN
  GHOST_INTRO_TAC `r12_0:int64` `read R12` THEN
  GHOST_INTRO_TAC `r13_0:int64` `read R13` THEN
  GHOST_INTRO_TAC `r14_0:int64` `read R14` THEN
  GHOST_INTRO_TAC `r15_0:int64` `read R15` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBX` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R12` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R13` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R14` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R15` THEN
  let epilogue_tac =
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
    ABBREV_TAC `pc_ac = pc + 0x215` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ac + 0x216)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ac" THEN REWRITE_TAC[ARITH_RULE `(pc + 533) + 534 = pc + 1067`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_ACYCLIC_EXEC (1--8) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; PAIR]) THEN
    ACYCLIC_RO_FINISH_TAC in
  SUBGOAL_THEN `val (word mark:int64) = mark /\ val (word ntrail:int64) = ntrail` STRIP_ASSUME_TAC THENL
  [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `ntrail <= mark` THENL [
    (* No fresh bindings: return 1 immediately *)
    ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x42b`
     `\s. read RSP s = word_sub stackpointer (word 56) /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RAX s = word 1 /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          seen_mem seen nnodes seen_fn s /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
      UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_ac = pc + 0x215` THEN
      SUBGOAL_THEN `read RIP s0 = word pc_ac`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_ac" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_ACYCLIC_EXEC (1--7) THEN
      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (8--12) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LE] THEN
      X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (13--14) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      ACYCLIC_PRESERVE_ALL_TAC;
      epilogue_tac
    ];
    (* mark < ntrail: check seengen >= 0xfffffffd (4294967293) *)
    ASM_CASES_TAC `4294967293 <= val (seengen:int32)` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x42b`
       `\s. read RSP s = word_sub stackpointer (word 56) /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RAX s = word 0xfffffffffffffffa /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
            seen_mem seen nnodes seen_fn s /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
        UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
        ABBREV_TAC `pc_ac = pc + 0x215` THEN
        SUBGOAL_THEN `read RIP s0 = word pc_ac`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_ac" THEN REFL_TAC; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_ACYCLIC_EXEC (1--7) THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (8--12) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LE] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (13--15) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_IMM_CF_EQ;
                        ARITH_RULE `4294967293 < 2 EXP 32`] THEN
        X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC [16] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        ACYCLIC_PRESERVE_ALL_TAC;
        epilogue_tac
      ];
      (* Normal path: bump seengen by 2 (grey = seengen+1, black = seengen+2) -> TRAIL_LOOP -> epilogue *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ABBREV_TAC `grey:int32 = word_add seengen (word 1)` THEN
      ABBREV_TAC `black:int32 = word_add seengen (word 2)` THEN
      ABBREV_TAC `tr = acyclic_trail_aux (ntrail - mark) kind_fn flags_fn nargs_fn args_fn val_fn
                                         bind_fn env_fn argv_fn capbind capenv deref_d fuel_en capwork
                                         trail_slot trail_old acyc_d grey black mark seen_fn fuel` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x42b`
       `\s. read RSP s = word_sub stackpointer (word 56) /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RAX s = FST tr /\
            read (memory :> bytes32 (word_add vm (word 168))) s = black /\
            seen_mem seen nnodes (FST (SND tr)) s /\
            read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND tr)` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x254`
         `\s. read RSP s = word_sub stackpointer (word 56) /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RBX s = vm /\
              read RBP s = word_zx (grey:int32) /\
              read R12 s = word mark /\
              read R13 s = word ntrail /\
              read R15 s = nodes /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes32 (word_add vm (word 168))) s = black /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              trail_mem trail ntrail trail_slot trail_old s /\
              seen_mem seen nnodes seen_fn s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_ACYCLIC) THEN
          UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_ac = pc + 0x215` THEN
          SUBGOAL_THEN `read RIP s0 = word pc_ac`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_ac" THEN REFL_TAC; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_ACYCLIC_EXEC (1--7) THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (8--12) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LE] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (13--15) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_IMM_CF_EQ;
                        ARITH_RULE `4294967293 < 2 EXP 32`] THEN
          X86_STEPS_TAC TCALC_X86_ACYCLIC_EXEC (16--19) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
          REPEAT CONJ_TAC THEN
          TRY (EXPAND_TAC "grey" THEN REWRITE_TAC[WORD_SX_64_32] THEN AP_TERM_TAC THEN
               MP_TAC (SPECL [`seengen:int32`; `1`] WORD_ZX_ADD_32_64) THEN
               REWRITE_TAC[VAL_WORD; DIMINDEX_64; MULT_CLAUSES; ARITH_RULE `1 < 2 EXP 32 /\ 1 MOD 2 EXP 64 = 1`] THEN
               DISCH_THEN ACCEPT_TAC THEN NO_TAC) THEN
          ACYCLIC_PRESERVE_ALL_TAC;
          MP_TAC (SPECL
            [`ntrail - mark`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
             `bind_p:int64`; `env_p:int64`; `trail:int64`; `seen:int64`; `work:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`; `capwork:int64`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
             `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
             `deref_d:int32->num`; `fuel_en:int32`; `ntrail:num`; `trail_slot:num->int32`; `trail_old:num->int32`;
             `acyc_d:num->num`; `grey:int32`; `black:int32`; `mark:num`; `seen_fn:int32->int32`; `fuel:int64`;
             `stackpointer:int64`]
            TCALC_X86_ACYCLIC_TRAIL_LOOP) THEN
          REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          ANTS_TAC THENL [
            FIRST_ASSUM (MP_TAC o REWRITE_RULE[acyclic_halts; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `acyclic_halts`)) (concl th))) THEN
            ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
            DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
              let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
              MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
            UNPACK_ACYCLIC_NONOVERLAP_TAC THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC (stack_frame_rews `64`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              ASM_REWRITE_TAC[] THEN ACYCLIC_PRESERVE_ALL_TAC
            ]
          ]
        ];
        epilogue_tac
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_DEREF_COMPRESS_CORRECT (0x135, 224B) + TCALC_X86_ACYCLIC_CORRECT (0x215, 549B) + core ELF link\n";;
