(* ========================================================================= *)
(* Shared DAG-VM memory predicates and array-update lemmas for Tier 1-3      *)
(* proofs (acyclic, same, unify, separated, possible, guard_count,           *)
(* decide_guards, decide_step) over real 40-byte tr_node / tr_slot /         *)
(* 232-byte tr_x86_vm structures.                                            *)
(* ========================================================================= *)

(* Any two distinct slots of a contiguous stride-s array of n elements are
   nonoverlapping (provided s * n <= 2^64). *)
let NONOVERLAPPING_ARRAY_SLOT = prove
 (`!(a:int64) s n i j.
     s * n <= 2 EXP 64 /\ i < n /\ j < n /\ ~(i = j)
     ==> nonoverlapping (word_add a (word (s * i)), s)
                        (word_add a (word (s * j)), s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_64_OFFSET_BOTH THEN
  SUBGOAL_THEN `s * i + s <= s * j \/ s * j + s <= s * i` MP_TAC THENL
  [DISJ_CASES_TAC (ARITH_RULE `i + 1 <= j \/ j + 1 <= i \/ i = j`) THENL
   [DISJ1_TAC THEN
    MATCH_MP_TAC (ARITH_RULE `s * (i + 1) <= s * j ==> s * i + s <= s * j`) THEN
    ASM_SIMP_TAC[LE_MULT_LCANCEL];
    POP_ASSUM DISJ_CASES_TAC THENL
    [DISJ2_TAC THEN
     MATCH_MP_TAC (ARITH_RULE `s * (j + 1) <= s * i ==> s * j + s <= s * i`) THEN
     ASM_SIMP_TAC[LE_MULT_LCANCEL];
     ASM_MESON_TAC[]]];
   STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `s * j + s <= s * n` MP_TAC THENL
    [REWRITE_TAC[ARITH_RULE `s * j + s = s * (j + 1)`] THEN
     MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
     ASM_ARITH_TAC];
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `s * i + s <= s * n` MP_TAC THENL
    [REWRITE_TAC[ARITH_RULE `s * i + s = s * (i + 1)`] THEN
     MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC;
     ASM_ARITH_TAC]]]);;

(* Well-formedness of deref chains and child indices on a real tr_node DAG. *)
let vm_dag_wf = new_definition
 `vm_dag_wf (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
            (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
            (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
            (argv_fn:int32->int32) (deref_d:int32->num) : bool =
    let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
    (!x:int32. val x < nnodes
      ==> (!i. i < deref_d x ==> ~(next (deref_at next x i) = word 0)) /\
          next (deref_at next x (deref_d x)) = word 0 /\
          (!i. i <= deref_d x ==> val (deref_at next x i) < nnodes) /\
          val (args_fn x) + val (nargs_fn x) <= nargv /\
          (!k. k < val (nargs_fn x)
               ==> val (argv_fn (word_add (args_fn x) (word k))) < nnodes))`;;

(* Real memory layout of the core DAG arrays inside tr_x86_vm:
   nodes[0..nnodes) (40B each), argv[0..nargv) (4B each),
   bind[0..capbind) (4B each), env[0..capenv) (4B each). *)
let vm_dag_mem = new_definition
 `vm_dag_mem (vm:int64) (nodes:int64) (argv:int64) (bind_p:int64) (env_p:int64)
             (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
             (kind_fn:int32->byte) (flags_fn:int32->byte)
             (nargs_fn:int32->int32) (args_fn:int32->int32)
             (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
             (argv_fn:int32->int32) (s:x86state) <=>
    read (memory :> bytes64 vm) s = nodes /\
    read (memory :> bytes64 (word_add vm (word 8))) s = argv /\
    read (memory :> bytes64 (word_add vm (word 16))) s = bind_p /\
    read (memory :> bytes64 (word_add vm (word 24))) s = env_p /\
    read (memory :> bytes32 (word_add vm (word 160))) s = capbind /\
    read (memory :> bytes32 (word_add vm (word 164))) s = capenv /\
    (!u:int32. val u < nnodes
      ==> let node = word_add nodes (word (40 * val u)) in
          read (memory :> bytes8 node) s = kind_fn u /\
          read (memory :> bytes8 (word_add node (word 1))) s = flags_fn u /\
          read (memory :> bytes32 (word_add node (word 4))) s = nargs_fn u /\
          read (memory :> bytes32 (word_add node (word 8))) s = args_fn u /\
          read (memory :> bytes64 (word_add node (word 24))) s = val_fn u) /\
    (!k:int64. val k < val capbind
      ==> read (memory :> bytes32 (word_add bind_p (word (4 * val k)))) s = bind_fn k) /\
    (!k:int64. val k < val capenv
      ==> read (memory :> bytes32 (word_add env_p (word (4 * val k)))) s = env_fn k) /\
    (!j:int32. val j < nargv
      ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j)`;;

(* Any well-formed DAG state immediately supplies `deref_chain_mem` for any
   in-bounds node id `t`. *)
let VM_DAG_MEM_IMP_DEREF_CHAIN = prove
 (`!vm nodes argv bind_p env_p nnodes nargv capbind capenv
     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn deref_d t s.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
     val (t:int32) < nnodes
     ==> deref_chain_mem vm nodes bind_p env_p capbind capenv
                         kind_fn val_fn bind_fn env_fn t (deref_d t) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[vm_dag_wf; vm_dag_mem; deref_chain_mem; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `val (deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) t i) < nnodes`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* Work stack above `base`: `work[base .. base + LENGTH stk)` stores `REV stk`,
   so the top element `HD stk` sits at `work[base + LENGTH (TL stk)]`. *)
let work_stack_mem = new_definition
 `work_stack_mem (work:int64) (base:num) (stk:int32 list) (s:x86state) <=>
    !j. j < LENGTH stk
        ==> read (memory :> bytes32 (word_add work (word (4 * (base + j))))) s =
              EL j (REVERSE stk)`;;

(* Generation-stamped `seen[0..nnodes)` array. *)
let seen_mem = new_definition
 `seen_mem (seen:int64) (nnodes:num) (seen_fn:int32->int32) (s:x86state) <=>
    !u:int32. val u < nnodes
      ==> read (memory :> bytes32 (word_add seen (word (4 * val u)))) s = seen_fn u`;;

(* 16-byte hash-table entries `(key:int64, gen:int32)` for `.Lpairs_add`. *)
let pairs_mem = new_definition
 `pairs_mem (pairs:int64) (mask:int64) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
            (s:x86state) <=>
    !slot:int64. val slot <= val mask
      ==> let p = word_add pairs (word (16 * val slot)) in
          read (memory :> bytes64 p) s = pkey_fn slot /\
          read (memory :> bytes32 (word_add p (word 8))) s = pgen_fn slot`;;

(* Top element of a non-empty work stack sits at `base + LENGTH rest`. *)
let WORK_STACK_MEM_TOP = prove
 (`!work base top rest s.
     work_stack_mem work base (CONS top rest) s
     ==> read (memory :> bytes32 (word_add work (word (4 * (base + LENGTH rest))))) s = top`,
  REPEAT GEN_TAC THEN REWRITE_TAC[work_stack_mem; LENGTH; REVERSE] THEN
  DISCH_THEN (MP_TAC o SPEC `LENGTH (rest:int32 list)`) THEN
  REWRITE_TAC[LT_SUC_LE; LE_REFL; EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD]);;

(* Popping the top element preserves `work_stack_mem` for `rest`. *)
let WORK_STACK_MEM_POP = prove
 (`!work base top rest s.
     work_stack_mem work base (CONS top rest) s
     ==> work_stack_mem work base rest s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[work_stack_mem; LENGTH; REVERSE] THEN
  DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `j:num`) THEN
  ASM_SIMP_TAC[ARITH_RULE `j < n ==> j < SUC n`; EL_APPEND; LENGTH_REVERSE]);;

(* Pushing one element `x` at `base + LENGTH stk` extends `work_stack_mem`. *)
let WORK_STACK_MEM_PUSH = prove
 (`!work base capwork x stk s.
     4 * capwork <= 2 EXP 64 /\
     base + LENGTH stk < capwork /\
     work_stack_mem work base stk s /\
     read (memory :> bytes32 (word_add work (word (4 * (base + LENGTH stk))))) s = x
     ==> work_stack_mem work base (CONS x stk) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[work_stack_mem; LENGTH; REVERSE] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j < LENGTH (stk:int32 list)` THENL [
    ASM_SIMP_TAC[EL_APPEND; LENGTH_REVERSE];
    SUBGOAL_THEN `j = LENGTH (stk:int32 list)` SUBST_ALL_TAC THENL
    [ASM_ARITH_TAC;
     ASM_REWRITE_TAC[EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD]]
  ]);;

(* Updating seen[u] = gen when val u < nnodes updates `seen_mem` functionally. *)
let SEEN_MEM_UPDATE = prove
 (`!seen nnodes seen_fn (u:int32) (gen:int32) s s'.
     4 * nnodes <= 2 EXP 64 /\
     val u < nnodes /\
     seen_mem seen nnodes seen_fn s /\
     read (memory :> bytes32 (word_add seen (word (4 * val u)))) s' = gen /\
     (!v:int32. val v < nnodes /\ ~(v = u)
       ==> read (memory :> bytes32 (word_add seen (word (4 * val v)))) s' =
             read (memory :> bytes32 (word_add seen (word (4 * val v)))) s)
     ==> seen_mem seen nnodes (\v. if v = u then gen else seen_fn v) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[seen_mem] THEN STRIP_TAC THEN
  X_GEN_TAC `v:int32` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `v:int32 = u` THEN ASM_SIMP_TAC[]);;

(* Preserving `work_stack_mem` across a state transition that leaves all
   active slots `work[base .. base + LENGTH stk)` unchanged. *)
let WORK_STACK_MEM_PRESERVED = prove
 (`!work base stk s s'.
     work_stack_mem work base stk s /\
     (!j. j < LENGTH stk
          ==> read (memory :> bytes32 (word_add work (word (4 * (base + j))))) s' =
                read (memory :> bytes32 (word_add work (word (4 * (base + j))))) s)
     ==> work_stack_mem work base stk s'`,
  REWRITE_TAC[work_stack_mem] THEN MESON_TAC[]);;

(* Pure functional representation of pushing a slice of children
   `argv_fn (args + k0) .. argv_fn (args + nargs - 1)` onto `stk`. *)
let push_children_rec = define
 `(push_children_rec (argv_fn:int32->int32) (args:int32) (k:num) 0 (stk:int32 list) = stk) /\
  (push_children_rec argv_fn args k (SUC cnt) stk =
     push_children_rec argv_fn args (SUC k) cnt
       (CONS (argv_fn (word_add args (word k))) stk))`;;

let LENGTH_PUSH_CHILDREN_REC = prove
 (`!cnt argv_fn args k stk.
     LENGTH (push_children_rec argv_fn args k cnt stk) = LENGTH stk + cnt`,
  INDUCT_TAC THEN REWRITE_TAC[push_children_rec; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let WORD_ADD_ZX_32_64_SUBWORD = prove
 (`!(a:int32) (b:int32).
     word_subword (word_add (word_zx a:int64) (word_zx b:int64)) (0, 32) = word_add a b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_ADD; VAL_WORD_ZX_GEN;
              DIMINDEX_32; DIMINDEX_64; EXP; DIV_1; ARITH_RULE `MIN 32 32 = 32`;
              MOD_MOD_EXP_MIN; ARITH_RULE `MIN 64 32 = 32`] THEN
  SUBGOAL_THEN `val (a:int32) MOD 2 EXP 64 = val a /\ val (b:int32) MOD 2 EXP 64 = val b`
    (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THENL
  [MP_TAC (ISPEC `a:int32` VAL_BOUND); MP_TAC (ISPEC `b:int32` VAL_BOUND)] THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let WORD_4_MUL_ADD = prove
 (`!(a:int64) (b:num) (j:num).
     word_add a (word (4 * (b + j))) = word_add (word_add a (word (4 * b))) (word (4 * j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LEFT_ADD_DISTRIB; WORD_ADD] THEN CONV_TAC WORD_RULE);;

let VAL_WORD_ADD_32_LT = prove
 (`!(a:int32) (k:num).
     val a + k < 2 EXP 32 ==> val (word_add a (word k)) = val a + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
  [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
   MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

(* Updating a single 16-byte entry `(key, gen)` in `pairs[0..mask]` updates `pairs_mem`. *)
let PAIRS_MEM_UPDATE = prove
 (`!pairs mask pkey_fn pgen_fn (slot:int64) (key:int64) (gen:int32) s s'.
     val slot <= val mask /\
     pairs_mem pairs mask pkey_fn pgen_fn s /\
     read (memory :> bytes64 (word_add pairs (word (16 * val slot)))) s' = key /\
     read (memory :> bytes32 (word_add (word_add pairs (word (16 * val slot))) (word 8))) s' = gen /\
     (!j:int64. val j <= val mask /\ ~(j = slot)
       ==> let p = word_add pairs (word (16 * val j)) in
           read (memory :> bytes64 p) s' = read (memory :> bytes64 p) s /\
           read (memory :> bytes32 (word_add p (word 8))) s' =
             read (memory :> bytes32 (word_add p (word 8))) s)
     ==> pairs_mem pairs mask
           (\j. if j = slot then key else pkey_fn j)
           (\j. if j = slot then gen else pgen_fn j) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pairs_mem; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  X_GEN_TAC `j:int64` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `j:int64 = slot` THEN ASM_SIMP_TAC[]);;

(* Pair work stack for `same` and `unify`: `work[0 .. 2 * LENGTH ps)` stores
   `REVERSE ps` as consecutive `(x, y)` pairs (`work[2*j] = FST`, `work[2*j+1] = SND`). *)
let pair_stack_mem = new_definition
 `pair_stack_mem (work:int64) (ps:(int32#int32)list) (s:x86state) <=>
    !j. j < LENGTH ps
        ==> read (memory :> bytes32 (word_add work (word (4 * (2 * j))))) s = FST (EL j (REVERSE ps)) /\
            read (memory :> bytes32 (word_add work (word (4 * (2 * j + 1))))) s = SND (EL j (REVERSE ps))`;;

let PAIR_STACK_MEM_TOP = prove
 (`!work x y rest s.
     pair_stack_mem work (CONS (x, y) rest) s
     ==> read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH rest))))) s = x /\
         read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH rest + 1))))) s = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pair_stack_mem; LENGTH; REVERSE] THEN
  DISCH_THEN (MP_TAC o SPEC `LENGTH (rest:(int32#int32)list)`) THEN
  REWRITE_TAC[LT_SUC_LE; LE_REFL; EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD; FST; SND]);;

let PAIR_STACK_MEM_POP = prove
 (`!work p rest s.
     pair_stack_mem work (CONS p rest) s ==> pair_stack_mem work rest s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pair_stack_mem; LENGTH; REVERSE] THEN
  DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `j:num`) THEN
  ASM_SIMP_TAC[ARITH_RULE `j < n ==> j < SUC n`; EL_APPEND; LENGTH_REVERSE]);;

let PAIR_STACK_MEM_PUSH = prove
 (`!work x y ps s.
     pair_stack_mem work ps s /\
     read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH ps))))) s = x /\
     read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH ps + 1))))) s = y
     ==> pair_stack_mem work (CONS (x, y) ps) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pair_stack_mem; LENGTH; REVERSE] THEN
  STRIP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j < LENGTH (ps:(int32#int32)list)` THENL [
    ASM_SIMP_TAC[EL_APPEND; LENGTH_REVERSE];
    SUBGOAL_THEN `j = LENGTH (ps:(int32#int32)list)` SUBST_ALL_TAC THENL
    [ASM_ARITH_TAC;
     ASM_REWRITE_TAC[EL_APPEND; LENGTH_REVERSE; LT_REFL; SUB_REFL; EL; HD; FST; SND]]
  ]);;

let push_pair_children_rec = define
 `(push_pair_children_rec (argv_fn:int32->int32) (args_x:int32) (args_y:int32) (k:num) 0 (ps:(int32#int32)list) = ps) /\
  (push_pair_children_rec argv_fn args_x args_y k (SUC cnt) ps =
     push_pair_children_rec argv_fn args_x args_y (SUC k) cnt
       (CONS (argv_fn (word_add args_x (word k)), argv_fn (word_add args_y (word k))) ps))`;;

let LENGTH_PUSH_PAIR_CHILDREN_REC = prove
 (`!cnt argv_fn args_x args_y k ps.
     LENGTH (push_pair_children_rec argv_fn args_x args_y k cnt ps) = LENGTH ps + cnt`,
  INDUCT_TAC THEN REWRITE_TAC[push_pair_children_rec; ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let VM_DAG_MEM_EQ_MEM = prove
 (`!vm nodes argv bind_p env_p nnodes nargv capbind capenv
     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s s'.
     read memory s' = read memory s /\
     vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s
     ==> vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                    kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s'`,
  REWRITE_TAC[vm_dag_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let WORK_STACK_MEM_EQ_MEM = prove
 (`!work base stk s s'.
     read memory s' = read memory s /\ work_stack_mem work base stk s
     ==> work_stack_mem work base stk s'`,
  REWRITE_TAC[work_stack_mem; READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let SEEN_MEM_EQ_MEM = prove
 (`!seen nnodes seen_fn s s'.
     read memory s' = read memory s /\ seen_mem seen nnodes seen_fn s
     ==> seen_mem seen nnodes seen_fn s'`,
  REWRITE_TAC[seen_mem; READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;
