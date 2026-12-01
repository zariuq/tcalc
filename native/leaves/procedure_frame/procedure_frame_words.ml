(* Exact prefix effects; full construction additionally clears the control tail. *)
needs "native/leaves/procedure_frame/procedure_frame_programs.ml";;
needs "native/hol/control_word_patch.ml";;
needs "native/abi/native_abi_decl_load.ml";;

let procedure_frame_prefix = new_definition
 `procedure_frame_prefix is_seed =
    if is_seed then procedure_frame_seed else procedure_frame_reset`;;

let procedure_frame_prefix_supported = new_definition
 `procedure_frame_prefix_supported t <=>
    15 <= val(tisa_fword t 22) /\
    val(tisa_fword t 22) <= native_abi_ProcedureFrameLoopCap /\
    8 * (10 + val(tisa_fword t 22)) <= val(tisa_len t 1)`;;

let procedure_frame_argument = new_definition
 `procedure_frame_argument is_seed t j =
    if is_seed then tisa_read t (word_add (tisa_base t 0) (word(8 * j))) 8
    else tisa_read t (word_add (tisa_base t 1) (word(24 + 8 * j))) 8`;;

let procedure_frame_prefix_value = new_definition
 `procedure_frame_prefix_value is_seed t i =
    if i = 0 then tisa_fword t 23
    else if i = 1 then (if is_seed then tregs t 1 else tisa_fword t 23)
    else if i = 2 then word 0
    else if i < 10 then procedure_frame_argument is_seed t (i - 3)
    else if i < 17 then word(i - 10)
    else if i = 17 then word 0
    else procedure_frame_argument is_seed t (i - 18)`;;

let procedure_frame_prefix_indices = new_definition
 `procedure_frame_prefix_indices is_seed =
    if is_seed then list_of_seq (\i:num. i) 25
    else APPEND [1;2] (list_of_seq (\i:num. 10 + i) 15)`;;

let procedure_frame_prefix_patch = new_definition
 `procedure_frame_prefix_patch is_seed t =
    ITLIST (\i mem. write (bytes(word_add (tisa_base t 1) (word(8 * i)),8))
      (val(procedure_frame_prefix_value is_seed t i)) mem)
      (REVERSE(procedure_frame_prefix_indices is_seed)) (tmem t)`;;

let procedure_frame_prefix_post = new_definition
 `procedure_frame_prefix_post is_seed t k u <=>
    tregs u 0 = tregs t 0 /\ tisa_fword u 18 = word k /\
    tisa_fword u 20 = tisa_fword t 20 /\ tisa_fword u 21 = tisa_fword t 21 /\
    (if procedure_frame_prefix_supported t
     then k = 1 /\ tisa_fword u 19 = tisa_fword t 22 /\
          tmem u = tmem(tisa_finst 1 (tisa_fword t 22)
            (TState (tregs t) (procedure_frame_prefix_patch is_seed t)))
     else k = 2 /\ tisa_fword u 19 = word 0 /\
          tmem u = tmem(tisa_finst 2 (word 0) t))`;;

let PROCEDURE_FRAME_PREFIX_ENTRY = prove
 (`!is_seed t. tisa_entry_ok (procedure_frame_prefix is_seed) t ==>
    val(tregs t 0) + 192 <= 2 EXP 64 /\
    val(tisa_base t 1) + val(tisa_len t 1) < 2 EXP 64 /\
    200 <= val(tisa_len t 1) /\
    (val(tisa_base t 1) + val(tisa_len t 1) <= val(tregs t 0) \/
     val(tregs t 0) + 192 <= val(tisa_base t 1)) /\
    (is_seed ==>
      val(tisa_base t 0) + val(tisa_len t 0) < 2 EXP 64 /\ 56 <= val(tisa_len t 0) /\
      (val(tisa_base t 0) + val(tisa_len t 0) <= val(tisa_base t 1) \/
       val(tisa_base t 1) + val(tisa_len t 1) <= val(tisa_base t 0)))`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `is_seed:bool` THEN
  REWRITE_TAC[procedure_frame_prefix;PROCEDURE_FRAME_SEED_TERM;PROCEDURE_FRAME_RESET_TERM;
    tisa_entry_ok;tisa_decls_ok;tisa_pairs_ok;tisa_pair_ok;tisa_init_ok;tisa_region_ok;
    tisa_frame;tisa_base;tisa_len] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let PROCEDURE_FRAME_PREFIX_INDEX = prove
 (`!is_seed j. MEM j (REVERSE(procedure_frame_prefix_indices is_seed)) <=>
               if is_seed then j < 25 else j = 1 \/ j = 2 \/ 10 <= j /\ j < 25`,
  let prefix = REWRITE_RULE[CONTROL_MEM_REVERSE] CONTROL_INDEX_MEMBER in
  let shifted = prove
   (`!j. MEM j (list_of_seq (\i:num. 10 + i) 15) <=> 10 <= j /\ j < 25`,
    GEN_TAC THEN REWRITE_TAC[MEM_EXISTS_EL;LENGTH_LIST_OF_SEQ] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN ASM_ARITH_TAC;
      STRIP_TAC THEN EXISTS_TAC `j - 10` THEN
      SUBGOAL_THEN `j - 10 < 15` ASSUME_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
      ASM_SIMP_TAC[EL_LIST_OF_SEQ;ARITH_RULE `10 <= j ==> 10 + (j - 10) = j`]]) in
  GEN_TAC THEN GEN_TAC THEN BOOL_CASES_TAC `is_seed:bool` THEN
  REWRITE_TAC[procedure_frame_prefix_indices;CONTROL_MEM_REVERSE;MEM_APPEND;MEM;prefix;shifted;
              DISJ_ASSOC]);;

let PROCEDURE_FRAME_PATCH_WORD = prove
 (`!is_seed t j. procedure_frame_prefix_supported t /\
               val(tisa_base t 1) + val(tisa_len t 1) < 2 EXP 64 /\
               j < 10 + val(tisa_fword t 22)
     ==> drv_word (procedure_frame_prefix_patch is_seed t)
                  (word_add (tisa_base t 1) (word(8 * j))) =
         if (if is_seed then j < 25 else j = 1 \/ j = 2 \/ 10 <= j /\ j < 25)
         then procedure_frame_prefix_value is_seed t j
         else drv_word (tmem t) (word_add (tisa_base t 1) (word(8 * j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[procedure_frame_prefix_supported] THEN STRIP_TAC THEN
  REWRITE_TAC[procedure_frame_prefix_patch;GSYM PROCEDURE_FRAME_PREFIX_INDEX] THEN
  MATCH_MP_TAC(SPECL [`REVERSE(procedure_frame_prefix_indices is_seed)`;`tisa_base t 1`;
       `procedure_frame_prefix_value is_seed t`;`tmem t`;`val(tisa_len t 1)`;`j:num`] CONTROL_WORD_PATCH) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM;PROCEDURE_FRAME_PREFIX_INDEX] THEN
  X_GEN_TAC `word_slot:num` THEN BOOL_CASES_TAC `is_seed:bool` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* Reading the activation is independent of the outcome words in the caller's frame. *)
let PROCEDURE_FRAME_PREFIX_POST_WORD = prove
 (`!is_seed t k u j. tisa_entry_ok (procedure_frame_prefix is_seed) t /\
        procedure_frame_prefix_post is_seed t k u /\ procedure_frame_prefix_supported t /\
        j < 10 + val(tisa_fword t 22)
     ==> drv_word (tmem u) (word_add (tisa_base t 1) (word(8 * j))) =
         if (if is_seed then j < 25 else j = 1 \/ j = 2 \/ 10 <= j /\ j < 25)
         then procedure_frame_prefix_value is_seed t j
         else drv_word (tmem t) (word_add (tisa_base t 1) (word(8 * j)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)(MATCH_MP PROCEDURE_FRAME_PREFIX_ENTRY
    (ASSUME `tisa_entry_ok (procedure_frame_prefix is_seed) t`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[procedure_frame_prefix_supported]
    (ASSUME `procedure_frame_prefix_supported t`)) THEN
  SUBGOAL_THEN `val(word_add (tisa_base t 1) (word(8 * j)):int64) = val(tisa_base t 1) + 8 * j`
    ASSUME_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC;ALL_TAC] THEN
  MP_TAC(SPECL [`TState (tregs t) (procedure_frame_prefix_patch is_seed t)`;`1`;`tisa_fword t 22`;
    `word_add(tisa_base t 1)(word(8 * j)):int64`] TISA_READ_FINST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[tregs] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  REWRITE_TAC[tisa_read;tmem;GSYM drv_word] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[procedure_frame_prefix_post;ASSUME `procedure_frame_prefix_supported t`]
    (ASSUME `procedure_frame_prefix_post is_seed t k u`)) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PROCEDURE_FRAME_PATCH_WORD THEN ASM_REWRITE_TAC[]);;

