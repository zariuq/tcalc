(* Execute the seed and reset prefixes of a procedure activation. *)
needs "native/leaves/procedure_frame/procedure_frame_words.ml";;

let PROCEDURE_FRAME_STORE_VIEW = prove
 (`!is_seed t s j (v:int64).
    tisa_entry_ok (procedure_frame_prefix is_seed) t ==>
    tregs s 0 = tregs t 0 /\ j + 8 <= 200 ==>
    (!i. i < 24 ==> tisa_fword (tisa_store
          (word_add (tisa_base t 1) (word j)) 8 v s) i = tisa_fword s i) /\
    (!r. r < 12 ==> tisa_base (tisa_store
          (word_add (tisa_base t 1) (word j)) 8 v s) r = tisa_base s r) /\
    (!r. r < 12 ==> tisa_len (tisa_store
          (word_add (tisa_base t 1) (word j)) 8 v s) r = tisa_len s r)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    MATCH_MP PROCEDURE_FRAME_PREFIX_ENTRY) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`word_add (tisa_base t 1) (word j):int64`; `8`; `v:int64`;
                `s:tisa_state`] TISA_STORE_KEEPS_FRAME) THEN
  SUBGOAL_THEN `val(word_add (tisa_base t 1) (word j):int64) = val(tisa_base t 1) + j`
    SUBST1_TAC THENL [MATCH_MP_TAC TISA_VAL_OFFSET THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; MESON_TAC[]]);;

let PROCEDURE_FRAME_STORE_READ = prove
 (`!is_seed t s r i j (v:int64).
    tisa_entry_ok (procedure_frame_prefix is_seed) t ==>
    j + 8 <= 200 /\
    (r = 0 /\ is_seed /\ i + 8 <= 56 \/
     r = 1 /\ i + 8 <= 200 /\ (i = j \/ i + 8 <= j \/ j + 8 <= i))
    ==> tisa_read (tisa_store (word_add (tisa_base t 1) (word j)) 8 v s)
                  (word_add (tisa_base t r) (word i)) 8 =
        if r = 1 /\ i = j then v else tisa_read s (word_add (tisa_base t r) (word i)) 8`,
  let address t n =
    let law = SPECL [t;n] TISA_VAL_OFFSET in
    SUBGOAL_THEN (lhand(concl law)) (ASSUME_TAC o MP law) THENL [ASM_ARITH_TAC;ALL_TAC] in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    MATCH_MP PROCEDURE_FRAME_PREFIX_ENTRY) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  address `tisa_base t 1` `j:num` THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `is_seed:bool`)) THEN
    address `tisa_base t 0` `i:num` THEN REWRITE_TAC[ARITH_EQ] THEN
    MATCH_MP_TAC TISA_READ_STORE_APART THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    address `tisa_base t 1` `i:num` THEN ASM_CASES_TAC `i:num = j` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TISA_READ_STORE_SAME THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TISA_READ_STORE_APART THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let PROCEDURE_FRAME_NEED_VAL = prove
 (`!(n:int64). val n <= 4294967295 ==>
    val(word_shl (word_add n (word 10)) 3) = 8 * (10 + val n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add n (word 10):int64) = 10 + val n` ASSUME_TAC THENL
   [REWRITE_TAC[TISA_WORD_ADD_VAL;ARITH_RULE `v + 10 = 10 + v`] THEN
    MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[TISA_VAL_SHL_EXACT;ARITH_RULE `2 EXP 3 = 8`;
      ARITH_RULE `n <= 4294967295 ==> 8 * (10 + n) < 2 EXP 64`]]);;

(* Discharge word reads using the region geometry once per preserved word.
   The ordered writes stay opaque until the final equality of memories. *)
let procedure_frame_word_conv is_seed entry =
  let t = `t:tisa_state` in
  let truth tm = EQT_ELIM((REWRITE_CONV[ARITH_EQ; TISA_TREGS_SETREG; TISA_TREGS_STORE]
                           THENC NUM_REDUCE_CONV) tm) in
  let offset address =
    match strip_comb address with
    | h,[refst;r] when h = `tisa_base` && refst = t -> r,`0`
    | h,[base;off] when h = `word_add:int64->int64->int64` ->
        (match strip_comb base,strip_comb off with
         | (b,[refst;r]),(w,[i]) when b = `tisa_base` && refst = t &&
                                     w = `word:num->int64` && is_numeral i -> r,i
         | _ -> failwith "activation address")
    | _ -> failwith "activation address" in
  let reduce = CONV_RULE (TRY_CONV NUM_REDUCE_CONV) o REWRITE_RULE[ARITH_EQ] in
  fun tm -> match strip_comb tm with
  | h,[s;i] when mem h [`tisa_fword`;`tisa_base`;`tisa_len`] ->
      (match strip_comb s with
       | f,[a;n;v;st] when f = `tisa_store` && n = `8` ->
           let r,j = offset a in
           if r <> `1` then failwith "activation write region";
           let guarded = MP (SPECL [is_seed;t;st;j;v] PROCEDURE_FRAME_STORE_VIEW) entry in
           let view = CONJUNCTS(MP guarded (truth(lhand(concl guarded)))) in
           let law = SPEC i (el (if h = `tisa_fword` then 0 else if h = `tisa_base` then 1 else 2) view) in
           REWRITE_RULE[WORD_ADD_0] (MP law (truth(lhand(concl law))))
       | _ -> failwith "activation write")
  | h,[s;a;n] when h = `tisa_read` && n = `8` ->
      (match strip_comb s with
       | f,[b;m;v;st] when f = `tisa_store` && m = `8` ->
           let r,i = offset a and dest,j = offset b in
           if dest <> `1` then failwith "activation write region";
           let law = MP (SPECL [is_seed;t;st;r;i;j;v] PROCEDURE_FRAME_STORE_READ) entry in
           REWRITE_RULE[WORD_ADD_0] (reduce(MP law (truth(lhand(concl law)))))
       | _ -> failwith "activation write")
  | _ -> failwith "activation word";;

let procedure_frame_norm_conv is_seed entry =
  let words = procedure_frame_word_conv is_seed entry in
  let state_rules = TISA_STATE_SIMPS @ [TISA_READ_SETREG;TISA_TREGS_SETREG;
    TISA_TREGS_STORE;TISA_SETREG_SETREG;TISA_TREGS_FINST] in
  REPEATC(CHANGED_CONV(SIMP_CONV state_rules THENC REWRITE_CONV(WORD_ADD_0::TISA_FRAME_FOLDS)
                         THENC TOP_DEPTH_CONV words));;

let PROCEDURE_FRAME_LOAD_WORD = prove
 (`!s r d p off. tisa_inside s r (tisa_ea s p (&off)) 8 ==>
     tisa_instr (TLoad TyU64 8 r d p (&off)) s =
     TCont(tisa_setreg d (tisa_read s (word_add (tregs s p) (word off)) 8) s)`,
  SIMP_TAC[tisa_instr;TISA_TY_DISTINCT_ALL;tisa_norm;tisa_ea;TISA_IWORD_OFFSET]);;

let PROCEDURE_FRAME_STORE_WORD = prove
 (`!s r p off v. tisa_inside s r (tisa_ea s p (&off)) 8 ==>
     tisa_instr (TStore 8 r p (&off) v) s =
     TCont(tisa_store (word_add (tregs s p) (word off)) 8 (tregs s v) s)`,
  SIMP_TAC[tisa_instr;tisa_ea;TISA_IWORD_OFFSET]);;

let PROCEDURE_FRAME_COND_WORDS = prove
 (`tisa_bool(word 0) /\ tisa_bool(word 1) /\ ~((word 1:int64) = word 0)`,
  REWRITE_TAC[tisa_bool] THEN CONV_TAC WORD_REDUCE_CONV THEN ARITH_TAC);;

let rec PROCEDURE_FRAME_EXEC_TAC normalize (asl,w) =
  match strip_comb w with
  | h,[stm;_;_;s] when h = `tisa_wp` ->
      let next = PROCEDURE_FRAME_EXEC_TAC normalize in
      (match strip_comb stm with
       | seq,_ when seq = `TSeq` ->
           (GEN_REWRITE_TAC I [TISA_WP_SEQ] THEN next) (asl,w)
       | skip,_ when skip = `TSkip` ->
           (GEN_REWRITE_TAC I [TISA_WP_SKIP] THEN BETA_TAC THEN next) (asl,w)
       | ret,_ when ret = `TReturn` ->
           (GEN_REWRITE_TAC I [TISA_WP_RETURN] THEN BETA_TAC) (asl,w)
       | if_,_ when if_ = `TIf` ->
           (GEN_REWRITE_TAC I [TISA_WP_IF] THEN CONV_TAC normalize THEN
            ASM_REWRITE_TAC[TISA_BOOL_COND01;TISA_COND01_EQ_0;PROCEDURE_FRAME_COND_WORDS] THEN next) (asl,w)
       | instr,[op] when instr = `TInstr` ->
           let step th = GEN_REWRITE_TAC I [TISA_WP_INSTR] THEN
             GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV o RAND_CONV) [th] THEN
             GEN_REWRITE_TAC I [TISA_RWP_CONT] THEN BETA_TAC THEN next in
           let memory law field =
             SUBGOAL_THEN (lhand(concl law))
               (fun th -> step(CONV_RULE(RAND_CONV(RAND_CONV field)) (MP law th))) THENL
               [REWRITE_TAC[tisa_inside;tisa_ea;INT_OF_NUM_ADD;INT_OF_NUM_LE] THEN
                CONV_TAC normalize THEN ASM_ARITH_TAC;
                ALL_TAC] in
           let value = RATOR_CONV(RAND_CONV normalize) in
           (match strip_comb op with
            | k,[ty;width;r;d;p;off] when k = `TLoad` && ty = `TyU64` && width = `8` ->
                memory (SPECL [s;r;d;p;rand off] PROCEDURE_FRAME_LOAD_WORD) value
            | k,[width;r;p;off;v] when k = `TStore` && width = `8` ->
                let address = RATOR_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV normalize))) in
                memory (SPECL [s;r;p;rand off;v] PROCEDURE_FRAME_STORE_WORD) (address THENC value)
            | _ ->
                let executed = REWRITE_CONV([tisa_instr] @ TISA_INSTR_REWRS)
                  (list_mk_comb(`tisa_instr`,[op;s])) in
                let fields = value THENC
                  RATOR_CONV(RAND_CONV(LEAF_VAL_NUMERALS_CONV THENC
                                      REWRITE_CONV(map snd asl))) in
                step (CONV_RULE(RAND_CONV(RAND_CONV fields)) executed)) (asl,w)
       | _ -> failwith "unexpected statement in activation prefix")
  | _ -> ALL_TAC (asl,w);;

let PROCEDURE_FRAME_PREFIX_PATCH_EXPAND =
  REWRITE_TAC[procedure_frame_prefix_patch;procedure_frame_prefix_indices] THEN
  CONV_TAC(DEPTH_CONV LIST_OF_SEQ_CONV) THEN
  REWRITE_TAC[REVERSE;APPEND;ITLIST;procedure_frame_prefix_value;procedure_frame_argument] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let PROCEDURE_FRAME_PREFIX_WP = prove
 (`!is_seed t. tisa_entry_ok (procedure_frame_prefix is_seed) t ==>
    tisa_wp (tisa_root(procedure_frame_prefix is_seed)) (\s. F)
      (procedure_frame_prefix_post is_seed t) t`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `is_seed:bool` THEN W(fun (_,w) ->
    let entry = ASSUME(lhand w) in
    let is_seed = rand(hd(snd(strip_comb(lhand w)))) in
    let normalize = procedure_frame_norm_conv is_seed entry in
    let normal = CONV_TAC normalize in
    DISCH_TAC THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
      (MATCH_MP PROCEDURE_FRAME_PREFIX_ENTRY entry) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `val(tisa_fword t 22) < 15` THENL [ALL_TAC;
      ASM_CASES_TAC `val(tisa_fword t 22) <= 4294967295` THENL
       [ASM_CASES_TAC `8 * (10 + val(tisa_fword t 22)) <= val(tisa_len t 1)`;ALL_TAC]] THEN
    MP_TAC(SPEC `tisa_fword t 22` PROCEDURE_FRAME_NEED_VAL) THEN ASM_REWRITE_TAC[] THEN
    TRY DISCH_TAC THEN
    REWRITE_TAC[procedure_frame_prefix;PROCEDURE_FRAME_SEED_TERM;PROCEDURE_FRAME_RESET_TERM;tisa_root] THEN
    PROCEDURE_FRAME_EXEC_TAC normalize THEN
    ASM_REWRITE_TAC[procedure_frame_prefix_post;procedure_frame_prefix_supported;
      NATIVE_ABI_ProcedureFrameLoopCap;ARITH_RULE `15 <= v <=> ~(v < 15)`] THEN
    TRY PROCEDURE_FRAME_PREFIX_PATCH_EXPAND THEN
    REWRITE_TAC[TISA_TREGS_FINST;TISA_TREGS_SETREG;TISA_TREGS_STORE;ARITH_EQ] THEN
    normal THEN LEAF_FOCUS_TAC TISA_FINST_TAC THEN normal THEN
    REWRITE_TAC[tisa_finst;tisa_setfword;tisa_frame;TISA_TREGS_SETREG;TISA_TREGS_STORE;
                TISA_TMEM_SETREG;TISA_TMEM_STORE;tregs;tmem;ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[]));;

let PROCEDURE_FRAME_PREFIX_RUN = prove
 (`!is_seed t k u. tisa_entry_ok (procedure_frame_prefix is_seed) t /\
    tisa_run (procedure_frame_prefix is_seed) t = TStop k u ==>
    procedure_frame_prefix_post is_seed t k u`,
  MESON_TAC[PROCEDURE_FRAME_PREFIX_WP;LEAF_RUN_BY_WP]);;

let PROCEDURE_FRAME_PREFIX_FRAME = prove
 (`!is_seed t k u. tisa_entry_ok (procedure_frame_prefix is_seed) t /\
    tisa_run (procedure_frame_prefix is_seed) t = TStop k u ==>
    tisa_keeps (tisa_decls(procedure_frame_prefix is_seed)) t u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`procedure_frame_prefix is_seed`;`t:tisa_state`;`k:num`;`u:tisa_state`]
    TISA_RUN_KEEPS) THEN ASM_REWRITE_TAC[] THEN
  BOOL_CASES_TAC `is_seed:bool` THEN
  REWRITE_TAC[procedure_frame_prefix;PROCEDURE_FRAME_SEED_WF;PROCEDURE_FRAME_RESET_WF]);;

let PROCEDURE_FRAME_PREFIX_CONTRACT = prove
 (`!is_seed t k u. tisa_entry_ok (procedure_frame_prefix is_seed) t /\
    tisa_run (procedure_frame_prefix is_seed) t = TStop k u ==>
    procedure_frame_prefix_post is_seed t k u /\ tisa_keeps (tisa_decls(procedure_frame_prefix is_seed)) t u`,
  MESON_TAC[PROCEDURE_FRAME_PREFIX_RUN;PROCEDURE_FRAME_PREFIX_FRAME]);;

let PROCEDURE_FRAME_PREFIX_TERMINATES = prove
 (`!is_seed t. tisa_entry_ok (procedure_frame_prefix is_seed) t ==>
    ?k u. tisa_run (procedure_frame_prefix is_seed) t = TStop k u /\
          procedure_frame_prefix_post is_seed t k u`,
  MESON_TAC[TISA_RUN_STOP;PROCEDURE_FRAME_PREFIX_RUN]);;

let procedure_frame_prefix_theorems =
 ["PROCEDURE_FRAME_PREFIX_ENTRY",PROCEDURE_FRAME_PREFIX_ENTRY;
  "PROCEDURE_FRAME_PREFIX_WP",PROCEDURE_FRAME_PREFIX_WP;
  "PROCEDURE_FRAME_PREFIX_RUN",PROCEDURE_FRAME_PREFIX_RUN;
  "PROCEDURE_FRAME_PREFIX_FRAME",PROCEDURE_FRAME_PREFIX_FRAME;
  "PROCEDURE_FRAME_PREFIX_CONTRACT",PROCEDURE_FRAME_PREFIX_CONTRACT;
  "PROCEDURE_FRAME_PREFIX_TERMINATES",PROCEDURE_FRAME_PREFIX_TERMINATES];;
