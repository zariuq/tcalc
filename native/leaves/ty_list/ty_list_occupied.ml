(* Decode an occupied slot's one-based row index and check the live range. *)

needs "native/leaves/ty_list/ty_list_probe_step.ml";;

let ty_list_occupied_head = new_definition
 `ty_list_occupied_head =
    TSeq (TInstr (TImm TyU64 9 (word 1)))
      (TSeq (TInstr (TBin BinSub TyU64 8 8 9))
      (TSeq (TSeq (TInstr (TLoadFrame TyPtr 9 14)) (TInstr (TLoad TyU64 8 7 9 9 (&24:int))))
      (TSeq (TSeq (TInstr (TLoadFrame TyPtr 10 14)) (TInstr (TLoad TyU64 8 7 10 10 (&48:int))))
      (TSeq (TInstr (TBin BinAdd TyU64 10 9 10))
            (TInstr (TCmp CondUlt TyU64 11 8 (OpReg 10)))))))`;;

let TY_LIST_OCCUPIED_HEAD_WP = prove
 (`!st old log. ty_list_reservation_plan st old log /\ ~(tregs st 8 = word 0)
      ==> tisa_wp ty_list_occupied_head
           (\u. (!r. r < 8 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\
                tregs u 8 = word(val(tregs st 8) - 1) /\ tregs u 9 = word old /\
                tregs u 10 = word(old + LENGTH log) /\
                tregs u 11 = (if val(tregs st 8) - 1 < old + LENGTH log then word 1 else word 0))
            (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ty_list_reservation_plan; ty_list_log_rep] o
    check (fun th -> concl th = `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`)) THEN
  SUBGOAL_THEN `val(tisa_base st 7) + val(tisa_len st 7) < 2 EXP 64 /\ 256 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry]; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(old + LENGTH(log:((int64#int64)#num)list)):int64) = old + LENGTH log`
    ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN
    MP_TAC(SPECL [`val(tisa_len st 0)`; `16`] DIV_LE) THEN
    MP_TAC(ISPEC `tisa_len st 0` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (tregs st 8) (word 1)) = val(tregs st 8) - 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`tregs st 8`; `word 1:int64`] TISA_VAL_SUB_EXACT) THEN
    LEAF_VAL_NUMERALS_TAC THEN ASM_MESON_TAC[VAL_EQ_0; ARITH_RULE `~(n = 0) ==> 1 <= n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `word_sub (tregs st 8) (word 1) = word(val(tregs st 8) - 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[WORD_VAL]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ty_list_word]) THEN
  REWRITE_TAC[ty_list_occupied_head] THEN TISA_VCG_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `r < 8 ==> ~(r = 8) /\ ~(r = 9) /\ ~(r = 10) /\ ~(r = 11)`;
               GSYM WORD_ADD]);;

let ty_list_occupied_read =
  let branch = funpow 6 rand (rand(concl ty_list_check_occupied)) in
  let read = rand(rator branch) in
  new_definition(mk_eq(mk_var("ty_list_occupied_read",type_of read),read));;

let TY_LIST_OCCUPIED_BLOCKS = prove
 (`!st. tisa_exec ty_list_check_occupied st =
       tisa_then (tisa_exec ty_list_occupied_head st)
         (\u. tisa_exec (TIf 11 ty_list_occupied_read TSkip) u)`,
  REWRITE_TAC[ty_list_check_occupied; ty_list_occupied_head; ty_list_occupied_read;
              tisa_exec; TY_LIST_SEQ_ASSOC]);;

let TY_LIST_OCCUPIED_RANGE = prove
 (`!st old log. ty_list_reservation_plan st old log /\ ~(tregs st 8 = word 0)
      ==> ?u. tisa_exec ty_list_occupied_head st = TCont u /\
              (!r. r < 8 ==> tregs u r = tregs st r) /\ tmem u = tmem st /\
              tregs u 8 = word(val(tregs st 8) - 1) /\ tregs u 9 = word old /\
              tisa_exec ty_list_check_occupied st =
                (if val(tregs st 8) - 1 < old + LENGTH log then tisa_exec ty_list_occupied_read u
                 else TCont u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_OCCUPIED_HEAD_WP) THEN
  ASM_REWRITE_TAC[tisa_wp] THEN
  MP_TAC(ISPEC `tisa_exec ty_list_occupied_head st` TISA_RESULT_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC)
    (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[TISA_RWP_CONT; TISA_RWP_STOP; TY_LIST_OCCUPIED_BLOCKS; tisa_then] THEN
  STRIP_TAC THEN EXISTS_TAC `u:tisa_state` THEN
  ASM_REWRITE_TAC[tisa_exec; TISA_BOOL_COND01; TISA_COND01_EQ_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let TY_LIST_OCCUPIED_READ_BOUNDS = prove
 (`!st old log i. ty_list_reservation_plan st old log /\ i < old + LENGTH log
      ==> (i < old ==> 16 * i + 16 <= val(tisa_len st 0)) /\
          (old <= i ==> 128 + 32 * (i - old) + 16 <= val(tisa_len st 7))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_reservation_plan] THEN STRIP_TAC THEN
  SUBGOAL_THEN `16 * (old + LENGTH(log:((int64#int64)#num)list)) <= val(tisa_len st 0) /\
                32 * LENGTH log <= val(tisa_len st 7) - 128 /\ 128 <= val(tisa_len st 7)`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM LE_RDIV_EQ; ARITH_EQ] THEN
    ASM_MESON_TAC[ty_list_commit_geometry; ARITH_RULE `256 <= n ==> 128 <= n`];
    CONJ_TAC THEN DISCH_TAC THEN ASM_ARITH_TAC]);;
