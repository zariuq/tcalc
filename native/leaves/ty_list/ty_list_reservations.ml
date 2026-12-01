(* A work log represents reserved keys and their original empty slots. *)

needs "native/leaves/ty_list/ty_list_log.ml";;
needs "native/leaves/ty_list/ty_list_table_init.ml";;

let ty_list_log_rep = new_definition
 `ty_list_log_rep st old (log:((int64#int64)#num)list) <=>
    ty_list_word st 7 24 = word old /\
    ty_list_word st 7 48 = word(LENGTH log) /\
    (!i. i < LENGTH log
         ==> ty_list_word st 7 (128 + 32 * i) = FST(FST(EL i log)) /\
             ty_list_word st 7 (128 + 32 * i + 8) = SND(FST(EL i log)) /\
             ty_list_reserved_slot st i = SND(EL i log))`;;

let ty_list_reservation_plan = new_definition
 `ty_list_reservation_plan st old (log:((int64#int64)#num)list) <=>
    ty_list_commit_geometry st /\ ty_list_word st 2 0 = word old /\
    ty_list_capacity_words st /\ ty_list_log_rep st old log /\
    ty_log_ok log (val(tisa_len st 1) DIV 8) (\i. val(ty_list_word st 1 (8 * i))) /\
    old + LENGTH log <= val(tisa_len st 0) DIV 16 /\
    LENGTH log <= (val(tisa_len st 7) - 128) DIV 32`;;

let TY_LIST_RESERVATION_PLAN_READY = prove
 (`!st old log. ty_list_reservation_plan st old log
       ==> ty_list_commit_ready st old (LENGTH log)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ty_list_reservation_plan; ty_list_capacity_words; ty_list_log_rep] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `128 <= val(tisa_len st 7)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ty_list_commit_geometry; ARITH_RULE `256 <= l ==> 128 <= l`]; ALL_TAC] THEN
  MP_TAC(ISPECL [`log:((int64#int64)#num)list`; `\i. val(ty_list_word st 1 (8 * i))`;
              `old:num`; `val(tisa_len st 0)`; `val(tisa_len st 1)`; `val(tisa_len st 7)`]
             TY_LOG_COMMIT_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `16 * (old + LENGTH (log:((int64#int64)#num)list)) <= val(tisa_len st 0) /\
                32 * LENGTH log <= val(tisa_len st 7) - 128` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM LE_RDIV_EQ; ARITH_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ty_list_commit_ready] THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; ASM_MESON_TAC[]]);;

let TY_LIST_EMPTY_RESERVATION_PLAN = prove
 (`!st u. tisa_entry_ok ty_list st /\ tisa_exec ty_list_prepare_table st = TCont u
          ==> ty_list_reservation_plan u (val(ty_list_word st 2 0)) []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `u:tisa_state`] TY_LIST_PREPARE_TABLE_CONT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ty_list_commit_ready; ty_list_table_seeded; ADD_0] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[ty_list_reservation_plan; ty_list_log_rep; ty_log_ok; LENGTH; LT; ALL;
               PAIRWISE; LE_0; ADD_0; MULT_CLAUSES; WORD_VAL; LE_RDIV_EQ; ARITH_EQ]);;
