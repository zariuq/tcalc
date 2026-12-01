(* Compute both row addresses and use the same two-word comparison at either. *)

needs "native/leaves/ty_list/ty_list_occupied_key.ml";;

let ty_list_occupied_address = new_definition
 `ty_list_occupied_address r x sh off =
    TSeq (TInstr (TShift ShiftLeft TyU64 10 x sh))
      (TSeq (TInstr (TLoadFrame TyPtr 9 (2 * r)))
            (TInstr (TAddr r 9 9 (SOME 10) 3 (&off:int))))`;;

let ty_list_occupied_key_offset = new_definition
 `ty_list_occupied_key_offset sh off i = 8 * (2 EXP sh * i) + off`;;

let TY_LIST_OCCUPIED_ADDRESS_WP = prove
 (`!st r x sh off i.
      val(tisa_base st r) + val(tisa_len st r) < 2 EXP 64 /\
      ty_list_occupied_key_offset sh off i + 16 <= val(tisa_len st r) /\
      i < 2 EXP 64 /\ tregs st x = word i
      ==> tisa_wp (ty_list_occupied_address r x sh off)
           (\u. (!j. j < 9 ==> tregs u j = tregs st j) /\ tmem u = tmem st /\
                tregs u 9 = word_add (tisa_base st r) (word(ty_list_occupied_key_offset sh off i)))
           (\k u. F) st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ty_list_occupied_key_offset] THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_shl (word i:int64) sh) = 2 EXP sh * i` ASSUME_TAC THENL
   [MP_TAC(SPECL [`word i:int64`; `sh:num`] TISA_VAL_SHL_EXACT) THEN
    ASM_SIMP_TAC[TISA_VAL_WORD_EXACT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ty_list_occupied_address] THEN LEAF_FOCUS_TAC
   (TISA_VCG_TAC THEN
    ASM_SIMP_TAC[GSYM tisa_base; TISA_WORD_ADD_OFFSETS; ADD_ASSOC;
      ARITH_RULE `j < 9 ==> ~(j = 9) /\ ~(j = 10) /\ ~(9 = j) /\ ~(10 = j)`]) THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term ((=) `tisa_inside`)) (concl th))) THEN
  REWRITE_TAC[tisa_inside; INT_ADD_RID; GSYM tisa_base; INT_REDUCE_CONV `(&2:int) pow 3`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p = val(tisa_base st r)` THEN
  ABBREV_TAC `m = 2 EXP sh * i` THEN
  ABBREV_TAC `n = val(tisa_len st r)` THEN
  SUBGOAL_THEN `(&p + &m * &8:int) = &(p + m * 8)` SUBST1_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(&(p + m * 8) + &off:int) = &((p + m * 8) + off)` SUBST1_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `(&p + &n:int) = &(p + n)` SUBST1_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_ADD]; ALL_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let ty_list_reuse_row = new_definition
 `ty_list_reuse_row st r off u <=>
    (!j. j < 7 \/ j = 8 ==> tregs u j = tregs st j) /\
    (let same = (ty_list_word st r off = ty_list_word st 7 72 /\
                 ty_list_word st r (off + 8) = ty_list_word st 7 80) in
     tregs u 7 = (if same then word 0 else tregs st 7) /\
     tmem u = (if same then tmem(ty_list_scratch_put st 8 (tregs st 8)) else tmem st))`;;

let TY_LIST_REUSE_ROW_PREDICATE = prove
 (`!st r off. ty_list_reuse_row st r off =
    (\u. (!j. j < 7 \/ j = 8 ==> tregs u j = tregs st j) /\
         (let same = (ty_list_word st r off = ty_list_word st 7 72 /\
                      ty_list_word st r (off + 8) = ty_list_word st 7 80) in
          tregs u 7 = (if same then word 0 else tregs st 7) /\
          tmem u = (if same then tmem(ty_list_scratch_put st 8 (tregs st 8)) else tmem st)))`,
  REWRITE_TAC[FUN_EQ_THM; ty_list_reuse_row]);;

let TY_LIST_OCCUPIED_KEY_WP = prove
 (`!st old log r x sh off i.
      ty_list_reservation_plan st old log /\ (r = 0 \/ r = 7) /\
      ty_list_occupied_key_offset sh off i + 16 <= val(tisa_len st r) /\
      i < 2 EXP 64 /\ tregs st x = word i
      ==> tisa_wp (TSeq (ty_list_occupied_address r x sh off) (ty_list_occupied_compare r))
           (ty_list_reuse_row st r (ty_list_occupied_key_offset sh off i)) (\k u. F) st`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[TISA_WP_SEQ] THEN MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `\u. (!j. j < 9 ==> tregs u j = tregs st j) /\ tmem u = tmem st /\
                   tregs u 9 = word_add (tisa_base st r) (word(ty_list_occupied_key_offset sh off i))` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC TY_LIST_OCCUPIED_ADDRESS_WP THEN
    ASM_MESON_TAC[ty_list_reservation_plan; ty_list_commit_geometry; ARITH_RULE `0 < 3`]] THEN
  X_GEN_TAC `v:tisa_state` THEN STRIP_TAC THEN
  SUBGOAL_THEN `tregs v 0 = tregs st 0 /\ tregs v 7 = tregs st 7 /\ tregs v 8 = tregs st 8`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `0 < 9 /\ 7 < 9 /\ 8 < 9`]; ALL_TAC] THEN
  MP_TAC(SPECL [`v:tisa_state`; `st:tisa_state`] TISA_SAME_VIEW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
         TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TISA_WP_MONO THEN
  EXISTS_TAC `ty_list_reuse_row v r (ty_list_occupied_key_offset sh off i)` THEN
  EXISTS_TAC `\k:num u:tisa_state. F` THEN BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ty_list_reuse_row; ty_list_scratch_put; TISA_TMEM_STORE; LET_DEF; LET_END_DEF] THEN
    ASM_SIMP_TAC[ARITH_RULE `j < 7 \/ j = 8 ==> j < 9`];
    REWRITE_TAC[TY_LIST_REUSE_ROW_PREDICATE] THEN
    MATCH_MP_TAC (SPECL [`v:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `r:num`;
      `ty_list_occupied_key_offset sh off i`] TY_LIST_OCCUPIED_COMPARE_WP) THEN
    ASM_REWRITE_TAC[]]);;

let ty_list_occupied_access = new_definition
 `ty_list_occupied_access =
    TSeq (TInstr (TCmp CondUlt TyU64 11 8 (OpReg 9)))
      (TIf 11
        (TSeq (ty_list_occupied_address 0 8 1 0) (ty_list_occupied_compare 0))
        (TSeq (TInstr (TBin BinSub TyU64 10 8 9))
          (TSeq (ty_list_occupied_address 7 10 2 128) (ty_list_occupied_compare 7))))`;;

let TY_LIST_OCCUPIED_ACCESS_EXEC = prove
 (`!st. tisa_exec ty_list_occupied_read st = tisa_exec ty_list_occupied_access st`,
  REWRITE_TAC[TY_LIST_OCCUPIED_READ_BLOCKS; ty_list_occupied_access;
              ty_list_occupied_address; tisa_exec; TY_LIST_SEQ_ASSOC] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let TY_LIST_OCCUPIED_ACCESS_ROUTE = prove
 (`!st i old. i < 2 EXP 64 /\ old < 2 EXP 64 /\ tregs st 8 = word i /\ tregs st 9 = word old
      ==> tisa_exec ty_list_occupied_read st =
          if i < old then
            tisa_exec (TSeq (ty_list_occupied_address 0 8 1 0) (ty_list_occupied_compare 0))
              (tisa_setreg 11 (word 1) st)
          else
            tisa_exec (TSeq (ty_list_occupied_address 7 10 2 128) (ty_list_occupied_compare 7))
              (tisa_setreg 10 (word(i - old)) (tisa_setreg 11 (word 0) st))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word i:int64) = i /\ val(word old:int64) = old` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TISA_VAL_WORD_EXACT]; ALL_TAC] THEN
  ASM_CASES_TAC `i < old` THENL
   [ALL_TAC;
    SUBGOAL_THEN `word_sub (word i:int64) (word old) = word(i - old)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`word i:int64`; `word old:int64`] TISA_VAL_SUB_EXACT) THEN
      ASM_REWRITE_TAC[ARITH_RULE `old <= i <=> ~(i < old)`] THEN MESON_TAC[WORD_VAL];
      ALL_TAC]] THEN
  ASM_SIMP_TAC[TY_LIST_OCCUPIED_ACCESS_EXEC; ty_list_occupied_access; tisa_exec;
    tisa_instr; tisa_then; tisa_rhs; tisa_compare; tisa_compare_at; tisa_narrow; tisa_binop;
    tisa_norm; tisa_bool; VAL_WORD_0; VAL_WORD_1; TISA_TREGS_SETREG; TISA_TY_DISTINCT_ALL;
    ARITH_RULE `~(8 = 11) /\ ~(9 = 11) /\ 0 <= 1 /\ 1 <= 1`;
    WORD_REDUCE_CONV `(word 1:int64) = word 0`]);;

let TY_LIST_OCCUPIED_REUSE_SCRATCH = prove
 (`!st old log j (w:int64). 9 <= j
      ==> (ty_list_reservation_plan (tisa_setreg j w st) old log <=> ty_list_reservation_plan st old log) /\
          (!r. tisa_len (tisa_setreg j w st) r = tisa_len st r) /\
          (!r off. ty_list_reuse_row (tisa_setreg j w st) r off = ty_list_reuse_row st r off)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `j:num`; `w:int64`]
         TY_LIST_PROBE_SCRATCH_REGS) THEN
  ASM_SIMP_TAC[ARITH_RULE `9 <= j ==> 8 <= j`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM; ty_list_reuse_row; ty_list_scratch_put; TISA_TMEM_STORE;
    TISA_TMEM_SETREG; TISA_TREGS_SETREG; TISA_LEN_SETREG; TISA_BASE_SETREG;
    ARITH_RULE `9 <= j ==> ~(0 = j) /\ ~(j = 0) /\ ~(7 = j) /\ ~(8 = j)`;
    ARITH_RULE `9 <= j /\ (i < 7 \/ i = 8) ==> ~(i = j)`]);;

let TY_LIST_OCCUPIED_READ_WP = prove
 (`!st old log i. ty_list_reservation_plan st old log /\ i < old + LENGTH log /\
                   tregs st 8 = word i /\ tregs st 9 = word old
      ==> tisa_wp ty_list_occupied_read
           (if i < old then ty_list_reuse_row st 0 (16 * i)
            else ty_list_reuse_row st 7 (128 + 32 * (i - old))) (\k u. F) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `old + LENGTH(log:((int64#int64)#num)list) < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[ty_list_reservation_plan]
      (ASSUME `ty_list_reservation_plan st old (log:((int64#int64)#num)list)`)) THEN STRIP_TAC THEN
    MP_TAC(SPECL [`val(tisa_len st 0)`; `16`] DIV_LE) THEN
    MP_TAC(ISPEC `tisa_len st 0` VAL_BOUND_64) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `i < 2 EXP 64 /\ old < 2 EXP 64 /\ i - old < 2 EXP 64`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`]
         TY_LIST_OCCUPIED_READ_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(i < old ==> ~(val(tisa_len st 0) < 16 * i + 16)) /\
    (~(i < old) ==> ~(val(tisa_len st 7) < (128 + 32 * (i - old)) + 16))`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tisa_wp] THEN
  MP_TAC(SPECL [`st:tisa_state`; `i:num`; `old:num`] TY_LIST_OCCUPIED_ACCESS_ROUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `i < old` THEN ASM_REWRITE_TAC[GSYM tisa_wp] THENL
   [MP_TAC(SPECL [`tisa_setreg 11 (word 1) st`; `old:num`; `log:((int64#int64)#num)list`;
      `0`; `8`; `1`; `0`; `i:num`] TY_LIST_OCCUPIED_KEY_WP);
    MP_TAC(SPECL [`tisa_setreg 10 (word(i - old)) (tisa_setreg 11 (word 0) st)`;
      `old:num`; `log:((int64#int64)#num)list`; `7`; `10`; `2`; `128`; `i - old`]
      TY_LIST_OCCUPIED_KEY_WP)] THEN
  ASM_SIMP_TAC[TY_LIST_OCCUPIED_REUSE_SCRATCH; ty_list_occupied_key_offset; TISA_TREGS_SETREG;
    ARITH_RULE `9 <= 10 /\ 9 <= 11 /\ ~(8 = 11) /\ (0 = 0 \/ 0 = 7) /\ (7 = 0 \/ 7 = 7)`;
    ARITH_RULE `8 * (2 EXP 1 * i) + 0 = 16 * i /\ 8 * (2 EXP 2 * i) + 128 = 128 + 32 * i`;
    ARITH_RULE `old <= i <=> ~(i < old)`]);;

let TY_LIST_OCCUPIED_RUN = prove
 (`!st old log. ty_list_reservation_plan st old log /\ ~(tregs st 8 = word 0)
      ==> ?v u. tisa_exec ty_list_occupied_head st = TCont v /\
                tisa_exec ty_list_check_occupied st = TCont u /\
                ty_list_reservation_plan v old log /\ tmem v = tmem st /\
                (!j. j < 8 ==> tregs v j = tregs st j) /\
                (let i = val(tregs st 8) - 1 in
                 tregs v 8 = word i /\
                 if i < old + LENGTH log then
                   if i < old then ty_list_reuse_row v 0 (16 * i) u
                   else ty_list_reuse_row v 7 (128 + 32 * (i - old)) u
                 else u = v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`st:tisa_state`; `old:num`; `log:((int64#int64)#num)list`] TY_LIST_OCCUPIED_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v:tisa_state` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ty_list_reservation_plan v old (log:((int64#int64)#num)list)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`st:tisa_state`; `v:tisa_state`; `old:num`; `log:((int64#int64)#num)list`]
          TY_LIST_RESERVATION_SAME_VIEW) THEN ASM_SIMP_TAC[ARITH_RULE `0 < 8`];
    ALL_TAC] THEN
  ABBREV_TAC `i = val(tregs st 8) - 1` THEN EXISTS_TAC `v:tisa_state` THEN
  ASM_CASES_TAC `i < old + LENGTH(log:((int64#int64)#num)list)` THENL
   [MP_TAC(SPECL [`v:tisa_state`; `old:num`; `log:((int64#int64)#num)list`; `i:num`]
       TY_LIST_OCCUPIED_READ_WP) THEN ASM_REWRITE_TAC[tisa_wp] THEN
    MP_TAC(ISPEC `tisa_exec ty_list_occupied_read v` TISA_RESULT_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC)
      (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `u:tisa_state` ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[TISA_RWP_CONT; TISA_RWP_STOP; COND_RATOR] THEN DISCH_TAC THEN
    EXISTS_TAC `u:tisa_state` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `v:tisa_state` THEN ASM_REWRITE_TAC[]]);;
