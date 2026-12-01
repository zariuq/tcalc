(* The physical rows, hash slots and invariants used by the native interner. *)

needs "native/hol/tisa_wp.ml";;

(* The row count, and word i of the rows region (row j is words 2j, 2j+1). *)
let intern_count = new_definition
 `intern_count st = tisa_read st (tisa_base st 2) 8`;;

let intern_word = new_definition
 `intern_word st i = tisa_read st (word_add (tisa_base st 0) (word(8 * i))) 8`;;

(* ------------------------------------------------------------------------- *)
(* The table: the hash intern16 computes, its probe positions, and slots.    *)
(* ------------------------------------------------------------------------- *)

let intern_hash = new_definition
 `intern_hash (k0:int64) (k1:int64) =
    word_xor (word_mul (word_xor k0 k1) (word 11400714819323198485))
             (word_ushr (word_mul (word_xor k0 k1) (word 11400714819323198485)) 29)`;;

let intern_slots = new_definition
 `intern_slots st = word_ushr (tisa_len st 1) 3`;;

let intern_pos = new_definition
 `intern_pos st (h:int64) x = word_and (word_add h (word x)) (word_sub (intern_slots st) (word 1))`;;

let intern_slot = new_definition
 `intern_slot st (p:int64) = tisa_read st (word_add (tisa_base st 1) (word(8 * val p))) 8`;;

(* Row i holds the key (k0,k1). *)
let intern_has = new_definition
 `intern_has st i (k0:int64) (k1:int64) <=>
    intern_word st (2 * i) = k0 /\ intern_word st (2 * i + 1) = k1`;;

(* Completeness: every row below the count is reachable by probing from its *)
(* key's hash through non-empty slots, and its slot holds its id plus one.  *)
let intern_complete = new_definition
 `intern_complete st <=>
    !i. i < val(intern_count st)
        ==> ?d. d < val(intern_slots st) /\
                intern_slot st (intern_pos st (intern_hash (intern_word st (2 * i))
                                                           (intern_word st (2 * i + 1))) d) =
                word(i + 1) /\
                !e. e < d
                    ==> ~(intern_slot st (intern_pos st (intern_hash (intern_word st (2 * i))
                                                                     (intern_word st (2 * i + 1))) e) =
                          word 0)`;;

(* Canonicity: no two rows below the count hold the same key. *)
let intern_distinct = new_definition
 `intern_distinct st <=>
    !i j. i < val(intern_count st) /\ j < val(intern_count st) /\
          intern_has st i (intern_word st (2 * j)) (intern_word st (2 * j + 1))
          ==> i = j`;;

(* A well-formed interner: the rows below the count lie in the rows region, *)
(* each is found by probing from its key's hash, and no two hold one key.   *)
(* The first conjunct is needed: rows past the rows region can lie in the   *)
(* frame (a rows region just below it, a count above its capacity), and the *)
(* status and return words every stop writes would then change those rows. *)
let intern_ok = new_definition
 `intern_ok st <=>
    val(intern_count st) <= val(tisa_len st 0) DIV 16 /\
    intern_complete st /\ intern_distinct st`;;

(* What one probe that continued established: the slot was not empty, and   *)
(* if it named a row below the count, that row does not hold the key.       *)
let intern_probed = new_definition
 `intern_probed st x <=>
    let p = intern_pos st (intern_hash (tisa_fword st 22) (tisa_fword st 23)) x in
    ~(intern_slot st p = word 0) /\
    (val(word_sub (intern_slot st p) (word 1)) < val(intern_count st)
     ==> ~intern_has st (val(word_sub (intern_slot st p) (word 1)))
                        (tisa_fword st 22) (tisa_fword st 23))`;;

(* ------------------------------------------------------------------------- *)
(* Probe positions lie below the slot count; words one past a row id.        *)
(* ------------------------------------------------------------------------- *)

let INTERN_POS_LT = prove
 (`!st h x. 0 < val(intern_slots st) ==> val(intern_pos st h x) < val(intern_slots st)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[intern_pos] THEN
  MP_TAC(ISPECL [`word_add h (word x):int64`; `word_sub (intern_slots st) (word 1):int64`]
         (CONJUNCT2 VAL_WORD_AND_LE)) THEN
  MP_TAC(ISPECL [`intern_slots st`; `word 1:int64`] TISA_VAL_SUB_EXACT) THEN
  REWRITE_TAC[VAL_WORD_1] THEN ASM_ARITH_TAC);;

let INTERN_WORD_SUC_NZ = prove
 (`!i. i + 1 < 2 EXP 64 ==> ~(word(i + 1):int64 = word 0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  ASM_SIMP_TAC[TISA_VAL_WORD_EXACT; VAL_WORD_0] THEN ARITH_TAC);;

let INTERN_WORD_SUC_PRED = prove
 (`!i. i + 1 < 2 EXP 64 ==> val(word_sub (word(i + 1):int64) (word 1)) = i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word(i + 1):int64) = i + 1` ASSUME_TAC THENL
   [MATCH_MP_TAC TISA_VAL_WORD_EXACT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`word(i + 1):int64`; `word 1:int64`] TISA_VAL_SUB_EXACT) THEN
  ASM_REWRITE_TAC[VAL_WORD_1] THEN ARITH_TAC);;

let INTERN_SLOTS_VAL = prove
 (`!st. val(intern_slots st) = val(tisa_len st 1) DIV 8`,
  REWRITE_TAC[intern_slots; VAL_WORD_USHR] THEN CONV_TAC NUM_REDUCE_CONV);;
