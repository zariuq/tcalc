(* Interning with a count held in scratch until publication. The binder
   walk and the type-list builder both use this invariant. *)

needs "native/hol/intern16_table.ml";;

(* ------------------------------------------------------------------------- *)
(* The table with an explicit count (intern16_complete.ml's intern_ok is it  *)
(* at the published count).                                                  *)
(* ------------------------------------------------------------------------- *)

let bw_complete = new_definition
 `bw_complete st c <=>
    !i. i < c
        ==> ?d. d < val(intern_slots st) /\
                intern_slot st (intern_pos st (intern_hash (intern_word st (2 * i))
                                                           (intern_word st (2 * i + 1))) d) =
                word(i + 1) /\
                !e. e < d
                    ==> ~(intern_slot st (intern_pos st (intern_hash (intern_word st (2 * i))
                                                                     (intern_word st (2 * i + 1))) e) =
                          word 0)`;;

let bw_distinct = new_definition
 `bw_distinct st c <=>
    !i j. i < c /\ j < c /\ intern_has st i (intern_word st (2 * j)) (intern_word st (2 * j + 1))
          ==> i = j`;;

let bw_iok = new_definition
 `bw_iok st c <=> c <= val(tisa_len st 0) DIV 16 /\ bw_complete st c /\ bw_distinct st c`;;

let INTERN_OK_BW = prove
 (`!st. intern_ok st <=> bw_iok st (val(intern_count st))`,
  REWRITE_TAC[intern_ok; bw_iok; intern_complete; bw_complete; intern_distinct; bw_distinct]);;

let BW_IOK_DOWN = prove
 (`!st c c'. bw_iok st c /\ c' <= c ==> bw_iok st c'`,
  REWRITE_TAC[bw_iok; bw_complete; bw_distinct] THEN REPEAT STRIP_TAC THENL
   [ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* A state that shows the rows below c, the slots and the rows region's     *)
(* length of a well-formed one keeps the table well formed at c.            *)
let BW_IOK_TRANSFER = prove
 (`!s t c. bw_iok s c /\ intern_slots t = intern_slots s /\ tisa_len t 0 = tisa_len s 0 /\
           (!i. i < 2 * c ==> intern_word t i = intern_word s i) /\
           (!p. val p < val(intern_slots s) ==> intern_slot t p = intern_slot s p)
           ==> bw_iok t c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bw_iok] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!h x. intern_pos t h x = intern_pos s h x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[intern_pos]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < c ==> intern_word t (2 * i) = intern_word s (2 * i) /\
                              intern_word t (2 * i + 1) = intern_word s (2 * i + 1)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!h d. d < val(intern_slots s)
                      ==> intern_slot t (intern_pos s h d) = intern_slot s (intern_pos s h d)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC INTERN_POS_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `bw_complete s c`)) THEN
    REWRITE_TAC[bw_complete] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `intern_word`)) (concl th) &&
      not (can (find_term ((=) `intern_slot`)) (concl th)) &&
      can (find_term ((=) `2 * i + 1`)) (concl(SPEC `i:num` th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `e < val(intern_slots s)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `bw_distinct s c`)) THEN
    REWRITE_TAC[bw_distinct; intern_has] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic over the assumptions, in widening rings: first the arithmetic *)
(* assumptions sharing an atom (a numeric leaf: val x, a variable, LENGTH l, *)
(* ...) with the goal, then those sharing one with that set, and so on; at  *)
(* each ring also each disjunctive assumption that touches the ring, one at *)
(* a time. The invariant carries many facts with DIV and subtraction;       *)
(* handing ARITH_TAC all of them at once is slow. A goal without atoms (F)  *)
(* starts from the atoms of the latest arithmetic assumption.                *)
(* ------------------------------------------------------------------------- *)

let bw_arith_ops = ["+"; "*"; "-"; "DIV"; "MOD"; "EXP"; "<"; "<="; ">"; ">="; "=";
                    "/\\"; "\\/"; "==>"];;

let rec bw_arith_leaves t acc =
  if is_numeral t then acc else
  match t with
    Comb(Comb(Const(op,_),a),b) when mem op bw_arith_ops ->
      bw_arith_leaves a (bw_arith_leaves b acc)
  | Comb(Const(("SUC" | "~"),_),a) -> bw_arith_leaves a acc
  | _ -> if type_of t = `:num` then insert t acc else acc;;

let BW_ARITH_TAC : tactic =
  let atoms tm = bw_arith_leaves tm [] in
  let atoms_of ths a = itlist (fun th acc -> union (atoms (concl th)) acc) ths a in
  fun (asl,w) ->
    let ok th = let c = concl th in
      not (is_forall c) && tisa_focus_arith_fm c && atoms c <> [] in
    let cands = map snd (filter (fun (_,th) -> ok th) asl) in
    let plain = filter (fun th -> not (can (find_term is_disj) (concl th))) cands
    and disj = filter (fun th -> can (find_term is_disj) (concl th)) cands in
    let attempt ths = (MAP_EVERY MP_TAC ths THEN ARITH_TAC) (asl,w) in
    let rec rings seen ats acc =
      let nw = filter (fun th -> not (mem th seen) && intersect (atoms (concl th)) ats <> []) plain in
      if nw = [] then rev acc
      else let seen' = seen @ nw in rings seen' (atoms_of nw ats) ((seen',atoms_of nw ats)::acc) in
    let seed = if atoms w <> [] then atoms w
               else match cands with th::_ -> atoms (concl th) | [] -> [] in
    let rs = (([], seed) :: rings [] seed []) in
    let tries = flat (map (fun (ths,ats) ->
                  ths :: map (fun d -> ths @ [d])
                             (filter (fun d -> intersect (atoms (concl d)) ats <> []) disj)) rs) in
    tryfind attempt tries;;

(* ------------------------------------------------------------------------- *)
(* The table with an explicit count c and key (k0, k1): a probe that went on *)
(* found a used slot whose row, if below c, is not the key; appending the    *)
(* key at c through the first empty slot of its probe sequence keeps the     *)
(* table well formed (intern16_complete.ml's INTERN_OK_APPEND, with the      *)
(* count and the key as parameters).                                          *)
(* ------------------------------------------------------------------------- *)

let bw_probed = new_definition
 `bw_probed s c (k0:int64) (k1:int64) x <=>
    ~(intern_slot s (intern_pos s (intern_hash k0 k1) x) = word 0) /\
    (val(word_sub (intern_slot s (intern_pos s (intern_hash k0 k1) x)) (word 1)) < c
     ==> ~intern_has s (val(word_sub (intern_slot s (intern_pos s (intern_hash k0 k1) x)) (word 1)))
                       k0 k1)`;;

let BW_IOK_APPEND =
  let rows_x = `!x. x < c
                    ==> intern_word t (2 * x) = intern_word s (2 * x) /\
                        intern_word t (2 * x + 1) = intern_word s (2 * x + 1)`
  and no_old = `!i. i < c ==> ~(intern_word s (2 * i) = k0 /\ intern_word s (2 * i + 1) = k1)` in
  prove
 (`!s t c j (k0:int64) (k1:int64).
     bw_iok s c /\ c < val(tisa_len s 0) DIV 16 /\
     j < val(intern_slots s) /\
     (!x. x < j ==> bw_probed s c k0 k1 x) /\
     intern_slot s (intern_pos s (intern_hash k0 k1) j) = word 0 /\
     intern_slots t = intern_slots s /\ tisa_len t 0 = tisa_len s 0 /\
     (!i. i < 2 * c ==> intern_word t i = intern_word s i) /\
     intern_word t (2 * c) = k0 /\ intern_word t (2 * c + 1) = k1 /\
     (!p. val p < val(intern_slots s)
          ==> intern_slot t p =
              if p = intern_pos s (intern_hash k0 k1) j then word(c + 1) else intern_slot s p)
     ==> bw_iok t (c + 1) /\ (!i. i < c ==> ~intern_has s i k0 k1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[bw_iok] o
                check (fun th -> concl th = `bw_iok s c`)) THEN
  SUBGOAL_THEN `c + 1 < 2 EXP 64 /\ 0 < val(intern_slots s)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `tisa_len s 0` VAL_BOUND_64) THEN BW_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!h x. intern_pos t h x = intern_pos s h x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[intern_pos]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h d. d < val(intern_slots s)
          ==> intern_slot t (intern_pos s h d) =
              if intern_pos s h d = intern_pos s (intern_hash k0 k1) j
              then word(c + 1) else intern_slot s (intern_pos s h d)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC INTERN_POS_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word(c + 1):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTERN_WORD_SUC_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* No row below c holds the key: its probe chain would have passed the    *)
  (* key's probe j, met the empty slot, or been seen by a probe.           *)
  SUBGOAL_THEN no_old ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `i + 1 < 2 EXP 64` ASSUME_TAC THENL [BW_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o REWRITE_RULE[bw_complete] o
                check (fun th -> concl th = `bw_complete s c`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC (ARITH_RULE `d < j \/ d = j \/ j < d`) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `d:num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `bw_probed`)) (concl th))) THEN
      ASM_REWRITE_TAC[bw_probed] THEN
      ASM_SIMP_TAC[INTERN_WORD_SUC_PRED; intern_has];
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `d:num = j`)) THEN
      SUBGOAL_THEN `word(i + 1):int64 = word 0` MP_TAC THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[INTERN_WORD_SUC_NZ]];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[intern_has] THEN ASM_MESON_TAC[]] THEN
  REWRITE_TAC[bw_iok; bw_complete; bw_distinct; intern_has] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [BW_ARITH_TAC;
    (* every row is found by probing: old rows at their old distance, the  *)
    (* new row at the key's probe j                                          *)
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i < c \/ i = c` STRIP_ASSUME_TAC THENL
     [BW_ARITH_TAC;
      SUBGOAL_THEN `intern_word t (2 * i) = intern_word s (2 * i) /\
                    intern_word t (2 * i + 1) = intern_word s (2 * i + 1)`
       (fun th -> REWRITE_TAC[th]) THENL
       [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN BW_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `i + 1 < 2 EXP 64` ASSUME_TAC THENL [BW_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `i:num` o REWRITE_RULE[bw_complete] o
                  check (fun th -> concl th = `bw_complete s c`)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `d:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `word(i + 1):int64 = word 0` MP_TAC THENL
         [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
                                     can (find_term ((=) `d:num`)) (lhand(concl th)) &&
                                     not(is_forall(concl th)) &&
                                     type_of(lhand(concl th)) = `:int64`
                                  then SUBST_ALL_TAC th else NO_TAC) THEN
          ASM_MESON_TAC[];
          ASM_SIMP_TAC[INTERN_WORD_SUC_NZ]];
        X_GEN_TAC `e:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `e < val(intern_slots s)` ASSUME_TAC THENL
         [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]];
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `i:num = c`)) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `e < val(intern_slots s)` ASSUME_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `bw_probed`)) (concl th))) THEN
      ASM_SIMP_TAC[bw_probed]];
    (* no two rows hold one key *)
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN rows_x ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN BW_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(a < c \/ a = c) /\ (b < c \/ b = c)` MP_TAC THENL
     [CONJ_TAC THEN BW_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC DISJ_CASES_TAC) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      is_var(lhand(concl th)) && rand(concl th) = `c:num`))) THEN
    REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[bw_distinct; intern_has] o
                    check (fun th -> concl th = `bw_distinct s c`)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(MP (SPEC `a:num` (ASSUME rows_x)) (ASSUME `a < c`)) THEN
      MP_TAC(MP (SPEC `b:num` (ASSUME rows_x)) (ASSUME `b < c`)) THEN
      REPEAT(DISCH_THEN(CONJUNCTS_THEN (fun th -> REWRITE_TAC[GSYM th]))) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPEC `a:num` (ASSUME rows_x)) THEN MP_TAC(SPEC `a:num` (ASSUME no_old)) THEN
      MP_TAC(ASSUME `intern_word t (2 * a) = intern_word t (2 * c)`) THEN
      MP_TAC(ASSUME `intern_word t (2 * a + 1) = intern_word t (2 * c + 1)`) THEN
      MP_TAC(ASSUME `intern_word t (2 * c) = k0`) THEN
      MP_TAC(ASSUME `intern_word t (2 * c + 1) = k1`) THEN
      MP_TAC(ASSUME `a < c`) THEN MESON_TAC[];
      MP_TAC(SPEC `b:num` (ASSUME rows_x)) THEN MP_TAC(SPEC `b:num` (ASSUME no_old)) THEN
      MP_TAC(ASSUME `intern_word t (2 * c) = intern_word t (2 * b)`) THEN
      MP_TAC(ASSUME `intern_word t (2 * c + 1) = intern_word t (2 * b + 1)`) THEN
      MP_TAC(ASSUME `intern_word t (2 * c) = k0`) THEN
      MP_TAC(ASSUME `intern_word t (2 * c + 1) = k1`) THEN
      MP_TAC(ASSUME `b < c`) THEN MESON_TAC[]]]);;
