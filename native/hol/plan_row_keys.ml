(* Row encodings shared by plans and their compiled leaves. *)

(* The row a packed key stands for. *)
let pl_key = new_definition
 `pl_key k0 (k1:num) = (k0 MOD 8, k0 DIV 8, k1)`;;

let PL_TAG_MODDIV = prove
 (`!t a. t < 8 ==> (t + 8 * a) MOD 8 = t /\ (t + 8 * a) DIV 8 = a`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; MOD_LT; DIV_LT; ARITH_EQ; ADD_CLAUSES]);;

let PL_SMALL = ARITH_RULE
 `0 < 8 /\ 1 < 8 /\ 2 < 8 /\ 3 < 8 /\ 4 < 8 /\ 5 < 8 /\ 6 < 8 /\ 7 < 8`;;

let PL_KEY_PACK = prove
 (`!tag a b. tag < 8 ==> pl_key (tag + 8 * a) b = (tag,a,b)`,
  SIMP_TAC[pl_key; PL_TAG_MODDIV]);;

(* A type list uses cells (3,a,b) and the empty key (2,0,0). *)
let pl_tyids = define
 `(pl_tyids (D:(num#num#num)list) l [] <=> l < LENGTH D /\ EL l D = (2,0,0)) /\
  (pl_tyids D l (CONS a ids) <=> l < LENGTH D /\ ?b. EL l D = (3,a,b) /\ pl_tyids D b ids)`;;

(* Each appended type-list cell refers to an earlier type and type-list tail. *)
let pl_ty_cells_new = new_definition
 `pl_ty_cells_new n0 (D:(num#num#num)list) (ok:num->bool) <=>
    !i. n0 <= i /\ i < LENGTH D
        ==> ?a b ids. EL i D = (3,a,b) /\ a < i /\ b < i /\ ok a /\
                      pl_tyids D b ids /\ ALL ok ids`;;
