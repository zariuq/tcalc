(* ========================================================================= *)
(* Shared ELF slice loader, word arithmetic lemmas, and branching tactics    *)
(* for HOL Light / s2n-bignum verification of build/tcalc_x86_core.o.        *)
(* ========================================================================= *)

(* The driver gives this process its own immutable copy of the object. *)
let tcalc_text_cache : (string, bytes) Hashtbl.t = Hashtbl.create 1;;
let tcalc_slices : (string * string * int * int) list ref = ref [];;

let read_tcalc_text path =
  match Hashtbl.find_opt tcalc_text_cache path with
  | Some text -> text
  | None ->
      let text = load_elf_contents_x86 path in
      Hashtbl.add tcalc_text_cache path text;
      text;;

let assert_elf_slice (name:string) (objfile:string) (off:int) (expected:int list) =
  let text = read_tcalc_text objfile in
  let len = List.length expected in
  if len = 0 || off < 0 || off > Bytes.length text - len then
    failwith (Printf.sprintf "%s: slice [0x%x..0x%x) out of .text bounds (0x%x)"
                name off (off + len) (Bytes.length text));
  List.iteri (fun i byte ->
    let pos = off + i in
    let actual = Char.code (Bytes.get text pos) in
    if actual <> byte then
      failwith (Printf.sprintf "%s: .text[0x%x]: expected 0x%02x, found 0x%02x"
                  name pos byte actual)) expected;
  let theorem = define_assert_word_list name (term_of_list_int expected) expected in
  tcalc_slices := (objfile, name, off, len) :: !tcalc_slices;
  theorem;;

let assert_tcalc_slice_cover objfile =
  let ranges = List.sort (fun (_,_,a,_) (_,_,b,_) -> compare a b) !tcalc_slices in
  let finish = List.fold_left (fun previous (path, name, off, len) ->
    if path <> objfile || previous <> off then
      failwith (Printf.sprintf "%s: expected next slice at .text+0x%x, found 0x%x"
                  name previous off);
    off + len) 0 ranges in
  let text_length = Bytes.length (read_tcalc_text objfile) in
  if finish <> text_length then
    failwith (Printf.sprintf "frozen slices end at 0x%x, .text ends at 0x%x" finish text_length);
  Printf.printf "[HOL-LIGHT SLICES] %d frozen slices cover %d .text bytes\n%!"
    (List.length ranges) text_length;;

(* Shared bitvector / address-scaling lemmas for 40-byte tr_node & 32-bit ABI *)

let WORD_SUBWORD_ZX32 = prove
 (`!w:int64. word_subword w (0,32) = (word_zx w:int32) /\
             word_subword w (0,dimindex(:32)) = (word_zx w:int32)`,
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC WORD_BLAST);;

let WORD_40_MUL = prove
 (`!x:int32.
     word_shl (word_add (word_zx x:int64) (word (4 * val (word_zx x:int64)))) 3 =
       word (40 * val x):int64 /\
     word_shl (word_add (word_zx x:int64) (word_mul (word 4) (word_zx x:int64))) 3 =
       word (40 * val x):int64`,
  GEN_TAC THEN
  SUBGOAL_THEN
    `word_shl (word_add (word_zx (x:int32):int64) (word_mul (word 4) (word_zx (x:int32):int64))) 3 =
       word (40 * val x):int64` ASSUME_TAC THENL [
    TRANS_TAC EQ_TRANS `word_mul (word 40) (word_zx (x:int32):int64):int64` THEN
    CONJ_TAC THENL [CONV_TAC WORD_BLAST; REWRITE_TAC[word_zx; GSYM WORD_MUL]];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `word (4 * val (word_zx (x:int32):int64)):int64 =
                  word_mul (word 4) (word_zx (x:int32):int64)`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[WORD_MUL] THEN REWRITE_TAC[WORD_VAL]
  ]);;

let WORD_40_MUL_ZX = prove
 (`!x:int32 p:int64.
     word_add (word_shl (word_add (word_zx x:int64) (word (4 * val (word_zx x:int64)))) 3) p =
       word_add p (word (40 * val x):int64)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `word (4 * val (word_zx (x:int32):int64)):int64 =
                word_mul (word 4) (word_zx (x:int32):int64)`
    (fun th -> REWRITE_TAC[th]) THENL
  [REWRITE_TAC[WORD_MUL] THEN REWRITE_TAC[WORD_VAL]; ALL_TAC] THEN
  SUBGOAL_THEN
    `word_shl (word_add (word_zx (x:int32):int64) (word_mul (word 4) (word_zx (x:int32):int64))) 3 =
       word_mul (word 40) (word_zx (x:int32):int64)`
    (fun th -> REWRITE_TAC[th; word_zx; GSYM WORD_MUL] THEN CONV_TAC WORD_RULE) THEN
  CONV_TAC WORD_BLAST);;

let WORD_ZX_32_64_32 = prove
 (`!x:int32. (word_zx:int64->int32) ((word_zx:int32->int64) x) = x /\
             (word_subword (word_zx x:int64) (0,32):int32) = x`,
  GEN_TAC THEN CONJ_TAC THENL
  [MATCH_MP_TAC WORD_ZX_ZX THEN REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC;
   CONV_TAC WORD_BLAST]);;

let WORD_ZX_8_64_32 = prove
 (`!b:byte. (word_zx:int64->int32) ((word_zx:byte->int64) b) = word_zx b`,
  CONV_TAC WORD_BLAST);;

let WORD_ZX_8_32_64 = prove
 (`!b:byte. (word_zx:int32->int64) ((word_zx:byte->int32) b) = word_zx b`,
  CONV_TAC WORD_BLAST);;

let WORD_ZX_8_32_EQ_0 = prove
 (`!(b:byte). (word_zx b:int32 = word 0) <=> b = word 0`,
  CONV_TAC WORD_BLAST);;

let WORD_ZX_8_32_INJ = prove
 (`!(a:byte) (b:byte). (word_zx a:int32 = word_zx b) <=> a = b`,
  CONV_TAC WORD_BLAST);;

let VAL_WORD_ZX_32_64 = prove
 (`!c:int32. val (word_zx c:int64) = val c`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  MP_TAC (ISPEC `c:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  SIMP_TAC[ARITH_RULE `x < 2 EXP 32 ==> x < 2 EXP 64`; MOD_LT]);;

let WORD_ZX_32_64_LT = prove
 (`!v:int64 c:int32. val v < val (word_zx c:int64) <=> val v < val c`,
  REWRITE_TAC[VAL_WORD_ZX_32_64]);;

let WORD_AND_IDEM32 = prove
 (`!x:int32. word_and x x = x`,
  CONV_TAC WORD_BLAST);;

let WORD_AND_IDEM64 = prove
 (`!x:int64. word_and x x = x`,
  CONV_TAC WORD_BLAST);;

let WORD_SUB_ZX_BYTE = prove
 (`!b:byte n. n < 256 ==> ((val (word_sub (word_zx b:int32) (word n)) = 0) <=> b = word n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_SUB_EQ_0] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  MP_TAC (ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val (b:byte) MOD 2 EXP 32 = val b /\ n MOD 2 EXP 32 = n`
    (fun th -> REWRITE_TAC[th]) THENL
  [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
  [DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
   ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
   CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
   DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
   MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let WORD_SUB_ZX_BYTE_EQ = prove
 (`!(b:byte) (c:num).
     c < 256 ==> ((word_sub (word_zx b:int32) (word c) = word 0) <=> b = word c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_SIMP_TAC[WORD_SUB_ZX_BYTE]);;

let TESTB_BIT = prove
 (`!f:byte k. k < 8 ==> ((val (word_and f (word (2 EXP k))) = 0) <=> ~bit k f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_EQ_BITS; BIT_WORD_AND_ALT; BIT_WORD_0;
              BIT_WORD_POW2; DIMINDEX_8] THEN
  ASM_MESON_TAC[]);;

let TESTL_BIT = prove
 (`!e:int32 k. k < 32 ==> ((val (word_and e (word (2 EXP k))) = 0) <=> ~bit k e)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_EQ_BITS; BIT_WORD_AND_ALT; BIT_WORD_0;
              BIT_WORD_POW2; DIMINDEX_32] THEN
  ASM_MESON_TAC[]);;

let CMP32_CF_EQ = prove
 (`!x:int32 y:int32.
     ((&(val x):int) - &(val y) = &(val (word_sub x y))) <=> val y <= val x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_EQ_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_EQ;
              VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC (ISPEC `x:int32` VAL_BOUND) THEN MP_TAC (ISPEC `y:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let CMP64_CF_EQ = prove
 (`!x:int64 y:int64.
     ((&(val x):int) - &(val y) = &(val (word_sub x y))) <=> val y <= val x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INT_EQ_SUB_RADD; INT_OF_NUM_ADD; INT_OF_NUM_EQ;
              VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
  MP_TAC (ISPEC `x:int64` VAL_BOUND) THEN MP_TAC (ISPEC `y:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let CMP64_WORD_CF_EQ = prove
 (`!a b. a < 2 EXP 64 /\ b < 2 EXP 64
         ==> (((&a:int) - &b = &(val (word_sub (word a:int64) (word b:int64)))) <=> b <= a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val (word a:int64) = a /\ val (word b:int64) = b`
    (fun th -> MP_TAC (SPECL [`word a:int64`; `word b:int64`] CMP64_CF_EQ) THEN
               REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT]);;

let CMP32_WORD_CF_EQ = prove
 (`!a b. a < 2 EXP 32 /\ b < 2 EXP 32
         ==> (((&a:int) - &b = &(val (word_sub (word a:int32) (word b:int32)))) <=> b <= a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val (word a:int32) = a /\ val (word b:int32) = b`
    (fun th -> MP_TAC (SPECL [`word a:int32`; `word b:int32`] CMP32_CF_EQ) THEN
               REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let JA_SIMP = ARITH_RULE
  `(!a b. (b <= a /\ ~(a = b)) <=> b < a) /\
   (!a b. (~(a = b) /\ b <= a) <=> b < a) /\
   (!a b. (~(b <= a) \/ a = b) <=> ~(b < a)) /\
   (!a b. (a = b \/ ~(b <= a)) <=> ~(b < a))`;;

let JBE_SIMP = ARITH_RULE
  `(!a b. (a < b \/ a = b) <=> a <= b) /\
   (!a b. (a = b \/ a < b) <=> a <= b) /\
   (!a b. (~(b <= a) \/ a = b) <=> a <= b) /\
   (!a b. (a = b \/ ~(b <= a)) <=> a <= b) /\
   (!a b. (b <= a /\ ~(a = b)) <=> ~(a <= b)) /\
   (!a b. (~(a = b) /\ b <= a) <=> ~(a <= b))`;;

(* Pop the conditional `read RIP sN = if ... then ... else ...` assumption *)
let POP_COND_RIP_TAC : tactic =
  FIRST_X_ASSUM (MP_TAC o check (fun th ->
    let c = concl th in
    is_eq c &&
    let l = lhs c in
    is_comb l && is_comb (rator l) &&
    let op = rator (rator l) and comp = rand (rator l) in
    is_const op && fst (dest_const op) = "read" &&
    is_const comp && fst (dest_const comp) = "RIP" &&
    can (find_term is_cond) (rhs c)));;

let WORD_ZX_8_64_MOD256 = prove
 (`!b:byte.
     (word_zx (word_zx b:int64):byte) = b /\
     (word_zx (word_zx b:int32):byte) = b /\
     (word (val (word_zx b:int64) MOD 256):byte) = b /\
     (word (val (word_zx b:int32) MOD 256):byte) = b`,
  GEN_TAC THEN
  SUBGOAL_THEN `val (word_zx (b:byte):int64) = val b /\ val (word_zx (b:byte):int32) = val b`
    (fun h -> REWRITE_TAC[h]) THENL
  [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
   CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
   MP_TAC (ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC;
   REPEAT CONJ_TAC THEN TRY (CONV_TAC WORD_BLAST) THEN
   REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8; ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL] THEN
   MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN ARITH_TAC]);;

(* Simplify conditional `read RIP sN` if still symbolic; fail loudly if still conditional *)
let RESOLVE_RIP_TAC (rws:thm list) : tactic =
  let rws' = rws @ map (REWRITE_RULE[WORD_SUBWORD_ZX32]) rws in
  fun gl ->
    match (try Some (POP_COND_RIP_TAC gl) with Failure _ -> None) with
    | None -> ALL_TAC gl
    | Some _ ->
        (POP_COND_RIP_TAC THEN ASM_SIMP_TAC (WORD_VAL :: LE_REFL :: WORD_SUBWORD_ZX32 :: WORD_ZX_32_64_32 :: VAL_WORD_ZX_32_64 :: WORD_ZX_8_64_MOD256 :: rws') THEN
         W (fun (_, w) ->
           let a = fst (dest_imp w) in
           if can (find_term is_cond) (rhs a) then
             failwith ("RESOLVE_RIP_TAC unresolved: " ^ string_of_term a)
           else ALL_TAC) THEN
         DISCH_TAC) gl;;

(* Derive `word_zx reg64_v = rhs` ONLY from the matching `read REG32 s0 = rhs` *)
let EXTRACT_REG32_TAC (reg32_tm:term) (reg32_def:thm) (reg64_tm:term) : tactic =
  FIRST_ASSUM (fun h64 ->
    if is_eq (concl h64) && lhs (concl h64) = reg64_tm then
      RULE_ASSUM_TAC (fun th ->
        let c = concl th in
        if is_eq c && lhs c = reg32_tm then
          REWRITE_RULE[reg32_def; READ_COMPONENT_COMPOSE;
                       bottom_32; bottomhalf; READ_SUBWORD;
                       WORD_SUBWORD_ZX32; h64] th
        else th)
    else fail());;

(* Normalize `read REG sN = ...` in-place via a rewrite rule list *)
let NORMALIZE_REG_TAC (reg_tm:term) (rws:thm list) : tactic =
  RULE_ASSUM_TAC (fun th ->
    let c = concl th in
    if is_eq c && lhs c = reg_tm then REWRITE_RULE rws th else th);;

(* Discharge an `ensures` goal from a proved `ensures` theorem with a smaller frame *)
let WEAKEN_FRAME_TAC (th:thm) : tactic =
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC (rand (concl th)) THEN
  CONJ_TAC THENL
   [TRY COND_CASES_TAC THEN SUBSUMED_MAYCHANGE_TAC;
    ACCEPT_TAC th];;

let SEQ_PRESERVES_READ = prove
 (`!(c:(S,A)component) (R1:S->S->bool) (R2:S->S->bool).
     (!s s'. R1 s s' ==> read c s' = read c s) /\
     (!s s'. R2 s s' ==> read c s' = read c s)
     ==> (!s s'. (R1 ,, R2) s s' ==> read c s' = read c s)`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let MAYCHANGE_LIST_PRESERVES_READ = prove
 (`!(c:(S,A)component) (cs:((S,B)component)list).
     ALL (orthogonal_components c) cs
     ==> (!s s'. MAYCHANGE cs s s' ==> read c s' = read c s)`,
  MESON_TAC[MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT]);;

let WORD_SUB_SUB_NORM = prove
 (`!(x:int64) m n. word_sub (word_sub x (word m)) (word n) = word_sub x (word (m + n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let WORD_ADD_SUB_NORM = prove
 (`!(x:int64) m n.
     word_add (word_sub x (word m)) (word n) =
     if n <= m then word_sub x (word (m - n)) else word_add x (word (n - m))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THENL [
    SUBGOAL_THEN `m = (m - n) + n`
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
    [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE];
    SUBGOAL_THEN `n = (n - m) + m`
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
    [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]
  ]);;

let WORD_ADD_ADD_NORM = prove
 (`!(x:int64) m n. word_add (word_add x (word m)) (word n) = word_add x (word (m + n))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let WORD_SP_ADD_ADD_NORM = SPEC `stackpointer:int64` WORD_ADD_ADD_NORM;;

let NORM_STACK_RULE =
  REWRITE_RULE[WORD_SUB_0; WORD_ADD_0] o CONV_RULE NUM_REDUCE_CONV o
  REWRITE_RULE[WORD_ADD_SUB_NORM] o CONV_RULE NUM_REDUCE_CONV o
  REWRITE_RULE[WORD_SUB_SUB_NORM; WORD_SP_ADD_ADD_NORM];;

let NORM_STACK_ASSUMS_TAC =
  RULE_ASSUM_TAC (fun th ->
    if can (find_term ((=) `stackpointer:int64`)) (concl th)
    then NORM_STACK_RULE th else th) THEN
  REWRITE_TAC[WORD_SUB_SUB_NORM; WORD_SP_ADD_ADD_NORM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_SUB_NORM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_SUB_0; WORD_ADD_0];;

(* Express stack-slot address `word_sub sp (word k)` as positive offset from
   frame base `word_sub sp (word n)` so CONTAINED_TAC discharges stack-frame
   subsumption automatically. *)
let WORD_SUB_AS_FRAME_OFF = prove
 (`!(sp:int64) n k.
     k <= n ==> word_sub sp (word k) = word_add (word_sub sp (word n)) (word (n - k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n = (n - k) + k`
    (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
  [ASM_ARITH_TAC; REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

let WORD_SP_AS_FRAME_TOP = prove
 (`!(sp:int64) n. sp = word_add (word_sub sp (word n)) (word n)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_RULE);;

let stack_frame_rews =
  let cache = Hashtbl.create 16 in
  fun frame_sz_tm ->
    let n = dest_small_numeral frame_sz_tm in
    try Hashtbl.find cache n with Not_found ->
      let rec mk_offs i = if i >= n then [] else i :: mk_offs (i + 4) in
      let res = map (fun k ->
        let kt = mk_small_numeral k in
        let th = SPECL [`stackpointer:int64`; frame_sz_tm; kt] WORD_SUB_AS_FRAME_OFF in
        CONV_RULE NUM_REDUCE_CONV
          (MP th (ARITH_RULE (mk_binop `(<=):num->num->bool` kt frame_sz_tm)))) (mk_offs 4) in
      Hashtbl.add cache n res; res;;

let stack_frame_conv =
  let sp_tm = `stackpointer:int64` in
  let th_cache = Hashtbl.create 64 in
  fun frame_sz_tm ->
    let n = dest_small_numeral frame_sz_tm in
    let get_th k =
      try Hashtbl.find th_cache (n, k) with Not_found ->
        let kt = mk_small_numeral k in
        let th = CONV_RULE NUM_REDUCE_CONV
          (MP (SPECL [sp_tm; frame_sz_tm; kt] WORD_SUB_AS_FRAME_OFF)
              (ARITH_RULE (mk_binop `(<=):num->num->bool` kt frame_sz_tm))) in
        Hashtbl.add th_cache (n, k) th; th in
    let rec conv tm =
      if not (vfree_in sp_tm tm) then REFL tm else
      match tm with
      | Comb(Comb(Const("word_sub", _), v), Comb(Const("word", _), kt))
        when v = sp_tm && is_numeral kt ->
          let k = dest_small_numeral kt in
          if k > 0 && k < n then get_th k else REFL tm
      | Comb(f, x) ->
          let th1 = conv f and th2 = conv x in
          if rand (concl th1) == f && rand (concl th2) == x then REFL tm
          else MK_COMB (th1, th2)
      | Abs(v, b) ->
          let th = conv b in
          if rand (concl th) == b then REFL tm else ABS v th
      | _ -> REFL tm in
    conv;;

let STACK_FRAME_TAC (frame_sz_tm:term) : tactic =
  let c = stack_frame_conv frame_sz_tm in
  CONV_TAC c;;

let RULE_ASSUM_STACK_FRAME_TAC (frame_sz_tm:term) : tactic =
  let sp_tm = `stackpointer:int64` in
  let c = stack_frame_conv frame_sz_tm in
  RULE_ASSUM_TAC (fun th ->
    if vfree_in sp_tm (concl th) then
      let eq_th = c (concl th) in
      if rand (concl eq_th) == concl th then th else EQ_MP eq_th th
    else th);;

let stack_frame_sp_conv =
  let sp_tm = `stackpointer:int64` in
  fun frame_sz_tm ->
    let base_tm = mk_comb (mk_comb (`word_sub:int64->int64->int64`, sp_tm),
                           mk_comb (`word:num->int64`, frame_sz_tm)) in
    let top_th = SPECL [sp_tm; frame_sz_tm] WORD_SP_AS_FRAME_TOP in
    let rec conv tm =
      if not (vfree_in sp_tm tm) then REFL tm
      else if tm = base_tm then REFL tm
      else if tm = sp_tm then top_th
      else if is_comb tm then COMB_CONV conv tm
      else if is_abs tm then ABS_CONV conv tm
      else REFL tm in
    conv;;

(* Fast assumption-filtered orthogonal-component proof: keeps only the
   nonoverlapping assumptions whose base addresses share variables with the
   two memory components, plus simple numeric bounds, falling back to
   canonicalized stack-frame offsets and full ORTHOGONAL_COMPONENTS_TAC. *)
let WORD_SUB_STACK_REBASE = prove
 (`!(stk:int64) (k:num) (n:num).
     k <= n ==> word_sub stk (word k) = word_add (word_sub stk (word n)) (word (n - k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word (n:num):int64 = word_add (word (n - k)) (word k)`
    (fun h -> REWRITE_TAC[h] THEN CONV_TAC WORD_RULE) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let FAST_ORTHOGONAL_COMPONENTS_TAC : tactic =
  let sp_tm = `stackpointer:int64` in
  let is_mem_var v =
    let n, ty = dest_var v in
    n = "pc" || ty = `:int64` in
  let is_nonoverlap_tm tm =
    is_comb tm && is_comb (rator tm) &&
    let op = rator (rator tm) in
    is_const op && fst (dest_const op) = "nonoverlapping" in
  let has_any_var vs tm =
    let fvs = frees tm in
    exists (fun v -> mem v vs) fvs in
  let is_pure_arith_tm tm =
    (is_eq tm || is_binary "<=" tm || is_binary "<" tm ||
     (is_neg tm && is_eq (rand tm))) &&
    not (can (find_term (fun t ->
      is_const t &&
      mem (fst (dest_const t))
          ["read"; "ensures"; "MAYCHANGE"; "bytes_loaded"; "nonoverlapping"])) tm) in
  let rec collect_sp_offs acc tm =
    match tm with
    | Comb(Comb(Const("word_sub", _), v), Comb(Const("word", _), nt))
        when v = sp_tm && is_numeral nt ->
        let n = dest_small_numeral nt in
        if n > 0 && n mod 4 = 0 && not (mem n acc) then n :: acc else acc
    | Comb(f, x) -> collect_sp_offs (collect_sp_offs acc f) x
    | Abs(_, b) -> collect_sp_offs acc b
    | _ -> acc in
  fun (asl, w as gl) ->
    let c1 = rand (rator w) in
    let c2 = rand w in
    let has_mem t = can (find_term (fun x -> is_const x && fst (dest_const x) = "memory")) t in
    if not (has_mem c1 && has_mem c2) then
      ((POP_ASSUM_LIST (K ALL_TAC) THEN ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC)
       ORELSE ORTHOGONAL_COMPONENTS_TAC) gl
    else
      let unlock_nov_imps (asl0, _ as gl0) =
        let new_ths = mapfilter (fun (_, imp_th) ->
          let c = concl imp_th in
          if is_imp c && can (find_term is_nonoverlap_tm) (rand c) then
            let ant = lhand c in
            let ant_th = snd (find (fun (_, h) -> concl h = ant) asl0) in
            let res = MP imp_th ant_th in
            if exists (fun (_, h) -> concl h = concl res) asl0 then fail()
            else res
          else fail()) asl0 in
        if new_ths = [] then ALL_TAC gl0
        else MAP_EVERY STRIP_ASSUME_TAC new_ths gl0 in
      (unlock_nov_imps THEN unlock_nov_imps THEN
      (fun (asl, _ as gl1) ->
      let bvs = filter is_mem_var (union (frees c1) (frees c2)) in
      let keep th =
        let tm = concl th in
        if is_nonoverlap_tm tm then
          let a1 = lhand (rand (rator tm)) in
          let a2 = lhand (rand tm) in
          has_any_var bvs a1 && has_any_var bvs a2
        else
          is_pure_arith_tm tm in
      let sp_fallback_tac (asl', _ as gl') =
        if not (vfree_in sp_tm c1 || vfree_in sp_tm c2) then failwith "no_sp" else
        let offs = itlist (fun (_, th) acc ->
          let t = concl th in
          if is_nonoverlap_tm t then collect_sp_offs acc t else acc) asl' [] in
        let offs_sorted = sort (fun a b -> a > b) offs in
        if offs_sorted = [] then failwith "no_sp_offs" else
        let try_n n =
          let nt = mk_small_numeral n in
          let rews = stack_frame_rews nt in
          let spc = stack_frame_sp_conv nt in
          let norm_sp =
            NORM_STACK_ASSUMS_TAC THEN
            RULE_ASSUM_TAC (fun th ->
              if vfree_in sp_tm (concl th) then CONV_RULE spc (REWRITE_RULE rews th) else th) THEN
            REWRITE_TAC rews THEN CONV_TAC spc in
          (POP_ASSUM_LIST (fun ths -> MAP_EVERY ASSUME_TAC (List.rev (filter keep ths))) THEN
           norm_sp THEN ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC) ORELSE
          (POP_ASSUM_LIST (fun ths -> MAP_EVERY ASSUME_TAC (List.rev (filter keep ths))) THEN
           norm_sp THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
           ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC) ORELSE
          (norm_sp THEN ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC) ORELSE
          (norm_sp THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
           ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC) in
        FIRST (map try_n offs_sorted) gl' in
      let concrete_sp_rebase_tac (asl', _ as gl') =
        if not (vfree_in sp_tm c1 && vfree_in sp_tm c2) then failwith "not_both_sp" else
        let offs = collect_sp_offs (collect_sp_offs [] c1) c2 in
        if offs = [] then failwith "no_concrete_sp_offs" else
        let max_n = itlist max offs 0 in
        let nt = mk_small_numeral max_n in
        let rews = stack_frame_rews nt in
        let spc = stack_frame_sp_conv nt in
        (POP_ASSUM_LIST (K ALL_TAC) THEN
         REWRITE_TAC rews THEN CONV_TAC spc THEN
         (ORTHOGONAL_COMPONENTS_TAC ORELSE
          (REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ORTHOGONAL_COMPONENTS_TAC)) THEN
         NO_TAC) gl' in
      let rec collect_sp_terms acc tm =
        match tm with
        | Comb(Comb(Const("word_sub", _), v), Comb(Const("word", _), nt)) when v = sp_tm ->
            if mem nt acc then acc else nt :: acc
        | Comb(f, x) -> collect_sp_terms (collect_sp_terms acc f) x
        | Abs(_, b) -> collect_sp_terms acc b
        | _ -> acc in
      let sym_sp_rebase_tac (asl', _ as gl') =
        if not (vfree_in sp_tm c1 || vfree_in sp_tm c2) then failwith "no_sp" else
        let goal_ks = collect_sp_terms (collect_sp_terms [] c1) c2 in
        if goal_ks = [] then failwith "no_goal_ks" else
        let nov_ns = itlist (fun (_, th) acc ->
          let t = concl th in
          if is_nonoverlap_tm t then collect_sp_terms acc t else acc) asl' [] in
        let arith_ths = itlist (fun (_, th) acc ->
          filter (fun cth -> is_pure_arith_tm (concl cth)) (CONJUNCTS th) @ acc) asl' [] in
        let try_n n_tm =
          let ks = filter (fun k -> k <> n_tm) goal_ks in
          if ks = [] then failwith "no_ks" else
          let eq_ths = mapfilter (fun k_tm ->
            let le_tm = mk_binary "<=" (k_tm, n_tm) in
            let le_th = prove (le_tm, MAP_EVERY MP_TAC arith_ths THEN ARITH_TAC) in
            MP (SPECL [sp_tm; k_tm; n_tm] WORD_SUB_STACK_REBASE) le_th) ks in
          if eq_ths = [] then failwith "no_eq_ths" else
          (POP_ASSUM_LIST (fun ths -> MAP_EVERY ASSUME_TAC (List.rev (filter keep ths))) THEN
           REWRITE_TAC (eq_ths @ [GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) THEN
           ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC) in
        FIRST (map (fun n -> fun g -> try try_n n g with Failure _ -> failwith "n_fail") nov_ns) gl' in
      (concrete_sp_rebase_tac
       ORELSE sym_sp_rebase_tac
       ORELSE (POP_ASSUM_LIST (fun ths -> MAP_EVERY ASSUME_TAC (List.rev (filter keep ths))) THEN
               ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC)
       ORELSE (POP_ASSUM_LIST (fun ths -> MAP_EVERY ASSUME_TAC (List.rev (filter keep ths))) THEN
               REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
               ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC)
       ORELSE sp_fallback_tac
       ORELSE (REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ORTHOGONAL_COMPONENTS_TAC THEN NO_TAC)
       ORELSE ORTHOGONAL_COMPONENTS_TAC) gl1)) gl;;

let ro_mem_defs : thm list ref = ref [];;

let IMP_AND_DISTRIB = TAUT `!p q r. (p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;;

(* Prove `read c sN = rhs` by showing every component in `MAYCHANGE ... s0 sN`
   is orthogonal to `c`, then matching `read c s0 = rhs`. *)
let PRESERVE_READ_BY_MAYCHANGE_TAC : tactic =
  fun (asl, w as gl) ->
    let l, _ = dest_eq w in
    let r_c, sN = dest_comb l in
    let mc_th = tryfind (fun (_, th) ->
      let c = concl th in
      if is_comb c && rand c = sN &&
         can (find_term (fun t -> is_const t &&
           mem (fst (dest_const t)) ["MAYCHANGE"; "ASSIGNS"])) c
      then th else fail()) asl in
    let s0 = rand (rator (concl mc_th)) in
    (TRANS_TAC EQ_TRANS (mk_comb (r_c, s0)) THEN
     CONJ_TAC THENL [
       MP_TAC mc_th THEN
       SPEC_TAC (sN, `s':x86state`) THEN SPEC_TAC (s0, `s:x86state`) THEN
       REPEAT (MATCH_MP_TAC SEQ_PRESERVES_READ THEN CONJ_TAC) THEN
       REWRITE_TAC[GSYM MAYCHANGE_SING] THEN
       ((MATCH_MP_TAC MAYCHANGE_LIST_PRESERVES_READ THEN
         REWRITE_TAC[ALL; SOME_FLAGS] THEN REPEAT CONJ_TAC THEN FAST_ORTHOGONAL_COMPONENTS_TAC)
        ORELSE (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]));
       fun (asl', w' as gl') ->
         if exists (fun (_, th) -> concl th = w') asl' then
           ACCEPT_TAC (snd (find (fun (_, th) -> concl th = w') asl')) gl'
         else if !ro_mem_defs = [] then ALL_TAC gl'
         else
           (try (ASM_SIMP_TAC[] THEN NO_TAC) gl'
            with Failure _ ->
              let def_heads = mapfilter (fun d ->
                fst (dest_const (fst (strip_comb (lhs (snd (strip_forall (concl d)))))))) !ro_mem_defs in
              let to_unfold = mapfilter (fun (_, th) ->
                let c = concl th in
                if is_comb c && rand c = s0 then
                  let h = fst (strip_comb c) in
                  if is_const h && mem (fst (dest_const h)) def_heads then
                    REWRITE_RULE[IMP_AND_DISTRIB; FORALL_AND_THM]
                      (CONV_RULE (DEPTH_CONV BETA_CONV)
                        (REWRITE_RULE (!ro_mem_defs @ [LET_DEF; LET_END_DEF]) th))
                  else fail()
                else fail()) asl' in
              if to_unfold = [] then ALL_TAC gl'
              else MAP_EVERY STRIP_ASSUME_TAC to_unfold gl')
     ]) gl;;

(* Resolve PC-relative address arithmetic including negative 64-bit CALL/JMP
   displacements wrapped modulo 2^64 (e.g. word ((pc + off) + (2^64 - d)) = word (pc + dst)). *)
let WORD_PC_TAC =
  REWRITE_TAC[WORD_ADD; GSYM WORD_ADD_ASSOC] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  CONV_TAC WORD_RULE;;

(* Prove `bytes_loaded s' a mc` from `read memory s' = read memory s` and
   `bytes_loaded s a mc`. *)
let PRESERVE_BYTES_LOADED_MEM_EQ_TAC =
  FIRST_ASSUM (MP_TAC o REWRITE_RULE[bytes_loaded; READ_COMPONENT_COMPOSE] o
    check (fun th ->
      can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th))) THEN
  ASM_REWRITE_TAC[bytes_loaded; READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN ACCEPT_TAC;;

(* Instantiate an assumption `!i. i <= bound ==> body` at `idx` using
   assumption `idx <= bound`, unfold `let`, and strip conjuncts into assumptions. *)
let INST_LE_ASSUM_TAC idx bound pred =
  FIRST_ASSUM (fun th ->
    if is_forall (concl th) && pred (concl th)
    then STRIP_ASSUME_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF]
           (MP (SPEC idx th) (ASSUME (mk_binop `(<=):num->num->bool` idx bound))))
    else fail());;

(* Express stack-slot reads `word_sub stackpointer (word k)` (4 <= k < N)
   as `word_add (word_sub stackpointer (word N)) (word (N - k))` whenever the
   current `read RSP s = word_sub stackpointer (word N)`, so `X86_STEPS_TAC`
   matches `off(%rsp)` memory operands directly before normalizing back. *)
let PREP_RSP_MEM_TAC : tactic =
  fun (asl, w as gl) ->
    let find_rsp_off () =
      tryfind (fun (_, th) ->
        let c = concl th in
        if is_eq c then
          let l = lhs c and r = rhs c in
          if is_comb l && is_comb (rator l) &&
             is_const (rator (rator l)) && fst (dest_const (rator (rator l))) = "read" &&
             is_const (rand (rator l)) && fst (dest_const (rand (rator l))) = "RSP" &&
             is_comb r && is_comb (rator r) &&
             is_const (rator (rator r)) && fst (dest_const (rator (rator r))) = "word_sub" &&
             rand (rator r) = `stackpointer:int64` &&
             is_comb (rand r) && is_const (rator (rand r)) &&
             fst (dest_const (rator (rand r))) = "word" &&
             is_numeral (rand (rand r))
          then
            let nt = rand (rand r) in
            let nv = dest_small_numeral nt in
            if nv > 4 && nv mod 4 = 0 then nt else failwith "rsp"
          else failwith "rsp"
        else failwith "rsp") asl in
    match (try Some (find_rsp_off ()) with Failure _ -> None) with
    | None -> ALL_TAC gl
    | Some nt ->
        let rews = stack_frame_rews nt in
        RULE_ASSUM_TAC (fun th ->
          let c = concl th in
          if is_eq c && can (find_term (fun t -> is_const t && fst (dest_const t) = "memory")) (lhs c) &&
             can (find_term ((=) `stackpointer:int64`)) (lhs c)
          then REWRITE_RULE rews th
          else th) gl;;

(* Add NORMALIZE_RELATIVE_ADDRESS_CONV-normalized copies of non-stackpointer
   memory read assumptions of the form
   `read (memory :> bytesK (word_add (word_add b (word a)) (word d))) s = rhs`,
   because X86_STEP_TAC applies NORMALIZE_RELATIVE_ADDRESS_CONV to computed addresses. *)
let PREP_NESTED_MEM_TAC : tactic =
  let has_nested_wa t =
    can (find_term (fun x ->
      match x with
      | Comb(Comb(Const("word_add", _),
                  Comb(Comb(Const("word_add", _), _), Comb(Const("word", _), _))),
             Comb(Const("word", _), _)) -> true
      | _ -> false)) t in
  fun (asl, _ as gl) ->
    let existing = map (fun (_, th) -> concl th) asl in
    let extras = itlist (fun (_, th) acc ->
      let c = concl th in
      if is_eq c &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "memory")) (lhs c) &&
         not (vfree_in `stackpointer:int64` (lhs c)) &&
         has_nested_wa (lhs c) then
        let th' = CONV_RULE (LAND_CONV (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) th in
        let c' = concl th' in
        if c' <> c && not (mem c' existing) && not (mem c' (map concl acc))
        then th' :: acc else acc
      else acc) asl [] in
    if extras = [] then ALL_TAC gl
    else MAP_EVERY ASSUME_TAC extras gl;;

(* Preserve conditional/quantified state-0 `read` assumptions across
   `X86_STEPS_TAC` (whose `DISCARD_OLDSTATE_TAC` otherwise erases any
   assumption mentioning an unbound `read _ s0` after step 1). If an
   implication's antecedent already holds in `asl`, also derive its
   consequent so `X86_STEPS_TAC` can read that memory slot directly. *)
let saved_state_pred = new_definition
 `saved_state_pred (P:x86state->bool) (s:x86state) <=> P s`;;

let SAVE_IMP_READS_TAC : tactic =
  let rec unbound_read_svars bound tm =
    match tm with
    | Comb(Comb(Const("read", _), _), s) ->
        if mem s bound then [] else [s]
    | Comb(a, b) -> union (unbound_read_svars bound a) (unbound_read_svars bound b)
    | Abs(v, t) -> unbound_read_svars (v :: bound) t
    | _ -> [] in
  let is_skip_const t =
    is_const t &&
    mem (fst (dest_const t))
        ["ensures"; "eventually"; "MAYCHANGE"; "ASSIGNS"; "bytes_loaded"; "saved_state_pred"] in
  fun (asl, _ as gl) ->
    let existing = map (fun (_, th) -> concl th) asl in
    let derived = ref [] in
    let wrap th =
      let c = concl th in
      if not (is_imp c) || can (find_term is_skip_const) c then th
      else
        match unbound_read_svars [] c with
        | [sv] when is_var sv && type_of sv = `:x86state` ->
            (let ant = fst (dest_imp c) in
             try
               let a_th = snd (find (fun (_, a) -> concl a = ant) asl) in
               let mp_th = MP th a_th in
               if not (mem (concl mp_th) existing) then derived := mp_th :: !derived
             with Failure _ -> ());
            let sv_sav = variant (frees c) `s_sav:x86state` in
            let p_abs = mk_abs (sv_sav, subst [sv_sav, sv] c) in
            let eq1 = SPEC sv (ISPEC p_abs saved_state_pred) in
            let eq2 = BETA_CONV (mk_comb (p_abs, sv)) in
            EQ_MP (SYM (TRANS eq1 eq2)) th
        | _ -> th in
    (RULE_ASSUM_TAC wrap THEN
     (fun gl' -> MAP_EVERY ASSUME_TAC (List.rev !derived) gl')) gl;;

let ENSURES_FINAL_STATE_TAC =
  let raw_final = ENSURES_FINAL_STATE_TAC in
  let has_saved th =
    can (find_term (fun t -> is_const t && fst (dest_const t) = "saved_state_pred")) (concl th) in
  let has_mem tm =
    can (find_term (fun t -> is_const t && fst (dest_const t) = "memory")) tm in
  let unwrap_and_prop (asl, _ as gl) =
    let saved_ths = filter (fun (_, th) -> has_saved th) asl in
    if saved_ths = [] then ALL_TAC gl
    else
      let unwrapped = map (fun (_, th) -> BETA_RULE (REWRITE_RULE[saved_state_pred] th)) saved_ths in
      let extras =
        try
          let mc_th = tryfind (fun (_, th) ->
            let c = concl th in
            if is_comb c && is_comb (rator c) &&
               type_of (rand c) = `:x86state` &&
               type_of (rand (rator c)) = `:x86state` &&
               not (has_mem c) &&
               can (find_term (fun t -> is_const t &&
                 mem (fst (dest_const t)) ["MAYCHANGE"; "ASSIGNS"])) c
            then th else fail()) asl in
          let sN = rand (concl mc_th) and s0 = rand (rator (concl mc_th)) in
          let imp_tm = mk_imp (concl mc_th, mk_eq (mk_comb (`read memory`, sN), mk_comb (`read memory`, s0))) in
          let mem_eq = MP (prove (imp_tm, DISCH_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC)) mc_th in
          mapfilter (fun th0 ->
            let thN = PURE_REWRITE_RULE[GSYM READ_COMPONENT_COMPOSE]
                        (SUBS [SYM mem_eq] (PURE_REWRITE_RULE[READ_COMPONENT_COMPOSE] th0)) in
            if concl thN = concl th0 then fail() else thN) unwrapped
        with Failure msg ->
          if msg <> "tryfind" then Printf.printf "[unwrap_and_prop warn] %s\n%!" msg;
          [] in
      (RULE_ASSUM_TAC (fun th -> if has_saved th then BETA_RULE (REWRITE_RULE[saved_state_pred] th) else th) THEN
       MAP_EVERY ASSUME_TAC extras) gl in
  raw_final THEN unwrap_and_prop;;

let NONOVERLAPPING_PC_SUFFIX = prove
 (`!(pc:num) (off:num) (pc_ab:num) (total:num) (buf:int64) (len:num).
     pc + off = pc_ab /\ off <= total /\
     nonoverlapping (word pc, total) (buf, len)
     ==> nonoverlapping (word pc_ab, total - off) (buf, len)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo; DIMINDEX_64; NOT_EXISTS_THM;
              TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`off + i`; `j:num`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[CONG; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `((pc + off) MOD 2 EXP 64 + i) MOD 2 EXP 64 = (pc MOD 2 EXP 64 + (off + i)) MOD 2 EXP 64`
    (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let DERIVE_PC_ABBREV_NONOVERLAP_TAC : tactic =
  fun (asl, _ as gl) ->
    let abbrevs = mapfilter (fun (_, th) ->
      match concl th with
      | Comb(Comb(Const("=", _), Comb(Comb(Const("+", _), pc_tm), off_tm)), pc_ab)
          when is_numeral off_tm && is_var pc_ab -> (pc_tm, off_tm, pc_ab, th)
      | _ -> fail()) asl in
    let novs = mapfilter (fun (_, th) ->
      match concl th with
      | Comb(Comb(Const("nonoverlapping", _),
                  Comb(Comb(Const(",", _), Comb(Const("word", _), pc_tm)), tot_tm)),
             Comb(Comb(Const(",", _), buf_tm), len_tm))
          when is_numeral tot_tm -> (pc_tm, tot_tm, buf_tm, len_tm, th)
      | _ -> fail()) asl in
    let new_ths = ref [] in
    List.iter (fun (pc1, off_tm, _, eq_th) ->
      let off_n = dest_small_numeral off_tm in
      List.iter (fun (pc2, tot_tm, _, _, nov_th) ->
        if pc1 = pc2 && off_n <= dest_small_numeral tot_tm then
          let le_th = EQT_ELIM (NUM_LE_CONV (mk_binary "<=" (off_tm, tot_tm))) in
          let raw = MATCH_MP NONOVERLAPPING_PC_SUFFIX (CONJ eq_th (CONJ le_th nov_th)) in
          let clean = CONV_RULE (LAND_CONV (RAND_CONV NUM_SUB_CONV)) raw in
          if not (exists (fun (_, h) -> concl h = concl clean) asl) then
            new_ths := clean :: !new_ths) novs) abbrevs;
    if !new_ths = [] then failwith "no new pc_abbrev nonoverlapping"
    else MAP_EVERY ASSUME_TAC !new_ths gl;;

let WORD_SUBWORD_JOIN_32 = prove
 (`!(hi:(32)word) (lo:int32).
     word_subword (word_join hi lo:int64) (0, 32):int32 = lo /\
     word_subword (word_join hi lo:int64) (0, dimindex(:32)):int32 = lo /\
     word_zx (word_join hi lo:int64):int32 = lo`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DIMINDEX_32] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let READ_REG32_EXPAND = prove
 (`!(r:(x86state,int64)component) (s:x86state) (v:int32).
     read (r :> bottom_32) s = v ==> ?hi:(32)word. read r s = word_join hi v`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `word_subword (read (r:(x86state,int64)component) (s:x86state)) (32, 32):(32)word` THEN
  POP_ASSUM (MP_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE; bottom_32; bottomhalf; READ_SUBWORD; DIMINDEX_32]) THEN
  DISCH_THEN (SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST);;

let PREP_REG32_READS_TAC : tactic =
  let reg32_pairs =
    [ (`EAX`, EAX, `RAX`); (`EBX`, EBX, `RBX`); (`ECX`, ECX, `RCX`); (`EDX`, EDX, `RDX`);
      (`ESI`, ESI, `RSI`); (`EDI`, EDI, `RDI`); (`EBP`, EBP, `RBP`); (`ESP`, ESP, `RSP`);
      (`R8D`, R8D, `R8`);  (`R9D`, R9D, `R9`);  (`R10D`, R10D, `R10`); (`R11D`, R11D, `R11`);
      (`R12D`, R12D, `R12`); (`R13D`, R13D, `R13`); (`R14D`, R14D, `R14`); (`R15D`, R15D, `R15`) ] in
  fun (asl, _ as gl) ->
    let has_reg64 r64 s_tm =
      exists (fun (_, th) ->
        match concl th with
        | Comb(Comb(Const("=", _), Comb(Comb(Const("read", _), r), s)), _) -> r = r64 && s = s_tm
        | _ -> false) asl in
    let to_expand = mapfilter (fun (_, th) ->
      match concl th with
      | Comb(Comb(Const("=", _), Comb(Comb(Const("read", _), r32), s_tm)), _) ->
          let (_, rdef, r64) = find (fun (c, _, _) -> c = r32) reg32_pairs in
          if has_reg64 r64 s_tm then fail()
          else MATCH_MP READ_REG32_EXPAND (GEN_REWRITE_RULE (LAND_CONV o LAND_CONV) [rdef] th)
      | _ -> fail()) asl in
    if to_expand = [] then ALL_TAC gl
    else MAP_EVERY (CHOOSE_THEN ASSUME_TAC) to_expand gl;;

(* Step an instruction and normalize stack-pointer arithmetic immediately so
   subsequent `pop`/`ret` and `off(%rsp)` instructions match cleanly. *)
let X86_STEP_NORM_TAC exec n =
  SAVE_IMP_READS_TAC THEN PREP_REG32_READS_TAC THEN PREP_RSP_MEM_TAC THEN PREP_NESTED_MEM_TAC THEN
  (fun (asl, _ as gl) ->
    try X86_STEPS_TAC exec [n] gl
    with Failure msg ->
      try (DERIVE_PC_ABBREV_NONOVERLAP_TAC THEN X86_STEPS_TAC exec [n]) gl
      with Failure _ ->
        let st_nm = "s" ^ string_of_int (n - 1) in
        let s_assums = map (fun (_, th) -> string_of_term (concl th))
          (filter (fun (_, th) ->
            can (find_term (fun t -> is_var t && fst (dest_var t) = st_nm)) (concl th)) asl) in
        failwith ("X86_STEP_NORM_TAC s" ^ string_of_int n ^ " (" ^ msg ^ ") " ^ st_nm ^ " assums:\n" ^ String.concat "\n  " s_assums)) THEN
  RULE_ASSUM_TAC (fun th ->
    if can (find_term (fun t -> is_const t && fst (dest_const t) = "word_join")) (concl th)
    then REWRITE_RULE[WORD_SUBWORD_JOIN_32] th else th) THEN
  NORM_STACK_ASSUMS_TAC;;

let X86_STEPS_NORM_TAC exec ns =
  EVERY (map (X86_STEP_NORM_TAC exec) ns);;

(* Split all conjuncts and discharge each with the first tactic in `tacs`
   that completely solves it; leave any remaining conjuncts untouched. *)
let TRY_CONJS_TAC (tacs:tactic list) : tactic =
  let one = itlist (fun t acc -> (t THEN NO_TAC) ORELSE acc) tacs ALL_TAC in
  REPEAT CONJ_TAC THEN one;;

let STACK_MAYCHANGE_TAC frame_sz_tm =
  let rews = stack_frame_rews frame_sz_tm in
  NORM_STACK_ASSUMS_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE rews) THEN
  ((COND_CASES_TAC THEN MONOTONE_MAYCHANGE_TAC) ORELSE MONOTONE_MAYCHANGE_TAC);;

let STACK_NONOVERLAPPING_TAC frame_sz_tm =
  (POP_ASSUM_LIST (K ALL_TAC) THEN REWRITE_TAC (stack_frame_rews frame_sz_tm) THEN NONOVERLAPPING_TAC THEN NO_TAC) ORELSE
  (REWRITE_TAC (stack_frame_rews frame_sz_tm) THEN NONOVERLAPPING_TAC);;

let WEAKEN_FRAME_STACK_TAC frame_sz_tm (th:thm) : tactic =
  let rews = stack_frame_rews frame_sz_tm in
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  EXISTS_TAC (rand (concl th)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC rews THEN TRY COND_CASES_TAC THEN SUBSUMED_MAYCHANGE_TAC;
    ACCEPT_TAC th];;

(* Compositional subroutine-call rule: given a proved callee specification
   `ensures t P' Q' R'`, reduce caller goal `ensures t P Q R` to the 3
   side conditions (precondition implication, frame subsumption, postcondition
   + frame preservation). *)
let ENSURES_SUBLEMMA_CALL = prove
 (`!t P' Q' R' P Q R.
     ensures t P' Q' R'
     ==> (!s. P s ==> P' s) /\
         R' subsumed R /\
         (!s s'. P s /\ Q' s' /\ R' s s' ==> Q s')
     ==> ensures t P Q R`,
  MESON_TAC[ENSURES_SUBLEMMA_THM]);;

let READ_BOTTOM_32_ZX = prove
 (`!x:int32. read bottom_32 (word_zx x:int64) = x`,
  GEN_TAC THEN
  REWRITE_TAC[bottom_32; bottomhalf; read; subword; EXP; DIV_1;
              VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64; MOD_MOD_REFL] THEN
  SUBGOAL_THEN `val (x:int32) MOD 2 EXP 64 = val x` SUBST1_TAC THENL
  [MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `x:int32` VAL_BOUND) THEN
   REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC;
   REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32; MOD_MOD_REFL] THEN
   MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `x:int32` VAL_BOUND) THEN
   REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC]);;

let WORD_ZX_32_64_EQ_WORD = prove
 (`!x:int32. word_zx x:int64 = word (val x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_64]);;

let WORD_SUBWORD_WORD_32 = prove
 (`!n. (word_subword (word n:int64) (0,32):int32) = word n`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_32; DIMINDEX_64;
              EXP; DIV_1; ARITH_RULE `MIN 32 32 = 32`;
              MOD_MOD_EXP_MIN; ARITH_RULE `MIN 64 32 = 32`]);;

let WORD_ZX_WORD_32 = prove
 (`!n. (word_zx (word n:int64):int32) = word n`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64;
              MOD_MOD_EXP_MIN; ARITH_RULE `MIN 64 32 = 32`]);;

let WORD_SX_64_32 = prove
 (`!x:int64. (word_sx x:int32) = word_zx x`,
  CONV_TAC WORD_BLAST);;

let WORD_ZX_ADD_32_64 = prove
 (`!(a:int32) (k:num).
     k < 2 EXP 32
     ==> (word_zx (word_add (word_zx a:int64) (word (1 * val (word k:int64)))):int32) =
         word_add a (word k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_ADD; VAL_WORD;
              DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN;
              ARITH_RULE `MIN 64 32 = 32 /\ MIN 64 64 = 64`] THEN
  MP_TAC (ISPEC `a:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val (a:int32) MOD 2 EXP 64 = val a /\ k MOD 2 EXP 64 = k /\ k MOD 2 EXP 32 = k`
    (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let CMP32_IMM_CF_EQ = prove
 (`!(x:int32) n. n < 2 EXP 32
    ==> ((&(val x):int) - &n = &(val (word_sub x (word n))) <=> n <= val x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n = val (word n:int32)`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
  [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC SYM_CONV THEN
   MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
   REWRITE_TAC[CMP32_CF_EQ; VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]]);;

(* Prove `read REG32 sN = rhs` when the parent 64-bit register was untouched
   from `s0` (and `EXTRACT_REG32_TAC` rewrote `read REG32 s0 = rhs`). *)
let PRESERVE_REG32_TAC (reg32_def:thm) : tactic =
  let reg32_c = lhs (concl reg32_def) in
  let reg_rews = [READ_ZEROTOP_32; READ_BOTTOM_32_ZX;
                  bottom_32; bottomhalf; READ_SUBWORD; WORD_SUBWORD_ZX32;
                  WORD_SUBWORD_WORD_32; REWRITE_RULE[WORD_SUBWORD_ZX32] WORD_SUBWORD_WORD_32;
                  WORD_ZX_32_64_32] in
  fun (asl, w as gl) ->
    if not (is_eq w && can (find_term ((=) reg32_c)) (lhs w)) then
      failwith "PRESERVE_REG32_TAC"
    else
      ((REWRITE_TAC (reg32_def :: READ_COMPONENT_COMPOSE :: reg_rews) THEN
        ASM_REWRITE_TAC reg_rews THEN TRY (CONV_TAC WORD_RULE) THEN NO_TAC)
       ORELSE
       (REWRITE_TAC[reg32_def; READ_COMPONENT_COMPOSE] THEN
        (fun (_, w' as gl') ->
           let reg_read = rand (lhs w') in
           let r_c, _ = dest_comb reg_read in
           let s0_read = mk_comb (r_c, `s0:x86state`) in
           (SUBGOAL_THEN (mk_eq (reg_read, s0_read)) SUBST1_TAC THENL
            [TRY PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
             (ASM_REWRITE_TAC reg_rews THEN NO_TAC) ORELSE
             (ASM_REWRITE_TAC [GSYM READ_COMPONENT_COMPOSE; GSYM reg32_def] THEN NO_TAC)]) gl'))) gl;;

(* Linear :num arithmetic tactic that keeps `val(...)` and `LENGTH(...)`
   hypotheses while filtering out `2 EXP 64` and state/memory predicates
   that would make ARITH_TAC slow. *)
let SAFE_ARITH_TAC : tactic =
  let rec is_arith_term t =
    if is_conj t then is_arith_term (lhand t) && is_arith_term (rand t)
    else
      let t = if is_neg t then rand t else t in
      (is_binary "<=" t || is_binary "<" t || is_binary ">=" t ||
       is_binary ">" t || (is_eq t && type_of (lhs t) = `:num`)) &&
      not (can (find_term (fun c -> is_const c &&
        mem (fst (dest_const c)) ["read"; "bytes_loaded"; "nonoverlapping";
                                  "ensures"; "eventually"; "MAYCHANGE"])) t) in
  fun (asl, w) ->
    if can (find_term (fun c -> is_const c &&
      mem (fst (dest_const c)) ["read"; "bytes_loaded"; "nonoverlapping";
                                "ensures"; "eventually"; "MAYCHANGE"])) w
    then failwith "SAFE_ARITH_TAC: non-arith goal"
    else
    let ths = itlist (fun (_, th) acc ->
      filter (fun cth -> is_arith_term (concl cth)) (CONJUNCTS th) @ acc) asl [] in
    (MAP_EVERY MP_TAC ths THEN ARITH_TAC) (asl, w);;

let SAFE_INT_ARITH_TAC : tactic =
  let rec is_int_tm tm =
    match tm with
    | Comb(Const("~", _), x) -> is_int_tm x
    | Comb(Comb(Const(s, _), _), _) when mem s ["int_lt"; "int_le"; "int_gt"; "int_ge"] -> true
    | Comb(Comb(Const("=", _), x), _) when type_of x = `:int` -> true
    | _ -> false in
  fun (asl, w as gl) ->
    let ths = itlist (fun (_, th) acc ->
      filter (fun cth -> is_int_tm (concl cth)) (CONJUNCTS th) @ acc) asl [] in
    (MAP_EVERY MP_TAC ths THEN INT_ARITH_TAC) gl;;

let resolve_rip_pre_rws : thm list ref = ref [];;
let resolve_rip_post_rws : thm list ref = ref [];;

let RESOLVE_RIP_TAC (rws:thm list) : tactic =
  let rws' = rws @ map (REWRITE_RULE[WORD_SUBWORD_ZX32]) rws in
  let word_cond_tac : tactic =
    W (fun (_, w) ->
      let a = fst (dest_imp w) in
      let cond_tm = find_term is_cond (rhs a) in
      let c = lhand (rator cond_tm) in
      let th = WORD_REDUCE_CONV c in
      if rand (concl th) = `T` || rand (concl th) = `F` then SIMP_TAC[th] else fail()) in
  let int_cond_tac : tactic =
    W (fun (asl, w) ->
      let a = fst (dest_imp w) in
      let cond_tm = find_term is_cond (rhs a) in
      let c = lhand (rator cond_tm) in
      if not (can (find_term (fun t -> type_of t = `:int`)) c) then fail() else
      let rec is_int_assum tm =
        match tm with
        | Comb(Const("~", _), x) -> is_int_assum x
        | Comb(Comb(Const(s, _), _), _) when mem s ["int_lt"; "int_le"; "int_gt"; "int_ge"] -> true
        | Comb(Comb(Const("=", _), x), _) when type_of x = `:int` -> true
        | _ -> false in
      let int_ths = mapfilter (fun (_, th) -> if is_int_assum (concl th) then th else fail()) asl in
      let try_int goal_c =
        SUBGOAL_THEN goal_c (fun h -> SIMP_TAC[h]) THENL
        [MAP_EVERY MP_TAC int_ths THEN INT_ARITH_TAC; ALL_TAC] in
      try_int c ORELSE try_int (mk_neg c)) in
  let arith_cond_tac : tactic =
    W (fun (_, w) ->
      let a = fst (dest_imp w) in
      let cond_tm = find_term is_cond (rhs a) in
      let c = lhand (rator cond_tm) in
      (SUBGOAL_THEN c (fun h -> SIMP_TAC[h]) THENL [SAFE_ARITH_TAC; ALL_TAC]) ORELSE
      (SUBGOAL_THEN (mk_neg c) (fun h -> SIMP_TAC[h]) THENL [SAFE_ARITH_TAC; ALL_TAC])) in
  fun gl ->
    match (try Some (POP_COND_RIP_TAC gl) with Failure _ -> None) with
    | None -> ALL_TAC gl
    | Some _ ->
        (POP_COND_RIP_TAC THEN
         W (fun (_, w) ->
           let a = fst (dest_imp w) in
           if can (find_term (fun t -> is_const t && fst (dest_const t) = "ival")) a
           then REWRITE_TAC (!resolve_rip_pre_rws) else ALL_TAC) THEN
         ASM_SIMP_TAC (WORD_VAL :: LE_REFL :: WORD_SUBWORD_ZX32 :: WORD_ZX_32_64_32 :: VAL_WORD_ZX_32_64 :: WORD_ZX_8_64_MOD256 :: (!resolve_rip_post_rws @ rws')) THEN
         REPEAT (word_cond_tac ORELSE int_cond_tac ORELSE arith_cond_tac) THEN
         W (fun (_, w) ->
           let a = fst (dest_imp w) in
           if can (find_term is_cond) (rhs a) then
             failwith ("RESOLVE_RIP_TAC unresolved: " ^ string_of_term a)
           else ALL_TAC) THEN
         DISCH_TAC) gl;;

(* Instantiate a universally-quantified conditional assumption `!x. P x ==> Q x`
   at `t`, prove `P t` from assumptions, and strip `Q t` into assumptions. *)
let INST_ASSUM_TAC (t:term) (pred:term->bool) : tactic =
  FIRST_ASSUM (fun th ->
    if is_forall (concl th) && pred (concl th) then
      let imp = SPEC t th in
      let ant = lhand (concl imp) in
      SUBGOAL_THEN ant (fun h -> STRIP_ASSUME_TAC (MP imp h)) THENL
      [ASM_REWRITE_TAC[]; ALL_TAC]
    else fail());;

(* Contained-interval and MAYCHANGE monotonicity tactics using SAFE_ARITH_TAC
   so symbolic array indices like `val slot`, `val mask`, `val capwork`, and
   `LENGTH stk` are discharged cleanly. *)
let SAFE_CONTAINED_BASE_TAC : tactic =
  GEN_REWRITE_TAC I [GSYM CONTAINED_MODULO_MOD2] THEN
  GEN_REWRITE_TAC (BINOP_CONV o LAND_CONV o LAND_CONV o TOP_DEPTH_CONV)
   [VAL_WORD_ADD; VAL_WORD] THEN
  CONV_TAC (ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
  CONV_TAC (BINOP_CONV (LAND_CONV MOD_DOWN_CONV)) THEN
  GEN_REWRITE_TAC I [CONTAINED_MODULO_MOD2] THEN
  ((GEN_REWRITE_TAC I [CONTAINED_MODULO_REFL] THEN SAFE_ARITH_TAC) ORELSE
   (MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN SAFE_ARITH_TAC) ORELSE
   (MATCH_MP_TAC CONTAINED_MODULO_SIMPLE THEN SAFE_ARITH_TAC));;

let CONTAINED_STACK_SUB_64 = prove
 (`!(stk:int64) (a:num) (b:num) (len_a:num) (len_b:num).
     a <= b /\ (b - a) + len_a <= len_b /\ b < 2 EXP 64
     ==> contained_modulo (2 EXP 64) (val (word_sub stk (word a)), len_a)
                                     (val (word_sub stk (word b)), len_b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (stk:int64) (word a) = word_add (word_sub stk (word b)) (word (b - a))` SUBST1_TAC THENL
  [SUBGOAL_THEN `word (b:num):int64 = word_add (word (b - a)) (word a)`
     (fun h -> REWRITE_TAC[h] THEN CONV_TAC WORD_RULE) THEN
   REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
   SAFE_CONTAINED_BASE_TAC]);;

let CONTAINED_STACK_TOP_64 = prove
 (`!(stk:int64) (b:num) (len_a:num) (len_b:num).
     b + len_a <= len_b /\ b < 2 EXP 64
     ==> contained_modulo (2 EXP 64) (val stk, len_a)
                                     (val (word_sub stk (word b)), len_b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`stk:int64`; `0`; `b:num`; `len_a:num`; `len_b:num`] CONTAINED_STACK_SUB_64) THEN
  REWRITE_TAC[WORD_SUB_0; SUB_0; LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let SAFE_CONTAINED_TAC : tactic =
  (CONV_TAC (ONCE_DEPTH_CONV DIMINDEX_CONV) THEN
   ((MATCH_MP_TAC CONTAINED_STACK_SUB_64 THEN SAFE_ARITH_TAC) ORELSE
    (MATCH_MP_TAC CONTAINED_STACK_TOP_64 THEN SAFE_ARITH_TAC)) THEN NO_TAC) ORELSE
  SAFE_CONTAINED_BASE_TAC;;

let SAFE_SUBSUMED_ASSIGNS_TAC : tactic =
  let is_int64_var v = snd (dest_var v) = `:int64` in
  let bytes_base_ok (_, w) =
    try
      let lhs_c = rand (lhand w) and rhs_c = rand (rand w) in
      let b1 = filter is_int64_var (frees lhs_c) in
      let b2 = filter is_int64_var (frees rhs_c) in
      b1 = [] || b2 = [] || exists (fun v -> mem v b2) b1
    with _ -> true in
  MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
  (MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
   CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV THEN NO_TAC) ORELSE
  (W (fun gl -> if bytes_base_ok gl then ALL_TAC else failwith "disjoint base") THEN
   CONV_TAC (BINOP_CONV (RAND_CONV COMPONENT_CANON_CONV)) THEN
   REPEAT (MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS) THEN
   TRY (MATCH_ACCEPT_TAC SUBSUMED_ASSIGNS_SUBCOMPONENT) THEN
   GEN_REWRITE_TAC (BINOP_CONV o TRY_CONV)
    [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
     ASSIGNS_BYTES128; ASSIGNS_BYTES256] THEN
   MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN SAFE_CONTAINED_TAC);;

let ASSIGNS_MEM_BYTES_SWAP = prove
 (`!(a:int64) (m:num) (b:int64) (n:num).
     ASSIGNS (memory :> bytes (a, m)) ,, ASSIGNS (memory :> bytes (b, n)) =
     ASSIGNS (memory :> bytes (b, n)) ,, ASSIGNS (memory :> bytes (a, m))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ASSIGNS_SWAP_SUBCOMPONENTS THEN
  CONJ_TAC THENL [CONV_TAC VALID_COMPONENT_CONV; MATCH_ACCEPT_TAC ASSIGNS_SWAP_BYTES]);;

let ASSIGNS_MEM_BYTES_IDEMPOT = prove
 (`!(a:int64) (m:num).
     ASSIGNS (memory :> bytes (a, m)) ,, ASSIGNS (memory :> bytes (a, m)) =
     ASSIGNS (memory :> bytes (a, m))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC ASSIGNS_ABSORB_SAME_COMPONENTS THEN
  CONV_TAC WEAKLY_VALID_COMPONENT_CONV);;

let ASSIGNS_MEM_SUB_SWAP_ORTH = prove
 (`!(c:(x86state,A)component) (e:(int64->byte,B)component).
     orthogonal_components memory c
     ==> ASSIGNS (memory :> e) ,, ASSIGNS c = ASSIGNS c ,, ASSIGNS (memory :> e) /\
         ASSIGNS c ,, ASSIGNS (memory :> e) = ASSIGNS (memory :> e) ,, ASSIGNS c`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ASSIGNS_SWAP_ORTHOGONAL_COMPONENTS THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[orthogonal_components; WRITE_COMPONENT_COMPOSE; READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let FAST_MAYCHANGE_IDEMPOT_TAC : tactic =
  let mem_tm = `memory` in
  let orth_const_cache : (term, thm * thm) Hashtbl.t = Hashtbl.create 64 in
  let idempot_cache : (term, thm) Hashtbl.t = Hashtbl.create 64 in
  let get_mem_const_swap c =
    try Hashtbl.find orth_const_cache c
    with Not_found ->
      let orth_tm = mk_comb(mk_comb(inst [type_of mem_tm, aty; type_of c, bty]
        `orthogonal_components:(x86state,A)component->(x86state,B)component->bool`, mem_tm), c) in
      let orth_th = EQT_ELIM (ORTHOGONAL_COMPONENTS_CONV orth_tm) in
      let th = MATCH_MP (ISPEC c ASSIGNS_MEM_SUB_SWAP_ORTH) orth_th in
      let pair = (CONJUNCT1 th, CONJUNCT2 th) in
      Hashtbl.add orth_const_cache c pair; pair in
  let dest_mem_sub t =
    match t with
    | Comb(Comb(Const(":>", _), m), e) when m = mem_tm -> Some e
    | _ -> None in
  let dest_bytes_pair e =
    match e with
    | Comb(Const("bytes", _), Comb(Comb(Const(",", _), a), m)) -> Some (a, m)
    | _ -> None in
  let fast_swap_conv tm =
    match tm with
    | Comb(Comb(Const(",,", _), Comb(Const("ASSIGNS", _), x)), Comb(Const("ASSIGNS", _), y)) ->
        if x = y then REFL tm else
        (match dest_mem_sub x, dest_mem_sub y with
         | Some ex, Some ey ->
             (match dest_bytes_pair ex, dest_bytes_pair ey with
              | Some (a, m), Some (b, n) -> SPECL [a; m; b; n] ASSIGNS_MEM_BYTES_SWAP
              | _ -> ASSIGNS_SWAP_CONV tm)
         | Some ex, None when is_const y ->
             (try ISPEC ex (fst (get_mem_const_swap y)) with _ -> ASSIGNS_SWAP_CONV tm)
         | None, Some ey when is_const x ->
             (try ISPEC ey (snd (get_mem_const_swap x)) with _ -> ASSIGNS_SWAP_CONV tm)
         | _ -> ASSIGNS_SWAP_CONV tm)
    | _ -> failwith "fast_swap_conv" in
  let fast_idempot_conv tm =
    match tm with
    | Comb(Comb(Const(",,", _), Comb(Const("ASSIGNS", _), x)), Comb(Const("ASSIGNS", _), y)) when x = y ->
        (match dest_mem_sub x with
         | Some ex ->
             (match dest_bytes_pair ex with
              | Some (a, m) -> SPECL [a; m] ASSIGNS_MEM_BYTES_IDEMPOT
              | None -> ASSIGNS_IDEMPOT_CONV tm)
         | None -> ASSIGNS_IDEMPOT_CONV tm)
    | _ -> ASSIGNS_IDEMPOT_CONV tm in
  let rec move_back tm =
    try
      let th0 = GEN_REWRITE_CONV I [GSYM SEQ_ASSOC] tm in
      let ltm, rtm = dest_comb (rand (concl th0)) in
      let (p, th1) = move_back rtm in
      let th2 = TRANS th0 (AP_TERM ltm th1) in
      if p <> 0 then (p, th2) else
      let th3 = GEN_REWRITE_RULE RAND_CONV [SEQ_ASSOC] th2 in
      (try 1, CONV_RULE (RAND_CONV (LAND_CONV fast_idempot_conv)) th3
       with Failure _ ->
         try
           let th4 = CONV_RULE (RAND_CONV (LAND_CONV fast_swap_conv)) th3 in
           0, GEN_REWRITE_RULE RAND_CONV [GSYM SEQ_ASSOC] th4
         with Failure _ -> -1, th2)
    with Failure _ ->
      try 1, fast_idempot_conv tm
      with Failure _ ->
        try 0, fast_swap_conv tm
        with Failure _ -> -1, REFL tm in
  let rec seq_absorb tm =
    match tm with
    | Comb(Comb(Const(",,", _), _), Comb(Comb(Const(",,", _), _), _)) ->
        let th0 = GEN_REWRITE_CONV I [SEQ_ASSOC] tm in
        let lop, rtm = dest_comb (rand (concl th0)) in
        let op, ltm = dest_comb lop in
        let n, th1 = move_back ltm in
        if n <> 1 then failwith "fast_seq_absorb" else
        let th2 = TRANS th0 (AP_THM (AP_TERM op th1) rtm) in
        TRANS th2 (seq_absorb (rand (concl th2)))
    | _ ->
        let n, th = move_back tm in
        if n <> 1 then failwith "fast_seq_absorb" else th in
  let bytes_norm_conv =
    GEN_REWRITE_CONV TOP_DEPTH_CONV
      [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
       ASSIGNS_BYTES128; ASSIGNS_BYTES256] in
  let the_truth = `true` in
  fun (asl, w as gl) ->
    match w with
    | Comb(Comb(Const("=", _) as etm, Comb(Comb(Const(",,", _) as ctm, ltm), rtm)), stm)
        when ltm = stm && rtm = stm ->
        if is_gabs ltm && snd (strip_gabs ltm) = the_truth then
          MATCH_ACCEPT_TAC SEQ_TRIVIAL gl
        else
          let res_th =
            try Hashtbl.find idempot_cache stm
            with Not_found ->
              let th1 = (MAYCHANGE_CANON_CONV THENC bytes_norm_conv) stm in
              let th2 = MK_BINOP ctm (th1, th1) in
              let th3 = MK_BINOP etm (th2, th1) in
              let th4 =
                if is_const (rand (concl th1)) then ISPEC (rand (concl th1)) (CONJUNCT1 SEQ_ID)
                else seq_absorb (lhand (rand (concl th3))) in
              let final_th = EQ_MP (SYM th3) th4 in
              Hashtbl.add idempot_cache stm final_th; final_th in
          ACCEPT_TAC res_th gl
    | _ -> failwith "FAST_MAYCHANGE_IDEMPOT_TAC";;

let SAFE_SUBSUMED_MAYCHANGE_TAC : tactic =
  let lemma_step = prove
   (`(D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
     ==> (D ,, D = D ==> (C1 ,, C2) subsumed D)`,
    MESON_TAC[SUBSUMED_FOR_SEQ])
  and lemma_start = prove
   (`D ,, D = D /\
     (D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
    ==> (C1 ,, C2) subsumed D`,
    MESON_TAC[SUBSUMED_FOR_SEQ]) in
  let is_seq_tm t =
    is_comb t && is_comb (rator t) &&
    let op = rator (rator t) in
    is_const op && fst (dest_const op) = ",," in
  let rec tac (asl, w as gl) =
    let lhs_t = lhand w and rhs_t = rand w in
    if is_seq_tm lhs_t then failwith "SAFE_SUBSUMED_MAYCHANGE_TAC: unsplit lhs" else
    if is_seq_tm rhs_t then
      let d1 = lhand rhs_t and d2 = rand rhs_t in
      let left_first =
        can (find_term ((=) lhs_t)) d1 ||
        not (can (find_term ((=) lhs_t)) d2) in
      if left_first then
        ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
            [tac; SUBSUMED_ID_MAYCHANGE_TAC]) ORELSE
         (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
            [SUBSUMED_ID_MAYCHANGE_TAC; tac])) gl
      else
        ((MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
            [SUBSUMED_ID_MAYCHANGE_TAC; tac]) ORELSE
         (MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
            [tac; SUBSUMED_ID_MAYCHANGE_TAC])) gl
    else
      SAFE_SUBSUMED_ASSIGNS_TAC gl in
  REWRITE_TAC[SOME_FLAGS] THEN
  (MATCH_ACCEPT_TAC SUBSUMED_TRIVIAL ORELSE (
  TRY (W (fun (_, w) ->
    if can (find_term (fun t -> is_const t && fst (dest_const t) = "COND")) w
    then COND_CASES_TAC else failwith "no COND")) THEN
  CONV_TAC (BINOP_CONV MAYCHANGE_CANON_CONV) THEN
  TRY (MATCH_MP_TAC lemma_start THEN CONJ_TAC THENL
        [(FAST_MAYCHANGE_IDEMPOT_TAC ORELSE MAYCHANGE_IDEMPOT_TAC) THEN NO_TAC; CONJ_TAC] THEN
       REPEAT (MATCH_MP_TAC lemma_step THEN CONJ_TAC) THEN
       DISCH_THEN (K ALL_TAC)) THEN
  ((POP_ASSUM_LIST (K ALL_TAC) THEN tac) ORELSE tac)));;

let SAFE_MONOTONE_MAYCHANGE_TAC : tactic =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;;

let STACK_MAYCHANGE_TAC frame_sz_tm =
  let rews = stack_frame_rews frame_sz_tm in
  NORM_STACK_ASSUMS_TAC THEN
  RULE_ASSUM_TAC (REWRITE_RULE rews) THEN
  (((COND_CASES_TAC THEN (SAFE_MONOTONE_MAYCHANGE_TAC ORELSE MONOTONE_MAYCHANGE_TAC)) ORELSE
    (SAFE_MONOTONE_MAYCHANGE_TAC ORELSE MONOTONE_MAYCHANGE_TAC))
   ORELSE (fun (asl, w) ->
     let interesting = mapfilter (fun (_, th) ->
       let s = string_of_term (concl th) in
       if String.length s < 160 then s else fail()) asl in
     failwith ("STACK_MAYCHANGE_TAC failed on: " ^ string_of_term w ^
               "\n  short assums:\n  " ^ String.concat "\n  " interesting)));;

let LIGHT_MESON_TAC (ths:thm list) : tactic =
  let has_suffix suf s =
    let ls = String.length s and lf = String.length suf in
    ls >= lf && String.sub s (ls - lf) lf = suf in
  let rec tsize t =
    match t with
    | Comb(f, x) -> 1 + tsize f + tsize x
    | Abs(_, b) -> 1 + tsize b
    | _ -> 1 in
  let skip_consts =
    ["="; "/\\"; "\\/"; "==>"; "~"; "<=>"; "!"; "?"; "COND"; "LET"; "LET_END";
     "word"; "val"; "ival"; "NUMERAL"; "BIT0"; "BIT1"; "_0"; "FST"; "SND";
     "+"; "-"; "*"; "<"; "<="; ">"; ">="; "EXP"; "T"; "F"; "SUC"; "word_zx";
     "word_subword"; "word_add"; "word_sub"; "word_and"; "word_or";
     "read"; ":>"; "memory"; "bytes"; "bytes8"; "bytes16"; "bytes32"; "bytes64"] in
  let skip_vars = ["s"; "s0"; "s1"; "s2"; "vm"; "ext"; "qvm"; "stackpointer"] in
  let rec collect_syms drop_vars acc t =
    match t with
    | Var(n, _) ->
        if (drop_vars && mem n skip_vars) || mem n acc then acc else n :: acc
    | Const(n, _) ->
        if mem n skip_consts || mem n acc then acc else n :: acc
    | Comb(f, x) -> collect_syms drop_vars (collect_syms drop_vars acc f) x
    | Abs(v, b) ->
        let vn = fst (dest_var v) in
        filter (fun s -> s <> vn) (collect_syms drop_vars acc b) in
  let shares_sym drop_vars syms t =
    let ts = collect_syms drop_vars [] t in
    exists (fun s -> mem s syms) ts in
  fun (asl, w as gl) ->
    let want_nonov =
      can (find_term (fun t -> is_const t && fst (dest_const t) = "nonoverlapping")) w in
    let is_heavy th =
      let c = concl th in
      tsize c > 100 ||
      can (find_term (fun t ->
        is_const t &&
        let nm = fst (dest_const t) in
        mem nm ["ensures"; "MAYCHANGE"; "ASSIGNS"; "bytes_loaded"] ||
        (not want_nonov && nm = "nonoverlapping") ||
        has_suffix "_halts" nm || has_suffix "_ro_mem" nm ||
        has_suffix "_contract" nm || has_suffix "_nonoverlap" nm)) c in
    let light_ths = map snd (filter (fun (_, th) -> not (is_heavy th)) asl) in
    let g_tight = itlist (fun th acc -> collect_syms true acc (concl th)) ths (collect_syms true [] w) in
    let rel_t = filter (fun th -> shares_sym true g_tight (concl th)) light_ths in
    let g_t2 = itlist (fun th acc -> collect_syms true acc (concl th)) rel_t g_tight in
    let rel_t2 = filter (fun th -> shares_sym true g_t2 (concl th)) light_ths in
    let try_meson lim ts =
      POP_ASSUM_LIST (K ALL_TAC) THEN GEN_MESON_TAC 0 lim 1 (ts @ ths) in
    (try_meson 8 rel_t ORELSE
     try_meson 14 rel_t2 ORELSE
     try_meson 50 light_ths) gl;;

let IVAL_WORD_0_NOT_LT_0 = prove
 (`~(ival (word 0:int64) < &0)`,
  REWRITE_TAC[ival; VAL_WORD_0; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

(* Abbreviate all components of a right-nested tuple variable `tup_name` already in
   assumptions or goal, preserving its exact concrete HOL type (no invented type vars). *)
let ABBREV_TUPLE_TAC (tup_name:string) (names:string list) : tactic =
  fun (asl, w as gl) ->
    let rec find_var t =
      match t with
      | Var(s, _) when s = tup_name -> t
      | Comb(f, x) -> (try find_var f with _ -> find_var x)
      | Abs(_, b) -> find_var b
      | _ -> failwith "find_var" in
    let tup_v =
      try tryfind (fun (_, th) -> find_var (concl th)) asl
      with _ -> find_var w in
    let rec mk_projs tm = function
      | [] -> []
      | [nm] -> [(nm, tm)]
      | nm :: rest ->
          (nm, mk_icomb (`FST`, tm)) :: mk_projs (mk_icomb (`SND`, tm)) rest in
    EVERY (map (fun (nm, proj) -> ABBREV_TAC (mk_eq (mk_var (nm, type_of proj), proj)))
               (mk_projs tup_v names)) gl;;

let WORD_EQ_REDUCE_CONV tm =
  match tm with
  | Comb(Comb(Const("=", _), Comb(Const("word", _), m)), Comb(Const("word", _), n))
    when is_numeral m && is_numeral n -> WORD_REDUCE_CONV tm
  | _ -> failwith "WORD_EQ_REDUCE_CONV";;

(* Simplify a non-quantified *_halts assumption in asl using all other current
   assumptions (branch guards and ABBREV_TAC bindings) and split conjunctions. *)
let SIMP_HALTS_ASSUM_TAC (halts_name:string) : tactic =
  FIRST_X_ASSUM (fun th ->
    if can (find_term (fun t -> is_const t && fst (dest_const t) = halts_name)) (concl th) &&
       not (is_forall (concl th))
    then fun (asl, _ as gl) ->
      let useful_th (_, h) =
        let c = concl h in
        not (is_forall c) &&
        not (can (find_term (fun t -> is_const t && mem (fst (dest_const t))
          ["ensures"; "nonoverlapping"; "bytes_loaded"; "MAYCHANGE"; "ASSIGNS"])) c) &&
        not (can (find_term (fun t -> type_of t = `:x86state`)) c) in
      let small_ths = map snd (filter useful_th asl) in
      let abbrevs = filter (fun h ->
        let c = concl h in
        is_eq c && is_var (rhs c) && not (is_var (lhs c))) small_ths in
      let non_vsubs = filter (fun h ->
        let c = concl h in
        not (is_eq c && is_var (lhs c))) small_ths in
      let th1 = CONV_RULE (DEPTH_CONV BETA_CONV) (REWRITE_RULE (LET_DEF :: LET_END_DEF :: FST :: SND :: abbrevs) th) in
      let th2 = CONV_RULE (DEPTH_CONV BETA_CONV) (REWRITE_RULE (LET_DEF :: LET_END_DEF :: FST :: SND :: abbrevs) th1) in
      let th3 = REWRITE_RULE (FST :: SND :: non_vsubs) th2 in
      let th4 = CONV_RULE (DEPTH_CONV WORD_EQ_REDUCE_CONV)
                  (CONV_RULE (DEPTH_CONV BETA_CONV)
                    (REWRITE_RULE (LET_DEF :: LET_END_DEF :: FST :: SND :: small_ths) th3)) in
      let th5 = REWRITE_RULE (FST :: SND :: small_ths) th4 in
      MAP_EVERY ASSUME_TAC (CONJUNCTS th5) gl
    else fail());;

let ABBREV_FST_TAC (tup_name:string) (field_name:string) : tactic =
  fun (asl, w as gl) ->
    let rec find_var t =
      match t with
      | Var(s, _) when s = tup_name -> t
      | Comb(f, x) -> (try find_var f with _ -> find_var x)
      | Abs(_, b) -> find_var b
      | _ -> failwith "find_var" in
    let tup_v =
      try tryfind (fun (_, th) -> find_var (concl th)) asl
      with _ -> find_var w in
    let proj = mk_icomb (`FST`, tup_v) in
    ABBREV_TAC (mk_eq (mk_var (field_name, type_of proj), proj)) gl;;

(* Expand an `ABBREV_TAC` variable `v` in both assumptions and goal and remove
   its `rhs = v` equation so subsequent `ASM_REWRITE_TAC` cannot fold it back.
   Prefer non-variable LHS equations (e.g. `SND pr = st_p`) over var-var aliases
   (e.g. `st1 = st_p`). *)
let UNABBREV_TAC (v:string) : tactic =
  let matches_v non_var th =
    is_eq (concl th) && is_var (rhs (concl th)) && fst (dest_var (rhs (concl th))) = v &&
    (not non_var || not (is_var (lhs (concl th)))) &&
    not (can (find_term (fun t -> is_const t && fst (dest_const t) = "read")) (lhs (concl th))) in
  fun gl ->
    try
      (FIRST_X_ASSUM (fun th -> if matches_v true th then SUBST_ALL_TAC (SYM th) else fail()) ORELSE
       FIRST_X_ASSUM (fun th -> if matches_v false th then SUBST_ALL_TAC (SYM th) else fail())) gl
    with Failure _ -> failwith ("UNABBREV_TAC failed for: " ^ v);;

(* Hoist all state-independent conjuncts from an `ensures x86 (\s. ...) Q R`
   precondition into an explicit implication subgoal `(A ==> ensures ...) /\ (!s. P s ==> A)`. *)
let ENSURES_HOIST_PURE_THM = prove
 (`!P Q R A. (A ==> ensures x86 P Q R) /\ (!s. P s ==> A) ==> ensures x86 P Q R`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let HOIST_PURE_PRE_MATCH_TAC : tactic =
  fun (asl,w) ->
    let _, args = strip_comb w in
    let pre = el 1 args and post = el 2 args and frame = el 3 args in
    let sv, body = dest_abs pre in
    let pures = filter (fun t -> not (vfree_in sv t)) (conjuncts body) in
    let a = if pures = [] then `T` else list_mk_conj pures in
    MATCH_MP_TAC (SPECL [pre; post; frame; a] ENSURES_HOIST_PURE_THM) (asl,w);;

let TRAMP_ACCEPT_TAC (tag:string) (th:thm) : tactic =
  fun (_, w as gl) ->
    try ACCEPT_TAC th gl
    with Failure _ ->
      failwith (tag ^ " ACCEPT_TAC mismatch:\n  THM:  " ^ string_of_term (concl th) ^
                "\n  GOAL: " ^ string_of_term w);;

(* Reduce s2n-bignum's `setcc %al; movzbl %al, %eax` byte-join + mod-256 pattern. *)
let SETCC_JOIN_ZBL_64 = prove
 (`!(hi:(56)word) (b:bool).
     (word_zx (word_zx (word (val (word_join hi (if b then (word 1:byte) else (word 0:byte)):int64) MOD 256):byte):int32):int64) =
     if b then word 1 else word 0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
    `!(lo:byte). val (word_join (hi:(56)word) lo:int64) MOD 256 = val lo`
    (fun th -> REWRITE_TAC[th; WORD_VAL]) THENL
  [GEN_TAC THEN REWRITE_TAC[VAL_WORD_JOIN; DIMINDEX_8; DIMINDEX_64] THEN
   MP_TAC (ISPEC `hi:(56)word` VAL_BOUND) THEN
   MP_TAC (ISPEC `lo:byte` VAL_BOUND) THEN
   REWRITE_TAC[DIMINDEX_8; DIMINDEX_CONV `dimindex(:56)`; ARITH_RULE `2 EXP 8 = 256`] THEN
   REPEAT DISCH_TAC THEN
   SUBGOAL_THEN `(256 * val (hi:(56)word) + val (lo:byte)) MOD 2 EXP 64 = 256 * val hi + val lo` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC];
   COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC WORD_BLAST]);;

(* Instantiate any invented polymorphic type variables in a tactic term `tm`
   against matching free variables in the current goal `(asl, w)`. *)
let inst_goal_tyvars (asl, w) tm =
  let gvars = itlist (union o frees o concl o snd) asl (frees w) in
  let gtvs = itlist (union o tyvars o type_of) gvars [] in
  let tyinst =
    itlist (fun v acc ->
      let nm, ty = dest_var v in
      if subtract (tyvars ty) gtvs = [] then acc
      else
        try
          tryfind (fun u ->
            if fst (dest_var u) = nm then type_match ty (type_of u) acc else fail()) gvars
        with Failure _ -> acc)
      (frees tm) [] in
  if tyinst = [] then tm else inst tyinst tm;;

let ENSURES_SEQUENCE_TAC =
  let raw_seq = ENSURES_SEQUENCE_TAC in
  fun n q (asl, w as gl) ->
    let q' = inst_goal_tyvars gl q in
    try raw_seq n q' gl
    with Failure msg ->
      failwith ("ENSURES_SEQUENCE_TAC (" ^ msg ^ ") at pc=" ^ string_of_term n ^
                "\n  GOAL: " ^ string_of_term w);;

let SUBGOAL_THEN =
  let raw_subgoal = SUBGOAL_THEN in
  fun tm ttac gl -> raw_subgoal (inst_goal_tyvars gl tm) ttac gl;;

let ASM_CASES_TAC =
  let raw_asm_cases = ASM_CASES_TAC in
  fun tm gl -> raw_asm_cases (inst_goal_tyvars gl tm) gl;;

let UNDISCH_TAC =
  let raw_undisch = UNDISCH_TAC in
  fun tm gl -> raw_undisch (inst_goal_tyvars gl tm) gl;;

let READ_BYTES_EQ_PREFIX = prove
 (`!(a:int64) (n:num) (m:num) s0 s1.
     m <= n /\ read (memory :> bytes (a, n)) s1 = read (memory :> bytes (a, n)) s0
     ==> read (memory :> bytes (a, m)) s1 = read (memory :> bytes (a, m)) s0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ] THEN
  FIRST_X_ASSUM (MP_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE; READ_BYTES_EQ]) THEN
  DISCH_THEN (fun h -> X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC h THEN ASM_ARITH_TAC));;

let READ_BYTES_EQ_SUBRANGE = prove
 (`!(k:num) (a:int64) (b:int64) (n:num) (m:num) s0 s1.
     read (memory :> bytes (a, n)) s1 = read (memory :> bytes (a, n)) s0 /\
     word_add a (word k) = b /\ m + k <= n
     ==> read (memory :> bytes (b, m)) s1 = read (memory :> bytes (b, m)) s0`,
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2
    (ASSUME_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE; READ_BYTES_EQ])
    (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ENSURES_EXISTS_LEFT = prove
 (`!step (P:A->B->bool) Q R.
     (!x. ensures step (\s. P x s) Q R) ==> ensures step (\s. ?x. P x s) Q R`,
  REWRITE_TAC[ensures] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let ENSURES_EXISTS_LEFT_TAC : tactic =
  fun (_, w as gl) ->
    let r = rand w and w1 = rator w in
    let q = rand w1 and w2 = rator w1 in
    let pre = rand w2 and step = rand (rator w2) in
    let s_v, ex_b = dest_abs pre in
    let x_v, body = dest_exists ex_b in
    let p_abs = mk_abs (x_v, mk_abs (s_v, body)) in
    let beta2 = RATOR_CONV BETA_CONV THENC BETA_CONV in
    let th =
      CONV_RULE
        (LAND_CONV (BINDER_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV (ABS_CONV beta2))))) THENC
         RAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV (ABS_CONV (BINDER_CONV beta2))))))
        (ISPECL [step; p_abs; q; r] ENSURES_EXISTS_LEFT) in
    MATCH_MP_TAC th gl;;

let ENSURES_POSTCONDITION_WEAKEN = prove
 (`!step P Q Q' R.
     (!s. Q s ==> Q' s) /\ ensures step P Q R ==> ensures step P Q' R`,
  MESON_TAC[ENSURES_SUBLEMMA_CALL; SUBSUMED_REFL]);;

let ENSURES_POST_WEAKEN = prove
 (`!step P Q Q' R.
     ensures step P Q R ==> (!s. Q s ==> Q' s) ==> ensures step P Q' R`,
  MESON_TAC[ENSURES_POSTCONDITION_WEAKEN]);;

let LE_MULT_LCANCEL_IMP = prove
 (`!a b c. b <= c ==> a * b <= a * c`,
  MESON_TAC[LE_MULT_LCANCEL]);;

let NONOVERLAPPING_EMPTY = prove
 (`(!a:N word b:N word n. nonoverlapping (a, n) (b, 0)) /\
   (!a:N word b:N word n. nonoverlapping (a, 0) (b, n))`,
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo; LT]);;

let WORD_SUBWORD_ZX8 = prove
 (`(!x:byte. (word_subword (word_zx x:int64) (0, 8):byte) = x) /\
   (!x:byte. (word_subword (word_zx x:int32) (0, 8):byte) = x)`,
  CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let WORD_ZX_8_64_8 = prove
 (`(!x:byte. (word_zx (word_zx x:int64):byte) = x) /\
   (!x:byte. (word_zx (word_zx x:int32):byte) = x)`,
  CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let WORD_ZX_WORD_32_64 = prove
 (`!n. (word_zx (word n:int32):int64) = word (n MOD 2 EXP 32)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `MIN 32 64 = 32`]);;

let VAL_WORD_2 = prove
 (`val (word 2:int64) = 2 /\ val (word 2:int32) = 2`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let SIGNED_CMP64_FLAGS =
  let base = prove
   (`!(a:int64) (b:int64).
      ((~(ival a - ival b = ival (word_sub a b)) <=> bit 63 (word_sub a b)) <=> ival b <= ival a) /\
      ((bit 63 (word_sub a b) <=> ~(ival a - ival b = ival (word_sub a b))) <=> ival b <= ival a) /\
      ((~(bit 63 (word_sub a b) <=> ~(ival a - ival b = ival (word_sub a b)))) <=> ival a < ival b) /\
      ((~(val (word_sub a b) = 0) /\ (bit 63 (word_sub a b) <=> ~(ival a - ival b = ival (word_sub a b)))) <=> ival b < ival a) /\
      ((val (word_sub a b) = 0 \/ ~(bit 63 (word_sub a b) <=> ~(ival a - ival b = ival (word_sub a b)))) <=> ival a <= ival b)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[REWRITE_RULE[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] (INST_TYPE [`:64`,`:N`] MSB_IVAL);
                VAL_WORD_SUB_EQ_0; GSYM IVAL_EQ; ival; VAL_WORD_SUB_CASES; DIMINDEX_64] THEN
    MP_TAC (ISPEC `a:int64` VAL_BOUND) THEN MP_TAC (ISPEC `b:int64` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
    REPEAT DISCH_TAC THEN
    MP_TAC (SPEC `val (a:int64)` INT_POS) THEN MP_TAC (SPEC `val (b:int64)` INT_POS) THEN
    REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `val (b:int64) <= val (a:int64)` THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_EQ] THENL [
      ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_EQ]) THEN
      REPEAT COND_CASES_TAC THEN POP_ASSUM_LIST (MAP_EVERY MP_TAC) THEN INT_ARITH_TAC;
      SUBGOAL_THEN `val (b:int64) <= 18446744073709551616` ASSUME_TAC THENL
      [ASM_ARITH_TAC;
       ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD] THEN
       RULE_ASSUM_TAC (REWRITE_RULE[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD]) THEN
       REPEAT COND_CASES_TAC THEN POP_ASSUM_LIST (MAP_EVERY MP_TAC) THEN INT_ARITH_TAC]
    ]) in
  let b63 = REWRITE_RULE[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`] (INST_TYPE [`:64`,`:N`] MSB_IVAL) in
  prove
   (`!(a:int64) (b:int64).
      ((~(ival a - ival b = ival (word_sub a b)) <=> bit 63 (word_sub a b)) <=> ival b <= ival a) /\
      ((bit 63 (word_sub a b) <=> ~(ival a - ival b = ival (word_sub a b))) <=> ival b <= ival a) /\
      ((~(bit 63 (word_sub a b) <=> ~(ival a - ival b = ival (word_sub a b)))) <=> ival a < ival b) /\
      ((~(~(ival a - ival b = ival (word_sub a b)) <=> bit 63 (word_sub a b))) <=> ival a < ival b) /\
      ((~(val (word_sub a b) = 0) /\ (bit 63 (word_sub a b) <=> ~(ival a - ival b = ival (word_sub a b)))) <=> ival b < ival a) /\
      ((val (word_sub a b) = 0 \/ ~(bit 63 (word_sub a b) <=> ~(ival a - ival b = ival (word_sub a b)))) <=> ival a <= ival b) /\
      ((~(ival a - ival b = ival (word_sub a b)) <=> ival (word_sub a b) < &0) <=> ival b <= ival a) /\
      ((ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b))) <=> ival b <= ival a) /\
      ((~(ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b)))) <=> ival a < ival b) /\
      ((~(~(ival a - ival b = ival (word_sub a b)) <=> ival (word_sub a b) < &0)) <=> ival a < ival b) /\
      ((~(val (word_sub a b) = 0) /\ (ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b)))) <=> ival b < ival a) /\
      ((~(val (word_sub a b) = 0) /\ (~(ival a - ival b = ival (word_sub a b)) <=> ival (word_sub a b) < &0)) <=> ival b < ival a) /\
      ((val (word_sub a b) = 0 \/ ~(ival (word_sub a b) < &0 <=> ~(ival a - ival b = ival (word_sub a b)))) <=> ival a <= ival b) /\
      ((val (word_sub a b) = 0 \/ ~(~(ival a - ival b = ival (word_sub a b)) <=> ival (word_sub a b) < &0)) <=> ival a <= ival b) /\
      ((a = b \/ ival a < ival b) <=> ival a <= ival b) /\
      ((ival a < ival b \/ a = b) <=> ival a <= ival b) /\
      ((~(a = b) /\ ival b <= ival a) <=> ival b < ival a) /\
      ((ival b <= ival a /\ ~(a = b)) <=> ival b < ival a)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM b63; base; VAL_WORD_SUB_EQ_0; VAL_EQ; GSYM IVAL_EQ] THEN
    INT_ARITH_TAC);;

let () =
  let ival_neg1 = prove
   (`ival (word 0xffffffffffffffff:int64) = --(&1)`,
    REWRITE_TAC[ival; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV) in
  let ival_0 = prove
   (`ival (word 0:int64) = &0`,
    REWRITE_TAC[ival; VAL_WORD_0; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV) in
  let ival_1 = prove
   (`ival (word 1:int64) = &1`,
    REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV) in
  let scmp_neg1 = GEN `a:int64` (REWRITE_RULE[ival_neg1]
    (SPECL [`a:int64`; `word 0xffffffffffffffff:int64`] SIGNED_CMP64_FLAGS)) in
  let scmp_0 = GEN `a:int64` (REWRITE_RULE[ival_0]
    (SPECL [`a:int64`; `word 0:int64`] SIGNED_CMP64_FLAGS)) in
  resolve_rip_pre_rws := [SIGNED_CMP64_FLAGS; scmp_neg1; scmp_0];
  resolve_rip_post_rws := [ival_neg1; ival_0; ival_1];;

(* Fast NONOVERLAPPING_TAC: discharge zero-length intervals via NONOVERLAPPING_EMPTY
   in O(1), and drop irrelevant state/bytes_loaded/ensures assumptions before
   invoking s2n-bignum's NONOVERLAPPING_TAC. *)
let NONOVERLAPPING_TAC =
  let raw_nov = NONOVERLAPPING_TAC in
  let nov_empty_r = CONJUNCT1 NONOVERLAPPING_EMPTY in
  let nov_empty_l = CONJUNCT2 NONOVERLAPPING_EMPTY in
  let is_nov_tm tm =
    is_comb tm && is_comb (rator tm) &&
    let op = rator (rator tm) in
    is_const op && fst (dest_const op) = "nonoverlapping" in
  let rec has_state ty =
    if ty = `:x86state` then true
    else if is_type ty then exists has_state (snd (dest_type ty))
    else false in
  let is_nonstate_assum th =
    let c = concl th in
    not (can (find_term (fun t -> (is_var t || is_const t) && has_state (type_of t))) c) &&
    not (can (find_term (fun t -> is_const t &&
      mem (fst (dest_const t)) ["ensures"; "eventually"; "bytes_loaded"; "MAYCHANGE"; "ASSIGNS"])) c) in
  let is_relevant_assum w th =
    let c = concl th in
    if is_forall c || is_imp c then false
    else if not (is_nonstate_assum th) then false
    else if is_nov_tm c then
      let bvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`) (frees w) in
      exists (fun v -> vfree_in v c) bvs
    else true in
  fun (asl, w as gl) ->
    if not (is_nov_tm w || (is_conj w && forall is_nov_tm (conjuncts w))) then
      failwith "NONOVERLAPPING_TAC: goal is not nonoverlapping"
    else
    (MATCH_ACCEPT_TAC nov_empty_r
     ORELSE MATCH_ACCEPT_TAC nov_empty_l
     ORELSE (POP_ASSUM_LIST (fun ths -> MAP_EVERY ASSUME_TAC (List.rev (filter (is_relevant_assum w) ths))) THEN
             raw_nov THEN NO_TAC)
     ORELSE (POP_ASSUM_LIST (fun ths -> MAP_EVERY ASSUME_TAC (List.rev (filter is_nonstate_assum ths))) THEN
             raw_nov THEN NO_TAC)) gl;;
