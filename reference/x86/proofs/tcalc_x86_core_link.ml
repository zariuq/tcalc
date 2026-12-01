(* ========================================================================= *)
(* Whole-object ELF linking lemma for build/tcalc_x86_core.o (4,793 bytes).  *)
(* Proves that loading the complete zero-relocation .text section implies    *)
(* every verified function slice is loaded at its exact symbol offset.       *)
(* ========================================================================= *)

let tcalc_x86_core_text_bytes = read_tcalc_text tcalc_x86_core_object;;
let tcalc_x86_core_mc =
  define_word_list "tcalc_x86_core_mc" (term_of_bytes tcalc_x86_core_text_bytes);;

let TCALC_X86_CORE_MC_LENGTH =
  let n = Bytes.length tcalc_x86_core_text_bytes in
  prove
   (mk_eq (`LENGTH tcalc_x86_core_mc`, mk_small_numeral n),
    REWRITE_TAC[tcalc_x86_core_mc; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

(* Preserve `bytes_loaded sN (word pc) tcalc_x86_core_mc` across any sequence
   of memory writes proven nonoverlapping with `(word pc, 4793)`. *)
let PRESERVE_CORE_BYTES_TAC : tactic =
  fun (asl, w as gl) ->
    if not (can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) w)
    then failwith "PRESERVE_CORE_BYTES_TAC"
    else
      (REWRITE_TAC[bytes_loaded; TCALC_X86_CORE_MC_LENGTH] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN
       FIRST_ASSUM (MP_TAC o check (fun th ->
         can (find_term (fun t -> is_const t && fst (dest_const t) = "bytes_loaded")) (concl th) &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "tcalc_x86_core_mc")) (concl th))) THEN
       SIMP_TAC[bytes_loaded; TCALC_X86_CORE_MC_LENGTH]) gl;;

(* Given a slice theorem `slice_mc = [...]` at byte offset `off`, prove in the
   HOL Light kernel:
     |- !s pc. bytes_loaded s (word pc) tcalc_x86_core_mc
               ==> bytes_loaded s (word (pc + off)) slice_mc *)
let prove_core_slice_loaded (off:int) (slice_def:thm) =
  let slice_const = lhs (concl slice_def) in
  let slice_len = List.length (dest_list (rhs (concl slice_def))) in
  let total_len = Bytes.length tcalc_x86_core_text_bytes in
  let pre_tm = term_of_bytes (Bytes.sub tcalc_x86_core_text_bytes 0 off) in
  let post_tm = term_of_bytes (Bytes.sub tcalc_x86_core_text_bytes (off + slice_len)
                                         (total_len - off - slice_len)) in
  let split_eq = prove
   (mk_eq (lhs (concl tcalc_x86_core_mc),
           mk_binop `APPEND:byte list->byte list->byte list` pre_tm
             (mk_binop `APPEND:byte list->byte list->byte list` slice_const post_tm)),
    REWRITE_TAC[tcalc_x86_core_mc; slice_def; APPEND]) in
  let pre_len_th = prove
   (mk_eq (mk_comb (`LENGTH:byte list->num`, pre_tm), mk_small_numeral off),
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV) in
  prove
   (mk_forall (`s:x86state`, mk_forall (`pc:num`,
      mk_imp (`bytes_loaded s (word pc) tcalc_x86_core_mc`,
              mk_comb (mk_comb (`bytes_loaded s`,
                mk_comb (`word:num->int64`,
                  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off))),
                slice_const)))),
    REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [split_eq] THEN
    REWRITE_TAC[bytes_loaded_append; pre_len_th; GSYM WORD_ADD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]);;
