(* Release gate for the rational-tree and ground EUF congruence-closure x86-64
   companion object build/tcalc_x86_eq.o (5,475 bytes, 0 relocations, 21 contiguous slices).
   Each exported theorem must be kernel-constructed with 0 hypotheses, and
   the asserted byte slices must partition 100% of .text with 0 gaps. *)
let () =
  let exports =
    [ "eq_fuel_tick", TCALC_X86_EQ_FUEL_TICK_CORRECT;
      "eq_deref", TCALC_X86_EQ_DEREF_CORRECT;
      "eq_undo", TCALC_X86_EQ_UNDO_CORRECT;
      "eq_uf_find", TCALC_X86_EQ_UF_FIND_CORRECT;
      "eq_uf_find_idempotent", EQ_UF_FIND_IDEMPOTENT;
      "eq_uf_union", TCALC_X86_EQ_UF_UNION_CORRECT;
      "eq_pairs_begin", TCALC_X86_EQ_PAIRS_BEGIN_CORRECT;
      "eq_pairs_add", TCALC_X86_EQ_PAIRS_ADD_CORRECT;
      "eq_bind_first", TCALC_X86_EQ_BIND_FIRST_CORRECT;
      "eq_bind_node", TCALC_X86_EQ_BIND_NODE_CORRECT;
      "eq_eval_arith", TCALC_X86_EQ_EVAL_ARITH_CORRECT;
      "eq_bsearch_u64", TCALC_X86_EQ_BSEARCH_U64_CORRECT;
      "eq_acyclic", TCALC_X86_EQ_ACYCLIC_CORRECT;
      "eq_cc_equiv", TCALC_X86_EQ_CC_EQUIV_CORRECT;
      "eq_cc_equiv_refl", EQ_CC_EQUIV_REFL;
      "eq_cc_equiv_sym", EQ_CC_EQUIV_SYM;
      "eq_cc_equiv_trans", EQ_CC_EQUIV_TRANS;
      "eq_cc_close", TCALC_X86_EQ_CC_CLOSE_CORRECT;
      "eq_cc_close_fixpoint_congruent", EQ_CC_CLOSE_FIXPOINT_CONGRUENT;
      "eq_same_rational", TCALC_X86_EQ_SAME_RATIONAL_CORRECT;
      "eq_unify_rational", TCALC_X86_EQ_UNIFY_RATIONAL_CORRECT;
      "eq_unify_rational_sound_rollback", EQ_UNIFY_RATIONAL_SOUND_ROLLBACK;
      "eq_separated_rational", TCALC_X86_EQ_SEPARATED_RATIONAL_CORRECT;
      "eq_possible_rational", TCALC_X86_EQ_POSSIBLE_RATIONAL_CORRECT;
      "eq_possible_rational_restores_bindings", EQ_POSSIBLE_RATIONAL_RESTORES_BINDINGS;
      "eq_guard_scan", TCALC_X86_EQ_GUARD_SCAN_CORRECT;
      "eq_guard_scan_possible_refutes_beats_undet", EQ_GUARD_SCAN_POSSIBLE_REFUTES_BEATS_UNDET;
      "eq_guard_scan_meets_contract", TCALC_X86_EQ_GUARD_SCAN_MEETS_CONTRACT;
      "eq_decide_guards", TCALC_X86_EQ_DECIDE_GUARDS_CORRECT;
      "eq_decide_guards_refusal_beats_undet", EQ_DECIDE_GUARDS_REFUSAL_BEATS_UNDET;
      "eq_decide_guards_meets_contract", TCALC_X86_EQ_DECIDE_GUARDS_MEETS_CONTRACT;
      "eq_decide_step", TCALC_X86_EQ_DECIDE_STEP_CORRECT;
      "eq_decide_step_sound_rollback", TCALC_X86_EQ_DECIDE_STEP_SOUND_ROLLBACK ] in
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith (name ^ ": undischarged hypotheses")) exports;
  assert_tcalc_slice_cover tcalc_x86_core_object;
  Printf.printf "[HOL-LIGHT EQ CONTRACTS] %d closed exported theorems\n%!" (List.length exports);;
