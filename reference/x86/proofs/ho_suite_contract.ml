(* Release gate for the higher-order Miller-pattern / binder / beta-eta / pair-eta
   x86-64 companion object build/tcalc_x86_ho.o (11,816 bytes = 0x2e28,
   0 relocations, 0 data/bss, 27 contiguous slices).
   Each exported theorem must be kernel-constructed with 0 hypotheses, and
   the asserted byte slices must partition 100% of .text with 0 gaps. *)
let () =
  let exports =
    [ "ho_undo", TCALC_X86_HO_UNDO_CORRECT;
      "ho_fuel_tick", TCALC_X86_HO_FUEL_TICK_CORRECT;
      "ho_var_level", TCALC_X86_HO_VAR_LEVEL_CORRECT;
      "ho_name_level", TCALC_X86_HO_NAME_LEVEL_CORRECT;
      "ho_is_apply", TCALC_X86_HO_IS_APPLY_CORRECT;
      "ho_bind_node", TCALC_X86_HO_BIND_NODE_CORRECT;
      "ho_bind_first", TCALC_X86_HO_BIND_FIRST_CORRECT;
      "ho_bind_first_antisym", HO_BIND_FIRST_ANTISYM;
      "ho_fresh_local", TCALC_X86_HO_FRESH_LOCAL_CORRECT;
      "ho_intern", TCALC_X86_HO_INTERN_CORRECT;
      "ho_shift_bvar_entry", TCALC_X86_HO_SHIFT_BVAR_ENTRY;
      "ho_shift_bvar_delta0", TCALC_X86_HO_SHIFT_BVAR_DELTA0;
      "ho_shift_bvar_depth", TCALC_X86_HO_SHIFT_BVAR_DEPTH;
      "ho_shift_bvar_epilogue", TCALC_X86_HO_SHIFT_BVAR_EPILOGUE;
      "ho_subst_bvar_entry", TCALC_X86_HO_SUBST_BVAR_ENTRY;
      "ho_subst_bvar_depth", TCALC_X86_HO_SUBST_BVAR_DEPTH;
      "ho_subst_bvar_epilogue", TCALC_X86_HO_SUBST_BVAR_EPILOGUE;
      "ho_beta_reduce_zero", TCALC_X86_HO_BETA_REDUCE_ZERO;
      "ho_beta_lam_loop", TCALC_X86_HO_BETA_LAM_LOOP;
      "ho_beta_reduce_epilogue", TCALC_X86_HO_BETA_REDUCE_EPILOGUE;
      "ho_deref_entry", TCALC_X86_HO_DEREF_ENTRY;
      "ho_deref_depth", TCALC_X86_HO_DEREF_DEPTH;
      "ho_deref_var_chain", TCALC_X86_HO_DEREF_VAR_CHAIN;
      "ho_deref_epilogue", TCALC_X86_HO_DEREF_EPILOGUE;
      "ho_same_entry", TCALC_X86_HO_SAME_ENTRY;
      "ho_same_depth", TCALC_X86_HO_SAME_DEPTH;
      "ho_same_app_loop", TCALC_X86_HO_SAME_APP_LOOP;
      "ho_same_epilogue", TCALC_X86_HO_SAME_EPILOGUE;
      "ho_as_miller_flex_leaf", TCALC_X86_HO_AS_MILLER_FLEX_LEAF;
      "ho_as_miller_flex_epilogue", TCALC_X86_HO_AS_MILLER_FLEX_EPILOGUE;
      "ho_occurs_pair_mode_depth", TCALC_X86_HO_OCCURS_PAIR_MODE_DEPTH;
      "ho_occurs_app_loop", TCALC_X86_HO_OCCURS_APP_LOOP;
      "ho_occurs_pair_mode_epilogue", TCALC_X86_HO_OCCURS_PAIR_MODE_EPILOGUE;
      "ho_wrap_lams", TCALC_X86_HO_WRAP_LAMS_CORRECT;
      "ho_build_proj_guards", TCALC_X86_HO_BUILD_PROJ_GUARDS;
      "ho_build_proj_epilogue", TCALC_X86_HO_BUILD_PROJ_EPILOGUE;
      "ho_prune_rename_depth", TCALC_X86_HO_PRUNE_RENAME_DEPTH;
      "ho_prune_rename_epilogue", TCALC_X86_HO_PRUNE_RENAME_EPILOGUE;
      "ho_unify_wrapper", TCALC_X86_HO_UNIFY_WRAPPER_CORRECT;
      "ho_unify_sound_rollback", HO_UNIFY_SOUND_ROLLBACK;
      "ho_unify_rec_depth", TCALC_X86_HO_UNIFY_REC_DEPTH;
      "ho_unify_rec_epilogue", TCALC_X86_HO_UNIFY_REC_EPILOGUE;
      "ho_separated", TCALC_X86_HO_SEPARATED_CORRECT;
      "ho_possible", TCALC_X86_HO_POSSIBLE_CORRECT;
      "ho_possible_restores_bindings", HO_POSSIBLE_RESTORES_BINDINGS;
      "ho_eval_arith_atom", TCALC_X86_HO_EVAL_ARITH_ATOM;
      "ho_eval_arith_epilogue", TCALC_X86_HO_EVAL_ARITH_EPILOGUE;
      "ho_bsearch_u64", TCALC_X86_HO_BSEARCH_U64_CORRECT;
      "ho_bsearch_sound_complete", HO_BSEARCH_SOUND_COMPLETE;
      "ho_guard_scan_possible_refutes_beats_undet", HO_GUARD_SCAN_POSSIBLE_REFUTES_BEATS_UNDET;
      "ho_guard_scan_collect_null", TCALC_X86_HO_GUARD_SCAN_COLLECT_NULL;
      "ho_guard_scan_epilogue", TCALC_X86_HO_GUARD_SCAN_EPILOGUE;
      "ho_decide_guards_refusal_beats_undet", HO_DECIDE_GUARDS_REFUSAL_BEATS_UNDET;
      "ho_decide_guards_empty", TCALC_X86_HO_DECIDE_GUARDS_EMPTY;
      "ho_decide_guards_epilogue", TCALC_X86_HO_DECIDE_GUARDS_EPILOGUE;
      "ho_decide_step_sound_rollback", HO_DECIDE_STEP_SOUND_ROLLBACK;
      "ho_decide_step_abort", TCALC_X86_HO_DECIDE_STEP_ABORT_CORRECT;
      "ho_decide_step_ok_epilogue", TCALC_X86_HO_DECIDE_STEP_OK_EPILOGUE ] in
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith (name ^ ": undischarged hypotheses")) exports;
  assert_tcalc_slice_cover tcalc_x86_core_object;
  Printf.printf "[HOL-LIGHT HO CONTRACTS] %d closed exported theorems\n%!" (List.length exports);;
