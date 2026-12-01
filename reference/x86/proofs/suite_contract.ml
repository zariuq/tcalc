(* Release gate. Each exported contract must have been constructed by the
   kernel. The frozen byte slices must cover this exact input object. *)
let () =
  let exports =
    [ "deref", TCALC_X86_DEREF_CORRECT;
      "undo", TCALC_X86_UNDO_CORRECT;
      "pairs_add", TCALC_X86_PAIRS_ADD_CORRECT;
      "deref_compress", TCALC_X86_DEREF_COMPRESS_CORRECT;
      "acyclic", TCALC_X86_ACYCLIC_CORRECT;
      "same", TCALC_X86_SAME_CORRECT;
      "unify", TCALC_X86_UNIFY_CORRECT;
      "separated", TCALC_X86_SEPARATED_CORRECT;
      "possible", TCALC_X86_POSSIBLE_CORRECT;
      "eval_arith", TCALC_X86_EVAL_ARITH_CORRECT;
      "guard_count", TCALC_X86_GUARD_COUNT_CORRECT;
      "decide_guards", TCALC_X86_DECIDE_GUARDS_CORRECT;
      "u64map_find", TCALC_X86_U64MAP_FIND_CORRECT;
      "open_check", TCALC_X86_OPEN_CHECK_CORRECT;
      "resolve_fast", TCALC_X86_RESOLVE_FAST_CORRECT;
      "head_bucket", TCALC_X86_HEAD_BUCKET_CORRECT;
      "decide_step", TCALC_X86_DECIDE_STEP_CORRECT;
      "decide_step_host_handoff", TCALC_X86_DECIDE_STEP_HOST_HANDOFF_SOUND ] in
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith (name ^ ": undischarged hypotheses")) exports;
  assert_tcalc_slice_cover tcalc_x86_core_object;
  Printf.printf "[HOL-LIGHT CONTRACTS] %d closed exported theorems\n%!" (List.length exports);;
