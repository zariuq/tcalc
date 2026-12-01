(* Release gate for the declarative queries/aggregates/maximality companion
   object build/tcalc_x86_queries.o (2,395 bytes, 0 relocations, 10 contiguous
   slices). Each exported theorem must be kernel-constructed with 0 hypotheses,
   and the asserted byte slices must partition 100% of .text with 0 gaps. *)
let () =
  let exports =
    [ "q_trampoline", TCALC_X86_Q_TRAMPOLINE_CORRECT;
      "q_trampoline_dispatch", Q_TRAMPOLINE_DISPATCH;
      "q_fuel_tick", TCALC_X86_Q_FUEL_TICK_CORRECT;
      "q_fuel_tick_nochange", TCALC_X86_Q_FUEL_TICK_NOCHANGE;
      "q_bsearch_sound_complete", Q_BSEARCH_SOUND_COMPLETE;
      "q_bsearch_u64", TCALC_X86_Q_BSEARCH_U64_CORRECT;
      "q_score", TCALC_X86_Q_SCORE_CORRECT;
      "q_pat_match", TCALC_X86_Q_PAT_MATCH_CORRECT;
      "q_classify", TCALC_X86_Q_CLASSIFY_CORRECT;
      "query_eval", TCALC_X86_QUERY_EVAL_CORRECT;
      "query_eval_possible_refutes_beats_undet", QUERY_EVAL_POSSIBLE_REFUTES_BEATS_UNDET;
      "agg_eval", TCALC_X86_AGG_EVAL_CORRECT;
      "agg_sum_overflow_no_silent_wrap", AGG_SUM_OVERFLOW_NO_SILENT_WRAP;
      "best_eval", TCALC_X86_BEST_EVAL_CORRECT;
      "best_eval_definite_loss_beats_undet", BEST_EVAL_DEFINITE_LOSS_BEATS_UNDET;
      "decide_query_guard_dispatch", TCALC_X86_DECIDE_QUERY_GUARD_DISPATCH ] in
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith (name ^ ": undischarged hypotheses")) exports;
  assert_tcalc_slice_cover tcalc_x86_core_object;
  Printf.printf "[HOL-LIGHT QUERIES CONTRACTS] %d closed exported theorems\n%!" (List.length exports);;
