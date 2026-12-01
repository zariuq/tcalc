(* Release gate for the extended strict-vericore x86-64 companion object
   build/tcalc_x86_ext.o (3,389 bytes, 0 relocations, 9 contiguous slices).
   Each exported theorem must be kernel-constructed with 0 hypotheses, and
   the asserted byte slices must partition 100% of .text with 0 gaps. *)
let () =
  let exports =
    [ "ext_trampoline", TCALC_X86_EXT_TRAMPOLINE_CORRECT;
      "ext_trampoline_dispatch", EXT_TRAMPOLINE_DISPATCH;
      "ext_pairs_add", TCALC_X86_EXT_PAIRS_ADD_CORRECT;
      "find_residual", TCALC_X86_FIND_RESIDUAL_CORRECT;
      "watch_push", TCALC_X86_WATCH_PUSH_CORRECT;
      "activate_apart", TCALC_X86_ACTIVATE_APART_CORRECT;
      "separated_ext", TCALC_X86_SEPARATED_EXT_CORRECT;
      "guard_scan_ext", TCALC_X86_GUARD_SCAN_EXT_CORRECT;
      "guard_scan_ext_meets_contract", TCALC_X86_GUARD_SCAN_EXT_MEETS_CONTRACT;
      "decide_guards_ext", TCALC_X86_DECIDE_GUARDS_EXT_CORRECT;
      "decide_guards_ext_refusal_beats_undet", DECIDE_GUARDS_EXT_REFUSAL_BEATS_UNDET;
      "decide_guards_ext_meets_contract", TCALC_X86_DECIDE_GUARDS_EXT_MEETS_CONTRACT;
      "decide_step_ext", TCALC_X86_DECIDE_STEP_EXT_CORRECT;
      "decide_step_ext_vericore_sound", TCALC_X86_DECIDE_STEP_EXT_VERICORE_SOUND ] in
  List.iter (fun (name, th) ->
    if hyp th <> [] then failwith (name ^ ": undischarged hypotheses")) exports;
  assert_tcalc_slice_cover tcalc_x86_core_object;
  Printf.printf "[HOL-LIGHT EXT CONTRACTS] %d closed exported theorems\n%!" (List.length exports);;
