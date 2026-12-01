needs "native/leaves/hyps_find/hyps_find_program.ml";;
needs "tisa/hol/tisa_x86_evidence.ml";;
needs "native/leaves/common/leaf_join_lib.ml";;
needs "native/leaves/hyps_find/hyps_find.hol";;

let HYPS_FIND_LEAF_SPEC =
  leaf_check_program "hyps_find" HYPS_FIND_TERM;
  leaf_spec "hyps_find" 8 HYPS_FIND_TERM HYPS_FIND_DECLS;;
