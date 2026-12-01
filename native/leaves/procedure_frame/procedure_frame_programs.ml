(* Exact p1 terms of the two work-frame prefix constructors. *)
needs "native/leaves/common/leaf_lib.ml";;
needs "native/leaves/procedure_frame/procedure_frame_seed_program.ml";;
needs "native/leaves/procedure_frame/procedure_frame_reset_program.ml";;

let PROCEDURE_FRAME_SEED_DECLS = prove
 (`tisa_decls procedure_frame_seed = [(1,56,8);(2,200,8)]`,
  REWRITE_TAC[PROCEDURE_FRAME_SEED_TERM;tisa_decls]);;
let PROCEDURE_FRAME_RESET_DECLS = prove
 (`tisa_decls procedure_frame_reset = [(0,0,8);(2,200,8)]`,
  REWRITE_TAC[PROCEDURE_FRAME_RESET_TERM;tisa_decls]);;
let PROCEDURE_FRAME_SEED_WF = prove
 (`tisa_leaf_wf procedure_frame_seed`,
  LEAF_WF_TAC PROCEDURE_FRAME_SEED_DECLS PROCEDURE_FRAME_SEED_TERM);;
let PROCEDURE_FRAME_RESET_WF = prove
 (`tisa_leaf_wf procedure_frame_reset`,
  LEAF_WF_TAC PROCEDURE_FRAME_RESET_DECLS PROCEDURE_FRAME_RESET_TERM);;

let procedure_frame_program_theorems =
 ["PROCEDURE_FRAME_SEED_DECLS",PROCEDURE_FRAME_SEED_DECLS;
  "PROCEDURE_FRAME_RESET_DECLS",PROCEDURE_FRAME_RESET_DECLS;
  "PROCEDURE_FRAME_SEED_WF",PROCEDURE_FRAME_SEED_WF;
  "PROCEDURE_FRAME_RESET_WF",PROCEDURE_FRAME_RESET_WF];;
