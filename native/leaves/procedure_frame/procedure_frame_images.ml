(* Native execution of the exact prefix images under the common component ABI. *)
needs "native/leaves/procedure_frame/procedure_frame.ml";;
needs "tisa/hol/tisa_x86_evidence.ml";;
needs "native/leaves/procedure_frame/procedure_frame_seed.hol";;
needs "native/leaves/procedure_frame/procedure_frame_reset.hol";;
needs "native/leaves/common/leaf_join_lib.ml";;
needs "native/driver/native_component_p1.ml";;

let PROCEDURE_FRAME_SEED_LEAF_SPEC =
  leaf_spec "procedure_frame_seed" 2 PROCEDURE_FRAME_SEED_TERM PROCEDURE_FRAME_SEED_DECLS;;
let PROCEDURE_FRAME_RESET_LEAF_SPEC =
  leaf_spec "procedure_frame_reset" 2 PROCEDURE_FRAME_RESET_TERM PROCEDURE_FRAME_RESET_DECLS;;

let procedure_frame_seed_component = new_definition
 `procedure_frame_seed_component = component_of_p1 procedure_frame_seed`;;
let procedure_frame_reset_component = new_definition
 `procedure_frame_reset_component = component_of_p1 procedure_frame_reset`;;

let PROCEDURE_FRAME_SEED_COMPONENT_OK = prove
 (`component_ok procedure_frame_seed_component`,
  REWRITE_TAC[procedure_frame_seed_component] THEN MATCH_MP_TAC COMPONENT_P1_OK THEN
  REWRITE_TAC[PROCEDURE_FRAME_SEED_WF]);;
let PROCEDURE_FRAME_RESET_COMPONENT_OK = prove
 (`component_ok procedure_frame_reset_component`,
  REWRITE_TAC[procedure_frame_reset_component] THEN MATCH_MP_TAC COMPONENT_P1_OK THEN
  REWRITE_TAC[PROCEDURE_FRAME_RESET_WF]);;

let PROCEDURE_FRAME_SEED_COMPONENT_IMAGE = prove
 (`!pc. component_image procedure_frame_seed_component procedure_frame_seed_mc pc`,
  REWRITE_TAC[procedure_frame_seed_component;COMPONENT_P1_IMAGE;PROCEDURE_FRAME_SEED_LEAF_SPEC]);;
let PROCEDURE_FRAME_RESET_COMPONENT_IMAGE = prove
 (`!pc. component_image procedure_frame_reset_component procedure_frame_reset_mc pc`,
  REWRITE_TAC[procedure_frame_reset_component;COMPONENT_P1_IMAGE;PROCEDURE_FRAME_RESET_LEAF_SPEC]);;

let PROCEDURE_FRAME_SEED_X86 =
  leaf_x86 "procedure_frame_seed" PROCEDURE_FRAME_SEED_TERM
    (REWRITE_RULE[procedure_frame_prefix] (SPEC `T` PROCEDURE_FRAME_PREFIX_CONTRACT));;

let PROCEDURE_FRAME_RESET_X86 =
  leaf_x86 "procedure_frame_reset" PROCEDURE_FRAME_RESET_TERM
    (REWRITE_RULE[procedure_frame_prefix] (SPEC `F` PROCEDURE_FRAME_PREFIX_CONTRACT));;

let procedure_frame_image_theorems = procedure_frame_program_theorems @ procedure_frame_prefix_theorems @
 ["PROCEDURE_FRAME_SEED_LEAF_SPEC",PROCEDURE_FRAME_SEED_LEAF_SPEC;
  "PROCEDURE_FRAME_RESET_LEAF_SPEC",PROCEDURE_FRAME_RESET_LEAF_SPEC;
  "PROCEDURE_FRAME_SEED_COMPONENT_OK",PROCEDURE_FRAME_SEED_COMPONENT_OK;
  "PROCEDURE_FRAME_RESET_COMPONENT_OK",PROCEDURE_FRAME_RESET_COMPONENT_OK;
  "PROCEDURE_FRAME_SEED_COMPONENT_IMAGE",PROCEDURE_FRAME_SEED_COMPONENT_IMAGE;
  "PROCEDURE_FRAME_RESET_COMPONENT_IMAGE",PROCEDURE_FRAME_RESET_COMPONENT_IMAGE;
  "PROCEDURE_FRAME_SEED_X86",PROCEDURE_FRAME_SEED_X86;
  "PROCEDURE_FRAME_RESET_X86",PROCEDURE_FRAME_RESET_X86];;
leaf_audit procedure_frame_image_theorems
  ["PROCEDURE_FRAME_SEED_X86",PROCEDURE_FRAME_SEED_X86;
   "PROCEDURE_FRAME_RESET_X86",PROCEDURE_FRAME_RESET_X86];;
tisa_evidence_summary();;
