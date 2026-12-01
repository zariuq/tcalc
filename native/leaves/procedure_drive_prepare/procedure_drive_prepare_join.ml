(* Bind the descriptor writer's contract to the exact calling convention and bytes. *)
needs "native/leaves/procedure_drive_prepare/procedure_drive_prepare.ml";;
needs "tisa/hol/tisa_x86_evidence.ml";;
needs "native/leaves/procedure_drive_prepare/procedure_drive_prepare.hol";;
needs "native/leaves/common/leaf_join_lib.ml";;

let PROCEDURE_DRIVE_PREPARE_X86 =
  leaf_x86 "procedure_drive_prepare" PROCEDURE_DRIVE_PREPARE_TERM PROCEDURE_DRIVE_PREPARE_RUN;;

let PROCEDURE_DRIVE_PREPARE_LEAF_SPEC =
  leaf_spec "procedure_drive_prepare" 5 PROCEDURE_DRIVE_PREPARE_TERM PROCEDURE_DRIVE_PREPARE_DECLS;;
