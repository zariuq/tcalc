(* Exact image and driver leaf contract for native procedure dispatch. *)
needs "native/leaves/procedure_dispatch/procedure_dispatch.ml";;
needs "tisa/hol/tisa_x86_evidence.ml";;
needs "native/leaves/procedure_dispatch/procedure_dispatch.hol";;
needs "native/leaves/common/leaf_join_lib.ml";;

let PROCEDURE_DISPATCH_X86 =
  leaf_x86 "procedure_dispatch" PROCEDURE_DISPATCH_TERM PROCEDURE_DISPATCH_RUN;;

let PROCEDURE_DISPATCH_LEAF_SPEC =
  leaf_spec "procedure_dispatch" 2 PROCEDURE_DISPATCH_TERM PROCEDURE_DISPATCH_DECLS;;
