(* Exact x86 image of the directory locator under the native component ABI. *)
needs "native/leaves/procedure_locate/procedure_locate.ml";;
needs "tisa/hol/tisa_x86_evidence.ml";;
needs "native/leaves/procedure_locate/procedure_locate.hol";;
needs "native/leaves/common/leaf_join_lib.ml";;

let PROCEDURE_LOCATE_X86 =
  leaf_x86 "procedure_locate" PROCEDURE_LOCATE_TERM PROCEDURE_LOCATE_RUN;;

let PROCEDURE_LOCATE_LEAF_SPEC =
  leaf_spec "procedure_locate" 4 PROCEDURE_LOCATE_TERM PROCEDURE_LOCATE_DECLS;;
