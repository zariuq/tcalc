(* Exact compiled image, the driver leaf contract, and both phase results. *)

needs "native/leaves/ty_list/ty_list_typed_run.ml";;

let ty_list_prepared_publish_exit = new_definition
 `ty_list_prepared_publish_exit t k u <=>
    !v old n. tisa_exec ty_list_prepare t = TCont v /\ ty_list_commit_ready v old n
              ==> k = 1 /\ ty_list_publish_post v old n k u`;;

let TY_LIST_PREPARED_PUBLISH_RUN = prove
 (`!t k u. tisa_entry_ok ty_list t /\ tisa_run ty_list t = TStop k u
      ==> ty_list_prepared_publish_exit t k u`,
  REWRITE_TAC[ty_list_prepared_publish_exit] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:tisa_state`; `v:tisa_state`; `old:num`; `n:num`] TY_LIST_PUBLISH_RUN) THEN
  ASM_REWRITE_TAC[TISA_RESULT_INJ] THEN MESON_TAC[]);;

needs "tisa/hol/tisa_x86_evidence.ml";;
needs "native/leaves/ty_list/ty_list.hol";;
needs "native/leaves/common/leaf_join_lib.ml";;

let TY_LIST_NATIVE_IMAGE = assoc "ty_list" !tisa_entry_thms;;
leaf_check_program "ty_list" TY_LIST_TERM;;
let TY_LIST_LEAF_SPEC = leaf_spec "ty_list" 8 TY_LIST_TERM TY_LIST_DECLS;;

let ty_list_prepare_exit = new_definition
 `ty_list_prepare_exit t k u <=>
     !j w. tisa_exec ty_list_prepare t = TStop j w
           ==> j = k /\ w = u /\
               !r a. r < 3 /\ val(tisa_base t r) <= val(a:int64) /\
                     val a < val(tisa_base t r) + val(tisa_len t r)
                     ==> tmem u a = tmem t a`;;

let TY_LIST_PREPARE_STOP_RUN = prove
 (`!t k u. tisa_entry_ok ty_list t /\ tisa_run ty_list t = TStop k u
      ==> ty_list_prepare_exit t k u`,
  REWRITE_TAC[ty_list_prepare_exit] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:tisa_state`; `j:num`; `w:tisa_state`] TY_LIST_PREPARE_STOP_TABLES) THEN
  ASM_REWRITE_TAC[TISA_RESULT_INJ] THEN ASM_MESON_TAC[]);;

let TY_LIST_PREPARE_STOP_X86 = leaf_x86 "ty_list" TY_LIST_TERM TY_LIST_PREPARE_STOP_RUN;;

let TY_LIST_PREPARED_PUBLISH_X86 =
  leaf_x86 "ty_list" TY_LIST_TERM TY_LIST_PREPARED_PUBLISH_RUN;;

let TY_LIST_TYPED_X86 = leaf_x86 "ty_list" TY_LIST_TERM TY_LIST_RETURN_TYPED;;
