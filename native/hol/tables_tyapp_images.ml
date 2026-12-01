(* The exact images used by the TYAPP record plan. *)
needs "native/hol/tables_tyapp_record.ml";;
needs "native/driver/driver.ml";;
needs "native/leaves/ty_list/ty_list_join.ml";;
needs "native/leaves/ids_next/ids_next_join.ml";;
needs "native/intern/intern16b.hol";;
needs "native/leaves/pack/pack.hol";;
needs "native/leaves/unpack/unpack.hol";;
needs "native/leaves/eqw/eqw.hol";;
needs "native/leaves/row_word/row_word.hol";;
needs "native/leaves/live/live.hol";;
needs "native/leaves/append_row/append_row.hol";;
needs "native/leaves/cur/cur.hol";;
needs "native/leaves/leb_next/leb_next.hol";;
needs "native/leaves/inc/inc.hol";;

let tyapp_leaf_select = new_definition
 `tyapp_leaf_select j (v_intern:A) v_pack v_unpack v_eq v_row v_live v_append v_ty v_cur v_leb v_ids v_inc =
    if j = 0 then v_intern else if j = 1 then v_pack else if j = 2 then v_unpack
    else if j = 4 then v_row else if j = 5 then v_live else if j = 6 then v_append
    else if j = 11 then v_ty else if j = 25 then v_cur else if j = 26 then v_leb
    else if j = 27 then v_ids else if j = 32 then v_inc else v_eq`;;

let tyapp_progs = new_definition
 `tyapp_progs j = tyapp_leaf_select j intern16 pack unpack eqw row_word live append_row ty_list cur leb_next ids_next inc`;;

let tyapp_mcs = new_definition
 `tyapp_mcs j = tyapp_leaf_select j intern16_mc pack_mc unpack_mc eqw_mc row_word_mc live_mc
                                      append_row_mc ty_list_mc cur_mc leb_next_mc ids_next_mc inc_mc`;;

let tyapp_pcs = new_definition
 `tyapp_pcs (internpc:num) packpc unpackpc eqpc rowpc livepc appendpc typc curpc lebpc idspc incpc j =
     tyapp_leaf_select j internpc packpc unpackpc eqpc rowpc livepc appendpc typc curpc lebpc idspc incpc`;;

let TYAPP_X86_PROGS = prove
 (`pl_progs_ok tyapp_progs /\ rd_progs_ok tyapp_progs /\
   tyapp_progs 11 = ty_list /\ tyapp_progs 27 = ids_next /\ tyapp_progs 32 = inc`,
  REWRITE_TAC[pl_progs_ok;rd_progs_ok;tyapp_progs;tyapp_leaf_select] THEN CONV_TAC NUM_REDUCE_CONV);;

let TYAPP_X86_LEAVES = prove
 (`!internpc packpc unpackpc eqpc rowpc livepc appendpc typc curpc lebpc idspc incpc j.
     tisa_leaf_wf (tyapp_progs j) /\
     tisa_leaf_spec (tyapp_progs j) (tyapp_mcs j)
                    (tyapp_pcs internpc packpc unpackpc eqpc rowpc livepc appendpc typc curpc lebpc idspc incpc j)`,
  let spec (name,program,decls) =
    leaf_spec name (length(dest_list(rhs(concl decls)))) program decls in
  let leaves = map spec
    ["intern16", INTERN16_TERM, INTERN16_DECLS; "pack", PACK_TERM, PACK_DECLS; "unpack", UNPACK_TERM, UNPACK_DECLS;
     "eqw", EQW_TERM, EQW_DECLS; "row_word", ROW_WORD_TERM, ROW_WORD_DECLS; "live", LIVE_TERM, LIVE_DECLS;
     "append_row", APPEND_ROW_TERM, APPEND_ROW_DECLS; "cur", CUR_TERM, CUR_DECLS;
     "leb_next", LEB_NEXT_TERM, LEB_NEXT_DECLS; "inc", INC_TERM, INC_DECLS] in
  REPEAT GEN_TAC THEN REWRITE_TAC[tyapp_progs;tyapp_mcs;tyapp_pcs;tyapp_leaf_select] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC(PL_LEAVES_WF @ leaves @ [TY_LIST_LEAF_WF;TY_LIST_LEAF_SPEC;CUR_LEAF_WF;LEB_NEXT_LEAF_WF;
    IDS_NEXT_LEAF_WF;IDS_NEXT_LEAF_SPEC;INC_LEAF_WF]));;

let TYAPP_HANDLER_WORDS = CONV_RULE(RAND_CONV
  (REWRITE_CONV[pl_tyapp_prefix;pl_prefix_op0;pl_ids_next_step;pl_tyapp_start;pl_plan_tyapp;pl_inc_cnt;APPEND]))
  pl_handler_tyapp;;

let TYAPP_HANDLER_DRIVER_X86 = GEN_ALL(REWRITE_RULE[TYAPP_X86_LEAVES]
 (ISPECL [`tyapp_progs`;`tyapp_pcs internpc packpc unpackpc eqpc rowpc livepc appendpc typc curpc lebpc idspc incpc`;
      `tyapp_mcs`;`33`;`pc:num`;`stackpointer:int64`;`d:int64`;`plan:int64`;`LENGTH pl_handler_tyapp`;
      `ctl:int64`;`nctl:num`;`bind:int64`;`nbw:num`;`leaves:int64`;`bw:num->int64`;`pl_handler_tyapp`;
      `budget:int64`;`used0:int64`;`m0:int64->byte`;`ret:int64`;`rbxv:int64`;
      `rbpv:int64`;`r12v:int64`;`r13v:int64`;`r14v:int64`;`r15v:int64`] DRV_CORRECT));;
