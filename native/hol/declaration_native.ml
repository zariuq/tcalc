needs "native/hol/declaration_return.ml";;

(* Exact compiled images shared by the two declaration plans. The plan
   driver consumes a table of relocatable entry addresses and byte lists. *)
needs "native/driver/driver.ml";;
needs "native/intern/intern16b.hol";;
needs "native/leaves/pack/pack.hol";;
needs "native/leaves/unpack/unpack.hol";;
needs "native/leaves/eqw/eqw.hol";;
needs "native/leaves/row_word/row_word.hol";;
needs "native/leaves/live/live.hol";;
needs "native/leaves/append_row/append_row.hol";;
needs "native/leaves/put_word/put_word.hol";;
needs "native/leaves/cur/cur.hol";;
needs "native/leaves/leb_next/leb_next.hol";;
needs "native/leaves/inc/inc.hol";;

let declaration_leaf_select = new_definition
 `declaration_leaf_select j (v_intern:A) v_pack v_unpack v_eq v_row v_live v_append v_put v_cur v_leb v_inc =
    if j = 0 then v_intern else if j = 1 then v_pack else if j = 2 then v_unpack
    else if j = 4 then v_row else if j = 5 then v_live else if j = 6 then v_append
    else if j = 9 then v_put else if j = 25 then v_cur else if j = 26 then v_leb
    else if j = 32 then v_inc else v_eq`;;

let declaration_progs = new_definition
 `declaration_progs j = declaration_leaf_select j intern16 pack unpack eqw row_word live append_row put_word cur leb_next inc`;;

let declaration_mcs = new_definition
 `declaration_mcs j = declaration_leaf_select j intern16_mc pack_mc unpack_mc eqw_mc row_word_mc live_mc
                                            append_row_mc put_word_mc cur_mc leb_next_mc inc_mc`;;

let declaration_pcs = new_definition
 `declaration_pcs (internpc:num) packpc unpackpc eqpc rowpc livepc appendpc putpc curpc lebpc incpc j =
    declaration_leaf_select j internpc packpc unpackpc eqpc rowpc livepc appendpc putpc curpc lebpc incpc`;;

let DECLARATION_X86_PROGS = prove
 (`pl_progs_ok declaration_progs /\ rd_progs_ok declaration_progs /\
   declaration_progs 9 = put_word /\ declaration_progs 32 = inc`,
  REWRITE_TAC[pl_progs_ok;rd_progs_ok;declaration_progs;declaration_leaf_select] THEN CONV_TAC NUM_REDUCE_CONV);;

let DECLARATION_X86_LEAVES = prove
 (`!internpc packpc unpackpc eqpc rowpc livepc appendpc putpc curpc lebpc incpc j.
     tisa_leaf_wf (declaration_progs j) /\
     tisa_leaf_spec (declaration_progs j) (declaration_mcs j)
        (declaration_pcs internpc packpc unpackpc eqpc rowpc livepc appendpc putpc curpc lebpc incpc j)`,
  let spec (name,program,decls) = leaf_spec name (length(dest_list(rhs(concl decls)))) program decls in
  let leaves = map spec
    ["intern16", INTERN16_TERM, INTERN16_DECLS; "pack", PACK_TERM, PACK_DECLS; "unpack", UNPACK_TERM, UNPACK_DECLS;
     "eqw", EQW_TERM, EQW_DECLS; "row_word", ROW_WORD_TERM, ROW_WORD_DECLS; "live", LIVE_TERM, LIVE_DECLS;
     "append_row", APPEND_ROW_TERM, APPEND_ROW_DECLS; "put_word", PUT_WORD_TERM, PUT_WORD_DECLS;
     "cur", CUR_TERM, CUR_DECLS; "leb_next", LEB_NEXT_TERM, LEB_NEXT_DECLS; "inc", INC_TERM, INC_DECLS] in
  REPEAT GEN_TAC THEN REWRITE_TAC[declaration_progs;declaration_mcs;declaration_pcs;declaration_leaf_select] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC(PL_LEAVES_WF @ leaves @ [PUT_WORD_LEAF_WF;CUR_LEAF_WF;LEB_NEXT_LEAF_WF;INC_LEAF_WF]));;

let DECLARATION_HANDLER_OVER_BUDGET def =
  let code = lhs(concl def) in
  let goal = subst [code,`P:(int64 list)list`]
   `!progs bw ctl budget cfr m used res.
      val budget < val used /\ drv_sem progs bw ctl budget cfr P 0 m used res
      ==> res = (word 3,0,m,used)` in
  prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    REWRITE_TAC[def;pl_prefix_op01;pl_prefix_op0;APPEND;drv_sem] THEN ASM_REWRITE_TAC[]);;

let NEW_TYPE_HANDLER_OVER_BUDGET = DECLARATION_HANDLER_OVER_BUDGET pl_handler_new_type;;
let NEW_CONSTANT_HANDLER_OVER_BUDGET = DECLARATION_HANDLER_OVER_BUDGET pl_handler_new_constant;;

let DECLARATION_X86_IMAGE general =
  GEN_ALL(REWRITE_RULE[DECLARATION_X86_PROGS;DECLARATION_X86_LEAVES]
    (INST [`declaration_progs:num->tisa_prog`,`progs:num->tisa_prog`;
           `declaration_pcs internpc packpc unpackpc eqpc rowpc livepc appendpc putpc curpc lebpc incpc`,`lpc:num->num`;
           `declaration_mcs:num->byte list`,`lmc:num->byte list`]
      (SPEC_ALL general)));;

let NEW_TYPE_HANDLER_X86 = DECLARATION_X86_IMAGE NEW_TYPE_HANDLER_X86_GENERAL;;
let NEW_CONSTANT_HANDLER_X86 = DECLARATION_X86_IMAGE NEW_CONSTANT_HANDLER_X86_GENERAL;;
