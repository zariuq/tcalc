needs "native/hol/expect_alpha_record.ml";;
needs "native/leaves/hyps_find/hyps_find_join.ml";;
needs "native/hol/reader_ids_tab.ml";;
needs "native/driver/driver.ml";;
needs "tisa/hol/tisa_x86_evidence.ml";;
needs "native/leaves/common/leaf_join_lib.ml";;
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
needs "native/leaves/hyps_find/hyps_find_run.ml";;

let expect_alpha_leaf_select = new_definition
 `expect_alpha_leaf_select j (v_intern:A) v_pack v_unpack v_eq v_row v_live v_append v_find v_cur v_leb v_ids v_inc =
    if j = 0 then v_intern else if j = 1 then v_pack else if j = 2 then v_unpack
    else if j = 4 then v_row else if j = 5 then v_live else if j = 6 then v_append
    else if j = 8 then v_find else if j = 25 then v_cur else if j = 26 then v_leb
    else if j = 27 then v_ids else if j = 32 then v_inc else v_eq`;;

let expect_alpha_progs = new_definition
 `expect_alpha_progs j =
    expect_alpha_leaf_select j intern16 pack unpack eqw row_word live append_row hyps_find cur leb_next ids_next inc`;;

let expect_alpha_mcs = new_definition
 `expect_alpha_mcs j =
    expect_alpha_leaf_select j intern16_mc pack_mc unpack_mc eqw_mc row_word_mc live_mc append_row_mc
      hyps_find_mc cur_mc leb_next_mc ids_next_mc inc_mc`;;

let expect_alpha_pcs = new_definition
 `expect_alpha_pcs (internpc:num) packpc unpackpc eqpc rowpc livepc appendpc findpc curpc lebpc idspc incpc j =
    expect_alpha_leaf_select j internpc packpc unpackpc eqpc rowpc livepc appendpc findpc curpc lebpc idspc incpc`;;

let EXPECT_ALPHA_X86_PROGS = prove
 (`pl_progs_ok expect_alpha_progs /\ rd_progs_ok expect_alpha_progs /\
   expect_alpha_progs 8 = hyps_find /\ expect_alpha_progs 27 = ids_next`,
  REWRITE_TAC[pl_progs_ok;rd_progs_ok;expect_alpha_progs;expect_alpha_leaf_select] THEN CONV_TAC NUM_REDUCE_CONV);;

let EXPECT_ALPHA_X86_LEAVES = prove
 (`!internpc packpc unpackpc eqpc rowpc livepc appendpc findpc curpc lebpc idspc incpc j.
     tisa_leaf_wf (expect_alpha_progs j) /\
     tisa_leaf_spec (expect_alpha_progs j) (expect_alpha_mcs j)
        (expect_alpha_pcs internpc packpc unpackpc eqpc rowpc livepc appendpc findpc curpc lebpc idspc incpc j)`,
  let spec (name,program,decls) = leaf_spec name (length(dest_list(rhs(concl decls)))) program decls in
  let leaves = map spec
    ["intern16", INTERN16_TERM, INTERN16_DECLS; "pack", PACK_TERM, PACK_DECLS;
     "unpack", UNPACK_TERM, UNPACK_DECLS; "eqw", EQW_TERM, EQW_DECLS;
     "row_word", ROW_WORD_TERM, ROW_WORD_DECLS; "live", LIVE_TERM, LIVE_DECLS;
     "append_row", APPEND_ROW_TERM, APPEND_ROW_DECLS; "cur", CUR_TERM, CUR_DECLS;
     "leb_next", LEB_NEXT_TERM, LEB_NEXT_DECLS; "inc", INC_TERM, INC_DECLS] in
  REPEAT GEN_TAC THEN REWRITE_TAC[expect_alpha_progs;expect_alpha_mcs;expect_alpha_pcs;expect_alpha_leaf_select] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC(PL_LEAVES_WF @ leaves @ [HYPS_FIND_LEAF_WF;HYPS_FIND_LEAF_SPEC;IDS_NEXT_LEAF_WF;
    IDS_NEXT_LEAF_SPEC;CUR_LEAF_WF;LEB_NEXT_LEAF_WF;INC_LEAF_WF]));;

let HYPS_FIND_SPEC = MATCH_MP PL_HYPS_FIND_SPEC_FROM_RUN HYPS_FIND_RUN;;

let EXPECT_ALPHA_HANDLER_WORDS = CONV_RULE(RAND_CONV
  (REWRITE_CONV[pl_alpha_prefix;pl_alpha_conclusion;pl_tyapp_prefix;pl_prefix_op0;
                pl_ids_next_step;pl_tyapp_start;pl_plan_expect_alpha;pl_inc_cnt;APPEND]))
  pl_handler_expect_alpha;;

let EXPECT_ALPHA_HANDLER_X86 = GEN_ALL
 (REWRITE_RULE[EXPECT_ALPHA_X86_PROGS;EXPECT_ALPHA_X86_LEAVES;HYPS_FIND_SPEC]
   (INST [`expect_alpha_progs:num->tisa_prog`,`progs:num->tisa_prog`;
          `expect_alpha_pcs internpc packpc unpackpc eqpc rowpc livepc appendpc findpc curpc lebpc idspc incpc`,
          `lpc:num->num`;
          `expect_alpha_mcs:num->byte list`,`lmc:num->byte list`]
    (SPEC_ALL EXPECT_ALPHA_HANDLER_X86_GENERAL)));;
