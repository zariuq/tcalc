(* Sorted hypothesis union through the bounded procedure interface. *)
needs "native/hol/procedure_recipes.ml";;
needs "native/hol/recipes_tac.ml";;
needs "native/hol/recipes_union.ml";;

let procedure_hyps_union_program = new_definition
 `procedure_hyps_union_program = [([]:((int64 list)list)list);rc_union]`;;

let PROCEDURE_UNION_TABLE = prove
 (`1 < LENGTH procedure_hyps_union_program /\ EL 1 procedure_hyps_union_program = rc_union`,
  REWRITE_TAC[procedure_hyps_union_program;LENGTH] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let PROCEDURE_UNION_CLOSED =
  MATCH_MP (SPEC `procedure_hyps_union_program` RC_UNION_CLOSED) PROCEDURE_UNION_TABLE;;

let PROCEDURE_UNION_FIRED = prove
 (`!L budget cap depth l1 l2 a2 a3 a4 a5 a6 ctx nms tys ntms dbs ths nmap ymap drops pol stk
       used pay ns' used'.
     procedure_recipe_leaves L stk /\
     procedure_call 32 L procedure_hyps_union_program budget cap depth 1 [l1;l2;a2;a3;a4;a5;a6]
       (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) used (1,pay,ns',used')
     ==> ?added. ns' = (ctx,nms,tys,ntms,APPEND dbs added,ths,nmap,ymap,drops,pol) /\
           rc_union_post dbs l1 l2 pay (APPEND dbs added) /\
           (keys_distinct dbs ==> keys_distinct (APPEND dbs added)) /\
           (LENGTH dbs < 2 EXP 60 ==> LENGTH (APPEND dbs added) < 2 EXP 60)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun admitted ->
    let call = REWRITE_RULE[PROCEDURE_UNION_TABLE]
      (CONJUNCT2(MATCH_MP PROCEDURE_RECIPE_CALL admitted)) in
    let table = CONJUNCT1 PROCEDURE_UNION_TABLE and recipe = CONJUNCT2 PROCEDURE_UNION_TABLE in
    X_CHOOSE_THEN `added:(num#num#num)list` (fun frame ->
      let shape,table_frame = CONJ_PAIR frame in
      let post = MATCH_MP RC_UNION_LEAF (CONJ table (CONJ recipe (REWRITE_RULE[shape] call))) in
      EXISTS_TAC `added:(num#num#num)list` THEN ACCEPT_TAC(CONJ shape (CONJ post table_frame)))
      (MATCH_MP RC_UNION_FRAME (CONJ table (CONJ recipe call)))));;

let PROCEDURE_UNION_FRAME = prove
 (`!L budget cap depth args (ns:nstate) used r.
     procedure_recipe_leaf_frame L (\r. r = 1) (F,T,F) /\
     procedure_leaf_receipt_ok L budget /\ used <= budget /\
     procedure_call 32 L procedure_hyps_union_program budget cap depth 1 args ns used r
     ==> rc_grows (F,T,F) ns (FST(SND(SND r))) /\
         used <= SND(SND(SND r)) /\ SND(SND(SND r)) <= budget`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun admitted ->
    let frame,receipt,within,run = match CONJUNCTS admitted with
      | [a;b;c;d] -> a,b,c,d | _ -> failwith "union admission" in
    let structural = last(CONJUNCTS(SPECL [`\r:num. r = 1`;`(F,T,F)`] PROCEDURE_RECIPE_FRAME)) in
    let spending = last(CONJUNCTS(INST_TYPE [`:nstate`,`:A`] PROCEDURE_RECEIPTS)) in
    let retained = MP (REWRITE_RULE[](MATCH_MP structural run)) (CONJ PROCEDURE_UNION_CLOSED frame) in
    let charged = MP (MATCH_MP spending run) (CONJ receipt within) in
    ACCEPT_TAC(CONJ retained charged)));;
