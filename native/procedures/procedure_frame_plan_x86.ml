(* Instantiate the driver for the actual activation constructor images. *)
needs "native/procedures/procedure_frame_plan.ml";;
needs "native/leaves/procedure_frame/procedure_frame_images.ml";;
needs "native/leaves/zero_words/zero_words_join.ml";;

let procedure_frame_plan_images = new_definition
 `procedure_frame_plan_images j =
    if j = 0 then zero_words_mc
    else if j = 1 then procedure_frame_seed_mc else procedure_frame_reset_mc`;;

let PROCEDURE_FRAME_PLAN_NATIVE_LEAVES = prove
 (`!lpc j. j < 3 ==>
     tisa_leaf_wf (procedure_frame_plan_program j) /\
     tisa_leaf_spec (procedure_frame_plan_program j) (procedure_frame_plan_images j) (lpc j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `(j:num) < 3 <=> j = 0 \/ j = 1 \/ j = 2`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[procedure_frame_plan_program;procedure_frame_plan_images;procedure_frame_prefix] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ZERO_WORDS_LEAF_WF;ZERO_WORDS_LEAF_SPEC;
    PROCEDURE_FRAME_SEED_WF;PROCEDURE_FRAME_SEED_LEAF_SPEC;
    PROCEDURE_FRAME_RESET_WF;PROCEDURE_FRAME_RESET_LEAF_SPEC]);;

let PROCEDURE_FRAME_PLAN_RUN =
  GEN `is_seed:bool` (MP (SPEC `is_seed:bool` PROCEDURE_FRAME_PLAN_BEHAVIOUR)
    (SPEC `is_seed:bool` PROCEDURE_FRAME_PREFIX_RUN));;

let PROCEDURE_FRAME_PLAN_DRIVER_X86 =
  let image = INST [`procedure_frame_plan_program`,`progs:num->tisa_prog`;
    `procedure_frame_plan_images`,`lmc:num->byte list`;
    `procedure_frame_plan is_seed`,`stepl:(int64 list)list`;
    `3`,`nl:num`; `2`,`ns:num`; `8`,`nbw:num`; `11`,`nctl:num`]
    (SPEC_ALL DRV_CORRECT_FRAME) in
  let _,layout = dest_conj(lhand(concl image)) in
  let leaves = SPEC `lpc:num->num` PROCEDURE_FRAME_PLAN_NATIVE_LEAVES in
  GEN_ALL(DISCH layout (MP image (CONJ leaves (ASSUME layout))));;
