(* A finite header for program-relative activations and their saved arguments. *)
needs "native/procedures/procedure_cursor.ml";;
needs "native/procedures/procedure_control_count.ml";;
needs "native/abi/native_abi_decl_load.ml";;

let procedure_activation_header = new_definition
 `procedure_activation_header pid clause position (args:num list) =
    APPEND [pid;clause;position] args`;;

let procedure_activation_argument_slots = new_definition
 `procedure_activation_argument_slots =
    [native_abi_ProcedureActivation_arg0;native_abi_ProcedureActivation_arg1;
     native_abi_ProcedureActivation_arg2;native_abi_ProcedureActivation_arg3;
     native_abi_ProcedureActivation_arg4;native_abi_ProcedureActivation_arg5;
     native_abi_ProcedureActivation_arg6]`;;

let procedure_activation_stride = new_definition
 `procedure_activation_stride nctl =
    native_abi_ProcedureActivationHeaderBytes + native_abi_WordBytes * nctl`;;

let NATIVE_ABI_ACTIVATION_PROFILE = prove
 (`native_abi_InterfaceVersion = 2 /\ native_abi_ProcedureActivationVersion = 1 /\
   native_abi_ProcedureActivationHeaderWords = 10 /\
   native_abi_ProcedureActivationHeaderBytes = 8 * native_abi_ProcedureActivationHeaderWords /\
   native_abi_ProcedureActivationAlignment = 8 /\
   native_abi_ProcedureActivation_pid = 0 /\
   native_abi_ProcedureActivation_clause = 1 /\
   native_abi_ProcedureActivation_position = 2 /\
   native_abi_ProcedureActivation_controls = native_abi_ProcedureActivationHeaderWords /\
   procedure_activation_argument_slots = [3;4;5;6;7;8;9] /\
   native_abi_ProcedureFrameLoopCap = 2 EXP 32 - 1`,
  REWRITE_TAC(procedure_activation_argument_slots::native_abi_definitions) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let PROCEDURE_ACTIVATION_HEADER_LENGTH = prove
 (`!pid clause position args. LENGTH args = 7 ==>
    LENGTH(procedure_activation_header pid clause position args) = native_abi_ProcedureActivationHeaderWords`,
  SIMP_TAC[procedure_activation_header;LENGTH_APPEND;LENGTH;
    NATIVE_ABI_ProcedureActivationHeaderWords] THEN ARITH_TAC);;

let PROCEDURE_ACTIVATION_HEADER_METADATA = prove
 (`!pid clause position args.
    EL native_abi_ProcedureActivation_pid (procedure_activation_header pid clause position args) = pid /\
    EL native_abi_ProcedureActivation_clause (procedure_activation_header pid clause position args) = clause /\
    EL native_abi_ProcedureActivation_position (procedure_activation_header pid clause position args) = position`,
  REWRITE_TAC[procedure_activation_header;EL_APPEND;LENGTH;NATIVE_ABI_ProcedureActivation_pid;
    NATIVE_ABI_ProcedureActivation_clause;NATIVE_ABI_ProcedureActivation_position] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[]);;

let PROCEDURE_ACTIVATION_HEADER_ARGUMENT = prove
 (`!pid clause position args j. j < 7 ==>
    EL (EL j procedure_activation_argument_slots)
      (procedure_activation_header pid clause position args) = EL j args`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(j:num) = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6`
    MP_TAC THENL [ASM_ARITH_TAC;DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
  REWRITE_TAC[procedure_activation_header;procedure_activation_argument_slots;
    NATIVE_ABI_ProcedureActivation_arg0;NATIVE_ABI_ProcedureActivation_arg1;
    NATIVE_ABI_ProcedureActivation_arg2;NATIVE_ABI_ProcedureActivation_arg3;
    NATIVE_ABI_ProcedureActivation_arg4;NATIVE_ABI_ProcedureActivation_arg5;
    NATIVE_ABI_ProcedureActivation_arg6] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC[EL_APPEND;LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let PROCEDURE_ACTIVATION_HEADER_VALUES = prove
 (`!pid clause position args.
    ALL (\v. v < 2 EXP 64) (procedure_activation_header pid clause position args) <=>
    pid < 2 EXP 64 /\ clause < 2 EXP 64 /\ position < 2 EXP 64 /\ ALL (\v. v < 2 EXP 64) args`,
  REWRITE_TAC[procedure_activation_header;ALL_APPEND;ALL] THEN MESON_TAC[]);;

let PROCEDURE_ACTIVATION_STRIDE = prove
 (`!nctl. procedure_activation_stride nctl = 8 * (10 + nctl) /\
          0 < procedure_activation_stride nctl /\
          native_abi_ProcedureActivationHeaderBytes + 8 * nctl = procedure_activation_stride nctl`,
  REWRITE_TAC[procedure_activation_stride;NATIVE_ABI_ProcedureActivationHeaderBytes;
    NATIVE_ABI_WordBytes] THEN ARITH_TAC);;

let PROCEDURE_ACTIVATION_PROGRAM_MINIMUM = prove
 (`!program.
    200 <= procedure_activation_stride (procedure_program_control_count program)`,
  GEN_TAC THEN MP_TAC(SPEC `program:(((int64 list)list)list)list`
    PROCEDURE_PROGRAM_CONTROL_COUNT_MINIMUM) THEN
  REWRITE_TAC[PROCEDURE_ACTIVATION_STRIDE] THEN ARITH_TAC);;

let PROCEDURE_ACTIVATION_HEADER_INHABITED = prove
 (`procedure_activation_header 4 2 3 [10;20;30;40;50;60;70] =
    [4;2;3;10;20;30;40;50;60;70] /\ procedure_activation_stride 15 = 200`,
  REWRITE_TAC[procedure_activation_header;APPEND;PROCEDURE_ACTIVATION_STRIDE] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let PROCEDURE_ACTIVATION_SMALL_STRIDE_CONTROL = prove
 (`~(procedure_activation_stride 14 = procedure_activation_stride 15) /\
   ~(8 * (10 + 2 EXP 64) < 2 EXP 64)`,
  REWRITE_TAC[PROCEDURE_ACTIVATION_STRIDE] THEN CONV_TAC NUM_REDUCE_CONV);;

let procedure_work_layout_theorems =
 ["NATIVE_ABI_ACTIVATION_PROFILE",NATIVE_ABI_ACTIVATION_PROFILE;
  "PROCEDURE_ACTIVATION_HEADER_LENGTH",PROCEDURE_ACTIVATION_HEADER_LENGTH;
  "PROCEDURE_ACTIVATION_HEADER_METADATA",PROCEDURE_ACTIVATION_HEADER_METADATA;
  "PROCEDURE_ACTIVATION_HEADER_ARGUMENT",PROCEDURE_ACTIVATION_HEADER_ARGUMENT;
  "PROCEDURE_ACTIVATION_HEADER_VALUES",PROCEDURE_ACTIVATION_HEADER_VALUES;
  "PROCEDURE_ACTIVATION_STRIDE",PROCEDURE_ACTIVATION_STRIDE;
  "PROCEDURE_ACTIVATION_PROGRAM_MINIMUM",PROCEDURE_ACTIVATION_PROGRAM_MINIMUM;
  "PROCEDURE_ACTIVATION_HEADER_INHABITED",PROCEDURE_ACTIVATION_HEADER_INHABITED;
  "PROCEDURE_ACTIVATION_SMALL_STRIDE_CONTROL",PROCEDURE_ACTIVATION_SMALL_STRIDE_CONTROL];;
