(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_open_check               *)
(* Target: build/tcalc_x86_core.o, section .text slice [0xe93 .. 0xe93 + 67) *)
(* Operates directly on the real 232-byte tr_x86_vm and 40-byte tr_node ABI. *)
(* ========================================================================= *)

let tcalc_x86_open_check_mc =
  assert_elf_slice "tcalc_x86_open_check_mc" tcalc_x86_core_object 0xe93
[
  0x85; 0xf6;                               (* test   %esi,%esi              *)
  0x74; 0x3c;                               (* je     +0x40 (.Loc_bad)       *)
  0x3b; 0xb7; 0xd8; 0x00; 0x00; 0x00;       (* cmp    0xd8(%rdi),%esi        *)
  0x73; 0x34;                               (* jae    +0x40 (.Loc_bad)       *)
  0x89; 0xf0;                               (* mov    %esi,%eax              *)
  0x48; 0x8d; 0x04; 0x80;                   (* lea    (%rax,%rax,4),%rax     *)
  0x48; 0xc1; 0xe0; 0x03;                   (* shl    $0x3,%rax              *)
  0x48; 0x03; 0x07;                         (* add    (%rdi),%rax            *)
  0x39; 0x50; 0x0c;                         (* cmp    %edx,0xc(%rax)         *)
  0x77; 0x22;                               (* ja     +0x40 (.Loc_bad)       *)
  0x39; 0x48; 0x10;                         (* cmp    %ecx,0x10(%rax)        *)
  0x77; 0x1d;                               (* ja     +0x40 (.Loc_bad)       *)
  0x44; 0x39; 0x40; 0x14;                   (* cmp    %r8d,0x14(%rax)        *)
  0x77; 0x17;                               (* ja     +0x40 (.Loc_bad)       *)
  0xf6; 0x40; 0x01; 0x04;                   (* testb  $0x4,0x1(%rax)         *)
  0x74; 0x0b;                               (* je     +0x3a (.Loc_unchanged) *)
  0x45; 0x85; 0xc9;                         (* test   %r9d,%r9d              *)
  0x74; 0x0c;                               (* je     +0x40 (.Loc_bad)       *)
  0xb8; 0x02; 0x00; 0x00; 0x00;             (* mov    $0x2,%eax              *)
  0xc3;                                     (* ret                           *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* mov    $0x1,%eax              *)
  0xc3;                                     (* ret                           *)
  0x31; 0xc0;                               (* xor    %eax,%eax              *)
  0xc3                                      (* ret                           *)
];;

let TCALC_X86_OPEN_CHECK_EXEC = X86_MK_EXEC_RULE tcalc_x86_open_check_mc;;

(* Pure mathematical specification of Transform Calculus term-opening header check.
     0 = invalid shape (TR_NONE, OOB, or maxvar/maxname/maxlocal/fresh out of scope)
     1 = valid and unchanged (no TR_FRESH inside DAG)
     2 = valid and contains TR_FRESH (requires OPEN_FRESH rebuild) *)
let open_check_spec = new_definition
  `open_check_spec term nnodes maxvar maxname maxlocal flags max_vars max_names max_locals max_fresh =
     if term = 0 \/ nnodes <= term then 0
     else if max_vars < maxvar \/ max_names < maxname \/ max_locals < maxlocal then 0
     else if ~bit 2 (word flags:byte) then 1
     else if max_fresh = 0 then 0
     else 2`;;

let TESTB_BIT2 = prove
 (`!f:byte. (val (word_and f (word 4)) = 0) <=> ~bit 2 f`,
  GEN_TAC THEN MP_TAC (SPECL [`f:byte`; `2`] TESTB_BIT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let TCALC_X86_OPEN_CHECK_CORRECT = prove
 (`!pc vm nodes term nnodes maxvar maxname maxlocal flags
       max_vars max_names max_locals max_fresh stackpointer returnaddress.
     term < 2 EXP 32 /\ nnodes < 2 EXP 32 /\
     maxvar < 2 EXP 32 /\ maxname < 2 EXP 32 /\ maxlocal < 2 EXP 32 /\
     flags < 256 /\
     max_vars < 2 EXP 32 /\ max_names < 2 EXP 32 /\
     max_locals < 2 EXP 32 /\ max_fresh < 2 EXP 32
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_open_check_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\
                read ESI s = word term /\
                read EDX s = word max_vars /\
                read ECX s = word max_names /\
                read R8D s = word max_locals /\
                read R9D s = word max_fresh /\
                read (memory :> bytes64 vm) s = nodes /\
                read (memory :> bytes32 (word_add vm (word 216))) s = word nnodes /\
                (~(term = 0) /\ term < nnodes
                 ==> let node = word_add nodes (word (40 * term)) in
                     read (memory :> bytes8  (word_add node (word 1)))  s = word flags /\
                     read (memory :> bytes32 (word_add node (word 12))) s = word maxvar /\
                     read (memory :> bytes32 (word_add node (word 16))) s = word maxname /\
                     read (memory :> bytes32 (word_add node (word 20))) s = word maxlocal))
           (\s. read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = word (open_check_spec term nnodes maxvar maxname maxlocal flags
                                                   max_vars max_names max_locals max_fresh))
           (MAYCHANGE [RSP; RIP; RAX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS; open_check_spec] THEN
  GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
  GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
  GHOST_INTRO_TAC `rcx_v:int64` `read RCX` THEN
  GHOST_INTRO_TAC `r8_v:int64`  `read R8` THEN
  GHOST_INTRO_TAC `r9_v:int64`  `read R9` THEN
  ENSURES_INIT_TAC "s0" THEN
  EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
  EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
  EXTRACT_REG32_TAC `read ECX s0` ECX `read RCX s0` THEN
  EXTRACT_REG32_TAC `read R8D s0` R8D `read R8 s0` THEN
  EXTRACT_REG32_TAC `read R9D s0` R9D `read R9 s0` THEN
  SUBGOAL_THEN `val (word term:int32) = term /\
                val (word nnodes:int32) = nnodes /\
                val (word maxvar:int32) = maxvar /\
                val (word maxname:int32) = maxname /\
                val (word maxlocal:int32) = maxlocal /\
                val (word max_vars:int32) = max_vars /\
                val (word max_names:int32) = max_names /\
                val (word max_locals:int32) = max_locals /\
                val (word max_fresh:int32) = max_fresh` STRIP_ASSUME_TAC THENL
  [ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]; ALL_TAC] THEN
  (* Step 1-2: test %esi, %esi ; je .Loc_bad *)
  X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (1--2) THEN
  ASM_CASES_TAC `term = 0` THENL [
    POP_COND_RIP_TAC THEN ASM_REWRITE_TAC[WORD_AND_IDEM32] THEN DISCH_TAC THEN
    X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC
  ] THEN
  POP_COND_RIP_TAC THEN ASM_REWRITE_TAC[WORD_AND_IDEM32] THEN DISCH_TAC THEN
  (* Step 3-4: cmp 0xd8(%rdi), %esi ; jae .Loc_bad *)
  X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (3--4) THEN
  ASM_CASES_TAC `nnodes:num <= term` THENL [
    POP_COND_RIP_TAC THEN ASM_SIMP_TAC[CMP32_WORD_CF_EQ] THEN DISCH_TAC THEN
    X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (5--6) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC
  ] THEN
  SUBGOAL_THEN `term:num < nnodes` ASSUME_TAC THENL
  [UNDISCH_TAC `~(nnodes:num <= term)` THEN ARITH_TAC; ALL_TAC] THEN
  POP_COND_RIP_TAC THEN ASM_SIMP_TAC[CMP32_WORD_CF_EQ] THEN DISCH_TAC THEN
  (* Instantiate node memory assumptions with abbreviated `node` so 0x1/0xc/0x10/0x14(%rax) match directly *)
  FIRST_X_ASSUM (MP_TAC o C MATCH_MP (CONJ (ASSUME `~(term = 0)`) (ASSUME `term < nnodes`))) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `node:int64 = word_add nodes (word (40 * term))` THEN
  STRIP_TAC THEN
  (* Step 5-8: mov %esi,%eax ; lea (%rax,%rax,4),%rax ; shl $3,%rax ; add (%rdi),%rax *)
  X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (5--8) THEN
  SUBGOAL_THEN `read RAX s8 = node`
    (fun h_new ->
       RULE_ASSUM_TAC (fun th ->
         if is_eq (concl th) && lhs (concl th) = `read RAX s8` then h_new else th)) THENL
  [ASM_REWRITE_TAC[WORD_40_MUL] THEN EXPAND_TAC "node" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  (* Step 9-10: cmp %edx, 0xc(%rax) ; ja .Loc_bad *)
  X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (9--10) THEN
  ASM_CASES_TAC `max_vars:num < maxvar` THENL [
    POP_COND_RIP_TAC THEN ASM_SIMP_TAC[CMP32_WORD_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN DISCH_TAC THEN
    X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (11--12) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC
  ] THEN
  POP_COND_RIP_TAC THEN ASM_SIMP_TAC[CMP32_WORD_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN DISCH_TAC THEN
  (* Step 11-12: cmp %ecx, 0x10(%rax) ; ja .Loc_bad *)
  X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (11--12) THEN
  ASM_CASES_TAC `max_names:num < maxname` THENL [
    POP_COND_RIP_TAC THEN ASM_SIMP_TAC[CMP32_WORD_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN DISCH_TAC THEN
    X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (13--14) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC
  ] THEN
  POP_COND_RIP_TAC THEN ASM_SIMP_TAC[CMP32_WORD_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN DISCH_TAC THEN
  (* Step 13-14: cmp %r8d, 0x14(%rax) ; ja .Loc_bad *)
  X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (13--14) THEN
  ASM_CASES_TAC `max_locals:num < maxlocal` THENL [
    POP_COND_RIP_TAC THEN ASM_SIMP_TAC[CMP32_WORD_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN DISCH_TAC THEN
    X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (15--16) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC
  ] THEN
  POP_COND_RIP_TAC THEN ASM_SIMP_TAC[CMP32_WORD_CF_EQ; VAL_WORD_SUB_EQ_0; JA_SIMP] THEN DISCH_TAC THEN
  (* Step 15-16: testb $4, 0x1(%rax) ; je .Loc_unchanged *)
  X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (15--16) THEN
  ASM_CASES_TAC `bit 2 (word flags:byte)` THENL [
    ALL_TAC;
    POP_COND_RIP_TAC THEN ASM_REWRITE_TAC[TESTB_BIT2] THEN DISCH_TAC THEN
    X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (17--18) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
  ] THEN
  POP_COND_RIP_TAC THEN ASM_REWRITE_TAC[TESTB_BIT2] THEN DISCH_TAC THEN
  (* Step 17-18: test %r9d, %r9d ; je .Loc_bad *)
  X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (17--18) THEN
  ASM_CASES_TAC `max_fresh = 0` THENL [
    POP_COND_RIP_TAC THEN ASM_REWRITE_TAC[WORD_AND_IDEM32] THEN DISCH_TAC THEN
    X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (19--20) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    POP_COND_RIP_TAC THEN ASM_REWRITE_TAC[WORD_AND_IDEM32] THEN DISCH_TAC THEN
    X86_STEPS_TAC TCALC_X86_OPEN_CHECK_EXEC (19--20) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]
  ]);;

let BYTES_LOADED_CORE_OPEN_CHECK =
  prove_core_slice_loaded 0xe93 tcalc_x86_open_check_mc;;

Printf.printf "[PROVED] TCALC_X86_OPEN_CHECK_CORRECT (off=0xe93, 67B) + core ELF link\n";;
