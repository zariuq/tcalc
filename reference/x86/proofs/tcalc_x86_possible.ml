(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_possible                 *)
(* Target: build/tcalc_x86_core.o, section .text slice [0xa03 .. 0xa03+63)   *)
(* Verifies speculative unify + separated check (normalizing TC_TRUE_REWATCH *)
(* 2 -> 1) with unconditional value-trail undo rollback to saved ntrail,     *)
(* preserving bind[], env[], ntrail, and sep_mark.                           *)
(* ========================================================================= *)

let tcalc_x86_possible_mc =
  assert_elf_slice "tcalc_x86_possible_mc" tcalc_x86_core_object 0xa03
[
  0x53;                                     (* a03 (+0x00): push   %rbx               *)
  0x41; 0x54;                               (* a04 (+0x01): push   %r12               *)
  0x41; 0x55;                               (* a06 (+0x03): push   %r13               *)
  0x48; 0x89; 0xfb;                         (* a08 (+0x05): mov    %rdi,%rbx          *)
  0x4c; 0x8b; 0x63; 0x70;                   (* a0b (+0x08): mov    0x70(%rbx),%r12    *)
  0xe8; 0xdd; 0xfb; 0xff; 0xff;             (* a0f (+0x0c): call   5f1 <unify>        *)
  0x48; 0x85; 0xc0;                         (* a14 (+0x11): test   %rax,%rax          *)
  0x7e; 0x12;                               (* a17 (+0x14): jle    a2b (.Lpos_undo)   *)
  0x48; 0x89; 0xdf;                         (* a19 (+0x16): mov    %rbx,%rdi          *)
  0xe8; 0xb6; 0xfe; 0xff; 0xff;             (* a1c (+0x19): call   8d7 <separated>    *)
  0x48; 0x85; 0xc0;                         (* a21 (+0x1e): test   %rax,%rax          *)
  0x7e; 0x05;                               (* a24 (+0x21): jle    a2b (.Lpos_undo)   *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* a26 (+0x23): mov    $0x1,%eax          *)
  0x49; 0x89; 0xc5;                         (* a2b (+0x28): mov    %rax,%r13          *)
  0x48; 0x89; 0xdf;                         (* a2e (+0x2b): mov    %rbx,%rdi          *)
  0x4c; 0x89; 0xe6;                         (* a31 (+0x2e): mov    %r12,%rsi          *)
  0xe8; 0x28; 0xf6; 0xff; 0xff;             (* a34 (+0x31): call   61 <undo>          *)
  0x4c; 0x89; 0xe8;                         (* a39 (+0x36): mov    %r13,%rax          *)
  0x41; 0x5d;                               (* a3c (+0x39): pop    %r13               *)
  0x41; 0x5c;                               (* a3e (+0x3b): pop    %r12               *)
  0x5b;                                     (* a40 (+0x3d): pop    %rbx               *)
  0xc3                                      (* a41 (+0x3e): ret                       *)
];;

let TCALC_X86_POSSIBLE_EXEC = X86_MK_EXEC_RULE tcalc_x86_possible_mc;;
let BYTES_LOADED_CORE_POSSIBLE =
  prove_core_slice_loaded 0xa03 tcalc_x86_possible_mc;;

let UNDO_SEP_MARK_RESTORES_NTRAIL = prove
 (`!sep_mark (ntrail:int64) ntrail1.
     val (sep_mark:int32) = val ntrail /\ val ntrail <= ntrail1 /\ ntrail1 < 2 EXP 32
     ==> undo_sep_mark sep_mark (val ntrail) = sep_mark /\
         undo_sep_mark (word_zx (word ntrail1:int64):int32) (val ntrail) = sep_mark`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[undo_sep_mark] THENL [
    ASM_REWRITE_TAC[LE_REFL];
    SUBGOAL_THEN `val (word_zx (word ntrail1:int64):int32) = ntrail1` SUBST1_TAC THENL
    [REWRITE_TAC[WORD_ZX_WORD_64_32; VAL_WORD; DIMINDEX_32] THEN
     MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL [
      SUBGOAL_THEN `ntrail1 = val (sep_mark:int32)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[WORD_ZX_WORD_64_32; WORD_VAL];
      FIRST_ASSUM (fun h -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM h]) THEN
      REWRITE_TAC[WORD_VAL]
    ]
  ]);;

(* Pure specification of tcalc_x86_possible:
   runs unify(vm, a, b), if > 0 runs separated(vm) and normalizes > 0 to 1,
   then unconditionally rolls back bind[]/env[]/ntrail/sep_mark to entry mark.
   Returns (rc, seengen', seen_fn', pairgen', pkey_fn', pgen_fn', fuel'). *)
let possible_spec = new_definition
 `possible_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                same_d watch_d usteps a b bind_fn env_fn (ntrail:int64) (sep_mark:int32)
                trail_slot trail_old
                seengen seen_fn pairgen pkey_fn pgen_fn fuel =
    let ures = unify_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                          capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                          usteps a b bind_fn env_fn (val ntrail) trail_slot trail_old
                          seengen seen_fn pairgen pkey_fn pgen_fn fuel in
    let urc = FST ures in
    let bind1 = FST (SND ures) in
    let env1 = FST (SND (SND ures)) in
    let ntrail1 = FST (SND (SND (SND ures))) in
    let tslot1 = FST (SND (SND (SND (SND ures)))) in
    let told1 = FST (SND (SND (SND (SND (SND ures))))) in
    let seengen1 = FST (SND (SND (SND (SND (SND (SND ures)))))) in
    let seen1 = FST (SND (SND (SND (SND (SND (SND (SND ures))))))) in
    let pairgen1 = FST (SND (SND (SND (SND (SND (SND (SND (SND ures)))))))) in
    let pkey1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND ures))))))))) in
    let pgen1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ures)))))))))) in
    let fuel1 = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ures)))))))))) in
    if ival urc <= &0 then
      (urc, seengen1, seen1, pairgen1, pkey1, pgen1, fuel1)
    else
      let sres = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn
                                capbind capenv (deref_d bind1 env1) fuel_en capwork mask
                                (word ntrail1) sep_mark tslot1 told1 watch_hd watch_env_hd
                                ws_diseq ws_next ds_l ds_r ds_live
                                (same_d bind1 env1) (watch_d bind1 env1)
                                pairgen1 pkey1 pgen1 fuel1 in
      let src = FST sres in
      let norm_rc = if ival src <= &0 then src else word 1 in
      (norm_rc, seengen1, seen1, FST (SND (SND sres)), FST (SND (SND (SND sres))),
       FST (SND (SND (SND (SND sres)))), SND (SND (SND (SND (SND sres)))))`;;

let possible_halts = new_definition
 `possible_halts kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                 nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                 nds nws watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                 same_d watch_d usteps a b bind_fn env_fn (ntrail:int64) (sep_mark:int32)
                 trail_slot trail_old
                 seengen seen_fn pairgen pkey_fn pgen_fn fuel <=>
    unify_halts kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                usteps a b bind_fn env_fn (val ntrail) trail_slot trail_old
                seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
    let ures = unify_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                          capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                          usteps a b bind_fn env_fn (val ntrail) trail_slot trail_old
                          seengen seen_fn pairgen pkey_fn pgen_fn fuel in
    let urc = FST ures in
    let bind1 = FST (SND ures) in
    let env1 = FST (SND (SND ures)) in
    let ntrail1 = FST (SND (SND (SND ures))) in
    let tslot1 = FST (SND (SND (SND (SND ures)))) in
    let told1 = FST (SND (SND (SND (SND (SND ures))))) in
    let pairgen1 = FST (SND (SND (SND (SND (SND (SND (SND (SND ures)))))))) in
    let pkey1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND ures))))))))) in
    let pgen1 = FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ures)))))))))) in
    let fuel1 = SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND ures)))))))))) in
    (~(ival urc <= &0)
     ==> vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
                   bind1 env1 argv_fn (deref_d bind1 env1) /\
         separated_halts kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn
                         capbind capenv (deref_d bind1 env1) fuel_en capwork mask nnodes nds nws
                         (word ntrail1) sep_mark tslot1 told1 watch_hd watch_env_hd
                         ws_diseq ws_next ds_l ds_r ds_live
                         (same_d bind1 env1) (watch_d bind1 env1)
                         pairgen1 pkey1 pgen1 fuel1)`;;

(* Nonoverlap bundle for tcalc_x86_possible: combines unify_nonoverlap and
   sep_nonoverlap at stackpointer - 32, plus disjointness of ds/ws/watched/watched_env
   from all unify writable regions. *)
let possible_nonoverlap = new_definition
 `possible_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                      (bind_p:int64) (env_p:int64) (trail:int64)
                      (seen:int64) (work:int64) (pairs:int64)
                      (ds:int64) (ws:int64) (watched:int64) (watched_env:int64)
                      (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
                      (captrail:int64) (capwork:int64) (mask:int64)
                      (nds:num) (nws:num) (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 176), 176) in
    let sp_all = (word_sub stackpointer (word 176), 184) in
    let ntrail_slot = (word_add vm (word 112), 8) in
    let fuel_slot = (word_add vm (word 144), 8) in
    let sgen_slot = (word_add vm (word 168), 4) in
    let pgen_slot = (word_add vm (word 172), 4) in
    let sepm_slot = (word_add vm (word 220), 4) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let trail_r = (trail, 8 * val captrail) in
    let seen_r = (seen, 4 * nnodes) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let ds_r = (ds, 16 * nds) in
    let ws_r = (ws, 8 * nws) in
    let watched_r = (watched, 4 * val capbind) in
    let watchede_r = (watched_env, 4 * val capenv) in
    let code_r = (word pc, 4793) in
    let vm_r = (vm, 232) in
    unify_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                     nnodes nargv capbind capenv captrail capwork mask
                     (word_sub stackpointer (word 32)) /\
    (!nt:int64. val nt <= val captrail
      ==> sep_nonoverlap pc vm nodes argv bind_p env_p work pairs ds ws watched watched_env trail
                         nnodes nargv capbind capenv capwork mask nt nds nws
                         (word_sub stackpointer (word 32))) /\
    nonoverlapping code_r sp_frame /\ nonoverlapping vm_r sp_frame /\
    nonoverlapping sp_all ntrail_slot /\ nonoverlapping sp_all fuel_slot /\
    nonoverlapping sp_all sgen_slot /\ nonoverlapping sp_all pgen_slot /\
    nonoverlapping sp_all sepm_slot /\
    nonoverlapping sp_all bind_r /\ nonoverlapping sp_all env_r /\
    nonoverlapping sp_all trail_r /\ nonoverlapping sp_all seen_r /\
    nonoverlapping sp_all work_r /\ nonoverlapping sp_all pairs_r /\
    nonoverlapping sp_all (nodes, 40 * nnodes) /\ nonoverlapping sp_all (argv, 4 * nargv) /\
    nonoverlapping ds_r sp_frame /\ nonoverlapping ds_r ntrail_slot /\
    nonoverlapping ds_r fuel_slot /\ nonoverlapping ds_r sgen_slot /\
    nonoverlapping ds_r pgen_slot /\ nonoverlapping ds_r sepm_slot /\
    nonoverlapping ds_r bind_r /\ nonoverlapping ds_r env_r /\
    nonoverlapping ds_r trail_r /\ nonoverlapping ds_r seen_r /\
    nonoverlapping ds_r work_r /\ nonoverlapping ds_r pairs_r /\
    nonoverlapping ws_r sp_frame /\ nonoverlapping ws_r ntrail_slot /\
    nonoverlapping ws_r fuel_slot /\ nonoverlapping ws_r sgen_slot /\
    nonoverlapping ws_r pgen_slot /\ nonoverlapping ws_r sepm_slot /\
    nonoverlapping ws_r bind_r /\ nonoverlapping ws_r env_r /\
    nonoverlapping ws_r trail_r /\ nonoverlapping ws_r seen_r /\
    nonoverlapping ws_r work_r /\ nonoverlapping ws_r pairs_r /\
    nonoverlapping watched_r sp_frame /\ nonoverlapping watched_r ntrail_slot /\
    nonoverlapping watched_r fuel_slot /\ nonoverlapping watched_r sgen_slot /\
    nonoverlapping watched_r pgen_slot /\ nonoverlapping watched_r sepm_slot /\
    nonoverlapping watched_r bind_r /\ nonoverlapping watched_r env_r /\
    nonoverlapping watched_r trail_r /\ nonoverlapping watched_r seen_r /\
    nonoverlapping watched_r work_r /\ nonoverlapping watched_r pairs_r /\
    nonoverlapping watchede_r sp_frame /\ nonoverlapping watchede_r ntrail_slot /\
    nonoverlapping watchede_r fuel_slot /\ nonoverlapping watchede_r sgen_slot /\
    nonoverlapping watchede_r pgen_slot /\ nonoverlapping watchede_r sepm_slot /\
    nonoverlapping watchede_r bind_r /\ nonoverlapping watchede_r env_r /\
    nonoverlapping watchede_r trail_r /\ nonoverlapping watchede_r seen_r /\
    nonoverlapping watchede_r work_r /\ nonoverlapping watchede_r pairs_r`;;

let POSSIBLE_NONOVERLAP_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0xa03):int64, 63) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let UNPACK_POSSIBLE_NONOVERLAP_TAC : tactic =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[possible_nonoverlap; unify_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `possible_nonoverlap`)) (concl th))) THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP POSSIBLE_NONOVERLAP_SLICE) th
    then ASSUME_TAC (MATCH_MP POSSIBLE_NONOVERLAP_SLICE th)
    else ALL_TAC) THEN
  TRY (FIRST_ASSUM (fun hp ->
    if is_eq (concl hp) && lhs (concl hp) = `pc + 0xa03`
    then RULE_ASSUM_TAC (fun th -> if concl th = concl hp then th else REWRITE_RULE[hp] th)
    else fail()));;

let TEST64_JLE_EQ = prove
 (`!x:int64. (((val x = 0) \/ ival x < &0) <=> ival x <= &0) /\
             ((ival x < &0 \/ val x = 0) <=> ival x <= &0)`,
  GEN_TAC THEN
  SUBGOAL_THEN `(val (x:int64) = 0) <=> (ival x = &0)` SUBST1_TAC THENL
  [REWRITE_TAC[VAL_EQ_0; GSYM IVAL_EQ_0]; INT_ARITH_TAC]);;

(* Main theorem: tcalc_x86_possible at core offset 0xa03 (63B).
   Composes TCALC_X86_UNIFY_CORRECT, TCALC_X86_SEPARATED_CORRECT, and
   TCALC_X86_UNDO_CORRECT, proving exact restoration of bind[], env[], ntrail, and sep_mark. *)
let TCALC_X86_POSSIBLE_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p trail seen work pairs ds ws watched watched_env
    nnodes nargv capbind capenv captrail capwork mask nds nws
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
    deref_d acyc_d same_d watch_d fuel_en
    usteps a b bind_fn env_fn ntrail sep_mark trail_slot trail_old
    seengen seen_fn pairgen pkey_fn pgen_fn fuel
    stackpointer returnaddress.
     possible_halts kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                    nnodes nargv capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                    nds nws watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                    same_d watch_d usteps a b bind_fn env_fn ntrail sep_mark trail_slot trail_old
                    seengen seen_fn pairgen pkey_fn pgen_fn fuel /\
     val (a:int32) < nnodes /\ val (b:int32) < nnodes /\
     val (sep_mark:int32) = val (ntrail:int64) /\
     val (ntrail:int64) <= val (captrail:int64) /\
     val (captrail:int64) < 2 EXP 32 /\
     val (capbind:int32) < 2 EXP 31 /\ val (capenv:int32) < 2 EXP 31 /\
     (!k:int64. val k < val capbind /\ ~(bind_fn k = word 0) ==> val (bind_fn k) < nnodes) /\
     (!k:int64. val k < val capenv /\ ~(env_fn k = word 0) ==> val (env_fn k) < nnodes) /\
     nnodes < 2 EXP 31 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     4 * val capbind < 2 EXP 64 /\ 4 * val capenv < 2 EXP 64 /\
     8 * val captrail < 2 EXP 64 /\ 4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     possible_nonoverlap pc vm nodes argv bind_p env_p trail seen work pairs
                         ds ws watched watched_env nnodes nargv capbind capenv captrail
                         capwork mask nds nws stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0xa03) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = vm /\
               read ESI s = a /\
               read EDX s = b /\
               read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
               read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes seen_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s)
          (\s. let res = possible_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                       capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                                       watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live
                                       same_d watch_d usteps a b bind_fn env_fn ntrail sep_mark
                                       trail_slot trail_old
                                       seengen seen_fn pairgen pkey_fn pgen_fn fuel in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RAX s = FST res /\
               read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
               read (memory :> bytes32 (word_add vm (word 168))) s = FST (SND res) /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND (SND res))) /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND (SND res))))) /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               trail_mem trail (val ntrail) trail_slot trail_old s /\
               seen_mem seen nnodes (FST (SND (SND res))) s /\
               pairs_mem pairs mask (FST (SND (SND (SND (SND res)))))
                                    (FST (SND (SND (SND (SND (SND res)))))) s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 176), 176);
                      memory :> bytes (word_add vm (word 112), 8);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 168), 4);
                      memory :> bytes (word_add vm (word 172), 4);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (bind_p, 4 * val capbind);
                      memory :> bytes (env_p, 4 * val capenv);
                      memory :> bytes (trail, 8 * val captrail);
                      memory :> bytes (seen, 4 * nnodes);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; possible_spec; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `rbx0:int64` `read RBX` THEN
  GHOST_INTRO_TAC `r12_0:int64` `read R12` THEN
  GHOST_INTRO_TAC `r13_0:int64` `read R13` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBX` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R12` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R13` THEN
  ABBREV_TAC `ures = unify_spec kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                                capbind capenv captrail deref_d acyc_d fuel_en capwork mask
                                usteps a b bind_fn env_fn (val (ntrail:int64)) trail_slot trail_old
                                seengen seen_fn pairgen pkey_fn pgen_fn fuel` THEN
  ABBREV_TUPLE_TAC "ures" ["urc"; "bind1"; "env1"; "ntrail1"; "tslot1"; "told1"; "seengen1"; "seen1"; "pairgen1"; "pkey1"; "pgen1"; "fuel1"] THEN
  (* Sequence 1: after CALL tcalc_x86_unify at pc + 0xa14 *)
  ENSURES_SEQUENCE_TAC `pc + 0xa14`
   `\s. read RSP s = word_sub stackpointer (word 24) /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RBX s = vm /\ read R12 s = ntrail /\ read RAX s = urc /\
        trail_restores capbind capenv (val ntrail) ntrail1 tslot1 told1 bind_fn env_fn bind1 env1 /\
        ntrail1 <= val captrail /\
        (!j. j < val ntrail ==> tslot1 j = trail_slot j /\ told1 j = trail_old j) /\
        read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
        read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
        read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail1 /\
        read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
        read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
        read (memory :> bytes32 (word_add vm (word 168))) s = seengen1 /\
        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen1 /\
        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                   kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
        trail_mem trail ntrail1 tslot1 told1 s /\
        seen_mem seen nnodes seen1 s /\
        pairs_mem pairs mask pkey1 pgen1 s /\
        sep_arrays_mem vm ds ws watched watched_env trail (word ntrail1) nds nws capbind capenv
                       tslot1 told1 watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
  CONJ_TAC THENL [
    (* Prologue + CALL tcalc_x86_unify *)
    ENSURES_SEQUENCE_TAC `pc + 0x5f1`
     `\s. read RSP s = word_sub stackpointer (word 32) /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0xa14) /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RBX s = vm /\ read R12 s = ntrail /\
          read RDI s = vm /\ read ESI s = a /\ read EDX s = b /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          trail_mem trail (val ntrail) trail_slot trail_old s /\
          seen_mem seen nnodes seen_fn s /\
          pairs_mem pairs mask pkey_fn pgen_fn s /\
          sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                         trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_POSSIBLE) THEN
      UNPACK_POSSIBLE_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_p = pc + 0xa03` THEN
      SUBGOAL_THEN `read RIP s0 = word pc_p`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[ADD_CLAUSES] THEN EXPAND_TAC "pc_p" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_POSSIBLE_EXEC (1--6) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC (stack_frame_rews `176`) THEN
      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `176`)) THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_p" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
             check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
           UNIFY_PRESERVE_VM_DAG_TAC THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC TRAIL_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           X_GEN_TAC `j:num` THEN DISCH_TAC THEN
           SUBGOAL_THEN `8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
             STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
             check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
           REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
           SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
           PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
           SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
           [UNDISCH_TAC `val (sl:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN
           REPEAT CONJ_TAC THEN
           TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
           TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
           TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
           TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                SUBGOAL_THEN `8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
                  STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
           TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
           TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
           TRY (X_GEN_TAC `wi:int32` THEN DISCH_TAC THEN
                SUBGOAL_THEN `8 * val (wi:int32) + 4 <= 8 * nws /\ (8 * val wi + 4) + 4 <= 8 * nws` STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
           TRY (X_GEN_TAC `didx:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                SUBGOAL_THEN `16 * val (didx:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN NO_TAC) THEN
      TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);
      (* Compositional CALL to TCALC_X86_UNIFY_CORRECT *)
      MP_TAC (SPECL
        [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
         `trail:int64`; `seen:int64`; `work:int64`; `pairs:int64`;
         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `captrail:int64`;
         `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
         `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
         `deref_d:(int64->int32)->(int64->int32)->int32->num`;
         `acyc_d:(int64->int32)->(int64->int32)->num->num`;
         `fuel_en:int32`; `sep_mark:int32`; `usteps:num`; `a:int32`; `b:int32`;
         `bind_fn:int64->int32`; `env_fn:int64->int32`; `val (ntrail:int64)`;
         `trail_slot:num->int32`; `trail_old:num->int32`;
         `seengen:int32`; `seen_fn:int32->int32`; `pairgen:int32`;
         `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`;
         `word_sub (stackpointer:int64) (word 32)`; `word (pc + 0xa14):int64`]
        TCALC_X86_UNIFY_CORRECT) THEN
      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[possible_halts; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `possible_halts`)) (concl th))) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[possible_nonoverlap; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `possible_nonoverlap`)) (concl th))) THEN
        ASM_REWRITE_TAC[LE_REFL];
        DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
          let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
        UNPACK_POSSIBLE_NONOVERLAP_TAC THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[WORD_VAL];
          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 32)) (word 144) =
                        word_sub stackpointer (word 176)` SUBST1_TAC THENL
          [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `176`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 32)) (word 144) =
                        word_sub stackpointer (word 176)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
          [CONV_TAC WORD_RULE; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          REWRITE_TAC (stack_frame_rews `176`) THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `176`)) THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
          TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[sep_arrays_mem; LET_DEF; LET_END_DEF] THEN
               FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
                 check (fun th -> can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
               FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[trail_mem] o
                 check (fun th -> can (find_term ((=) `trail_mem`)) (concl th))) THEN
               SUBGOAL_THEN `val (word ntrail1:int64) = ntrail1` SUBST1_TAC THENL
               [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
               REPEAT CONJ_TAC THEN
               TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `wi:int32` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `8 * val (wi:int32) + 4 <= 8 * nws /\ (8 * val wi + 4) + 4 <= 8 * nws`
                      STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
               TRY (X_GEN_TAC `didx:int32` THEN DISCH_TAC THEN
                    SUBGOAL_THEN `16 * val (didx:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                    REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN NO_TAC)
        ]
      ]
    ];
    (* Sequence 2: branch on ival urc <= &0, call separated if > 0 + normalize 2 -> 1 -> land at pc + 0xa2b (.Lpos_undo) *)
    ABBREV_TAC `sres = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn
                                      capbind capenv (deref_d bind1 env1) fuel_en capwork mask
                                      (word ntrail1) sep_mark tslot1 told1 watch_hd watch_env_hd
                                      ws_diseq ws_next ds_l ds_r ds_live
                                      (same_d bind1 env1) (watch_d bind1 env1)
                                      pairgen1 pkey1 pgen1 fuel1` THEN
    ABBREV_TUPLE_TAC "sres" ["s_rc"; "s_sepm"; "s_pgen"; "s_pkey"; "s_pgarr"; "s_fuel"] THEN
    ABBREV_TAC `norm_src:int64 = if ival (s_rc:int64) <= &0 then s_rc else word 1` THEN
    ABBREV_TAC `final_rc:int64 = if ival (urc:int64) <= &0 then urc else norm_src` THEN
    ABBREV_TAC `final_sepm:int32 = if ival (urc:int64) <= &0 then sep_mark else s_sepm` THEN
    ABBREV_TAC `final_pgen:int32 = if ival (urc:int64) <= &0 then pairgen1 else s_pgen` THEN
    ABBREV_TAC `final_pkey:int64->int64 = if ival (urc:int64) <= &0 then pkey1 else s_pkey` THEN
    ABBREV_TAC `final_pgarr:int64->int32 = if ival (urc:int64) <= &0 then pgen1 else s_pgarr` THEN
    ABBREV_TAC `final_fuel:int64 = if ival (urc:int64) <= &0 then fuel1 else s_fuel` THEN
    SUBGOAL_THEN `s_sepm:int32 = sep_mark \/ s_sepm = word_zx (word ntrail1:int64)` ASSUME_TAC THENL
    [EXPAND_TAC "s_sepm" THEN EXPAND_TAC "sres" THEN
     REWRITE_TAC[separated_spec; LET_DEF; LET_END_DEF] THEN MATCH_ACCEPT_TAC SEPARATED_SEP_MARK_CASES; ALL_TAC] THEN
    ENSURES_SEQUENCE_TAC `pc + 0xa2b`
     `\s. read RSP s = word_sub stackpointer (word 24) /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read RBX s = vm /\ read R12 s = ntrail /\ read RAX s = final_rc /\
          trail_restores capbind capenv (val ntrail) ntrail1 tslot1 told1 bind_fn env_fn bind1 env1 /\
          ntrail1 <= val captrail /\
          (!j. j < val ntrail ==> tslot1 j = trail_slot j /\ told1 j = trail_old j) /\
          read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
          read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail1 /\
          read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = final_fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen1 /\
          read (memory :> bytes32 (word_add vm (word 172))) s = final_pgen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes32 (word_add vm (word 220))) s = final_sepm /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
          trail_mem trail ntrail1 tslot1 told1 s /\
          seen_mem seen nnodes seen1 s /\
          pairs_mem pairs mask final_pkey final_pgarr s /\
          sep_arrays_mem vm ds ws watched watched_env trail (word ntrail1) nds nws capbind capenv
                         tslot1 told1 watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
    CONJ_TAC THENL [
      ASM_CASES_TAC `ival (urc:int64) <= &0` THENL [
        (* urc <= 0: jle taken directly to pc + 0xa2b *)
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_POSSIBLE) THEN
        ABBREV_TAC `pc_p = pc + 0xa03` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_p + 0x11)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_p" THEN REWRITE_TAC[ARITH_RULE `(pc + 2563) + 17 = pc + 2580`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_POSSIBLE_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN
        MAP_EVERY UNABBREV_TAC ["final_rc"; "final_sepm"; "final_pgen"; "final_pkey"; "final_pgarr"; "final_fuel"] THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_p" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
             [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
              FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
                     MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
                     MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM] THEN
              EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]] THEN NO_TAC);
        (* urc > 0: CALL tcalc_x86_separated -> pc + 0xa21 -> normalize > 0 to 1 -> pc + 0xa2b *)
        ENSURES_SEQUENCE_TAC `pc + 0xa21`
         `\s. read RSP s = word_sub stackpointer (word 24) /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read RBX s = vm /\ read R12 s = ntrail /\ read RAX s = s_rc /\
              trail_restores capbind capenv (val ntrail) ntrail1 tslot1 told1 bind_fn env_fn bind1 env1 /\
              ntrail1 <= val captrail /\
              (!j. j < val ntrail ==> tslot1 j = trail_slot j /\ told1 j = trail_old j) /\
              read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
              read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail1 /\
              read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = s_fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 168))) s = seengen1 /\
              read (memory :> bytes32 (word_add vm (word 172))) s = s_pgen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 220))) s = s_sepm /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
              trail_mem trail ntrail1 tslot1 told1 s /\
              seen_mem seen nnodes seen1 s /\
              pairs_mem pairs mask s_pkey s_pgarr s /\
              sep_arrays_mem vm ds ws watched watched_env trail (word ntrail1) nds nws capbind capenv
                             tslot1 told1 watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc + 0x8d7`
           `\s. read RSP s = word_sub stackpointer (word 32) /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0xa21) /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RBX s = vm /\ read R12 s = ntrail /\ read RDI s = vm /\
                trail_restores capbind capenv (val ntrail) ntrail1 tslot1 told1 bind_fn env_fn bind1 env1 /\
                ntrail1 <= val captrail /\
                (!j. j < val ntrail ==> tslot1 j = trail_slot j /\ told1 j = trail_old j) /\
                read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
                read (memory :> bytes64 (word_add vm (word 40))) s = seen /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail1 /\
                read (memory :> bytes64 (word_add vm (word 120))) s = captrail /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel1 /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 168))) s = seengen1 /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pairgen1 /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
                trail_mem trail ntrail1 tslot1 told1 s /\
                seen_mem seen nnodes seen1 s /\
                pairs_mem pairs mask pkey1 pgen1 s /\
                sep_arrays_mem vm ds ws watched watched_env trail (word ntrail1) nds nws capbind capenv
                               tslot1 told1 watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_POSSIBLE) THEN
            UNPACK_POSSIBLE_NONOVERLAP_TAC THEN
            ABBREV_TAC `pc_p = pc + 0xa03` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_p + 0x11)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_p" THEN REWRITE_TAC[ARITH_RULE `(pc + 2563) + 17 = pc + 2580`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_POSSIBLE_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
            X86_STEPS_TAC TCALC_X86_POSSIBLE_EXEC [3] THEN
            X86_STEP_NORM_TAC TCALC_X86_POSSIBLE_EXEC 4 THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REWRITE_TAC (stack_frame_rews `176`) THEN
            RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `176`)) THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_p" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                   check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                 UNIFY_PRESERVE_VM_DAG_TAC THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC TRAIL_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                 X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                 SUBGOAL_THEN `8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
                   STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                 CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
                   check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
                 REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                 SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                 PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
            TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                 X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                 SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                 [UNDISCH_TAC `val (sl:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
                 CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
            TRY (SUBGOAL_THEN `val (word ntrail1:int64) = ntrail1` ASSUME_TAC THENL
                 [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                 MATCH_MP_TAC SEP_ARRAYS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN
                 REPEAT CONJ_TAC THEN
                 TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                 TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                 TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                 TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                      SUBGOAL_THEN `8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
                        STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                      CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                 TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                      SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                      PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                 TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                      SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                      PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                 TRY (X_GEN_TAC `wi:int32` THEN DISCH_TAC THEN
                      SUBGOAL_THEN `8 * val (wi:int32) + 4 <= 8 * nws /\ (8 * val wi + 4) + 4 <= 8 * nws` STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                      CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                 TRY (X_GEN_TAC `didx:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                      SUBGOAL_THEN `16 * val (didx:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                      REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN NO_TAC) THEN
            TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);
            (* Compositional CALL to TCALC_X86_SEPARATED_CORRECT *)
            MATCH_MP_TAC (SPEC `ntrail1 <= val (captrail:int64)`
              (prove (`!A P Q R. (A ==> ensures x86 P Q R) /\ (!s. P s ==> A) ==> ensures x86 P Q R`,
                      REWRITE_TAC[ensures] THEN MESON_TAC[]))) THEN
            CONJ_TAC THENL [
              DISCH_THEN (fun hnt ->
                ASSUME_TAC hnt THEN
                SUBGOAL_THEN `val (word ntrail1:int64) = ntrail1` ASSUME_TAC THENL
                [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                MP_TAC (SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
                   `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
                   `word ntrail1:int64`; `nds:num`; `nws:num`;
                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                   `val_fn:int32->int64`; `bind1:int64->int32`; `env1:int64->int32`; `argv_fn:int32->int32`;
                   `(deref_d:(int64->int32)->(int64->int32)->int32->num) bind1 env1`;
                   `tslot1:num->int32`; `told1:num->int32`; `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                   `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                   `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                   `(same_d:(int64->int32)->(int64->int32)->int32->int32->num) bind1 env1`;
                   `(watch_d:(int64->int32)->(int64->int32)->num->num) bind1 env1`;
                   `fuel_en:int32`; `sep_mark:int32`; `pairgen1:int32`; `pkey1:int64->int64`; `pgen1:int64->int32`; `fuel1:int64`;
                   `word_sub (stackpointer:int64) (word 32)`; `word (pc + 0xa21):int64`]
                  TCALC_X86_SEPARATED_CORRECT) THEN
                REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                ANTS_TAC THENL [
                  FIRST_ASSUM (MP_TAC o REWRITE_RULE[possible_halts; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `possible_halts`)) (concl th))) THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[possible_nonoverlap; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `possible_nonoverlap`)) (concl th))) THEN
                  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
                  REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN SAFE_ARITH_TAC;
                  DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                    let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                    MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                  UNPACK_POSSIBLE_NONOVERLAP_TAC THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                    SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 32)) (word 128) =
                                  word_sub stackpointer (word 160)` SUBST1_TAC THENL
                    [CONV_TAC WORD_RULE; REWRITE_TAC (stack_frame_rews `176`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC];
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 32)) (word 128) =
                                  word_sub stackpointer (word 160)` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL
                    [CONV_TAC WORD_RULE; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN
                    REWRITE_TAC (stack_frame_rews `176`) THEN
                    RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `176`)) THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
                    TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                           check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                         UNIFY_PRESERVE_VM_DAG_TAC THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC TRAIL_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                         X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                         SUBGOAL_THEN `8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
                           STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                         CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                    TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
                           check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
                         REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                         SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                         PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN
                         REPEAT CONJ_TAC THEN
                         TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                         TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                         TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                         TRY (X_GEN_TAC `j_p:num` THEN DISCH_TAC THEN
                              SUBGOAL_THEN `8 * j_p + 4 <= 8 * val (captrail:int64) /\ (8 * j_p + 4) + 4 <= 8 * val captrail`
                                STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                              CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                         TRY (X_GEN_TAC `v_p:int32` THEN DISCH_TAC THEN
                              SUBGOAL_THEN `4 * val (v_p:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                              PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                         TRY (X_GEN_TAC `v_p:int32` THEN DISCH_TAC THEN
                              SUBGOAL_THEN `4 * val (v_p:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                              PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                         TRY (X_GEN_TAC `wi_p:int32` THEN DISCH_TAC THEN
                              SUBGOAL_THEN `8 * val (wi_p:int32) + 4 <= 8 * nws /\ (8 * val wi_p + 4) + 4 <= 8 * nws` STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                              CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                         TRY (X_GEN_TAC `didx_p:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                              SUBGOAL_THEN `16 * val (didx_p:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                              REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN NO_TAC)
                  ]
                ]);
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN SIMP_TAC[]
            ]
          ];
          (* Normalize s_rc > 0 -> 1 at pc + 0xa21 -> pc + 0xa2b *)
          ASM_CASES_TAC `ival (s_rc:int64) <= &0` THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_POSSIBLE) THEN
            ABBREV_TAC `pc_p = pc + 0xa03` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_p + 0x1e)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_p" THEN REWRITE_TAC[ARITH_RULE `(pc + 2563) + 30 = pc + 2593`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_POSSIBLE_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
            ENSURES_FINAL_STATE_TAC THEN
            MAP_EVERY UNABBREV_TAC ["final_rc"; "norm_src"; "final_sepm"; "final_pgen"; "final_pkey"; "final_pgarr"; "final_fuel"] THEN
            ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_p" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (SUBGOAL_THEN `read memory s2 = read memory s0` ASSUME_TAC THENL
                 [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                  FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
                         MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
                         MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM] THEN
                  EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]] THEN NO_TAC);
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_POSSIBLE) THEN
            ABBREV_TAC `pc_p = pc + 0xa03` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_p + 0x1e)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_p" THEN REWRITE_TAC[ARITH_RULE `(pc + 2563) + 30 = pc + 2593`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_POSSIBLE_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0; TEST64_JLE_EQ] THEN
            X86_STEPS_TAC TCALC_X86_POSSIBLE_EXEC [3] THEN
            ENSURES_FINAL_STATE_TAC THEN
            MAP_EVERY UNABBREV_TAC ["final_rc"; "norm_src"; "final_sepm"; "final_pgen"; "final_pkey"; "final_pgarr"; "final_fuel"] THEN
            ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_p" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (SUBGOAL_THEN `read memory s3 = read memory s0` ASSUME_TAC THENL
                 [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                  FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
                         MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
                         MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM] THEN
                  EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]] THEN NO_TAC)
          ]
        ]
      ];
    (* Sequence 3: unconditional rollback via CALL tcalc_x86_undo(vm, ntrail) + epilogue *)
    ENSURES_SEQUENCE_TAC `pc + 0xa39`
     `\s. read RSP s = word_sub stackpointer (word 24) /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read R13 s = final_rc /\
          read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
          read (memory :> bytes32 (word_add vm (word 168))) s = seengen1 /\
          read (memory :> bytes32 (word_add vm (word 172))) s = final_pgen /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          read (memory :> bytes64 (word_add vm (word 144))) s = final_fuel /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          trail_mem trail (val ntrail) trail_slot trail_old s /\
          seen_mem seen nnodes seen1 s /\
          pairs_mem pairs mask final_pkey final_pgarr s /\
          sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                         trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
    CONJ_TAC THENL [
      ENSURES_SEQUENCE_TAC `pc + 0x61`
       `\s. read RSP s = word_sub stackpointer (word 32) /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = word (pc + 0xa39) /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = vm /\ read RSI s = ntrail /\ read R13 s = final_rc /\
            trail_restores capbind capenv (val ntrail) ntrail1 tslot1 told1 bind_fn env_fn bind1 env1 /\
            ntrail1 <= val (captrail:int64) /\
            (!j. j < val ntrail ==> tslot1 j = trail_slot j /\ told1 j = trail_old j) /\
            read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
            read (memory :> bytes64 (word_add vm (word 112))) s = word ntrail1 /\
            read (memory :> bytes32 (word_add vm (word 168))) s = seengen1 /\
            read (memory :> bytes32 (word_add vm (word 172))) s = final_pgen /\
            read (memory :> bytes32 (word_add vm (word 220))) s = final_sepm /\
            read (memory :> bytes64 (word_add vm (word 144))) s = final_fuel /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind1 env1 argv_fn s /\
            trail_mem trail ntrail1 tslot1 told1 s /\
            seen_mem seen nnodes seen1 s /\
            pairs_mem pairs mask final_pkey final_pgarr s /\
            sep_arrays_mem vm ds ws watched watched_env trail (word ntrail1) nds nws capbind capenv
                           tslot1 told1 watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_POSSIBLE) THEN
        UNPACK_POSSIBLE_NONOVERLAP_TAC THEN
        ABBREV_TAC `pc_p = pc + 0xa03` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_p + 0x28)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_p" THEN REWRITE_TAC[ARITH_RULE `(pc + 2563) + 40 = pc + 2603`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_POSSIBLE_EXEC (1--3) THEN
        X86_STEP_NORM_TAC TCALC_X86_POSSIBLE_EXEC 4 THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC (stack_frame_rews `176`) THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `176`)) THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_p" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
             UNIFY_PRESERVE_VM_DAG_TAC THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC TRAIL_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
             X_GEN_TAC `j:num` THEN DISCH_TAC THEN
             SUBGOAL_THEN `8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
               STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
               check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
             REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
             X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
             SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
             [UNDISCH_TAC `val (sl:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
        TRY (SUBGOAL_THEN `val (word ntrail1:int64) = ntrail1` ASSUME_TAC THENL
             [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
             MATCH_MP_TAC SEP_ARRAYS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN
             REPEAT CONJ_TAC THEN
             TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
             TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
             TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
             TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                  SUBGOAL_THEN `8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
                    STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                  CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
             TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                  SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                  PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
             TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                  SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                  PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
             TRY (X_GEN_TAC `wi:int32` THEN DISCH_TAC THEN
                  SUBGOAL_THEN `8 * val (wi:int32) + 4 <= 8 * nws /\ (8 * val wi + 4) + 4 <= 8 * nws` STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                  CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
             TRY (X_GEN_TAC `didx:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                  SUBGOAL_THEN `16 * val (didx:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                  REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN NO_TAC) THEN
        TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);
        (* Compositional CALL to TCALC_X86_UNDO_CORRECT *)
        HOIST_PURE_PRE_MATCH_TAC THEN
        CONJ_TAC THENL [
          DISCH_THEN STRIP_ASSUME_TAC THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[trail_restores] o
            check (fun th -> can (find_term ((=) `trail_restores`)) (concl th))) THEN
          UNPACK_POSSIBLE_NONOVERLAP_TAC THEN
          MP_TAC (SPECL [`pc + 0x61`; `vm:int64`; `trail:int64`; `bind_p:int64`; `env_p:int64`;
                         `val (ntrail:int64)`; `ntrail1:num`; `val (capbind:int32)`; `val (capenv:int32)`;
                         `tslot1:num->int32`; `told1:num->int32`;
                         `\v:num. (bind1:int64->int32) (word v)`;
                         `\v:num. (env1:int64->int32) (word v)`;
                         `final_sepm:int32`;
                         `word_sub (stackpointer:int64) (word 32)`; `word (pc + 0xa39):int64`]
                        TCALC_X86_UNDO_CORRECT) THEN
          REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          ANTS_TAC THENL [
            SUBGOAL_THEN `8 * ntrail1 <= 8 * val (captrail:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            REPEAT CONJ_TAC THEN TRY SAFE_ARITH_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
            STACK_NONOVERLAPPING_TAC `176`;
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[WORD_VAL] THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
              FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[trail_mem] o
                check (fun th -> can (find_term ((=) `trail_mem`)) (concl th))) THEN
              REPEAT CONJ_TAC THENL [
                FIRST_ASSUM (ACCEPT_TAC o MATCH_MP BYTES_LOADED_CORE_UNDO);
                ASM_REWRITE_TAC[];
                ASM_REWRITE_TAC[];
                X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
                X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
                SUBGOAL_THEN `val (word v:int64) = v` (fun h ->
                  FIRST_ASSUM (fun th ->
                    if is_forall (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th) &&
                       can (find_term ((=) `s:x86state`)) (concl th)
                    then MATCH_MP_TAC (REWRITE_RULE[h] (SPEC `word v:int64` th))
                    else fail()) THEN ASM_REWRITE_TAC[]) THEN
                REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
                X_GEN_TAC `v:num` THEN DISCH_TAC THEN BETA_TAC THEN
                SUBGOAL_THEN `val (word v:int64) = v` (fun h ->
                  FIRST_ASSUM (fun th ->
                    if is_forall (concl th) && can (find_term ((=) `env_p:int64`)) (concl th) &&
                       can (find_term ((=) `s:x86state`)) (concl th)
                    then MATCH_MP_TAC (REWRITE_RULE[h] (SPEC `word v:int64` th))
                    else fail()) THEN ASM_REWRITE_TAC[]) THEN
                REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
              ];
              REWRITE_TAC (stack_frame_rews `176`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              SUBGOAL_THEN `MIN (val (ntrail:int64)) ntrail1 = val ntrail` SUBST_ALL_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
              SUBGOAL_THEN `undo_sep_mark final_sepm (val (ntrail:int64)) = sep_mark` SUBST_ALL_TAC THENL
              [MP_TAC (SPECL [`sep_mark:int32`; `ntrail:int64`; `ntrail1:num`] UNDO_SEP_MARK_RESTORES_NTRAIL) THEN
               ANTS_TAC THENL [SAFE_ARITH_TAC; STRIP_TAC] THEN
               UNABBREV_TAC "final_sepm" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
               UNDISCH_TAC `s_sepm:int32 = sep_mark \/ s_sepm = word_zx (word ntrail1:int64)` THEN
               STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_VAL]) THEN
              ASM_REWRITE_TAC[WORD_VAL] THEN
              REWRITE_TAC (stack_frame_rews `176`) THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `176`)) THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
              TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                     check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                   REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
                   REPEAT CONJ_TAC THEN TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THENL [
                     X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                     SUBGOAL_THEN `40 * val (w:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                     REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[];
                     X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
                     FIRST_X_ASSUM (fun th ->
                       if is_forall (concl th) && can (find_term ((=) `bind_p:int64`)) (concl th) &&
                          can (find_term ((=) `s1:x86state`)) (concl th)
                       then MP_TAC (SPEC `val (k:int64)` th) else fail()) THEN ANTS_TAC THENL
                     [ASM_REWRITE_TAC[]; REWRITE_TAC[WORD_VAL] THEN ASM_SIMP_TAC[]];
                     X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
                     FIRST_X_ASSUM (fun th ->
                       if is_forall (concl th) && can (find_term ((=) `env_p:int64`)) (concl th) &&
                          can (find_term ((=) `s1:x86state`)) (concl th)
                       then MP_TAC (SPEC `val (k:int64)` th) else fail()) THEN ANTS_TAC THENL
                     [ASM_REWRITE_TAC[]; REWRITE_TAC[WORD_VAL] THEN ASM_SIMP_TAC[]];
                     X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
                     SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
                   ] THEN NO_TAC) THEN
              TRY (REWRITE_TAC[trail_mem] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                   SUBGOAL_THEN `j < ntrail1 /\ 8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
                     STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[trail_mem] o
                     check (fun th -> can (find_term ((=) `trail_mem`)) (concl th))) THEN
                   ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[seen_mem] o
                     check (fun th -> can (find_term ((=) `seen_mem`)) (concl th))) THEN
                   REWRITE_TAC[seen_mem] THEN X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
                   SUBGOAL_THEN `4 * val (w:int32) + 4 <= 4 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                   X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                   SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                   [UNDISCH_TAC `val (sl:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
                   CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
              TRY (REWRITE_TAC[sep_arrays_mem; LET_DEF; LET_END_DEF] THEN
                   FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
                     check (fun th -> can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
                   FIRST_ASSUM (ASSUME_TAC o REWRITE_RULE[trail_mem] o
                     check (fun th -> can (find_term ((=) `trail_mem`)) (concl th))) THEN
                   REPEAT CONJ_TAC THEN
                   TRY (ASM_SIMP_TAC[WORD_VAL] THEN NO_TAC) THEN
                   TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                   TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                        SUBGOAL_THEN `j < ntrail1 /\ 8 * j + 4 <= 8 * val (captrail:int64) /\ (8 * j + 4) + 4 <= 8 * val captrail`
                          STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                        CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                   TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                        SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                   TRY (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN
                        SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                   TRY (X_GEN_TAC `wi:int32` THEN DISCH_TAC THEN
                        SUBGOAL_THEN `8 * val (wi:int32) + 4 <= 8 * nws /\ (8 * val wi + 4) + 4 <= 8 * nws` STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                        CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                   TRY (X_GEN_TAC `didx:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                        SUBGOAL_THEN `16 * val (didx:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                        REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN NO_TAC)
            ]
          ];
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN SIMP_TAC[]
        ]
      ];
      (* Epilogue at pc + 0xa39: mov %r13,%rax; pop r13,r12,rbx; ret *)
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_POSSIBLE) THEN
      ABBREV_TAC `pc_p = pc + 0xa03` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_p + 0x36)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_p" THEN REWRITE_TAC[ARITH_RULE `(pc + 2563) + 54 = pc + 2617`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_POSSIBLE_EXEC (1--5) THEN
      ENSURES_FINAL_STATE_TAC THEN
      MAP_EVERY UNABBREV_TAC ["final_rc"; "norm_src"; "final_sepm"; "final_pgen"; "final_pkey"; "final_pgarr"; "final_fuel"] THEN
      ASM_CASES_TAC `ival (urc:int64) <= &0` THEN
      FIRST_ASSUM (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h]) THEN REWRITE_TAC[h]) THEN
      ASM_REWRITE_TAC[FST; SND] THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
      TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (SUBGOAL_THEN `read memory s5 = read memory s0` ASSUME_TAC THENL
           [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
            FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC TRAIL_MEM_EQ_MEM;
                   MATCH_MP_TAC SEEN_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
                   MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM] THEN
            EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]] THEN NO_TAC)
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_POSSIBLE_CORRECT (off=0xa03, 63B, unify + separated + 2->1 normalization + unconditional value-trail undo) + core ELF link\n";;
