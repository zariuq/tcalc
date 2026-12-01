(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_watch_push               *)
(* Target: build/tcalc_x86_ext.o, section .text slice [0x030f .. 0x03a7)     *)
(* Verifies reversible watch-list prepend over watched[] / watched_env[],    *)
(* head deduplication no-op, capacity guards (TC_NEED_WTRAIL=-11,            *)
(* TC_NEED_WS=-10), and atomic wtrail/ws/head_ptr/counter updates.           *)
(* ========================================================================= *)

let tcalc_x86_watch_push_mc =
  assert_elf_slice "tcalc_x86_watch_push_mc" tcalc_x86_core_object 0x030f
[
  0x89; 0xf1;                               (* 30f (+0x000): mov    %esi,%ecx            *)
  0xf7; 0xc1; 0x00; 0x00; 0x00; 0x80;       (* 311 (+0x002): test   $0x80000000,%ecx     *)
  0x75; 0x06;                               (* 317 (+0x008): jne    31f (+0x010)         *)
  0x4c; 0x8b; 0x47; 0x50;                   (* 319 (+0x00a): mov    0x50(%rdi),%r8       *)
  0xeb; 0x0a;                               (* 31d (+0x00e): jmp    329 (+0x01a)         *)
  0x81; 0xe1; 0xff; 0xff; 0xff; 0x7f;       (* 31f (+0x010): and    $0x7fffffff,%ecx     *)
  0x4c; 0x8b; 0x47; 0x58;                   (* 325 (+0x016): mov    0x58(%rdi),%r8       *)
  0x4d; 0x8d; 0x04; 0x88;                   (* 329 (+0x01a): lea    (%r8,%rcx,4),%r8     *)
  0x45; 0x8b; 0x08;                         (* 32d (+0x01e): mov    (%r8),%r9d           *)
  0x41; 0x83; 0xf9; 0xff;                   (* 330 (+0x021): cmp    $0xffffffff,%r9d     *)
  0x74; 0x0a;                               (* 334 (+0x025): je     340 (+0x031)         *)
  0x48; 0x8b; 0x47; 0x48;                   (* 336 (+0x027): mov    0x48(%rdi),%rax      *)
  0x42; 0x3b; 0x14; 0xc8;                   (* 33a (+0x02b): cmp    (%rax,%r9,8),%edx    *)
  0x74; 0x51;                               (* 33e (+0x02f): je     391 (+0x082)         *)
  0x4c; 0x8b; 0x97; 0x90; 0x00; 0x00; 0x00; (* 340 (+0x031): mov    0x90(%rdi),%r10      *)
  0x4c; 0x3b; 0x97; 0x98; 0x00; 0x00; 0x00; (* 347 (+0x038): cmp    0x98(%rdi),%r10      *)
  0x73; 0x47;                               (* 34e (+0x03f): jae    397 (+0x088)         *)
  0x4c; 0x8b; 0x9f; 0x80; 0x00; 0x00; 0x00; (* 350 (+0x041): mov    0x80(%rdi),%r11      *)
  0x4c; 0x3b; 0x9f; 0x88; 0x00; 0x00; 0x00; (* 357 (+0x048): cmp    0x88(%rdi),%r11      *)
  0x73; 0x3f;                               (* 35e (+0x04f): jae    39f (+0x090)         *)
  0x48; 0x8b; 0x47; 0x60;                   (* 360 (+0x051): mov    0x60(%rdi),%rax      *)
  0x42; 0x89; 0x34; 0xd0;                   (* 364 (+0x055): mov    %esi,(%rax,%r10,8)   *)
  0x46; 0x89; 0x4c; 0xd0; 0x04;             (* 368 (+0x059): mov    %r9d,0x4(%rax,%r10,8)*)
  0x49; 0xff; 0xc2;                         (* 36d (+0x05e): inc    %r10                 *)
  0x4c; 0x89; 0x97; 0x90; 0x00; 0x00; 0x00; (* 370 (+0x061): mov    %r10,0x90(%rdi)      *)
  0x48; 0x8b; 0x47; 0x48;                   (* 377 (+0x068): mov    0x48(%rdi),%rax      *)
  0x42; 0x89; 0x14; 0xd8;                   (* 37b (+0x06c): mov    %edx,(%rax,%r11,8)   *)
  0x46; 0x89; 0x4c; 0xd8; 0x04;             (* 37f (+0x070): mov    %r9d,0x4(%rax,%r11,8)*)
  0x45; 0x89; 0x18;                         (* 384 (+0x075): mov    %r11d,(%r8)          *)
  0x49; 0xff; 0xc3;                         (* 387 (+0x078): inc    %r11                 *)
  0x4c; 0x89; 0x9f; 0x80; 0x00; 0x00; 0x00; (* 38a (+0x07b): mov    %r11,0x80(%rdi)      *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 391 (+0x082): mov    $0x1,%eax            *)
  0xc3;                                     (* 396 (+0x087): ret                         *)
  0x48; 0xc7; 0xc0; 0xf5; 0xff; 0xff; 0xff; (* 397 (+0x088): mov    $-11,%rax            *)
  0xc3;                                     (* 39e (+0x08f): ret                         *)
  0x48; 0xc7; 0xc0; 0xf6; 0xff; 0xff; 0xff; (* 39f (+0x090): mov    $-10,%rax            *)
  0xc3                                      (* 3a6 (+0x097): ret                         *)
];;

let TCALC_X86_WATCH_PUSH_EXEC = X86_MK_EXEC_RULE tcalc_x86_watch_push_mc;;
let BYTES_LOADED_EXT_WATCH_PUSH =
  prove_ext_slice_loaded 0x030f tcalc_x86_watch_push_mc;;

(* Mutable watch-buffer state in tr_x86_ext_vm: watched[], watched_env[], ws[], wtrail[]. *)
let ext_watch_mem = new_definition
 `ext_watch_mem (ext:int64) (ws:int64) (watched:int64) (watched_env:int64) (wtrail:int64)
                (capbind:num) (capenv:num) (capws:int64) (capwtrail:int64)
                (nws:int64) (nwtrail:int64)
                (watch_hd:int32->int32) (watch_env_hd:int32->int32)
                (ws_diseq:int32->int32) (ws_next:int32->int32)
                (wt_key:num->int32) (wt_old:num->int32) (s:x86state) <=>
    read (memory :> bytes64 (word_add ext (word 72))) s = ws /\
    read (memory :> bytes64 (word_add ext (word 80))) s = watched /\
    read (memory :> bytes64 (word_add ext (word 88))) s = watched_env /\
    read (memory :> bytes64 (word_add ext (word 96))) s = wtrail /\
    read (memory :> bytes64 (word_add ext (word 128))) s = nws /\
    read (memory :> bytes64 (word_add ext (word 136))) s = capws /\
    read (memory :> bytes64 (word_add ext (word 144))) s = nwtrail /\
    read (memory :> bytes64 (word_add ext (word 152))) s = capwtrail /\
    (!v:int32. val v < capbind
      ==> read (memory :> bytes32 (word_add watched (word (4 * val v)))) s = watch_hd v) /\
    (!v:int32. val v < capenv
      ==> read (memory :> bytes32 (word_add watched_env (word (4 * val v)))) s = watch_env_hd v) /\
    (!wi:int32. val wi < val nws
      ==> read (memory :> bytes32 (word_add ws (word (8 * val wi)))) s = ws_diseq wi /\
          read (memory :> bytes32 (word_add ws (word (8 * val wi + 4)))) s = ws_next wi) /\
    (!j:num. j < val nwtrail
      ==> read (memory :> bytes32 (word_add wtrail (word (8 * j)))) s = wt_key j /\
          read (memory :> bytes32 (word_add wtrail (word (8 * j + 4)))) s = wt_old j)`;;

let watch_push_spec = new_definition
 `watch_push_spec (capws:int64) (capwtrail:int64) (nws:int64) (nwtrail:int64)
                  (watch_hd:int32->int32) (watch_env_hd:int32->int32)
                  (ws_diseq:int32->int32) (ws_next:int32->int32)
                  (wt_key:num->int32) (wt_old:num->int32)
                  (key:int32) (diseq:int32) =
    let is_loc = bit 31 key in
    let idx = if is_loc then word_and key (word 0x7fffffff) else key in
    let old_hd = if is_loc then watch_env_hd idx else watch_hd idx in
    if ~(old_hd = word 0xffffffff) /\ ws_diseq old_hd = diseq then
      (word 1:int64, nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
    else if val capwtrail <= val nwtrail then
      (word 0xfffffffffffffff5:int64, nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
    else if val capws <= val nws then
      (word 0xfffffffffffffff6:int64, nws, nwtrail, watch_hd, watch_env_hd, ws_diseq, ws_next, wt_key, wt_old)
    else
      let new_hd:int32 = word_zx nws in
      (word 1:int64,
       word_add nws (word 1),
       word_add nwtrail (word 1),
       (if is_loc then watch_hd else (\v. if v = idx then new_hd else watch_hd v)),
       (if is_loc then (\v. if v = idx then new_hd else watch_env_hd v) else watch_env_hd),
       (\wi. if wi = new_hd then diseq else ws_diseq wi),
       (\wi. if wi = new_hd then old_hd else ws_next wi),
       (\j. if j = val nwtrail then key else wt_key j),
       (\j. if j = val nwtrail then old_hd else wt_old j))`;;

let WORD_4_MUL_ZX32 = prove
 (`!(x:int32) (p:int64).
     word_add p (word (4 * val (word_zx x:int64))) = word_add p (word (4 * val x))`,
  REWRITE_TAC[VAL_WORD_ZX_32_64]);;

let WORD_8_MUL_ZX32 = prove
 (`!(x:int32) (p:int64).
     word_add p (word (8 * val (word_zx x:int64))) = word_add p (word (8 * val x))`,
  REWRITE_TAC[VAL_WORD_ZX_32_64]);;

let WORD_ADD_4_MUL_8 = prove
 (`!(p:int64) (i:num).
     word_add (word_add p (word (8 * i))) (word 4) = word_add p (word (8 * i + 4))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let EXT_NONOVERLAPPING_SUB = prove
 (`!(a:int64) m (b:int64) n.
     nonoverlapping (a, m) (b, n)
     ==> !off1 k1 off2 k2. off1 + k1 <= m /\ off2 + k2 <= n
     ==> nonoverlapping (word_add a (word off1), k1) (word_add b (word off2), k2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`a:int64`; `m:num`; `b:int64`; `n:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  (REWRITE_TAC[WORD_IWORD] THEN
   GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [WORD_RULE `x:int64 = word_add x (iword (&0))`] THEN
   MATCH_MP_TAC CONTAINED_SIMPLE THEN DISCH_TAC THEN
   REWRITE_TAC[INT_SUB_RZERO; INT_POS; INT_OF_NUM_ADD; INT_OF_NUM_LE] THEN
   ASM_REWRITE_TAC[]));;

let EXT_NONOVERLAPPING_SUB_SYM = prove
 (`!(b:int64) n (a:int64) m.
     nonoverlapping (b, n) (a, m)
     ==> !off1 k1 off2 k2. off1 + k1 <= m /\ off2 + k2 <= n
     ==> nonoverlapping (word_add a (word off1), k1) (word_add b (word off2), k2)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
  MATCH_MP_TAC (MATCH_MP EXT_NONOVERLAPPING_SUB (ASSUME `nonoverlapping (b:int64, n) (a:int64, m)`)) THEN
  ASM_REWRITE_TAC[]);;

let EXT_NONOVERLAPPING_SUB_R = prove
 (`!(a:int64) m (b:int64) n.
     nonoverlapping (a, m) (b, n)
     ==> !off k. off + k <= n
     ==> nonoverlapping (a, m) (word_add b (word off), k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`0`; `m:num`; `off:num`; `k:num`]
           (MATCH_MP EXT_NONOVERLAPPING_SUB (ASSUME `nonoverlapping (a:int64, m) (b:int64, n)`))) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES; LE_REFL]);;

let EXT_NONOVERLAP_TAC : tactic =
  NONOVERLAPPING_TAC ORELSE
  FIRST_ASSUM (fun th ->
    MATCH_MP_TAC (MATCH_MP EXT_NONOVERLAPPING_SUB_R th) THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
  FIRST_ASSUM (fun th ->
    MATCH_MP_TAC (MATCH_MP EXT_NONOVERLAPPING_SUB th) THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
  FIRST_ASSUM (fun th ->
    MATCH_MP_TAC (MATCH_MP EXT_NONOVERLAPPING_SUB_SYM th) THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) ORELSE
  (PRINT_GOAL_TAC THEN FAIL_TAC "EXT_NONOVERLAP_TAC");;

let EXT_WATCH_MEM_EQ_MEM = prove
 (`!ext ws watched watched_env wtrail capbind capenv capws capwtrail nws nwtrail
    watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s s'.
     read memory s' = read memory s /\
     ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                   nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s
     ==> ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                       nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s'`,
  REWRITE_TAC[ext_watch_mem; READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let TCALC_X86_WATCH_PUSH_CORRECT = prove
 (`!pc ext ws watched watched_env wtrail capbind capenv capws capwtrail
    nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old
    key diseq stackpointer returnaddress.
     val nws <= val capws /\
     val nwtrail <= val capwtrail /\
     val capws < 2 EXP 32 /\
     val capwtrail < 2 EXP 63 /\
     4 * capbind <= 2 EXP 64 /\
     4 * capenv <= 2 EXP 64 /\
     8 * val capws <= 2 EXP 64 /\
     8 * val capwtrail <= 2 EXP 64 /\
     (~bit 31 key ==> val key < capbind /\
                      (~(watch_hd key = word 0xffffffff) ==> val (watch_hd key) < val nws)) /\
     (bit 31 key ==> val (word_and key (word 0x7fffffff)) < capenv /\
                     (~(watch_env_hd (word_and key (word 0x7fffffff)) = word 0xffffffff) ==>
                        val (watch_env_hd (word_and key (word 0x7fffffff))) < val nws)) /\
     nonoverlapping (word pc, 152) (ext, 176) /\
     nonoverlapping (word pc, 152) (watched, 4 * capbind) /\
     nonoverlapping (word pc, 152) (watched_env, 4 * capenv) /\
     nonoverlapping (word pc, 152) (ws, 8 * val capws) /\
     nonoverlapping (word pc, 152) (wtrail, 8 * val capwtrail) /\
     nonoverlapping (stackpointer, 8) (ext, 176) /\
     nonoverlapping (stackpointer, 8) (watched, 4 * capbind) /\
     nonoverlapping (stackpointer, 8) (watched_env, 4 * capenv) /\
     nonoverlapping (stackpointer, 8) (ws, 8 * val capws) /\
     nonoverlapping (stackpointer, 8) (wtrail, 8 * val capwtrail) /\
     nonoverlapping (ext, 176) (watched, 4 * capbind) /\
     nonoverlapping (ext, 176) (watched_env, 4 * capenv) /\
     nonoverlapping (ext, 176) (ws, 8 * val capws) /\
     nonoverlapping (ext, 176) (wtrail, 8 * val capwtrail) /\
     nonoverlapping (watched, 4 * capbind) (watched_env, 4 * capenv) /\
     nonoverlapping (watched, 4 * capbind) (ws, 8 * val capws) /\
     nonoverlapping (watched, 4 * capbind) (wtrail, 8 * val capwtrail) /\
     nonoverlapping (watched_env, 4 * capenv) (ws, 8 * val capws) /\
     nonoverlapping (watched_env, 4 * capenv) (wtrail, 8 * val capwtrail) /\
     nonoverlapping (ws, 8 * val capws) (wtrail, 8 * val capwtrail)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_watch_push_mc /\
                read RIP s = word pc /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = ext /\
                read ESI s = key /\
                read EDX s = diseq /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s)
           (\s. let res = watch_push_spec capws capwtrail nws nwtrail
                            watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old key diseq in
                let rc = FST res in
                let nws' = FST (SND res) in
                let nwtrail' = FST (SND (SND res)) in
                let wh' = FST (SND (SND (SND res))) in
                let weh' = FST (SND (SND (SND (SND res)))) in
                let wsd' = FST (SND (SND (SND (SND (SND res))))) in
                let wsn' = FST (SND (SND (SND (SND (SND (SND res)))))) in
                let wtk' = FST (SND (SND (SND (SND (SND (SND (SND res))))))) in
                let wto' = SND (SND (SND (SND (SND (SND (SND (SND res))))))) in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = rc /\
                ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                              nws' nwtrail' wh' weh' wsd' wsn' wtk' wto' s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; R8; R9; R10; R11] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes64 (word_add ext (word 128));
                       memory :> bytes64 (word_add ext (word 144))] ,,
            MAYCHANGE [memory :> bytes (watched, 4 * capbind);
                       memory :> bytes (watched_env, 4 * capenv);
                       memory :> bytes (ws, 8 * val capws);
                       memory :> bytes (wtrail, 8 * val capwtrail)] ,,
            MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; watch_push_spec; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  (* Split into frame-var (!bit 31 key) vs local-var (bit 31 key), factor into .Lwp_got_arr (+0x1a) *)
  ABBREV_TAC `idx:int32 = if bit 31 (key:int32) then word_and key (word 0x7fffffff) else key` THEN
  ABBREV_TAC `arr:int64 = if bit 31 (key:int32) then watched_env else watched` THEN
  ABBREV_TAC `old_hd:int32 = if bit 31 (key:int32) then watch_env_hd (idx:int32) else watch_hd idx` THEN
  ENSURES_SEQUENCE_TAC `pc + 0x1a`
   `\s. read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RDI s = ext /\
        read ESI s = key /\
        read EDX s = diseq /\
        read RCX s = word_zx (idx:int32) /\
        read R8 s = arr /\
        ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                      nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
  CONJ_TAC THENL [
    ASM_CASES_TAC `bit 31 (key:int32)` THENL [
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_watch_mem] o
        check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
      X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (1--3) THEN
      SUBGOAL_THEN `~(val (word_and (key:int32) (word 0x80000000)) = 0)` ASSUME_TAC THENL
      [MP_TAC (SPECL [`key:int32`; `31`] TESTL_BIT) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (4--5) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      REPEAT CONJ_TAC THENL [
        PRESERVE_REG32_TAC ESI;
        PRESERVE_REG32_TAC EDX;
        UNABBREV_TAC "idx" THEN ASM_REWRITE_TAC[];
        UNABBREV_TAC "arr" THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN
        ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
      ];
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_watch_mem] o
        check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
      X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (1--3) THEN
      SUBGOAL_THEN `val (word_and (key:int32) (word 0x80000000)) = 0` ASSUME_TAC THENL
      [MP_TAC (SPECL [`key:int32`; `31`] TESTL_BIT) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (4--5) THEN
      ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      REPEAT CONJ_TAC THENL [
        PRESERVE_REG32_TAC ESI;
        PRESERVE_REG32_TAC EDX;
        UNABBREV_TAC "idx" THEN ASM_REWRITE_TAC[];
        UNABBREV_TAC "arr" THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN
        ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
      ]
    ];
    (* From +0x1a (.Lwp_got_arr) to ret *)
    SUBGOAL_THEN
      `(~bit 31 (key:int32) ==> val (idx:int32) < capbind /\ (old_hd:int32) = watch_hd idx /\ (arr:int64) = watched) /\
       (bit 31 (key:int32) ==> val (idx:int32) < capenv /\ old_hd = watch_env_hd idx /\ arr = watched_env) /\
       (~(old_hd = word 0xffffffff) ==> val old_hd < val (nws:int64))`
      STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "old_hd" THEN EXPAND_TAC "idx" THEN EXPAND_TAC "arr" THEN
     ASM_CASES_TAC `bit 31 (key:int32)` THEN
     POP_ASSUM (fun h -> REWRITE_TAC[h] THEN ASSUME_TAC h) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `hd_ptr:int64 = word_add arr (word (4 * val (idx:int32)))` THEN
    let EXPAND_DROP_TAC (tm:term) : tactic =
      FIRST_X_ASSUM (fun th ->
        if is_eq (concl th) && rhs (concl th) = tm &&
           can (find_term (fun c -> is_const c && fst (dest_const c) = "word_add")) (lhs (concl th))
        then SUBST1_TAC (SYM th) else fail()) in
    (* Common helper tactic: read *hd_ptr = old_hd and step through dedup check *)
    let READ_OLD_HD_TAC =
      SUBGOAL_THEN `read (memory :> bytes32 hd_ptr) s0 = (old_hd:int32)` ASSUME_TAC THENL
      [EXPAND_DROP_TAC `hd_ptr:int64` THEN ASM_CASES_TAC `bit 31 (key:int32)` THEN
       ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] in
    (* Case 1: head dedup no-op *)
    ASM_CASES_TAC `~(old_hd:int32 = word 0xffffffff) /\ ws_diseq old_hd = (diseq:int32)` THENL [
      ASM_REWRITE_TAC[FST; SND] THEN
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_watch_mem] o
        check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
      READ_OLD_HD_TAC THEN
      SUBGOAL_THEN `val (old_hd:int32) < val (nws:int64)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add ws (word (8 * val (word_zx (old_hd:int32):int64))))) s0 = ws_diseq old_hd`
        ASSUME_TAC THENL [REWRITE_TAC[WORD_8_MUL_ZX32] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC [1] THEN
      SUBGOAL_THEN `read R8 s1 = hd_ptr`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R8 s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_4_MUL_ZX32] THEN EXPAND_TAC "hd_ptr" THEN REFL_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (2--4) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (5--7) THEN
      RESOLVE_RIP_TAC[WORD_8_MUL_ZX32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (8--9) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN
      ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      (* Not dedup: reach .Lwp_insert (+0x31) *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x31`
       `\s. read RSP s = stackpointer /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read RDI s = ext /\
            read ESI s = key /\
            read EDX s = diseq /\
            read R8 s = hd_ptr /\
            read R9 s = word_zx (old_hd:int32) /\
            ext_watch_mem ext ws watched watched_env wtrail capbind capenv capws capwtrail
                          nws nwtrail watch_hd watch_env_hd ws_diseq ws_next wt_key wt_old s` THEN
      CONJ_TAC THENL [
        ASM_CASES_TAC `old_hd:int32 = word 0xffffffff` THENL [
          GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
          GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
          ENSURES_INIT_TAC "s0" THEN
          EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
          EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_watch_mem] o
            check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
          READ_OLD_HD_TAC THEN
          X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC [1] THEN
          SUBGOAL_THEN `read R8 s1 = hd_ptr`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R8 s1` then h else th)) THENL
          [ASM_REWRITE_TAC[WORD_4_MUL_ZX32] THEN EXPAND_TAC "hd_ptr" THEN REFL_TAC; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (2--4) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
          TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
          TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN
               ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
          (PRINT_GOAL_TAC THEN FAIL_TAC "WATCH_PUSH_2A");
          GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
          GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
          ENSURES_INIT_TAC "s0" THEN
          EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
          EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_watch_mem] o
            check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
          READ_OLD_HD_TAC THEN
          SUBGOAL_THEN `val (old_hd:int32) < val (nws:int64)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `~(ws_diseq (old_hd:int32) = (diseq:int32))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add ws (word (8 * val (word_zx (old_hd:int32):int64))))) s0 = ws_diseq old_hd`
            ASSUME_TAC THENL [REWRITE_TAC[WORD_8_MUL_ZX32] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC [1] THEN
          SUBGOAL_THEN `read R8 s1 = hd_ptr`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R8 s1` then h else th)) THENL
          [ASM_REWRITE_TAC[WORD_4_MUL_ZX32] THEN EXPAND_TAC "hd_ptr" THEN REFL_TAC; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (2--4) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (5--7) THEN
          RESOLVE_RIP_TAC[WORD_8_MUL_ZX32; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
          TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
          TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN
               ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
          (PRINT_GOAL_TAC THEN FAIL_TAC "WATCH_PUSH_2B")
        ];
        (* From +0x31 (.Lwp_insert): check capwtrail, capws, then write *)
        ASM_CASES_TAC `val (capwtrail:int64) <= val (nwtrail:int64)` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_watch_mem] o
            check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
          X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (1--3) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
          X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (4--5) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN
          ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
          ASM_REWRITE_TAC[] THEN
          ASM_CASES_TAC `val (capws:int64) <= val (nws:int64)` THENL [
            ASM_REWRITE_TAC[FST; SND] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_watch_mem] o
              check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
            X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (1--3) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
            X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (4--6) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
            X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (7--8) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC EXT_WATCH_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN
            ASM_REWRITE_TAC[] THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
            (* Both capacities have room: perform atomic reversible push! *)
            ASM_REWRITE_TAC[FST; SND] THEN
            GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
            GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
            ENSURES_INIT_TAC "s0" THEN
            EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
            EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_watch_mem] o
              check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
            SUBGOAL_THEN `val (nwtrail:int64) < val (capwtrail:int64) /\ val (nws:int64) < val (capws:int64)`
              STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            SUBGOAL_THEN
              `8 * val (nwtrail:int64) + 8 <= 8 * val (capwtrail:int64) /\
               8 * val (nws:int64) + 8 <= 8 * val (capws:int64)`
              STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
            SUBGOAL_THEN
              `val (word_add (nwtrail:int64) (word 1)) = val nwtrail + 1 /\
               val (word_add (nws:int64) (word 1)) = val nws + 1 /\
               val (word_zx (nws:int64):int32) = val nws`
              STRIP_ASSUME_TAC THENL
            [REPEAT CONJ_TAC THENL [
               REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
               MP_TAC (ISPEC `capwtrail:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
               REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
               MP_TAC (ISPEC `capws:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC;
               REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
             ]; ALL_TAC] THEN
            (* Nonoverlapping facts for the 7 writes so X86_STEPS_TAC preserves code, pointers, and earlier writes *)
            SUBGOAL_THEN
              `nonoverlapping (word pc:int64, 152) (word_add wtrail (word (8 * val (nwtrail:int64))), 8) /\
               nonoverlapping (word pc:int64, 152) (word_add ws (word (8 * val (nws:int64))), 8) /\
               nonoverlapping (word pc:int64, 152) (hd_ptr:int64, 4) /\
               nonoverlapping (stackpointer:int64, 8) (word_add wtrail (word (8 * val (nwtrail:int64))), 8) /\
               nonoverlapping (stackpointer:int64, 8) (word_add ws (word (8 * val (nws:int64))), 8) /\
               nonoverlapping (stackpointer:int64, 8) (hd_ptr:int64, 4) /\
               nonoverlapping (ext:int64, 176) (word_add wtrail (word (8 * val (nwtrail:int64))), 8) /\
               nonoverlapping (ext:int64, 176) (word_add ws (word (8 * val (nws:int64))), 8) /\
               nonoverlapping (ext:int64, 176) (hd_ptr:int64, 4) /\
               nonoverlapping (word_add wtrail (word (8 * val (nwtrail:int64))), 8)
                              (word_add ws (word (8 * val (nws:int64))), 8) /\
               nonoverlapping (word_add wtrail (word (8 * val (nwtrail:int64))), 8) (hd_ptr:int64, 4) /\
               nonoverlapping (word_add ws (word (8 * val (nws:int64))), 8) (hd_ptr:int64, 4)`
              STRIP_ASSUME_TAC THENL
            [EXPAND_DROP_TAC `hd_ptr:int64` THEN
             ASM_CASES_TAC `bit 31 (key:int32)` THENL [
               SUBGOAL_THEN `val (idx:int32) < capenv /\ arr:int64 = watched_env /\ 4 * val (idx:int32) + 4 <= 4 * capenv`
                 STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC[]; CONJ_TAC THENL [ASM_MESON_TAC[]; SUBGOAL_THEN `val (idx:int32) < capenv` ASSUME_TAC THENL [ASM_MESON_TAC[]; SAFE_ARITH_TAC]]]; ALL_TAC] THEN
               ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN EXT_NONOVERLAP_TAC;
               SUBGOAL_THEN `val (idx:int32) < capbind /\ arr:int64 = watched /\ 4 * val (idx:int32) + 4 <= 4 * capbind`
                 STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC[]; CONJ_TAC THENL [ASM_MESON_TAC[]; SUBGOAL_THEN `val (idx:int32) < capbind` ASSUME_TAC THENL [ASM_MESON_TAC[]; SAFE_ARITH_TAC]]]; ALL_TAC] THEN
               ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN EXT_NONOVERLAP_TAC
             ]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (1--3) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
            X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (4--6) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
            X86_STEPS_TAC TCALC_X86_WATCH_PUSH_EXEC (7--19) THEN
            ENSURES_FINAL_STATE_TAC THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[ext_watch_mem] o
              check (fun th -> can (find_term ((=) `ext_watch_mem`)) (concl th))) THEN
            RULE_ASSUM_TAC (REWRITE_RULE[WORD_ADD_0; WORD_ADD_4_MUL_8]) THEN
            REWRITE_TAC[ext_watch_mem] THEN
            let FINISH_INSERT_TAC arr_tm cap_tm =
              SUBGOAL_THEN (mk_eq (`hd_ptr:int64`, mk_comb (mk_comb (`word_add:int64->int64->int64`, arr_tm), `word (4 * val (idx:int32)):int64`)))
                (fun th -> RULE_ASSUM_TAC (REWRITE_RULE[th; WORD_ADD_0; WORD_ADD_4_MUL_8])) THENL
              [EXPAND_DROP_TAC `hd_ptr:int64` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
              REPEAT CONJ_TAC THEN
              TRY (ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              W (fun (_, w) ->
                if is_forall w && type_of (fst (dest_forall w)) = `:int32` &&
                   can (find_term ((=) `ws:int64`)) w then
                  (X_GEN_TAC `wi:int32` THEN DISCH_TAC THEN BETA_TAC THEN
                   ASM_CASES_TAC `wi:int32 = word_zx (nws:int64)` THENL [
                     ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
                     ASM_REWRITE_TAC[] THEN
                     SUBGOAL_THEN `val (wi:int32) < val (nws:int64)` ASSUME_TAC THENL
                     [UNDISCH_TAC `~(wi:int32 = word_zx (nws:int64))` THEN REWRITE_TAC[GSYM VAL_EQ] THEN
                      ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                     SUBGOAL_THEN `8 * val (wi:int32) + 8 <= 8 * val (capws:int64)` ASSUME_TAC THENL
                     [SAFE_ARITH_TAC; ALL_TAC] THEN
                     SUBGOAL_THEN `nonoverlapping (word_add (ws:int64) (word (8 * val (wi:int32))), 8)
                                                   (word_add (ws:int64) (word (8 * val (nws:int64))), 8)` ASSUME_TAC THENL
                     [MATCH_MP_TAC EXT_NONOVERLAPPING_ARRAY_SLOT THEN
                      EXISTS_TAC `val (capws:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                     CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
                   ])
                else if is_forall w && type_of (fst (dest_forall w)) = `:int32` then
                  (X_GEN_TAC `v:int32` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
                   TRY (
                     SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * capbind` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                   TRY (
                     SUBGOAL_THEN `4 * val (v:int32) + 4 <= 4 * capenv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                   ASM_CASES_TAC `v:int32 = idx` THENL [
                     ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN TRY (CONV_TAC WORD_BLAST);
                     ASM_REWRITE_TAC[] THEN
                     SUBGOAL_THEN (mk_binop `nonoverlapping:(int64#num)->(int64#num)->bool`
                                     (mk_pair (mk_comb (mk_comb (`word_add:int64->int64->int64`, arr_tm), `word (4 * val (v:int32)):int64`), `4:num`))
                                     (mk_pair (mk_comb (mk_comb (`word_add:int64->int64->int64`, arr_tm), `word (4 * val (idx:int32)):int64`), `4:num`)))
                       ASSUME_TAC THENL
                     [MATCH_MP_TAC EXT_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC cap_tm THEN
                      ASM_SIMP_TAC[VAL_EQ]; ALL_TAC] THEN
                     PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
                   ])
                else if is_forall w && type_of (fst (dest_forall w)) = `:num` then
                  (X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
                   ASM_CASES_TAC `j = val (nwtrail:int64)` THENL [
                     ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32];
                     ASM_REWRITE_TAC[] THEN
                     SUBGOAL_THEN `j < val (nwtrail:int64) /\ 8 * j + 8 <= 8 * val (capwtrail:int64)` STRIP_ASSUME_TAC THENL
                     [SAFE_ARITH_TAC; ALL_TAC] THEN
                     SUBGOAL_THEN `nonoverlapping (word_add (wtrail:int64) (word (8 * j)), 8)
                                                   (word_add (wtrail:int64) (word (8 * val (nwtrail:int64))), 8)` ASSUME_TAC THENL
                     [MATCH_MP_TAC EXT_NONOVERLAPPING_ARRAY_SLOT THEN
                      EXISTS_TAC `val (capwtrail:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                     CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[]
                   ])
                else
                  (SAFE_MONOTONE_MAYCHANGE_TAC ORELSE MONOTONE_MAYCHANGE_TAC)) in
            ASM_CASES_TAC `bit 31 (key:int32)` THENL [
              SUBGOAL_THEN `val (idx:int32) < capenv /\ arr:int64 = watched_env /\ 4 * val (idx:int32) + 4 <= 4 * capenv`
                STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC[]; CONJ_TAC THENL [ASM_MESON_TAC[]; SUBGOAL_THEN `val (idx:int32) < capenv` ASSUME_TAC THENL [ASM_MESON_TAC[]; SAFE_ARITH_TAC]]]; ALL_TAC] THEN
              FINISH_INSERT_TAC `watched_env:int64` `capenv:num`;
              SUBGOAL_THEN `val (idx:int32) < capbind /\ arr:int64 = watched /\ 4 * val (idx:int32) + 4 <= 4 * capbind`
                STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC[]; CONJ_TAC THENL [ASM_MESON_TAC[]; SUBGOAL_THEN `val (idx:int32) < capbind` ASSUME_TAC THENL [ASM_MESON_TAC[]; SAFE_ARITH_TAC]]]; ALL_TAC] THEN
              FINISH_INSERT_TAC `watched:int64` `capbind:num`
            ]
          ]
        ]
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_WATCH_PUSH_CORRECT (off=0x30f, 152B)\n%!";;
