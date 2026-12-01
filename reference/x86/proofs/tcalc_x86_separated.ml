(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_separated                *)
(* Target: build/tcalc_x86_core.o, section .text slice [0x8d7 .. 0x8d7+300)  *)
(* Verifies incremental trail-mark watch sweep over trail[sep_mark..ntrail), *)
(* skipping path-compression entries (trail_old != 0), dispatching both      *)
(* frame watched[] and local watched_env[], fuel-free closed-distinct        *)
(* fast-path via two CALLs to tcalc_x86_deref, residual watch wakeup         *)
(* (TC_TRUE_REWATCH = 2) vs clean watermark advance (TC_TRUE = 1), and       *)
(* compositional CALLs to tcalc_x86_same over real VM arrays.                *)
(* ========================================================================= *)

let tcalc_x86_separated_mc =
  assert_elf_slice "tcalc_x86_separated_mc" tcalc_x86_core_object 0x8d7
[
  0x53;                                     (* 8d7 (+0x000): push   %rbx               *)
  0x55;                                     (* 8d8 (+0x001): push   %rbp               *)
  0x41; 0x54;                               (* 8d9 (+0x002): push   %r12               *)
  0x41; 0x55;                               (* 8db (+0x004): push   %r13               *)
  0x41; 0x56;                               (* 8dd (+0x006): push   %r14               *)
  0x41; 0x57;                               (* 8df (+0x008): push   %r15               *)
  0x48; 0x83; 0xec; 0x08;                   (* 8e1 (+0x00a): sub    $0x8,%rsp          *)
  0x48; 0x89; 0xfb;                         (* 8e5 (+0x00e): mov    %rdi,%rbx          *)
  0x44; 0x8b; 0xa3; 0xdc; 0x00; 0x00; 0x00; (* 8e8 (+0x011): mov    0xdc(%rbx),%r12d   *)
  0x4c; 0x8b; 0x6b; 0x70;                   (* 8ef (+0x018): mov    0x70(%rbx),%r13    *)
  0x45; 0x31; 0xff;                         (* 8f3 (+0x01c): xor    %r15d,%r15d        *)
  0x4d; 0x39; 0xec;                         (* 8f6 (+0x01f): cmp    %r13,%r12          *)
  0x0f; 0x83; 0xd9; 0x00; 0x00; 0x00;       (* 8f9 (+0x022): jae    9d8 (.Lsep_ok)     *)
  0x48; 0x8b; 0x43; 0x20;                   (* 8ff (+0x028): mov    0x20(%rbx),%rax    *)
  0x42; 0x83; 0x7c; 0xe0; 0x04; 0x00;       (* 903 (+0x02c): cmpl   $0x0,4(%rax,%r12,8)*)
  0x0f; 0x85; 0xc1; 0x00; 0x00; 0x00;       (* 909 (+0x032): jne    9d0 (.Lsep_next)   *)
  0x42; 0x8b; 0x0c; 0xe0;                   (* 90f (+0x038): mov    (%rax,%r12,8),%ecx *)
  0xf7; 0xc1; 0x00; 0x00; 0x00; 0x80;       (* 913 (+0x03c): test   $0x80000000,%ecx   *)
  0x75; 0x0a;                               (* 919 (+0x042): jne    925 (.Lsep_local)  *)
  0x48; 0x8b; 0x43; 0x50;                   (* 91b (+0x044): mov    0x50(%rbx),%rax    *)
  0x44; 0x8b; 0x34; 0x88;                   (* 91f (+0x048): mov    (%rax,%rcx,4),%r14d*)
  0xeb; 0x11;                               (* 923 (+0x04c): jmp    936 (.Lsep_watch)  *)
  0x81; 0xe1; 0xff; 0xff; 0xff; 0x7f;       (* 925 (+0x04e): and    $0x7fffffff,%ecx   *)
  0x48; 0x8b; 0x83; 0xe0; 0x00; 0x00; 0x00; (* 92b (+0x054): mov    0xe0(%rbx),%rax    *)
  0x44; 0x8b; 0x34; 0x88;                   (* 932 (+0x05b): mov    (%rax,%rcx,4),%r14d*)
  0x41; 0x83; 0xfe; 0xff;                   (* 936 (+0x05f): cmp    $0xffffffff,%r14d  *)
  0x0f; 0x84; 0x90; 0x00; 0x00; 0x00;       (* 93a (+0x063): je     9d0 (.Lsep_next)   *)
  0x48; 0x8b; 0x43; 0x48;                   (* 940 (+0x069): mov    0x48(%rbx),%rax    *)
  0x42; 0x8b; 0x0c; 0xf0;                   (* 944 (+0x06d): mov    (%rax,%r14,8),%ecx *)
  0x46; 0x8b; 0x74; 0xf0; 0x04;             (* 948 (+0x071): mov    4(%rax,%r14,8),%r14d*)
  0x48; 0x8b; 0x53; 0x40;                   (* 94d (+0x076): mov    0x40(%rbx),%rdx    *)
  0x48; 0xc1; 0xe1; 0x04;                   (* 951 (+0x07a): shl    $0x4,%rcx          *)
  0x48; 0x01; 0xd1;                         (* 955 (+0x07e): add    %rdx,%rcx          *)
  0x83; 0x79; 0x08; 0x00;                   (* 958 (+0x081): cmpl   $0x0,0x8(%rcx)     *)
  0x74; 0xd8;                               (* 95c (+0x085): je     936 (.Lsep_watch)  *)
  0x44; 0x8b; 0x11;                         (* 95e (+0x087): mov    (%rcx),%r10d       *)
  0x44; 0x8b; 0x59; 0x04;                   (* 961 (+0x08a): mov    0x4(%rcx),%r11d    *)
  0x83; 0xbb; 0xb0; 0x00; 0x00; 0x00; 0x00; (* 965 (+0x08e): cmpl   $0x0,0xb0(%rbx)    *)
  0x75; 0x42;                               (* 96c (+0x095): jne    9b0 (.Lsep_same)   *)
  0x48; 0x89; 0xdf;                         (* 96e (+0x097): mov    %rbx,%rdi          *)
  0x44; 0x89; 0xd6;                         (* 971 (+0x09a): mov    %r10d,%esi         *)
  0xe8; 0x87; 0xf6; 0xff; 0xff;             (* 974 (+0x09d): call   0 <tcalc_x86_deref>*)
  0x89; 0xc5;                               (* 979 (+0x0a2): mov    %eax,%ebp          *)
  0x48; 0x89; 0xdf;                         (* 97b (+0x0a4): mov    %rbx,%rdi          *)
  0x44; 0x89; 0xde;                         (* 97e (+0x0a7): mov    %r11d,%esi         *)
  0xe8; 0x7a; 0xf6; 0xff; 0xff;             (* 981 (+0x0aa): call   0 <tcalc_x86_deref>*)
  0x39; 0xc5;                               (* 986 (+0x0af): cmp    %eax,%ebp          *)
  0x74; 0x68;                               (* 988 (+0x0b1): je     9f2 (.Lsep_fail)   *)
  0x4c; 0x8b; 0x03;                         (* 98a (+0x0b3): mov    (%rbx),%r8         *)
  0x4c; 0x8d; 0x4c; 0xad; 0x00;             (* 98d (+0x0b6): lea    0(%rbp,%rbp,4),%r9 *)
  0x49; 0xc1; 0xe1; 0x03;                   (* 992 (+0x0bb): shl    $0x3,%r9           *)
  0x43; 0x0f; 0xb6; 0x4c; 0x08; 0x01;       (* 996 (+0x0bf): movzbl 1(%r8,%r9,1),%ecx  *)
  0x89; 0xc2;                               (* 99c (+0x0c5): mov    %eax,%edx          *)
  0x4c; 0x8d; 0x0c; 0x92;                   (* 99e (+0x0c7): lea    (%rdx,%rdx,4),%r9  *)
  0x49; 0xc1; 0xe1; 0x03;                   (* 9a2 (+0x0cb): shl    $0x3,%r9           *)
  0x43; 0x0a; 0x4c; 0x08; 0x01;             (* 9a6 (+0x0cf): or     1(%r8,%r9,1),%cl   *)
  0xf6; 0xc1; 0x03;                         (* 9ab (+0x0d4): test   $0x3,%cl           *)
  0x74; 0x86;                               (* 9ae (+0x0d7): je     936 (.Lsep_watch)  *)
  0x48; 0x89; 0xdf;                         (* 9b0 (+0x0d9): mov    %rbx,%rdi          *)
  0x44; 0x89; 0xd6;                         (* 9b3 (+0x0dc): mov    %r10d,%esi         *)
  0x44; 0x89; 0xda;                         (* 9b6 (+0x0df): mov    %r11d,%edx         *)
  0xe8; 0x7c; 0xfa; 0xff; 0xff;             (* 9b9 (+0x0e2): call   43a <tcalc_x86_same>*)
  0x48; 0x85; 0xc0;                         (* 9be (+0x0e7): test   %rax,%rax          *)
  0x78; 0x31;                               (* 9c1 (+0x0ea): js     9f4 (.Lsep_ret)    *)
  0x75; 0x2d;                               (* 9c3 (+0x0ec): jne    9f2 (.Lsep_fail)   *)
  0x41; 0xbf; 0x01; 0x00; 0x00; 0x00;       (* 9c5 (+0x0ee): mov    $0x1,%r15d         *)
  0xe9; 0x66; 0xff; 0xff; 0xff;             (* 9cb (+0x0f4): jmp    936 (.Lsep_watch)  *)
  0x49; 0xff; 0xc4;                         (* 9d0 (+0x0f9): inc    %r12               *)
  0xe9; 0x1e; 0xff; 0xff; 0xff;             (* 9d3 (+0x0fc): jmp    8f6 (.Lsep_trail)  *)
  0x45; 0x85; 0xff;                         (* 9d8 (+0x101): test   %r15d,%r15d        *)
  0x75; 0x0e;                               (* 9db (+0x104): jne    9eb (.Lsep_rewatch)*)
  0x44; 0x89; 0xab; 0xdc; 0x00; 0x00; 0x00; (* 9dd (+0x106): mov    %r13d,0xdc(%rbx)   *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 9e4 (+0x10d): mov    $0x1,%eax          *)
  0xeb; 0x09;                               (* 9e9 (+0x112): jmp    9f4 (.Lsep_ret)    *)
  0xb8; 0x02; 0x00; 0x00; 0x00;             (* 9eb (+0x114): mov    $0x2,%eax          *)
  0xeb; 0x02;                               (* 9f0 (+0x119): jmp    9f4 (.Lsep_ret)    *)
  0x31; 0xc0;                               (* 9f2 (+0x11b): xor    %eax,%eax          *)
  0x48; 0x83; 0xc4; 0x08;                   (* 9f4 (+0x11d): add    $0x8,%rsp          *)
  0x41; 0x5f;                               (* 9f8 (+0x121): pop    %r15               *)
  0x41; 0x5e;                               (* 9fa (+0x123): pop    %r14               *)
  0x41; 0x5d;                               (* 9fc (+0x125): pop    %r13               *)
  0x41; 0x5c;                               (* 9fe (+0x127): pop    %r12               *)
  0x5d;                                     (* a00 (+0x129): pop    %rbp               *)
  0x5b;                                     (* a01 (+0x12a): pop    %rbx               *)
  0xc3                                      (* a02 (+0x12b): ret                       *)
];;

let TCALC_X86_SEPARATED_EXEC = X86_MK_EXEC_RULE tcalc_x86_separated_mc;;
let BYTES_LOADED_CORE_SEPARATED =
  prove_core_slice_loaded 0x8d7 tcalc_x86_separated_mc;;

(* Read-only VM array memory predicates for ds/ws/watched/watched_env/8-byte trail. *)
let sep_arrays_mem = new_definition
 `sep_arrays_mem (vm:int64) (ds:int64) (ws:int64) (watched:int64) (watched_env:int64) (trail:int64)
                 (ntrail:int64) (nds:num) (nws:num) (capbind:int32) (capenv:int32)
                 (trail_slot:num->int32) (trail_old:num->int32)
                 (watch_hd:int32->int32) (watch_env_hd:int32->int32)
                 (ws_diseq:int32->int32) (ws_next:int32->int32)
                 (ds_l:int32->int32) (ds_r:int32->int32) (ds_live:int32->int32)
                 (s:x86state) <=>
    read (memory :> bytes64 (word_add vm (word 32))) s = trail /\
    read (memory :> bytes64 (word_add vm (word 64))) s = ds /\
    read (memory :> bytes64 (word_add vm (word 72))) s = ws /\
    read (memory :> bytes64 (word_add vm (word 80))) s = watched /\
    read (memory :> bytes64 (word_add vm (word 224))) s = watched_env /\
    read (memory :> bytes64 (word_add vm (word 112))) s = ntrail /\
    (!j. j < val ntrail
         ==> read (memory :> bytes32 (word_add trail (word (8 * j)))) s = trail_slot j /\
             read (memory :> bytes32 (word_add trail (word (8 * j + 4)))) s = trail_old j) /\
    (!v:int32. val v < val capbind
         ==> read (memory :> bytes32 (word_add watched (word (4 * val v)))) s = watch_hd v) /\
    (!v:int32. val v < val capenv
         ==> read (memory :> bytes32 (word_add watched_env (word (4 * val v)))) s = watch_env_hd v) /\
    (!wi:int32. val wi < nws
         ==> read (memory :> bytes32 (word_add ws (word (8 * val wi)))) s = ws_diseq wi /\
             read (memory :> bytes32 (word_add ws (word (8 * val wi + 4)))) s = ws_next wi) /\
    (!didx:int32. val didx < nds
         ==> let dp = word_add ds (word (16 * val didx)) in
             read (memory :> bytes32 dp) s = ds_l didx /\
             read (memory :> bytes32 (word_add dp (word 4))) s = ds_r didx /\
             read (memory :> bytes32 (word_add dp (word 8))) s = ds_live didx)`;;

(* Pure recursive specification of .Lsep_watch_loop:
   Returns (rc, woke', pairgen', pkey_fn', pgen_fn', fuel'):
     rc = 1 => watch list passed (continue trail with woke'),
     rc = 0 => disequality violated,
     rc < 0 => error from tcalc_x86_same propagated. *)
let sep_watch_aux = new_recursive_definition num_RECURSION
 `(sep_watch_aux 0 (kind_fn:int32->byte) (flags_fn:int32->byte)
                 (nargs_fn:int32->int32) (args_fn:int32->int32)
                 (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
                 (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
                 (deref_d:int32->num) (fuel_en:int32) (capwork:int64) (mask:int64)
                 (ws_diseq:int32->int32) (ws_next:int32->int32)
                 (ds_l:int32->int32) (ds_r:int32->int32) (ds_live:int32->int32)
                 (same_d:int32->int32->num)
                 (wi:int32) (woke:bool) (pairgen:int32) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                 (fuel:int64) =
     (word 0xfffffffffffffffe:int64, woke, pairgen, pkey_fn, pgen_fn, fuel)) /\
  (sep_watch_aux (SUC wsteps) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                 capbind capenv deref_d fuel_en capwork mask
                 ws_diseq ws_next ds_l ds_r ds_live same_d
                 wi woke pairgen pkey_fn pgen_fn fuel =
     if wi = word 0xffffffff then
       (word 1:int64, woke, pairgen, pkey_fn, pgen_fn, fuel)
     else
       let didx = ws_diseq wi in
       let wi' = ws_next wi in
       if ds_live didx = word 0 then
         sep_watch_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                       capbind capenv deref_d fuel_en capwork mask
                       ws_diseq ws_next ds_l ds_r ds_live same_d
                       wi' woke pairgen pkey_fn pgen_fn fuel
       else
         let x = ds_l didx in
         let y = ds_r didx in
         let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
         let rx = deref_at next x (deref_d x) in
         let ry = deref_at next y (deref_d y) in
         if fuel_en = word 0 /\ rx = ry then
           (word 0:int64, woke, pairgen, pkey_fn, pgen_fn, fuel)
         else if fuel_en = word 0 /\ word_and (word_or (flags_fn rx) (flags_fn ry)) (word 3) = word 0 then
           sep_watch_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                         capbind capenv deref_d fuel_en capwork mask
                         ws_diseq ws_next ds_l ds_r ds_live same_d
                         wi' woke pairgen pkey_fn pgen_fn fuel
         else
           let sres = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                capbind capenv deref_d fuel_en capwork mask pairgen
                                (same_d x y) x y pkey_fn pgen_fn fuel in
           let rc = FST sres in
           let pairgen' = FST (SND sres) in
           let pkey' = FST (SND (SND sres)) in
           let pgen' = FST (SND (SND (SND sres))) in
           let fuel' = SND (SND (SND (SND sres))) in
           if ival rc < &0 then
             (rc, woke, pairgen', pkey', pgen', fuel')
           else if ~(rc = word 0) then
             (word 0:int64, woke, pairgen', pkey', pgen', fuel')
           else
             sep_watch_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork mask
                           ws_diseq ws_next ds_l ds_r ds_live same_d
                           wi' T pairgen' pkey' pgen' fuel')`;;

let sep_watch_spec_def = new_definition
 `sep_watch_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                 capbind capenv deref_d fuel_en capwork mask
                 ws_diseq ws_next ds_l ds_r ds_live same_d
                 wsteps wi woke pairgen pkey_fn pgen_fn fuel =
    sep_watch_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                  capbind capenv deref_d fuel_en capwork mask
                  ws_diseq ws_next ds_l ds_r ds_live same_d
                  wi woke pairgen pkey_fn pgen_fn fuel`;;

(* Pure recursive specification of .Lsep_trail_loop over trail[idx .. ntrail).
   Returns (rc, sep_mark', pairgen', pkey_fn', pgen_fn', fuel'):
     rc = 1 => passed cleanly, sep_mark' = word_zx ntrail
     rc = 2 => passed with residual open watch wakeup (TC_TRUE_REWATCH), sep_mark' = sep_mark
     rc = 0 => disequality violated, sep_mark' = sep_mark
     rc < 0 => error from tcalc_x86_same propagated, sep_mark' = sep_mark. *)
let sep_trail_aux = new_recursive_definition num_RECURSION
 `(sep_trail_aux 0 (kind_fn:int32->byte) (flags_fn:int32->byte)
                 (nargs_fn:int32->int32) (args_fn:int32->int32)
                 (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
                 (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
                 (deref_d:int32->num) (fuel_en:int32) (capwork:int64) (mask:int64)
                 (ntrail:int64) (sep_mark:int32)
                 (trail_slot:num->int32) (trail_old:num->int32)
                 (watch_hd:int32->int32) (watch_env_hd:int32->int32)
                 (ws_diseq:int32->int32) (ws_next:int32->int32)
                 (ds_l:int32->int32) (ds_r:int32->int32) (ds_live:int32->int32)
                 (same_d:int32->int32->num) (watch_d:num->num)
                 (idx:num) (woke:bool) (pairgen:int32) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                 (fuel:int64) =
     if woke then (word 2:int64, sep_mark, pairgen, pkey_fn, pgen_fn, fuel)
     else (word 1:int64, word_zx ntrail, pairgen, pkey_fn, pgen_fn, fuel)) /\
  (sep_trail_aux (SUC cnt) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                 capbind capenv deref_d fuel_en capwork mask
                 ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                 ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                 idx woke pairgen pkey_fn pgen_fn fuel =
     if ~(trail_old idx = word 0) then
       sep_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                     capbind capenv deref_d fuel_en capwork mask
                     ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                     ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                     (SUC idx) woke pairgen pkey_fn pgen_fn fuel
     else
       let entry = trail_slot idx in
       let wi0 = if bit 31 entry then watch_env_hd (word_and entry (word 0x7fffffff))
                 else watch_hd entry in
       let wres = sep_watch_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                 capbind capenv deref_d fuel_en capwork mask
                                 ws_diseq ws_next ds_l ds_r ds_live same_d
                                 (watch_d idx) wi0 woke pairgen pkey_fn pgen_fn fuel in
       let rc = FST wres in
       let woke' = FST (SND wres) in
       let pairgen' = FST (SND (SND wres)) in
       let pkey' = FST (SND (SND (SND wres))) in
       let pgen' = FST (SND (SND (SND (SND wres)))) in
       let fuel' = SND (SND (SND (SND (SND wres)))) in
       if ival rc < &0 \/ rc = word 0 then
         (rc, sep_mark, pairgen', pkey', pgen', fuel')
       else
         sep_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                       capbind capenv deref_d fuel_en capwork mask
                       ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                       ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                       (SUC idx) woke' pairgen' pkey' pgen' fuel')`;;

let separated_spec = new_definition
 `separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                 capbind capenv deref_d fuel_en capwork mask
                 (ntrail:int64) (sep_mark:int32)
                 trail_slot trail_old watch_hd watch_env_hd
                 ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                 pairgen pkey_fn pgen_fn fuel =
    sep_trail_aux (val ntrail - val sep_mark) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                  capbind capenv deref_d fuel_en capwork mask
                  ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                  ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                  (val sep_mark) F pairgen pkey_fn pgen_fn fuel`;;

let SEP_ARRAYS_MEM_PRESERVED = prove
 (`!vm ds ws watched watched_env trail ntrail nds nws capbind capenv
    trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s s'.
     sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                    trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s /\
     read (memory :> bytes64 (word_add vm (word 32))) s' = read (memory :> bytes64 (word_add vm (word 32))) s /\
     read (memory :> bytes64 (word_add vm (word 64))) s' = read (memory :> bytes64 (word_add vm (word 64))) s /\
     read (memory :> bytes64 (word_add vm (word 72))) s' = read (memory :> bytes64 (word_add vm (word 72))) s /\
     read (memory :> bytes64 (word_add vm (word 80))) s' = read (memory :> bytes64 (word_add vm (word 80))) s /\
     read (memory :> bytes64 (word_add vm (word 224))) s' = read (memory :> bytes64 (word_add vm (word 224))) s /\
     read (memory :> bytes64 (word_add vm (word 112))) s' = read (memory :> bytes64 (word_add vm (word 112))) s /\
     (!j. j < val ntrail
          ==> read (memory :> bytes32 (word_add trail (word (8 * j)))) s' =
                read (memory :> bytes32 (word_add trail (word (8 * j)))) s /\
              read (memory :> bytes32 (word_add trail (word (8 * j + 4)))) s' =
                read (memory :> bytes32 (word_add trail (word (8 * j + 4)))) s) /\
     (!v:int32. val v < val capbind
          ==> read (memory :> bytes32 (word_add watched (word (4 * val v)))) s' =
                read (memory :> bytes32 (word_add watched (word (4 * val v)))) s) /\
     (!v:int32. val v < val capenv
          ==> read (memory :> bytes32 (word_add watched_env (word (4 * val v)))) s' =
                read (memory :> bytes32 (word_add watched_env (word (4 * val v)))) s) /\
     (!wi:int32. val wi < nws
          ==> read (memory :> bytes32 (word_add ws (word (8 * val wi)))) s' =
                read (memory :> bytes32 (word_add ws (word (8 * val wi)))) s /\
              read (memory :> bytes32 (word_add ws (word (8 * val wi + 4)))) s' =
                read (memory :> bytes32 (word_add ws (word (8 * val wi + 4)))) s) /\
     (!didx:int32. val didx < nds
          ==> let dp = word_add ds (word (16 * val didx)) in
              read (memory :> bytes32 dp) s' = read (memory :> bytes32 dp) s /\
              read (memory :> bytes32 (word_add dp (word 4))) s' =
                read (memory :> bytes32 (word_add dp (word 4))) s /\
              read (memory :> bytes32 (word_add dp (word 8))) s' =
                read (memory :> bytes32 (word_add dp (word 8))) s)
     ==> sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                        trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s'`,
  REWRITE_TAC[sep_arrays_mem; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* Nonoverlap bundle for tcalc_x86_separated: extends same_nonoverlap at
   stackpointer - 64 with disjointness of ds/ws/watched/watched_env/trail from
   stack[sp-128..sp), fuel, pairgen, sep_mark, work, pairs. *)
let sep_nonoverlap = new_definition
 `sep_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                 (bind_p:int64) (env_p:int64) (work:int64) (pairs:int64)
                 (ds:int64) (ws:int64) (watched:int64) (watched_env:int64) (trail:int64)
                 (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
                 (capwork:int64) (mask:int64)
                 (ntrail:int64) (nds:num) (nws:num)
                 (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 128), 128) in
    let sp_all = (word_sub stackpointer (word 128), 136) in
    let fuel_slot = (word_add vm (word 144), 8) in
    let pgen_slot = (word_add vm (word 172), 4) in
    let sepm_slot = (word_add vm (word 220), 4) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let ds_r = (ds, 16 * nds) in
    let ws_r = (ws, 8 * nws) in
    let watched_r = (watched, 4 * val capbind) in
    let watchede_r = (watched_env, 4 * val capenv) in
    let trail_r = (trail, 8 * val ntrail) in
    let code_r = (word pc, 4793) in
    let vm_r = (vm, 232) in
    same_nonoverlap pc vm nodes argv bind_p env_p work pairs
                    nnodes nargv capbind capenv capwork mask (word_sub stackpointer (word 64)) /\
    nonoverlapping code_r sp_frame /\
    nonoverlapping code_r sepm_slot /\
    nonoverlapping vm_r sp_frame /\
    nonoverlapping sp_all fuel_slot /\
    nonoverlapping sp_all pgen_slot /\
    nonoverlapping sp_all sepm_slot /\
    nonoverlapping sp_all work_r /\
    nonoverlapping sp_all pairs_r /\
    nonoverlapping sp_all (nodes, 40 * nnodes) /\
    nonoverlapping sp_all (argv, 4 * nargv) /\
    nonoverlapping sp_all (bind_p, 4 * val capbind) /\
    nonoverlapping sp_all (env_p, 4 * val capenv) /\
    nonoverlapping (nodes, 40 * nnodes) sepm_slot /\
    nonoverlapping (argv, 4 * nargv) sepm_slot /\
    nonoverlapping (bind_p, 4 * val capbind) sepm_slot /\
    nonoverlapping (env_p, 4 * val capenv) sepm_slot /\
    nonoverlapping work_r sepm_slot /\
    nonoverlapping pairs_r sepm_slot /\
    nonoverlapping ds_r sp_frame /\ nonoverlapping ds_r fuel_slot /\
    nonoverlapping ds_r pgen_slot /\ nonoverlapping ds_r sepm_slot /\
    nonoverlapping ds_r work_r /\ nonoverlapping ds_r pairs_r /\
    nonoverlapping ws_r sp_frame /\ nonoverlapping ws_r fuel_slot /\
    nonoverlapping ws_r pgen_slot /\ nonoverlapping ws_r sepm_slot /\
    nonoverlapping ws_r work_r /\ nonoverlapping ws_r pairs_r /\
    nonoverlapping watched_r sp_frame /\ nonoverlapping watched_r fuel_slot /\
    nonoverlapping watched_r pgen_slot /\ nonoverlapping watched_r sepm_slot /\
    nonoverlapping watched_r work_r /\ nonoverlapping watched_r pairs_r /\
    nonoverlapping watchede_r sp_frame /\ nonoverlapping watchede_r fuel_slot /\
    nonoverlapping watchede_r pgen_slot /\ nonoverlapping watchede_r sepm_slot /\
    nonoverlapping watchede_r work_r /\ nonoverlapping watchede_r pairs_r /\
    nonoverlapping trail_r sp_frame /\ nonoverlapping trail_r fuel_slot /\
    nonoverlapping trail_r pgen_slot /\ nonoverlapping trail_r sepm_slot /\
    nonoverlapping trail_r work_r /\ nonoverlapping trail_r pairs_r`;;

(* Inductive termination and in-bounds witnesses for watch and trail loops. *)
let sep_watch_halts_aux = new_recursive_definition num_RECURSION
 `(sep_watch_halts_aux 0 (kind_fn:int32->byte) (flags_fn:int32->byte)
                       (nargs_fn:int32->int32) (args_fn:int32->int32)
                       (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
                       (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
                       (deref_d:int32->num) (fuel_en:int32) (capwork:int64) (mask:int64)
                       (nnodes:num) (nds:num) (nws:num)
                       (ws_diseq:int32->int32) (ws_next:int32->int32)
                       (ds_l:int32->int32) (ds_r:int32->int32) (ds_live:int32->int32)
                       (same_d:int32->int32->num)
                       (wi:int32) (woke:bool) (pairgen:int32) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                       (fuel:int64) = F) /\
  (sep_watch_halts_aux (SUC wsteps) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                       capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                       ws_diseq ws_next ds_l ds_r ds_live same_d
                       wi woke pairgen pkey_fn pgen_fn fuel =
     if wi = word 0xffffffff then T
     else
       val wi < nws /\
       let didx = ws_diseq wi in
       let wi' = ws_next wi in
       val didx < nds /\
       if ds_live didx = word 0 then
         sep_watch_halts_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                             ws_diseq ws_next ds_l ds_r ds_live same_d
                             wi' woke pairgen pkey_fn pgen_fn fuel
       else
         let x = ds_l didx in
         let y = ds_r didx in
         val x < nnodes /\ val y < nnodes /\
         let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
         let rx = deref_at next x (deref_d x) in
         let ry = deref_at next y (deref_d y) in
         if fuel_en = word 0 /\ rx = ry then T
         else if fuel_en = word 0 /\ word_and (word_or (flags_fn rx) (flags_fn ry)) (word 3) = word 0 then
           sep_watch_halts_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                               capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                               ws_diseq ws_next ds_l ds_r ds_live same_d
                               wi' woke pairgen pkey_fn pgen_fn fuel
         else
           (~(word_add pairgen (word 1) = word 0) /\ 2 <= val capwork
            ==> same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork mask (word_add pairgen (word 1))
                           (same_d x y) [(x, y)] pkey_fn pgen_fn fuel) /\
           let sres = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                capbind capenv deref_d fuel_en capwork mask pairgen
                                (same_d x y) x y pkey_fn pgen_fn fuel in
           let rc = FST sres in
           let pairgen' = FST (SND sres) in
           let pkey' = FST (SND (SND sres)) in
           let pgen' = FST (SND (SND (SND sres))) in
           let fuel' = SND (SND (SND (SND sres))) in
           if ival rc < &0 \/ ~(rc = word 0) then T
           else
             sep_watch_halts_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                 capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                                 ws_diseq ws_next ds_l ds_r ds_live same_d
                                 wi' T pairgen' pkey' pgen' fuel')`;;

let sep_trail_halts_aux = new_recursive_definition num_RECURSION
 `(sep_trail_halts_aux 0 (kind_fn:int32->byte) (flags_fn:int32->byte)
                       (nargs_fn:int32->int32) (args_fn:int32->int32)
                       (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
                       (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
                       (deref_d:int32->num) (fuel_en:int32) (capwork:int64) (mask:int64)
                       (nnodes:num) (nds:num) (nws:num)
                       (trail_slot:num->int32) (trail_old:num->int32)
                       (watch_hd:int32->int32) (watch_env_hd:int32->int32)
                       (ws_diseq:int32->int32) (ws_next:int32->int32)
                       (ds_l:int32->int32) (ds_r:int32->int32) (ds_live:int32->int32)
                       (same_d:int32->int32->num) (watch_d:num->num)
                       (idx:num) (woke:bool) (pairgen:int32) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                       (fuel:int64) = T) /\
  (sep_trail_halts_aux (SUC cnt) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                       capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                       trail_slot trail_old watch_hd watch_env_hd
                       ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                       idx woke pairgen pkey_fn pgen_fn fuel =
     if ~(trail_old idx = word 0) then
       sep_trail_halts_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                           trail_slot trail_old watch_hd watch_env_hd
                           ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                           (SUC idx) woke pairgen pkey_fn pgen_fn fuel
     else
       let entry = trail_slot idx in
       (if bit 31 entry then val (word_and entry (word 0x7fffffff)) < val capenv
        else val entry < val capbind) /\
       let wi0 = if bit 31 entry then watch_env_hd (word_and entry (word 0x7fffffff))
                 else watch_hd entry in
       sep_watch_halts_aux (watch_d idx) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                           ws_diseq ws_next ds_l ds_r ds_live same_d
                           wi0 woke pairgen pkey_fn pgen_fn fuel /\
       let wres = sep_watch_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                 capbind capenv deref_d fuel_en capwork mask
                                 ws_diseq ws_next ds_l ds_r ds_live same_d
                                 (watch_d idx) wi0 woke pairgen pkey_fn pgen_fn fuel in
       let rc = FST wres in
       let woke' = FST (SND wres) in
       let pairgen' = FST (SND (SND wres)) in
       let pkey' = FST (SND (SND (SND wres))) in
       let pgen' = FST (SND (SND (SND (SND wres)))) in
       let fuel' = SND (SND (SND (SND (SND wres)))) in
       if ival rc < &0 \/ rc = word 0 then T
       else
         sep_trail_halts_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                             trail_slot trail_old watch_hd watch_env_hd
                             ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                             (SUC idx) woke' pairgen' pkey' pgen' fuel')`;;

let separated_halts = new_definition
 `separated_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                  capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                  (ntrail:int64) (sep_mark:int32)
                  trail_slot trail_old watch_hd watch_env_hd
                  ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                  pairgen pkey_fn pgen_fn fuel =
    sep_trail_halts_aux (val ntrail - val sep_mark) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                        capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                        trail_slot trail_old watch_hd watch_env_hd
                        ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                        (val sep_mark) F pairgen pkey_fn pgen_fn fuel`;;

let SEP_ARRAYS_MEM_EQ_MEM = prove
 (`!vm ds ws watched watched_env trail ntrail nds nws capbind capenv
    trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s s'.
     read memory s' = read memory s /\
     sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                    trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s
     ==> sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                        trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s'`,
  REWRITE_TAC[sep_arrays_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let SEP_NONOVERLAP_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0x8d7):int64, 300) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let UNPACK_SEP_NONOVERLAP_TAC : tactic =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_nonoverlap; same_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `sep_nonoverlap`)) (concl th))) THEN
  SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 64)) (word 64) =
                word_sub stackpointer (word 128)`
    (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP SEP_NONOVERLAP_SLICE) th
    then ASSUME_TAC (MATCH_MP SEP_NONOVERLAP_SLICE th)
    else ALL_TAC) THEN
  TRY (FIRST_ASSUM (fun hp ->
    if is_eq (concl hp) && lhs (concl hp) = `pc + 0x8d7`
    then RULE_ASSUM_TAC (fun th -> if concl th = concl hp then th else REWRITE_RULE[hp] th)
    else fail()));;

let SEP_PRESERVE_MEM_PRED_EQ_TAC : tactic =
  fun (asl, w as gl) ->
    let sN = rand w in
    let mc_th = tryfind (fun (_, th) ->
      let c = concl th in
      if is_comb c && rand c = sN &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "MAYCHANGE")) c
      then th else fail()) asl in
    let s0 = rand (rator (concl mc_th)) in
    (SUBGOAL_THEN (mk_eq (mk_comb (`read (memory:(x86state,int64->byte)component)`, sN),
                          mk_comb (`read (memory:(x86state,int64->byte)component)`, s0)))
       ASSUME_TAC THENL
     [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC PAIRS_MEM_EQ_MEM;
             MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM] THEN
      EXISTS_TAC s0 THEN ASM_REWRITE_TAC[]]) gl;;

let SEP_RO_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_sep" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY SEP_PRESERVE_MEM_PRED_EQ_TAC THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

let SEP_PRESERVE_ARRAYS_TAC =
  MATCH_MP_TAC SEP_ARRAYS_MEM_PRESERVED THEN
  EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (X_GEN_TAC `j_sep:num` THEN DISCH_TAC THEN
       SUBGOAL_THEN `8 * j_sep + 4 <= 8 * val (ntrail:int64) /\ (8 * j_sep + 4) + 4 <= 8 * val ntrail`
         STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (X_GEN_TAC `v_sep:int32` THEN DISCH_TAC THEN
       SUBGOAL_THEN `4 * val (v_sep:int32) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (X_GEN_TAC `v_sep:int32` THEN DISCH_TAC THEN
       SUBGOAL_THEN `4 * val (v_sep:int32) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (X_GEN_TAC `wi_sep:int32` THEN DISCH_TAC THEN
       SUBGOAL_THEN `8 * val (wi_sep:int32) + 4 <= 8 * nws /\ (8 * val wi_sep + 4) + 4 <= 8 * nws`
         STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (X_GEN_TAC `didx_sep:int32` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       SUBGOAL_THEN `16 * val (didx_sep:int32) + 16 <= 16 * nds` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC);;

let SEP_PRESERVE_ALL_TAC =
  REWRITE_TAC (stack_frame_rews `128`) THEN
  RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `128`)) THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_sep" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_sep" THEN CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY (ASM_REWRITE_TAC[ESI; EDX; READ_COMPONENT_COMPOSE; READ_BOTTOM_32_ZX;
                       bottom_32; bottomhalf; READ_SUBWORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
         check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
       SAME_PRESERVE_VM_DAG_TAC THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `slot_sep:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       SUBGOAL_THEN `16 * val (slot_sep:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
       [UNDISCH_TAC `val (slot_sep:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (REWRITE_TAC[sep_arrays_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
       ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (SEP_PRESERVE_ARRAYS_TAC THEN NO_TAC) THEN
  TRY (STACK_MAYCHANGE_TAC `128` THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

let SEP_WATCH_RETURN_RC = prove
 (`!wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    capbind capenv deref_d fuel_en capwork mask nnodes nds nws
    ws_diseq ws_next ds_l ds_r ds_live same_d
    wi woke pairgen pkey_fn pgen_fn fuel.
     sep_watch_halts_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                         capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                         ws_diseq ws_next ds_l ds_r ds_live same_d
                         wi woke pairgen pkey_fn pgen_fn fuel
     ==> let rc = FST (sep_watch_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                     capbind capenv deref_d fuel_en capwork mask
                                     ws_diseq ws_next ds_l ds_r ds_live same_d
                                     wi woke pairgen pkey_fn pgen_fn fuel) in
         rc = word 1 \/ rc = word 0 \/ ival rc < &0`,
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[sep_watch_halts_aux; sep_watch_aux; LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `wi:int32 = word 0xffffffff` THEN ASM_REWRITE_TAC[FST] THEN
  ASM_CASES_TAC `(ds_live:int32->int32) ((ws_diseq:int32->int32) (wi:int32)) = word 0` THEN
  ASM_REWRITE_TAC[] THENL [
    STRIP_TAC THEN
    FIRST_ASSUM (fun th ->
      if is_forall (concl th) then
        MATCH_MP_TAC (SPECL [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                             `args_fn:int32->int32`; `val_fn:int32->int64`; `bind_fn:int64->int32`;
                             `env_fn:int64->int32`; `argv_fn:int32->int32`; `capbind:int32`; `capenv:int32`;
                             `deref_d:int32->num`; `fuel_en:int32`; `capwork:int64`; `mask:int64`;
                             `nnodes:num`; `nds:num`; `nws:num`;
                             `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                             `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                             `same_d:int32->int32->num`;
                             `(ws_next:int32->int32) (wi:int32)`; `woke:bool`; `pairgen:int32`;
                             `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`] th)
      else fail()) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    ABBREV_TAC `x:int32 = ds_l ((ws_diseq:int32->int32) (wi:int32))` THEN
    ABBREV_TAC `y:int32 = ds_r ((ws_diseq:int32->int32) (wi:int32))` THEN
    ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
    ABBREV_TAC `rx:int32 = deref_at next x (deref_d x)` THEN
    ABBREV_TAC `ry:int32 = deref_at next y (deref_d y)` THEN
    ASM_CASES_TAC `fuel_en:int32 = word 0 /\ rx:int32 = ry` THEN ASM_REWRITE_TAC[FST] THEN
    ASM_CASES_TAC `fuel_en:int32 = word 0 /\ word_and (word_or ((flags_fn:int32->byte) rx) (flags_fn ry)) (word 3) = word 0` THEN
    ASM_REWRITE_TAC[] THENL [
      FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `sep_watch_halts_aux`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM (fun th ->
        if is_forall (concl th) then
          MATCH_MP_TAC (SPECL [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                               `args_fn:int32->int32`; `val_fn:int32->int64`; `bind_fn:int64->int32`;
                               `env_fn:int64->int32`; `argv_fn:int32->int32`; `capbind:int32`; `capenv:int32`;
                               `deref_d:int32->num`; `fuel_en:int32`; `capwork:int64`; `mask:int64`;
                               `nnodes:num`; `nds:num`; `nws:num`;
                               `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                               `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                               `same_d:int32->int32->num`;
                               `(ws_next:int32->int32) (wi:int32)`; `woke:bool`; `pairgen:int32`;
                               `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`] th)
        else fail()) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `sep_watch_halts_aux`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ABBREV_TAC `sres = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                   capbind capenv deref_d fuel_en capwork mask pairgen
                                   (same_d x y) x y pkey_fn pgen_fn fuel` THEN
      ASM_CASES_TAC `ival (FST (sres:int64#int32#(int64->int64)#(int64->int32)#int64)) < &0` THEN
      ASM_REWRITE_TAC[FST] THEN
      ASM_CASES_TAC `FST (sres:int64#int32#(int64->int64)#(int64->int32)#int64) = word 0` THEN
      ASM_REWRITE_TAC[FST] THEN
      FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `sep_watch_halts_aux`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM (fun th ->
        if is_forall (concl th) then
          MATCH_MP_TAC (SPECL [`kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                               `args_fn:int32->int32`; `val_fn:int32->int64`; `bind_fn:int64->int32`;
                               `env_fn:int64->int32`; `argv_fn:int32->int32`; `capbind:int32`; `capenv:int32`;
                               `deref_d:int32->num`; `fuel_en:int32`; `capwork:int64`; `mask:int64`;
                               `nnodes:num`; `nds:num`; `nws:num`;
                               `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                               `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                               `same_d:int32->int32->num`;
                               `(ws_next:int32->int32) (wi:int32)`; `T`;
                               `FST (SND (sres:int64#int32#(int64->int64)#(int64->int32)#int64))`;
                               `FST (SND (SND (sres:int64#int32#(int64->int64)#(int64->int32)#int64)))`;
                               `FST (SND (SND (SND (sres:int64#int32#(int64->int64)#(int64->int32)#int64))))`;
                               `SND (SND (SND (SND (sres:int64#int32#(int64->int64)#(int64->int32)#int64))))`] th)
        else fail()) THEN
      ASM_REWRITE_TAC[]
    ]
  ]);;

let WORD_1_NE_0_AND_POS = prove
 (`~((word 1:int64) = word 0) /\ ~(ival (word 1:int64) < &0)`,
  CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV;
    REWRITE_TAC[GSYM BIT_63_EQ_IVAL_LT_0] THEN CONV_TAC WORD_REDUCE_CONV]);;

let WORD_SUBWORD_ZX8 = prove
 (`!(a:byte). word_subword (word_zx a:int64) (0, 8) = a`,
  CONV_TAC WORD_BLAST);;

let BYTE_OR_ZX_SUBWORD = prove
 (`!(a:byte) (b:byte).
     word_subword (word_or (word_zx a:int64) (word_zx b:int64)) (0, 8) = word_or a b`,
  CONV_TAC WORD_BLAST);;

let WORD_40_MUL_ZX_EAX = prove
 (`!(x:int32).
     word_shl (word_add (word_zx x:int64) (word (4 * val (word_zx x:int64)))) 3 =
       word (40 * val x):int64`,
  REWRITE_TAC[WORD_40_MUL]);;

let BYTE_CL_SIMP = prove
 (`(!a:byte. word_subword (word_zx (word_zx a:int32):int64) (0, 8):byte = a) /\
   (!a:byte. word_zx (word_zx (word_zx a:int32):int64):byte = a) /\
   (!hi:(56)word lo:byte. word_subword (word_join hi lo:int64) (0, 8):byte = lo) /\
   (!hi:(56)word lo:byte. word_zx (word_join hi lo:int64):byte = lo)`,
  REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let WORD_ADD_SIB1_NODE_FLAGS = prove
 (`!(nodes:int64) (x:int32).
     word_add nodes (word (1 * val (word (40 * val x):int64) + 1)) =
     word_add (word_add nodes (word (40 * val x))) (word 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MULT_CLAUSES; WORD_ADD; WORD_VAL] THEN CONV_TAC WORD_RULE);;

(* Watch-list loop lemma at pc + 0x936 (.Lsep_watch):
   returns at pc + 0x9d0 (.Lsep_next) with R15 = word (if woke' then 1 else 0) if FST res = 1,
   else at pc + 0x9f4 (.Lsep_ret) with RAX = FST res. *)
let TCALC_X86_SEPARATED_WATCH_LOOP = prove
 (`!wsteps pc vm nodes argv bind_p env_p work pairs ds ws watched watched_env trail
    nnodes nargv capbind capenv capwork mask ntrail nds nws
    kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn deref_d
    trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live same_d
    fuel_en sep_mark idx wi woke pairgen pkey_fn pgen_fn fuel stackpointer.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     sep_watch_halts_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                         capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                         ws_diseq ws_next ds_l ds_r ds_live same_d
                         wi woke pairgen pkey_fn pgen_fn fuel /\
     nnodes < 2 EXP 32 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     4 * val capwork <= 2 EXP 64 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     8 * val ntrail <= 2 EXP 64 /\ 16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\
     sep_nonoverlap pc vm nodes argv bind_p env_p work pairs ds ws watched watched_env trail
                    nnodes nargv capbind capenv capwork mask ntrail nds nws stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x936) /\
               read RSP s = word_sub stackpointer (word 56) /\
               read RBX s = vm /\
               read R12 s = word idx /\
               read R13 s = ntrail /\
               read R14 s = word_zx (wi:int32) /\
               read R15 s = (if woke then word 1 else word 0) /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s)
          (\s. let res = sep_watch_aux wsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                       capbind capenv deref_d fuel_en capwork mask
                                       ws_diseq ws_next ds_l ds_r ds_live same_d
                                       wi woke pairgen pkey_fn pgen_fn fuel in
               bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = (if FST res = word 1 then word (pc + 0x9d0) else word (pc + 0x9f4)) /\
               read RSP s = word_sub stackpointer (word 56) /\
               read RBX s = vm /\
               read R12 s = word idx /\
               read R13 s = ntrail /\
               (FST res = word 1 ==> read R15 s = (if FST (SND res) then word 1 else word 0)) /\
               (~(FST res = word 1) ==> read RAX s = FST res) /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND res)))) /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND res)) /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               pairs_mem pairs mask (FST (SND (SND (SND res)))) (FST (SND (SND (SND (SND res))))) s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s)
          (MAYCHANGE [RSP; RIP; RAX; RBP; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R14; R15] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 128), 72);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 172), 4);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    REWRITE_TAC[sep_watch_halts_aux];
    STRIP_TAC THEN
    ASM_CASES_TAC `wi:int32 = word 0xffffffff` THENL [
      (* End of watch list -> je .Lsep_next (pc + 0x9d0) *)
      REWRITE_TAC[sep_watch_aux] THEN ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
      ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x5f)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 95 = pc + 2358`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      SEP_RO_FINISH_TAC;
      (* Active watch entry wi < nws *)
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[sep_watch_halts_aux; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `sep_watch_halts_aux`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ABBREV_TAC `didx:int32 = ws_diseq (wi:int32)` THEN
      ABBREV_TAC `wi':int32 = ws_next (wi:int32)` THEN
      ASM_CASES_TAC `ds_live (didx:int32) = (word 0:int32)` THENL [
        (* Dead disequality -> skip and jump back to pc + 0x936 *)
        FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `ds_live:int32->int32`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        REWRITE_TAC[sep_watch_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x936`
         `\s. read RSP s = word_sub stackpointer (word 56) /\
              read RBX s = vm /\
              read R12 s = word idx /\
              read R13 s = ntrail /\
              read R14 s = word_zx (wi':int32) /\
              read R15 s = (if woke then word 1 else word 0) /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              pairs_mem pairs mask pkey_fn pgen_fn s /\
              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
          INST_ASSUM_TAC `wi:int32` (fun tm -> can (find_term ((=) `ws_diseq:int32->int32`)) tm) THEN
          INST_ASSUM_TAC `didx:int32` (fun tm -> can (find_term ((=) `ds_live:int32->int32`)) tm) THEN
          ABBREV_TAC `dp:int64 = word_add ds (word (16 * val (didx:int32)))` THEN
          ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x5f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 95 = pc + 2358`]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add ws (word (8 * val (word_zx (wi:int32):int64))))) s2 = didx /\
                        read (memory :> bytes32 (word_add ws (word (8 * val (word_zx (wi:int32):int64) + 4)))) s2 = wi'`
            STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--8) THEN
          SUBGOAL_THEN `read RCX s8 = dp`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s8` then h else th)) THENL
          [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_SHL_4_EQ_16; VAL_WORD_ZX_32_64] THEN
           EXPAND_TAC "dp" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (9--10) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
          SEP_RO_FINISH_TAC;
          FIRST_X_ASSUM (MP_TAC o SPECL
            [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
             `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
             `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
             `ntrail:int64`; `nds:num`; `nws:num`;
             `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
             `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
             `deref_d:int32->num`; `trail_slot:num->int32`; `trail_old:num->int32`;
             `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
             `ws_diseq:int32->int32`; `ws_next:int32->int32`;
             `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`; `same_d:int32->int32->num`;
             `fuel_en:int32`; `sep_mark:int32`; `idx:num`; `wi':int32`; `woke:bool`; `pairgen:int32`;
             `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          DISCH_THEN ACCEPT_TAC
        ];
        (* Live disequality: load x -> r10d, y -> r11d, check fuel_en *)
        FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `ds_live:int32->int32`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ABBREV_TAC `x:int32 = ds_l (didx:int32)` THEN
        ABBREV_TAC `y:int32 = ds_r (didx:int32)` THEN
        ABBREV_TAC `next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv` THEN
        ABBREV_TAC `rx:int32 = deref_at next x (deref_d x)` THEN
        ABBREV_TAC `ry:int32 = deref_at next y (deref_d y)` THEN
        (* Helper sub-sequence: reach pc + 0x965 with r10=zx x, r11=zx y *)
        ENSURES_SEQUENCE_TAC `pc + 0x965`
         `\s. read RSP s = word_sub stackpointer (word 56) /\
              read RBX s = vm /\
              read R12 s = word idx /\
              read R13 s = ntrail /\
              read R14 s = word_zx (wi':int32) /\
              read R15 s = (if woke then word 1 else word 0) /\
              read R10 s = word_zx (x:int32) /\
              read R11 s = word_zx (y:int32) /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              pairs_mem pairs mask pkey_fn pgen_fn s /\
              sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                             trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
          INST_ASSUM_TAC `wi:int32` (fun tm -> can (find_term ((=) `ws_diseq:int32->int32`)) tm) THEN
          INST_ASSUM_TAC `didx:int32` (fun tm -> can (find_term ((=) `ds_live:int32->int32`)) tm) THEN
          ABBREV_TAC `dp:int64 = word_add ds (word (16 * val (didx:int32)))` THEN
          ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x5f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 95 = pc + 2358`]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add ws (word (8 * val (word_zx (wi:int32):int64))))) s2 = didx /\
                        read (memory :> bytes32 (word_add ws (word (8 * val (word_zx (wi:int32):int64) + 4)))) s2 = wi'`
            STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--8) THEN
          SUBGOAL_THEN `read RCX s8 = dp`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s8` then h else th)) THENL
          [ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_SHL_4_EQ_16; VAL_WORD_ZX_32_64] THEN
           EXPAND_TAC "dp" THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (9--10) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (11--12) THEN
          SEP_RO_FINISH_TAC;
          (* Now at pc + 0x965: test fuel_en == 0 for fast path vs fallback to .Lsep_same (pc + 0x9b0) *)
          SUBGOAL_THEN
            `(!i. i < (deref_d:int32->num) (x:int32) ==> ~((next:int32->int32) (deref_at next x i) = word 0)) /\
             (next:int32->int32) (rx:int32) = word 0 /\
             val (rx:int32) < nnodes /\
             (!i. i < (deref_d:int32->num) (y:int32) ==> ~((next:int32->int32) (deref_at next y i) = word 0)) /\
             (next:int32->int32) (ry:int32) = word 0 /\
             val (ry:int32) < nnodes`
            STRIP_ASSUME_TAC THENL [
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `vm_dag_wf`)) (concl th)
              then let wf = REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th in
                   MP_TAC (CONJ (MP (SPEC `x:int32` wf) (ASSUME `val (x:int32) < nnodes`))
                                (MP (SPEC `y:int32` wf) (ASSUME `val (y:int32) < nnodes`)))
              else fail()) THEN
            ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MAP_EVERY EXPAND_TAC ["rx"; "ry"] THEN
            ASM_SIMP_TAC[LE_REFL]; ALL_TAC
          ] THEN
          (* Split on fast-path completion vs reaching .Lsep_same (pc + 0x9b0) *)
          ASM_CASES_TAC `fuel_en:int32 = word 0 /\ rx:int32 = ry` THENL [
            (* Fast-path violation: fuel_en = 0 /\ rx = ry -> return 0 at pc + 0x9f4 *)
            REWRITE_TAC[sep_watch_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
            SUBGOAL_THEN `~((word 0:int64) = word 1)` (fun h -> REWRITE_TAC[h]) THENL
            [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
            (* Sequence 1: call deref(x) -> pc + 0x979 with RAX = word_zx rx *)
            ENSURES_SEQUENCE_TAC `pc + 0x979`
             `\s. read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\
                  read R10 s = word_zx (x:int32) /\
                  read R11 s = word_zx (y:int32) /\
                  read R12 s = word idx /\
                  read R13 s = ntrail /\
                  read R14 s = word_zx (wi':int32) /\
                  read R15 s = (if woke then word 1 else word 0) /\
                  read RAX s = word_zx (rx:int32) /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  pairs_mem pairs mask pkey_fn pgen_fn s /\
                  sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                 trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc:num`
               `\s. read RSP s = word_sub stackpointer (word 64) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x979) /\
                    read RDI s = vm /\ read ESI s = x /\
                    read RBX s = vm /\ read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                    read R12 s = word idx /\ read R13 s = ntrail /\
                    read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s /\
                    sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                   trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                UNPACK_SEP_NONOVERLAP_TAC THEN
                ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x8e)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 142 = pc + 2405`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--4) THEN
                X86_STEP_NORM_TAC TCALC_X86_SEPARATED_EXEC 5 THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                SEP_PRESERVE_ALL_TAC;
                MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                               `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                               `bind_fn:int64->int32`; `env_fn:int64->int32`; `x:int32`; `(deref_d:int32->num) x`;
                               `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x979):int64`]
                              TCALC_X86_DEREF_CORRECT) THEN
                ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
                  REPEAT CONJ_TAC THENL [
                    FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                    FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                    MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                    MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                          `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                    ASM_REWRITE_TAC[]
                  ];
                  SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                  [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                ]
              ];
              (* Sequence 2: move rx->ebp, call deref(y) -> pc + 0x986 with RAX = word_zx ry *)
              ENSURES_SEQUENCE_TAC `pc + 0x986`
               `\s. read RSP s = word_sub stackpointer (word 56) /\
                    read RBX s = vm /\ read RBP s = word_zx (rx:int32) /\
                    read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                    read R12 s = word idx /\ read R13 s = ntrail /\
                    read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                    read RAX s = word_zx (ry:int32) /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s /\
                    sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                   trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
              CONJ_TAC THENL [
                ENSURES_SEQUENCE_TAC `pc:num`
                 `\s. read RSP s = word_sub stackpointer (word 64) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x986) /\
                      read RDI s = vm /\ read ESI s = y /\
                      read RBX s = vm /\ read RBP s = word_zx (rx:int32) /\
                      read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                      read R12 s = word idx /\ read R13 s = ntrail /\
                      read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                      pairs_mem pairs mask pkey_fn pgen_fn s /\
                      sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                     trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                  UNPACK_SEP_NONOVERLAP_TAC THEN
                  ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xa2)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 162 = pc + 2425`]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--3) THEN
                  X86_STEP_NORM_TAC TCALC_X86_SEPARATED_EXEC 4 THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                  SEP_PRESERVE_ALL_TAC;
                  MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                                 `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                                 `bind_fn:int64->int32`; `env_fn:int64->int32`; `y:int32`; `(deref_d:int32->num) y`;
                                 `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x986):int64`]
                                TCALC_X86_DEREF_CORRECT) THEN
                  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
                    REPEAT CONJ_TAC THENL [
                      FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                      MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                      MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                            `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                      ASM_REWRITE_TAC[]
                    ];
                    SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                    TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                  ]
                ];
                (* cmp eax, ebp -> je .Lsep_fail -> xor eax,eax -> pc + 0x9f4 *)
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xaf)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 175 = pc + 2438`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC [3] THEN
                SEP_RO_FINISH_TAC
              ]
            ];
            ASM_CASES_TAC `fuel_en:int32 = word 0 /\ word_and (word_or ((flags_fn:int32->byte) rx) (flags_fn ry)) (word 3) = word 0` THENL [
              (* Fast-path closed distinct: skip same and jump back to pc + 0x936 with unchanged woke *)
              SUBGOAL_THEN `~(rx:int32 = ry)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
              REWRITE_TAC[sep_watch_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x936`
               `\s. read RSP s = word_sub stackpointer (word 56) /\
                    read RBX s = vm /\ read R12 s = word idx /\ read R13 s = ntrail /\
                    read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s /\
                    sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                   trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
              CONJ_TAC THENL [
                (* Call deref(x), call deref(y), check closed-distinct -> je 0x936 *)
                ENSURES_SEQUENCE_TAC `pc + 0x979`
                 `\s. read RSP s = word_sub stackpointer (word 56) /\
                      read RBX s = vm /\ read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                      read R12 s = word idx /\ read R13 s = ntrail /\
                      read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                      read RAX s = word_zx (rx:int32) /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                      pairs_mem pairs mask pkey_fn pgen_fn s /\
                      sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                     trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc:num`
                   `\s. read RSP s = word_sub stackpointer (word 64) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x979) /\
                        read RDI s = vm /\ read ESI s = x /\
                        read RBX s = vm /\ read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                        read R12 s = word idx /\ read R13 s = ntrail /\
                        read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        pairs_mem pairs mask pkey_fn pgen_fn s /\
                        sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                       trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                    UNPACK_SEP_NONOVERLAP_TAC THEN
                    ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x8e)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 142 = pc + 2405`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--4) THEN
                    X86_STEP_NORM_TAC TCALC_X86_SEPARATED_EXEC 5 THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                    SEP_PRESERVE_ALL_TAC;
                    MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                                   `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                                   `bind_fn:int64->int32`; `env_fn:int64->int32`; `x:int32`; `(deref_d:int32->num) x`;
                                   `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x979):int64`]
                                  TCALC_X86_DEREF_CORRECT) THEN
                    ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
                      REPEAT CONJ_TAC THENL [
                        FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                        FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                        MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                        MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                              `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                        ASM_REWRITE_TAC[]
                      ];
                      SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                      SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                      TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                    ]
                  ];
                  ENSURES_SEQUENCE_TAC `pc + 0x986`
                   `\s. read RSP s = word_sub stackpointer (word 56) /\
                        read RBX s = vm /\ read RBP s = word_zx (rx:int32) /\
                        read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                        read R12 s = word idx /\ read R13 s = ntrail /\
                        read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                        read RAX s = word_zx (ry:int32) /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        pairs_mem pairs mask pkey_fn pgen_fn s /\
                        sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                       trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc:num`
                     `\s. read RSP s = word_sub stackpointer (word 64) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x986) /\
                          read RDI s = vm /\ read ESI s = y /\
                          read RBX s = vm /\ read RBP s = word_zx (rx:int32) /\
                          read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                          read R12 s = word idx /\ read R13 s = ntrail /\
                          read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                          pairs_mem pairs mask pkey_fn pgen_fn s /\
                          sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                         trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                      UNPACK_SEP_NONOVERLAP_TAC THEN
                      ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xa2)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 162 = pc + 2425`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--3) THEN
                      X86_STEP_NORM_TAC TCALC_X86_SEPARATED_EXEC 4 THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                      SEP_PRESERVE_ALL_TAC;
                      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                                     `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                                     `bind_fn:int64->int32`; `env_fn:int64->int32`; `y:int32`; `(deref_d:int32->num) y`;
                                     `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x986):int64`]
                                    TCALC_X86_DEREF_CORRECT) THEN
                      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
                        REPEAT CONJ_TAC THENL [
                          FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                          MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                          MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                                `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                          ASM_REWRITE_TAC[]
                        ];
                        SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                        TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                      ]
                    ];
                    (* Check flags_fn rx | flags_fn ry & 3 == 0 -> je pc + 0x936 *)
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                    INST_ASSUM_TAC `rx:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                    INST_ASSUM_TAC `ry:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                    ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xaf)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 175 = pc + 2438`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--5) THEN
                    NORMALIZE_REG_TAC `read R9 s5` [WORD_ZX_32_64_32; WORD_40_MUL_ZX_EAX; WORD_40_MUL] THEN
                    SUBGOAL_THEN `read (memory :> bytes8 (word_add nodes (word (1 * val (word (40 * val (rx:int32)):int64) + 1)))) s5 = flags_fn rx`
                      ASSUME_TAC THENL [REWRITE_TAC[WORD_ADD_SIB1_NODE_FLAGS] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (6--9) THEN
                    NORMALIZE_REG_TAC `read R9 s9` [WORD_ZX_32_64_32; WORD_40_MUL_ZX_EAX; WORD_40_MUL] THEN
                    SUBGOAL_THEN `read (memory :> bytes8 (word_add nodes (word (1 * val (word (40 * val (ry:int32)):int64) + 1)))) s9 = flags_fn ry`
                      ASSUME_TAC THENL [REWRITE_TAC[WORD_ADD_SIB1_NODE_FLAGS] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (10--12) THEN
                    RESOLVE_RIP_TAC[BYTE_CL_SIMP; WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; WORD_SUBWORD_ZX8; BYTE_OR_ZX_SUBWORD; VAL_WORD_0; VAL_EQ_0; WORD_ZX_32_64_32] THEN
                    SEP_RO_FINISH_TAC
                  ]
                ];
                (* IH for next watch entry wi' with same woke *)
                FIRST_X_ASSUM (MP_TAC o SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
                   `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
                   `ntrail:int64`; `nds:num`; `nws:num`;
                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                   `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                   `deref_d:int32->num`; `trail_slot:num->int32`; `trail_old:num->int32`;
                   `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                   `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                   `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`; `same_d:int32->int32->num`;
                   `fuel_en:int32`; `sep_mark:int32`; `idx:num`; `wi':int32`; `woke:bool`; `pairgen:int32`;
                   `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]) THEN
                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                ANTS_TAC THENL [
                  FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `sep_watch_halts_aux`)) (concl th))) THEN
                  ASM_REWRITE_TAC[];
                  DISCH_THEN ACCEPT_TAC
                ]
              ];
              (* Fallback to .Lsep_same (pc + 0x9b0): either fuel_en <> 0, or fuel_en = 0 and open distinct *)
              FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `sep_watch_halts_aux`)) (concl th))) THEN
              ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
              ABBREV_TAC `sres = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                           capbind capenv deref_d fuel_en capwork mask pairgen
                                           (same_d x y) x y pkey_fn pgen_fn fuel` THEN
              ABBREV_TUPLE_TAC "sres" ["rc"; "pairgen'"; "pkey'"; "pgen'"; "fuel'"] THEN
              (* Reach pc + 0x9b0 (.Lsep_same) in both fuel_en <> 0 and fuel_en = 0 cases *)
              ENSURES_SEQUENCE_TAC `pc + 0x9b0`
               `\s. read RSP s = word_sub stackpointer (word 56) /\
                    read RBX s = vm /\ read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                    read R12 s = word idx /\ read R13 s = ntrail /\
                    read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s /\
                    sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                   trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
              CONJ_TAC THENL [
                ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
                  SUBGOAL_THEN `~(rx:int32 = ry) /\ ~(word_and (word_or ((flags_fn:int32->byte) rx) (flags_fn ry)) (word 3) = word 0)`
                    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x979`
                   `\s. read RSP s = word_sub stackpointer (word 56) /\
                        read RBX s = vm /\ read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                        read R12 s = word idx /\ read R13 s = ntrail /\
                        read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                        read RAX s = word_zx (rx:int32) /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        pairs_mem pairs mask pkey_fn pgen_fn s /\
                        sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                       trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                  CONJ_TAC THENL [
                    ENSURES_SEQUENCE_TAC `pc:num`
                     `\s. read RSP s = word_sub stackpointer (word 64) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x979) /\
                          read RDI s = vm /\ read ESI s = x /\
                          read RBX s = vm /\ read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                          read R12 s = word idx /\ read R13 s = ntrail /\
                          read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                          pairs_mem pairs mask pkey_fn pgen_fn s /\
                          sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                         trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                      UNPACK_SEP_NONOVERLAP_TAC THEN
                      ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x8e)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 142 = pc + 2405`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--4) THEN
                      X86_STEP_NORM_TAC TCALC_X86_SEPARATED_EXEC 5 THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                      SEP_PRESERVE_ALL_TAC;
                      MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                                     `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                                     `bind_fn:int64->int32`; `env_fn:int64->int32`; `x:int32`; `(deref_d:int32->num) x`;
                                     `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x979):int64`]
                                    TCALC_X86_DEREF_CORRECT) THEN
                      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
                        REPEAT CONJ_TAC THENL [
                          FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                          MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                          MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                                `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                          ASM_REWRITE_TAC[]
                        ];
                        SAFE_SUBSUMED_MAYCHANGE_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                        TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                      ]
                    ];
                    ENSURES_SEQUENCE_TAC `pc + 0x986`
                     `\s. read RSP s = word_sub stackpointer (word 56) /\
                          read RBX s = vm /\ read RBP s = word_zx (rx:int32) /\
                          read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                          read R12 s = word idx /\ read R13 s = ntrail /\
                          read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                          read RAX s = word_zx (ry:int32) /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                          pairs_mem pairs mask pkey_fn pgen_fn s /\
                          sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                         trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                    CONJ_TAC THENL [
                      ENSURES_SEQUENCE_TAC `pc:num`
                       `\s. read RSP s = word_sub stackpointer (word 64) /\
                            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x986) /\
                            read RDI s = vm /\ read ESI s = y /\
                            read RBX s = vm /\ read RBP s = word_zx (rx:int32) /\
                            read R10 s = word_zx (x:int32) /\ read R11 s = word_zx (y:int32) /\
                            read R12 s = word idx /\ read R13 s = ntrail /\
                            read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                            read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                            pairs_mem pairs mask pkey_fn pgen_fn s /\
                            sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                           trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                        UNPACK_SEP_NONOVERLAP_TAC THEN
                        ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xa2)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 162 = pc + 2425`]; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--3) THEN
                        X86_STEP_NORM_TAC TCALC_X86_SEPARATED_EXEC 4 THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                        SEP_PRESERVE_ALL_TAC;
                        MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                                       `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`; `val_fn:int32->int64`;
                                       `bind_fn:int64->int32`; `env_fn:int64->int32`; `y:int32`; `(deref_d:int32->num) y`;
                                       `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x986):int64`]
                                      TCALC_X86_DEREF_CORRECT) THEN
                        ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; SOME_FLAGS] THEN
                        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
                          REPEAT CONJ_TAC THENL [
                            FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                            FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                              check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                            MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                            MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`; `flags_fn:int32->byte`;
                                                  `nargs_fn:int32->int32`; `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                            ASM_REWRITE_TAC[]
                          ];
                          SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                          SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                          [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                          ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                          TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (MATCH_MP_TAC SEP_ARRAYS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                        ]
                      ];
                      (* flags open -> fall through to pc + 0x9b0 *)
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                      INST_ASSUM_TAC `rx:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                      INST_ASSUM_TAC `ry:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                      ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xaf)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 175 = pc + 2438`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--5) THEN
                      NORMALIZE_REG_TAC `read R9 s5` [WORD_ZX_32_64_32; WORD_40_MUL_ZX_EAX; WORD_40_MUL] THEN
                      SUBGOAL_THEN `read (memory :> bytes8 (word_add nodes (word (1 * val (word (40 * val (rx:int32)):int64) + 1)))) s5 = flags_fn rx`
                        ASSUME_TAC THENL [REWRITE_TAC[WORD_ADD_SIB1_NODE_FLAGS] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (6--9) THEN
                      NORMALIZE_REG_TAC `read R9 s9` [WORD_ZX_32_64_32; WORD_40_MUL_ZX_EAX; WORD_40_MUL] THEN
                      SUBGOAL_THEN `read (memory :> bytes8 (word_add nodes (word (1 * val (word (40 * val (ry:int32)):int64) + 1)))) s9 = flags_fn ry`
                        ASSUME_TAC THENL [REWRITE_TAC[WORD_ADD_SIB1_NODE_FLAGS] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (10--12) THEN
                      RESOLVE_RIP_TAC[BYTE_CL_SIMP; WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; WORD_SUBWORD_ZX8; BYTE_OR_ZX_SUBWORD; VAL_WORD_0; VAL_EQ_0; WORD_ZX_32_64_32] THEN
                      SEP_RO_FINISH_TAC
                    ]
                  ];
                  (* fuel_en <> 0 -> jne pc + 0x9b0 immediately *)
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                  ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x8e)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 142 = pc + 2405`]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
                  SEP_RO_FINISH_TAC
                ];
                (* Now at pc + 0x9b0 (.Lsep_same): CALL tcalc_x86_same(vm, x, y) -> pc + 0x9be *)
                ENSURES_SEQUENCE_TAC `pc + 0x9be`
                 `\s. read RSP s = word_sub stackpointer (word 56) /\
                      read RBX s = vm /\ read R12 s = word idx /\ read R13 s = ntrail /\
                      read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                      read RAX s = rc /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                      read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                 kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                      pairs_mem pairs mask pkey' pgen' s /\
                      sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                     trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                CONJ_TAC THENL [
                  ENSURES_SEQUENCE_TAC `pc + 0x43a`
                   `\s. read RSP s = word_sub stackpointer (word 64) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x9be) /\
                        read RDI s = vm /\ read ESI s = x /\ read EDX s = y /\
                        read RBX s = vm /\ read R12 s = word idx /\ read R13 s = ntrail /\
                        read R14 s = word_zx (wi':int32) /\ read R15 s = (if woke then word 1 else word 0) /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        pairs_mem pairs mask pkey_fn pgen_fn s /\
                        sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                       trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                    UNPACK_SEP_NONOVERLAP_TAC THEN
                    ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xd9)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 217 = pc + 2480`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--3) THEN
                    X86_STEP_NORM_TAC TCALC_X86_SEPARATED_EXEC 4 THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                    SEP_PRESERVE_ALL_TAC;
                    (* Compositional CALL to TCALC_X86_SAME_CORRECT *)
                    MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                   `work:int64`; `pairs:int64`; `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                                   `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                                   `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                                   `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                                   `deref_d:int32->num`; `x:int32`; `y:int32`; `fuel_en:int32`; `pairgen:int32`;
                                   `(same_d:int32->int32->num) (x:int32) (y:int32)`;
                                   `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`;
                                   `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x9be):int64`]
                                  TCALC_X86_SAME_CORRECT) THEN
                    REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                    ANTS_TAC THENL [
                      ASM_REWRITE_TAC[] THEN
                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[sep_nonoverlap; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `sep_nonoverlap`)) (concl th))) THEN SIMP_TAC[];
                      DISCH_THEN (fun th -> ASSUM_LIST (fun asl ->
                        let abbs = filter (fun a -> is_eq (concl a) && is_var (rhs (concl a)) && not (is_var (lhs (concl a)))) asl in
                        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (REWRITE_RULE abbs th)))) THEN
                      UNPACK_SEP_NONOVERLAP_TAC THEN
                      REPEAT CONJ_TAC THENL [
                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 64)) (word 64) =
                                      word_sub stackpointer (word 128)` SUBST1_TAC THENL
                        [CONV_TAC WORD_RULE; SAFE_SUBSUMED_MAYCHANGE_TAC];
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                        SUBGOAL_THEN `word_sub (word_sub (stackpointer:int64) (word 64)) (word 64) =
                                      word_sub stackpointer (word 128)`
                          (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h])) THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
                        ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (MAP_EVERY EXPAND_TAC ["pkey'"; "pgen'"; "sres"] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        SEP_PRESERVE_ALL_TAC
                      ]
                    ]
                  ];
                  (* Dispatch on rc at pc + 0x9be *)
                  ASM_CASES_TAC `ival (rc:int64) < &0` THENL [
                    REWRITE_TAC[sep_watch_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                    SUBGOAL_THEN `~(rc:int64 = word 1)` ASSUME_TAC THENL
                    [DISCH_THEN SUBST_ALL_TAC THEN MP_TAC WORD_1_NE_0_AND_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                    ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xe7)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 231 = pc + 2494`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                    SEP_RO_FINISH_TAC;
                    ASM_CASES_TAC `rc:int64 = word 0` THENL [
                      (* same returned 0 -> set r15d = 1 (woke = T), jump back to pc + 0x936 *)
                      ASSUME_TAC IVAL_WORD_0_NOT_LT_0 THEN
                      REWRITE_TAC[sep_watch_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x936`
                       `\s. read RSP s = word_sub stackpointer (word 56) /\
                            read RBX s = vm /\ read R12 s = word idx /\ read R13 s = ntrail /\
                            read R14 s = word_zx (wi':int32) /\ read R15 s = word 1 /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                            read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
                            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                            pairs_mem pairs mask pkey' pgen' s /\
                            sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                           trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                        ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xe7)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 231 = pc + 2494`]; ALL_TAC] THEN
                        X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                        X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC [3] THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                        X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (4--5) THEN
                        SEP_RO_FINISH_TAC;
                        FIRST_X_ASSUM (MP_TAC o SPECL
                          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                           `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
                           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
                           `ntrail:int64`; `nds:num`; `nws:num`;
                           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                           `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                           `deref_d:int32->num`; `trail_slot:num->int32`; `trail_old:num->int32`;
                           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`; `same_d:int32->int32->num`;
                           `fuel_en:int32`; `sep_mark:int32`; `idx:num`; `wi':int32`; `T`; `pairgen':int32`;
                           `pkey':int64->int64`; `pgen':int64->int32`; `fuel':int64`; `stackpointer:int64`]) THEN
                        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                        ANTS_TAC THENL [
                          FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && can (find_term ((=) `sep_watch_halts_aux`)) (concl th))) THEN
                          ASM_REWRITE_TAC[];
                          DISCH_THEN ACCEPT_TAC
                        ]
                      ];
                      (* same returned > 0 -> disequality violated -> xor eax,eax -> pc + 0x9f4 *)
                      REWRITE_TAC[sep_watch_aux; LET_DEF; LET_END_DEF] THEN
                      ASM_REWRITE_TAC[FST; SND; WORD_1_NE_0_AND_POS] THEN
                      SUBGOAL_THEN `~((word 0:int64) = word 1)` (fun h -> REWRITE_TAC[h]) THENL
                      [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
                      ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xe7)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 231 = pc + 2494`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC [3] THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC [4] THEN
                      SEP_RO_FINISH_TAC
                    ]
                  ]
                ]
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

(* Trail-watched loop lemma at pc + 0x8f6 (.Lsep_trail) -> exits at pc + 0x9f4 (.Lsep_ret). *)
let TCALC_X86_SEPARATED_TRAIL_LOOP = prove
 (`!cnt pc vm nodes argv bind_p env_p work pairs ds ws watched watched_env trail
    nnodes nargv capbind capenv capwork mask ntrail nds nws
    kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn deref_d
    trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
    fuel_en sep_mark idx woke pairgen pkey_fn pgen_fn fuel stackpointer.
     (cnt = 0 ==> val ntrail <= idx) /\
     (0 < cnt ==> idx + cnt = val (ntrail:int64)) /\
     idx < 2 EXP 64 /\
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     sep_trail_halts_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                         capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                         trail_slot trail_old watch_hd watch_env_hd
                         ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                         idx woke pairgen pkey_fn pgen_fn fuel /\
     nnodes < 2 EXP 32 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     4 * val capwork <= 2 EXP 64 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     8 * val ntrail <= 2 EXP 64 /\ 16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\
     sep_nonoverlap pc vm nodes argv bind_p env_p work pairs ds ws watched watched_env trail
                    nnodes nargv capbind capenv capwork mask ntrail nds nws stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x8f6) /\
               read RSP s = word_sub stackpointer (word 56) /\
               read RBX s = vm /\
               read R12 s = word idx /\
               read R13 s = ntrail /\
               read R15 s = (if woke then word 1 else word 0) /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s)
          (\s. let res = sep_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                       capbind capenv deref_d fuel_en capwork mask
                                       ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                                       ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                                       idx woke pairgen pkey_fn pgen_fn fuel in
               bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x9f4) /\
               read RSP s = word_sub stackpointer (word 56) /\
               read RAX s = FST res /\
               read (memory :> bytes32 (word_add vm (word 220))) s = FST (SND res) /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND res)))) /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND res)) /\
               pairs_mem pairs mask (FST (SND (SND (SND res)))) (FST (SND (SND (SND (SND res))))) s)
          (MAYCHANGE [RSP; RIP; RAX; RBP; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R14; R15] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 128), 72);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 172), 4);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THENL [
    (* cnt = 0: val ntrail <= idx -> jae .Lsep_ok -> branch on woke *)
    STRIP_TAC THEN
    SUBGOAL_THEN `val (ntrail:int64) <= idx /\ val (word idx:int64) = idx` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL [ASM_REWRITE_TAC[];
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    ASM_CASES_TAC `woke:bool` THENL [
      (* woke = T -> mov $2,%eax; jmp .Lsep_ret without modifying sep_mark *)
      REWRITE_TAC[sep_trail_aux; FST; SND] THEN ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
      ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x1f)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 31 = pc + 2294`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--4) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (5--6) THEN
      SEP_RO_FINISH_TAC;
      (* woke = F -> write vm->sep_mark = word_zx ntrail; mov $1,%eax; jmp .Lsep_ret *)
      REWRITE_TAC[sep_trail_aux; FST; SND] THEN ASM_REWRITE_TAC[] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
      UNPACK_SEP_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x1f)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 31 = pc + 2294`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--4) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (5--7) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
      SEP_PRESERVE_ALL_TAC
    ];
    (* SUC cnt: idx < val ntrail *)
    STRIP_TAC THEN
    SUBGOAL_THEN `idx + SUC cnt = val (ntrail:int64)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[ARITH_RULE `0 < SUC n`]; ALL_TAC] THEN
    SUBGOAL_THEN `idx < val (ntrail:int64) /\ val (word idx:int64) = idx /\ ~(val (ntrail:int64) <= idx)`
      STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THEN TRY SAFE_ARITH_TAC THEN
     REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `entry:int32 = trail_slot (idx:num)` THEN
    ASM_CASES_TAC `~((trail_old:num->int32) idx = word 0)` THENL [
      (* Path-compression trail entry (trail_old <> 0): skip to .Lsep_next -> inc r12; jmp .Lsep_trail *)
      REWRITE_TAC[sep_trail_aux; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x8f6`
       `\s. read RSP s = word_sub stackpointer (word 56) /\
            read RBX s = vm /\ read R12 s = word (SUC idx) /\ read R13 s = ntrail /\
            read R15 s = (if woke then word 1 else word 0) /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
            pairs_mem pairs mask pkey_fn pgen_fn s /\
            sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                           trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
        INST_ASSUM_TAC `idx:num` (fun tm -> can (find_term ((=) `trail_old:num->int32`)) tm) THEN
        ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x1f)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 31 = pc + 2294`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add trail (word (8 * val (word idx:int64) + 4)))) s2 = trail_old idx`
          ASSUME_TAC THENL
        [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--5) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ_0; VAL_EQ] THEN
        X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (6--7) THEN
        SEP_RO_FINISH_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
           `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
           `ntrail:int64`; `nds:num`; `nws:num`;
           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
           `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
           `deref_d:int32->num`; `trail_slot:num->int32`; `trail_old:num->int32`;
           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
           `same_d:int32->int32->num`; `watch_d:num->num`;
           `fuel_en:int32`; `sep_mark:int32`; `SUC idx`; `woke:bool`; `pairgen:int32`;
           `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
        ANTS_TAC THENL [
          REPEAT CONJ_TAC THEN
          TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
          TRY (MP_TAC (ISPEC `ntrail:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
          FIRST_ASSUM (MP_TAC o REWRITE_RULE[sep_trail_halts_aux; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `sep_trail_halts_aux`)) (concl th))) THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN ACCEPT_TAC
        ]
      ];
      (* Fresh bind entry (trail_old = 0): dispatch frame watched[] vs local watched_env[] *)
      SUBGOAL_THEN `(trail_old:num->int32) idx = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM (MP_TAC o REWRITE_RULE[sep_trail_halts_aux; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `sep_trail_halts_aux`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ABBREV_TAC `wi0:int32 = if bit 31 (entry:int32) then watch_env_hd (word_and entry (word 0x7fffffff)) else watch_hd entry` THEN
      ABBREV_TAC `wres = sep_watch_aux ((watch_d:num->num) (idx:num)) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                       capbind capenv deref_d fuel_en capwork mask
                                       ws_diseq ws_next ds_l ds_r ds_live same_d
                                       wi0 woke pairgen pkey_fn pgen_fn fuel` THEN
      ABBREV_TUPLE_TAC "wres" ["rc"; "woke'"; "pairgen'"; "pkey'"; "pgen'"; "fuel'"] THEN
      SUBGOAL_THEN `rc:int64 = word 1 \/ rc = word 0 \/ ival rc < &0` ASSUME_TAC THENL
      [FIRST_ASSUM (MP_TAC o MATCH_MP (REWRITE_RULE[LET_DEF; LET_END_DEF] SEP_WATCH_RETURN_RC)) THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
      (* Reach pc + 0x936 with R14 = word_zx wi0 *)
      ENSURES_SEQUENCE_TAC `pc + 0x936`
       `\s. read RSP s = word_sub stackpointer (word 56) /\
            read RBX s = vm /\ read R12 s = word idx /\ read R13 s = ntrail /\
            read R14 s = word_zx (wi0:int32) /\ read R15 s = (if woke then word 1 else word 0) /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
            read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
            pairs_mem pairs mask pkey_fn pgen_fn s /\
            sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                           trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
      CONJ_TAC THENL [
        ASM_CASES_TAC `bit 31 (entry:int32)` THENL [
          (* Local-env trail entry: mask bit 31, load watched_env[slot] *)
          ABBREV_TAC `eslot:int32 = word_and (entry:int32) (word 0x7fffffff)` THEN
          SUBGOAL_THEN `wi0:int32 = (watch_env_hd:int32->int32) (eslot:int32)` ASSUME_TAC THENL
          [UNABBREV_TAC "wi0" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `val (eslot:int32) < val (capenv:int32)` ASSUME_TAC THENL
          [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && fst (dest_cond (concl th)) = `bit 31 (entry:int32)`)) THEN
           ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
          INST_ASSUM_TAC `idx:num` (fun tm -> can (find_term ((=) `trail_slot:num->int32`)) tm) THEN
          INST_ASSUM_TAC `eslot:int32` (fun tm -> can (find_term ((=) `watch_env_hd:int32->int32`)) tm) THEN
          ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x1f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 31 = pc + 2294`]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add trail (word (8 * val (word idx:int64) + 4)))) s2 = word 0 /\
                        read (memory :> bytes32 (word_add trail (word (8 * val (word idx:int64))))) s2 = entry`
            STRIP_ASSUME_TAC THENL
          [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (6--8) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; ARITH_RULE `0x80000000 = 2 EXP 31`; TESTL_BIT; ARITH_RULE `31 < 32`] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (9--10) THEN
          SUBGOAL_THEN `read RCX s10 = word_zx (eslot:int32)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RCX s10` then h else th)) THENL
          [ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN EXPAND_TAC "eslot" THEN REFL_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add watched_env (word (4 * val (word_zx (eslot:int32):int64))))) s10 = wi0`
            ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC [11] THEN
          SEP_RO_FINISH_TAC;
          (* Frame-var trail entry: load watched[entry] *)
          SUBGOAL_THEN `wi0:int32 = (watch_hd:int32->int32) (entry:int32)` ASSUME_TAC THENL
          [UNABBREV_TAC "wi0" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `val (entry:int32) < val (capbind:int32)` ASSUME_TAC THENL
          [FIRST_X_ASSUM (MP_TAC o check (fun th -> is_cond (concl th) && fst (dest_cond (concl th)) = `bit 31 (entry:int32)`)) THEN
           ASM_REWRITE_TAC[]; ALL_TAC] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
          INST_ASSUM_TAC `idx:num` (fun tm -> can (find_term ((=) `trail_slot:num->int32`)) tm) THEN
          INST_ASSUM_TAC `entry:int32` (fun tm -> can (find_term ((=) `watch_hd:int32->int32`)) tm) THEN
          ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x1f)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 31 = pc + 2294`]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ] THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add trail (word (8 * val (word idx:int64) + 4)))) s2 = word 0 /\
                        read (memory :> bytes32 (word_add trail (word (8 * val (word idx:int64))))) s2 = entry`
            STRIP_ASSUME_TAC THENL
          [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (6--8) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; REWRITE_RULE[DIMINDEX_32] WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; ARITH_RULE `0x80000000 = 2 EXP 31`; TESTL_BIT; ARITH_RULE `31 < 32`] THEN
          SUBGOAL_THEN `read (memory :> bytes32 (word_add watched (word (4 * val (word_zx (entry:int32):int64))))) s8 = wi0`
            ASSUME_TAC THENL [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64]; ALL_TAC] THEN
          X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (9--11) THEN
          SEP_RO_FINISH_TAC
        ];
        (* Invoke TCALC_X86_SEPARATED_WATCH_LOOP *)
        ASM_CASES_TAC `rc:int64 = word 1` THENL [
          (* Watch list passed (rc = 1) -> arrives at pc + 0x9d0 -> inc r12; jmp pc + 0x8f6 -> IH *)
          REWRITE_TAC[sep_trail_aux; sep_watch_spec_def; LET_DEF; LET_END_DEF] THEN
          ASM_REWRITE_TAC[WORD_1_NE_0_AND_POS] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x9d0`
           `\s. read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\ read R12 s = word idx /\ read R13 s = ntrail /\
                read R15 s = (if woke' then word 1 else word 0) /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                pairs_mem pairs mask pkey' pgen' s /\
                sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                               trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
          CONJ_TAC THENL [
            MP_TAC (SPECL [`(watch_d:num->num) (idx:num)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
                           `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `ds:int64`;
                           `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
                           `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
                           `ntrail:int64`; `nds:num`; `nws:num`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                           `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                           `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                           `deref_d:int32->num`; `trail_slot:num->int32`; `trail_old:num->int32`;
                           `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                           `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                           `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                           `same_d:int32->int32->num`; `fuel_en:int32`; `sep_mark:int32`; `idx:num`;
                           `wi0:int32`; `woke:bool`; `pairgen:int32`;
                           `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]
                          TCALC_X86_SEPARATED_WATCH_LOOP) THEN
            ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
            ];
            ENSURES_SEQUENCE_TAC `pc + 0x8f6`
             `\s. read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\ read R12 s = word (SUC idx) /\ read R13 s = ntrail /\
                  read R15 s = (if woke' then word 1 else word 0) /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pairgen' /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  pairs_mem pairs mask pkey' pgen' s /\
                  sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                                 trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
              ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0xf9)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 249 = pc + 2512`]; ALL_TAC] THEN
              X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (1--2) THEN
              SEP_RO_FINISH_TAC THEN REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                 `work:int64`; `pairs:int64`; `ds:int64`; `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
                 `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
                 `ntrail:int64`; `nds:num`; `nws:num`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                 `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                 `deref_d:int32->num`; `trail_slot:num->int32`; `trail_old:num->int32`;
                 `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                 `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                 `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                 `same_d:int32->int32->num`; `watch_d:num->num`;
                 `fuel_en:int32`; `sep_mark:int32`; `SUC idx`; `woke':bool`; `pairgen':int32`;
                 `pkey':int64->int64`; `pgen':int64->int32`; `fuel':int64`; `stackpointer:int64`]) THEN
              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; sep_watch_spec_def] THEN
              ANTS_TAC THENL [
                REPEAT CONJ_TAC THEN
                TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
                TRY (MP_TAC (ISPEC `ntrail:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
                FIRST_X_ASSUM (MP_TAC o REWRITE_RULE[sep_watch_spec_def] o
                  check (fun th -> is_cond (concl th) && can (find_term ((=) `sep_trail_halts_aux`)) (concl th))) THEN
                ASM_REWRITE_TAC[WORD_1_NE_0_AND_POS];
                DISCH_THEN ACCEPT_TAC
              ]
            ]
          ];
          (* Watch list returned 0 or < 0 -> already at pc + 0x9f4 with RAX = rc! *)
          SUBGOAL_THEN `ival (rc:int64) < &0 \/ rc = word 0` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          REWRITE_TAC[sep_trail_aux; sep_watch_spec_def; LET_DEF; LET_END_DEF] THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          MP_TAC (SPECL [`(watch_d:num->num) (idx:num)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
                         `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `ds:int64`;
                         `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
                         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
                         `ntrail:int64`; `nds:num`; `nws:num`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                         `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                         `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                         `deref_d:int32->num`; `trail_slot:num->int32`; `trail_old:num->int32`;
                         `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                         `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                         `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                         `same_d:int32->int32->num`; `fuel_en:int32`; `sep_mark:int32`; `idx:num`;
                         `wi0:int32`; `woke:bool`; `pairgen:int32`;
                         `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]
                        TCALC_X86_SEPARATED_WATCH_LOOP) THEN
          ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          ]
        ]
      ]
    ]
  ]);;

(* Main Theorem: Full compositional machine-code correctness of tcalc_x86_separated
   at pc + 0x8d7 over the unified 4,793-byte build/tcalc_x86_core.o .text section! *)
let TCALC_X86_SEPARATED_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p work pairs ds ws watched watched_env trail
    nnodes nargv capbind capenv capwork mask ntrail nds nws
    kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn deref_d
    trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
    fuel_en sep_mark pairgen pkey_fn pgen_fn fuel stackpointer returnaddress.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     separated_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                     capbind capenv deref_d fuel_en capwork mask nnodes nds nws
                     ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                     ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                     pairgen pkey_fn pgen_fn fuel /\
     nnodes < 2 EXP 32 /\ nargv < 2 EXP 32 /\ nds < 2 EXP 32 /\ nws < 2 EXP 32 /\
     4 * val capwork <= 2 EXP 64 /\ 16 * (val mask + 1) <= 2 EXP 64 /\
     8 * val ntrail <= 2 EXP 64 /\ 16 * nds <= 2 EXP 64 /\ 8 * nws <= 2 EXP 64 /\
     4 * val capbind <= 2 EXP 64 /\ 4 * val capenv <= 2 EXP 64 /\
     sep_nonoverlap pc vm nodes argv bind_p env_p work pairs ds ws watched watched_env trail
                    nnodes nargv capbind capenv capwork mask ntrail nds nws stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x8d7) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = vm /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s /\
               sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                              trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s)
          (\s. let res = separated_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                        capbind capenv deref_d fuel_en capwork mask
                                        ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                                        ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                                        pairgen pkey_fn pgen_fn fuel in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RAX s = FST res /\
               read (memory :> bytes32 (word_add vm (word 220))) s = FST (SND res) /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND res)))) /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND res)) /\
               pairs_mem pairs mask (FST (SND (SND (SND res)))) (FST (SND (SND (SND (SND res))))) s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 128), 128);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 172), 4);
                      memory :> bytes (word_add vm (word 220), 4);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; separated_spec; separated_halts] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun (v, r) -> GHOST_INTRO_TAC v r)
    [(`rbx0:int64`, `read RBX`); (`rbp0:int64`, `read RBP`);
     (`r12_0:int64`, `read R12`); (`r13_0:int64`, `read R13`);
     (`r14_0:int64`, `read R14`); (`r15_0:int64`, `read R15`)] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBX` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R12` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R13` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R14` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R15` THEN
  ABBREV_TAC `res = sep_trail_aux (val (ntrail:int64) - val (sep_mark:int32))
                                  kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                  capbind capenv deref_d fuel_en capwork mask
                                  ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                                  ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                                  (val sep_mark) F pairgen pkey_fn pgen_fn fuel` THEN
  ENSURES_SEQUENCE_TAC `pc + 0x9f4`
   `\s. read RSP s = word_sub stackpointer (word 56) /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read RAX s = FST res /\
        read (memory :> bytes32 (word_add vm (word 220))) s = FST (SND res) /\
        read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND (SND res)))) /\
        read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND (SND res)) /\
        pairs_mem pairs mask (FST (SND (SND (SND res)))) (FST (SND (SND (SND (SND res))))) s` THEN
  CONJ_TAC THENL [
    ENSURES_SEQUENCE_TAC `pc + 0x8f6`
     `\s. read RSP s = word_sub stackpointer (word 56) /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read RBX s = vm /\
          read R12 s = word (val (sep_mark:int32)) /\
          read R13 s = ntrail /\
          read R15 s = word 0 /\
          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
          read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
          read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
          read (memory :> bytes32 (word_add vm (word 220))) s = sep_mark /\
          vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                     kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
          pairs_mem pairs mask pkey_fn pgen_fn s /\
          sep_arrays_mem vm ds ws watched watched_env trail ntrail nds nws capbind capenv
                         trail_slot trail_old watch_hd watch_env_hd ws_diseq ws_next ds_l ds_r ds_live s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
      UNPACK_SEP_NONOVERLAP_TAC THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[sep_arrays_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `sep_arrays_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
      X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXEC (1--7) THEN
      X86_STEPS_TAC TCALC_X86_SEPARATED_EXEC (8--11) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD; WORD_XOR_REFL; WORD_ZX_0] THEN
      SEP_PRESERVE_ALL_TAC;
      MP_TAC (SPECL [`val (ntrail:int64) - val (sep_mark:int32)`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
                     `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`; `ds:int64`;
                     `ws:int64`; `watched:int64`; `watched_env:int64`; `trail:int64`;
                     `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`; `capwork:int64`; `mask:int64`;
                     `ntrail:int64`; `nds:num`; `nws:num`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                     `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                     `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                     `deref_d:int32->num`; `trail_slot:num->int32`; `trail_old:num->int32`;
                     `watch_hd:int32->int32`; `watch_env_hd:int32->int32`;
                     `ws_diseq:int32->int32`; `ws_next:int32->int32`;
                     `ds_l:int32->int32`; `ds_r:int32->int32`; `ds_live:int32->int32`;
                     `same_d:int32->int32->num`; `watch_d:num->num`;
                     `fuel_en:int32`; `sep_mark:int32`; `val (sep_mark:int32)`; `F`; `pairgen:int32`;
                     `pkey_fn:int64->int64`; `pgen_fn:int64->int32`; `fuel:int64`; `stackpointer:int64`]
                    TCALC_X86_SEPARATED_TRAIL_LOOP) THEN
      ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      ANTS_TAC THENL [
        MP_TAC (ISPEC `sep_mark:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC;
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        UNPACK_SEP_NONOVERLAP_TAC THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
          SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC)
        ]
      ]
    ];
    (* Epilogue at pc + 0x9f4 (.Lsep_ret) *)
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SEPARATED) THEN
    ABBREV_TAC `pc_sep = pc + 0x8d7` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_sep + 0x11d)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_sep" THEN REWRITE_TAC[ARITH_RULE `(pc + 2263) + 285 = pc + 2548`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_SEPARATED_EXEC (1--8) THEN
    SEP_RO_FINISH_TAC
  ]);;

let SEPARATED_SEP_MARK_CASES = prove
 (`!cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
        capbind capenv deref_d fuel_en capwork mask
        ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
        ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
        idx woke pairgen pkey_fn pgen_fn fuel.
     FST (SND (sep_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork mask
                             ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                             ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                             idx woke pairgen pkey_fn pgen_fn fuel)) = sep_mark \/
     FST (SND (sep_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork mask
                             ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                             ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                             idx woke pairgen pkey_fn pgen_fn fuel)) = word_zx ntrail`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[sep_trail_aux; LET_DEF; LET_END_DEF] THENL [
    COND_CASES_TAC THEN REWRITE_TAC[FST; SND];
    COND_CASES_TAC THENL [
      ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[]
    ]
  ]);;

let SEPARATED_RC_1_SEP_MARK = prove
 (`!cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
        capbind capenv deref_d fuel_en capwork mask
        ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
        ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
        idx woke pairgen pkey_fn pgen_fn fuel.
     FST (sep_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                        capbind capenv deref_d fuel_en capwork mask
                        ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                        ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                        idx woke pairgen pkey_fn pgen_fn fuel) = word 1
     ==> FST (SND (sep_trail_aux cnt kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                 capbind capenv deref_d fuel_en capwork mask
                                 ntrail sep_mark trail_slot trail_old watch_hd watch_env_hd
                                 ws_diseq ws_next ds_l ds_r ds_live same_d watch_d
                                 idx woke pairgen pkey_fn pgen_fn fuel)) = word_zx ntrail`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[sep_trail_aux; LET_DEF; LET_END_DEF] THENL [
    COND_CASES_TAC THEN REWRITE_TAC[FST; SND] THEN
    REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV;
    COND_CASES_TAC THENL [
      ASM_SIMP_TAC[];
      COND_CASES_TAC THENL [
        REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
        FIRST_X_ASSUM (MP_TAC o check (fun th -> is_disj (concl th))) THEN
        ASM_REWRITE_TAC[WORD_1_NE_0_AND_POS];
        ASM_SIMP_TAC[]
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_SEPARATED_CORRECT (off=0x8d7, 300B, incremental sep_mark + watched_env + closed-distinct fast-path + CALL same) + core ELF link\n";;
