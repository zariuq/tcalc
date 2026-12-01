(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_same                     *)
(* Target: build/tcalc_x86_core.o, section .text slice [0x43a .. 0x43a+439)  *)
(* Verifies pairgen wrap (-5), work-stack overflow (-3), fuel (-2), O(1)     *)
(* closed-term inequality shortcut, structural APP/BDR comparison,           *)
(* compositional CALLs to tcalc_x86_deref (x2) and .Lpairs_add (dedup),      *)
(* and child-pair work-stack pushing over real 40-byte tr_node DAGs.         *)
(* ========================================================================= *)

let tcalc_x86_same_mc =
  assert_elf_slice "tcalc_x86_same_mc" tcalc_x86_core_object 0x43a
[
  0x53;                                     (* 24c: push   %rbx                *)
  0x55;                                     (* 24d: push   %rbp                *)
  0x41; 0x54;                               (* 24e: push   %r12                *)
  0x41; 0x55;                               (* 250: push   %r13                *)
  0x41; 0x56;                               (* 252: push   %r14                *)
  0x41; 0x57;                               (* 254: push   %r15                *)
  0x48; 0x83; 0xec; 0x08;                   (* 256: sub    $0x8,%rsp           *)
  0x48; 0x89; 0xfb;                         (* 25a: mov    %rdi,%rbx           *)
  0x4c; 0x8b; 0x3b;                         (* 25d: mov    (%rbx),%r15         *)
  0x8b; 0x83; 0xac; 0x00; 0x00; 0x00;       (* 260: mov    0xac(%rbx),%eax     *)
  0xff; 0xc0;                               (* 266: inc    %eax                *)
  0x0f; 0x84; 0x7f; 0x01; 0x00; 0x00;       (* 268: je     3ed (.Lsame_pairs)  *)
  0x89; 0x83; 0xac; 0x00; 0x00; 0x00;       (* 26e: mov    %eax,0xac(%rbx)     *)
  0x48; 0x83; 0xbb; 0x80; 0x00; 0x00; 0x00; (* 274: cmpq   $0x2,0x80(%rbx)     *)
  0x02;
  0x0f; 0x82; 0x62; 0x01; 0x00; 0x00;       (* 27c: jb     3e4 (.Lsame_work)   *)
  0x48; 0x8b; 0x43; 0x30;                   (* 282: mov    0x30(%rbx),%rax     *)
  0x89; 0x30;                               (* 286: mov    %esi,(%rax)         *)
  0x89; 0x50; 0x04;                         (* 288: mov    %edx,0x4(%rax)      *)
  0x49; 0xc7; 0xc6; 0x02; 0x00; 0x00; 0x00; (* 28b: mov    $0x2,%r14           *)
  0x4d; 0x85; 0xf6;                         (* 292: test   %r14,%r14           *)
  0x0f; 0x84; 0x35; 0x01; 0x00; 0x00;       (* 295: je     3d0 (.Lsame_yes)    *)
  0x83; 0xbb; 0xb0; 0x00; 0x00; 0x00; 0x00; (* 29b: cmpl   $0x0,0xb0(%rbx)     *)
  0x74; 0x1a;                               (* 2a2: je     2be (.Lsame_nofuel) *)
  0x48; 0x8b; 0x83; 0x90; 0x00; 0x00; 0x00; (* 2a4: mov    0x90(%rbx),%rax     *)
  0x48; 0x85; 0xc0;                         (* 2ab: test   %rax,%rax           *)
  0x0f; 0x84; 0x27; 0x01; 0x00; 0x00;       (* 2ae: je     3db (.Lsame_budget) *)
  0x48; 0xff; 0xc8;                         (* 2b4: dec    %rax                *)
  0x48; 0x89; 0x83; 0x90; 0x00; 0x00; 0x00; (* 2b7: mov    %rax,0x90(%rbx)     *)
  0x49; 0x83; 0xee; 0x02;                   (* 2be: sub    $0x2,%r14           *)
  0x48; 0x8b; 0x43; 0x30;                   (* 2c2: mov    0x30(%rbx),%rax     *)
  0x46; 0x8b; 0x24; 0xb0;                   (* 2c6: mov    (%rax,%r14,4),%r12d *)
  0x46; 0x8b; 0x6c; 0xb0; 0x04;             (* 2ca: mov    0x4(%rax,%r14,4),%r13d *)
  0x48; 0x89; 0xdf;                         (* 2cf: mov    %rbx,%rdi           *)
  0x44; 0x89; 0xe6;                         (* 2d2: mov    %r12d,%esi          *)
  0xe8; 0x38; 0xfb; 0xff; 0xff;             (* 2d5: call   0 <tcalc_x86_deref> *)
  0x41; 0x89; 0xc4;                         (* 2da: mov    %eax,%r12d          *)
  0x48; 0x89; 0xdf;                         (* 2dd: mov    %rbx,%rdi           *)
  0x44; 0x89; 0xee;                         (* 2e0: mov    %r13d,%esi          *)
  0xe8; 0x2a; 0xfb; 0xff; 0xff;             (* 2e3: call   0 <tcalc_x86_deref> *)
  0x41; 0x89; 0xc5;                         (* 2e8: mov    %eax,%r13d          *)
  0x45; 0x39; 0xec;                         (* 2eb: cmp    %r13d,%r12d         *)
  0x74; 0xa2;                               (* 2ee: je     292 (.Lsame_loop)   *)
  0x44; 0x89; 0xe0;                         (* 2f0: mov    %r12d,%eax          *)
  0x48; 0x8d; 0x2c; 0x80;                   (* 2f3: lea    (%rax,%rax,4),%rbp  *)
  0x48; 0xc1; 0xe5; 0x03;                   (* 2f7: shl    $0x3,%rbp           *)
  0x4c; 0x01; 0xfd;                         (* 2fb: add    %r15,%rbp           *)
  0x44; 0x89; 0xe8;                         (* 2fe: mov    %r13d,%eax          *)
  0x48; 0x8d; 0x14; 0x80;                   (* 301: lea    (%rax,%rax,4),%rdx  *)
  0x48; 0xc1; 0xe2; 0x03;                   (* 305: shl    $0x3,%rdx           *)
  0x4c; 0x01; 0xfa;                         (* 309: add    %r15,%rdx           *)
  0x0f; 0xb6; 0x45; 0x01;                   (* 30c: movzbl 0x1(%rbp),%eax      *)
  0x0a; 0x42; 0x01;                         (* 310: or     0x1(%rdx),%al       *)
  0xa8; 0x03;                               (* 313: test   $0x3,%al            *)
  0x0f; 0x84; 0xbc; 0x00; 0x00; 0x00;       (* 315: je     3d7 (.Lsame_no)     *)
  0x0f; 0xb6; 0x45; 0x00;                   (* 31b: movzbl 0x0(%rbp),%eax      *)
  0x0f; 0xb6; 0x0a;                         (* 31f: movzbl (%rdx),%ecx         *)
  0x39; 0xc8;                               (* 322: cmp    %ecx,%eax           *)
  0x0f; 0x85; 0xad; 0x00; 0x00; 0x00;       (* 324: jne    3d7 (.Lsame_no)     *)
  0x83; 0xf8; 0x00;                         (* 32a: cmp    $0x0,%eax           *)
  0x74; 0x09;                               (* 32d: je     338                 *)
  0x83; 0xf8; 0x08;                         (* 32f: cmp    $0x8,%eax           *)
  0x0f; 0x85; 0x9f; 0x00; 0x00; 0x00;       (* 332: jne    3d7 (.Lsame_no)     *)
  0x48; 0x8b; 0x45; 0x18;                   (* 338: mov    0x18(%rbp),%rax     *)
  0x48; 0x3b; 0x42; 0x18;                   (* 33c: cmp    0x18(%rdx),%rax     *)
  0x0f; 0x85; 0x91; 0x00; 0x00; 0x00;       (* 340: jne    3d7 (.Lsame_no)     *)
  0x8b; 0x45; 0x04;                         (* 346: mov    0x4(%rbp),%eax      *)
  0x3b; 0x42; 0x04;                         (* 349: cmp    0x4(%rdx),%eax      *)
  0x0f; 0x85; 0x85; 0x00; 0x00; 0x00;       (* 34c: jne    3d7 (.Lsame_no)     *)
  0x48; 0x89; 0xdf;                         (* 352: mov    %rbx,%rdi           *)
  0x44; 0x89; 0xe6;                         (* 355: mov    %r12d,%esi          *)
  0x44; 0x89; 0xea;                         (* 358: mov    %r13d,%edx          *)
  0xe8; 0x63; 0xfb; 0xff; 0xff;             (* 35b: call   a3 (.Lpairs_add)    *)
  0x48; 0x85; 0xc0;                         (* 360: test   %rax,%rax           *)
  0x0f; 0x88; 0x8b; 0x00; 0x00; 0x00;       (* 363: js     3f4 (.Lsame_ret)    *)
  0x0f; 0x84; 0x23; 0xff; 0xff; 0xff;       (* 369: je     292 (.Lsame_loop)   *)
  0x44; 0x89; 0xe8;                         (* 36f: mov    %r13d,%eax          *)
  0x48; 0x8d; 0x14; 0x80;                   (* 372: lea    (%rax,%rax,4),%rdx  *)
  0x48; 0xc1; 0xe2; 0x03;                   (* 376: shl    $0x3,%rdx           *)
  0x4c; 0x01; 0xfa;                         (* 37a: add    %r15,%rdx           *)
  0x44; 0x8b; 0x45; 0x04;                   (* 37d: mov    0x4(%rbp),%r8d      *)
  0x45; 0x85; 0xc0;                         (* 381: test   %r8d,%r8d           *)
  0x0f; 0x84; 0x08; 0xff; 0xff; 0xff;       (* 384: je     292 (.Lsame_loop)   *)
  0x4b; 0x8d; 0x04; 0x46;                   (* 38a: lea    (%r14,%r8,2),%rax   *)
  0x48; 0x3b; 0x83; 0x80; 0x00; 0x00; 0x00; (* 38e: cmp    0x80(%rbx),%rax     *)
  0x77; 0x4d;                               (* 395: ja     3e4 (.Lsame_work)   *)
  0x44; 0x8b; 0x4d; 0x08;                   (* 397: mov    0x8(%rbp),%r9d      *)
  0x44; 0x8b; 0x52; 0x08;                   (* 39b: mov    0x8(%rdx),%r10d     *)
  0x48; 0x8b; 0x4b; 0x08;                   (* 39f: mov    0x8(%rbx),%rcx      *)
  0x4c; 0x8b; 0x5b; 0x30;                   (* 3a3: mov    0x30(%rbx),%r11     *)
  0x31; 0xf6;                               (* 3a7: xor    %esi,%esi           *)
  0x41; 0x8d; 0x04; 0x31;                   (* 3a9: lea    (%r9,%rsi,1),%eax   *)
  0x8b; 0x04; 0x81;                         (* 3ad: mov    (%rcx,%rax,4),%eax  *)
  0x43; 0x89; 0x04; 0xb3;                   (* 3b0: mov    %eax,(%r11,%r14,4)  *)
  0x41; 0x8d; 0x04; 0x32;                   (* 3b4: lea    (%r10,%rsi,1),%eax  *)
  0x8b; 0x04; 0x81;                         (* 3b8: mov    (%rcx,%rax,4),%eax  *)
  0x43; 0x89; 0x44; 0xb3; 0x04;             (* 3bb: mov    %eax,0x4(%r11,%r14,4)*)
  0x49; 0x83; 0xc6; 0x02;                   (* 3c0: add    $0x2,%r14           *)
  0xff; 0xc6;                               (* 3c4: inc    %esi                *)
  0x44; 0x39; 0xc6;                         (* 3c6: cmp    %r8d,%esi           *)
  0x72; 0xde;                               (* 3c9: jb     3a9 (.Lsame_push)   *)
  0xe9; 0xc2; 0xfe; 0xff; 0xff;             (* 3cb: jmp    292 (.Lsame_loop)   *)
  0xb8; 0x01; 0x00; 0x00; 0x00;             (* 3d0: mov    $0x1,%eax           *)
  0xeb; 0x1d;                               (* 3d5: jmp    3f4 (.Lsame_ret)    *)
  0x31; 0xc0;                               (* 3d7: xor    %eax,%eax           *)
  0xeb; 0x19;                               (* 3d9: jmp    3f4 (.Lsame_ret)    *)
  0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; (* 3db: mov    $-2,%rax            *)
  0xeb; 0x10;                               (* 3e2: jmp    3f4 (.Lsame_ret)    *)
  0x48; 0xc7; 0xc0; 0xfd; 0xff; 0xff; 0xff; (* 3e4: mov    $-3,%rax            *)
  0xeb; 0x07;                               (* 3eb: jmp    3f4 (.Lsame_ret)    *)
  0x48; 0xc7; 0xc0; 0xfb; 0xff; 0xff; 0xff; (* 3ed: mov    $-5,%rax            *)
  0x48; 0x83; 0xc4; 0x08;                   (* 3f4: add    $0x8,%rsp           *)
  0x41; 0x5f;                               (* 3f8: pop    %r15                *)
  0x41; 0x5e;                               (* 3fa: pop    %r14                *)
  0x41; 0x5d;                               (* 3fc: pop    %r13                *)
  0x41; 0x5c;                               (* 3fe: pop    %r12                *)
  0x5d;                                     (* 400: pop    %rbp                *)
  0x5b;                                     (* 401: pop    %rbx                *)
  0xc3                                      (* 402: ret                        *)
];;

let TCALC_X86_SAME_EXEC = X86_MK_EXEC_RULE tcalc_x86_same_mc;;
let BYTES_LOADED_CORE_SAME =
  prove_core_slice_loaded 0x43a tcalc_x86_same_mc;;

(* Pure recursive specification of .Lsame_loop using num_RECURSION:
   returns (rc, pkey_fn', pgen_fn', fuel'). *)
let same_loop_aux = new_recursive_definition num_RECURSION
 `(same_loop_aux 0 (kind_fn:int32->byte) (flags_fn:int32->byte)
                 (nargs_fn:int32->int32) (args_fn:int32->int32)
                 (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
                 (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
                 (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
                 (mask:int64) (pgen:int32)
                 (ps:(int32#int32)list) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                 (fuel:int64) =
     (word 0xfffffffffffffffe:int64, pkey_fn, pgen_fn, fuel)) /\
  (same_loop_aux (SUC nsteps) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                 capbind capenv deref_d fuel_en capwork mask pgen ps pkey_fn pgen_fn fuel =
     match ps with
     | [] -> (word 1:int64, pkey_fn, pgen_fn, fuel)
     | CONS p rest ->
         if ~(fuel_en = word 0) /\ fuel = word 0 then
           (word 0xfffffffffffffffe:int64, pkey_fn, pgen_fn, fuel)
         else
           let fuel' = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
           let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
           let u = deref_at next (FST p) (deref_d (FST p)) in
           let v = deref_at next (SND p) (deref_d (SND p)) in
           if u = v then
             same_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork mask pgen rest pkey_fn pgen_fn fuel'
           else if word_and (word_or (flags_fn u) (flags_fn v)) (word 3:byte) = (word 0:byte) then
             (word 0:int64, pkey_fn, pgen_fn, fuel')
           else if ~(kind_fn u = kind_fn v) \/
                   (~(kind_fn u = (word 0:byte)) /\ ~(kind_fn u = (word 8:byte))) \/
                   ~(val_fn u = val_fn v) \/
                   ~(nargs_fn u = nargs_fn v) then
             (word 0:int64, pkey_fn, pgen_fn, fuel')
           else
             let pa = pairs_add_spec mask pkey_fn pgen_fn pgen u v in
             let pa_rc = FST pa in
             let pkey' = FST (SND pa) in
             let pgen' = SND (SND pa) in
             if ival pa_rc < &0 then
               (pa_rc, pkey', pgen', fuel')
             else if pa_rc = word 0 then
               same_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork mask pgen rest pkey' pgen' fuel'
             else if nargs_fn u = word 0 then
               same_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork mask pgen rest pkey' pgen' fuel'
             else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn u) then
               (word 0xfffffffffffffffd:int64, pkey', pgen', fuel')
             else
               let ps' = push_pair_children_rec argv_fn (args_fn u) (args_fn v) 0 (val (nargs_fn u)) rest in
               same_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                             capbind capenv deref_d fuel_en capwork mask pgen ps' pkey' pgen' fuel')`;;

let same_loop_spec_def = new_definition
 `same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                 capbind capenv deref_d fuel_en capwork mask pgen nsteps ps pkey_fn pgen_fn fuel =
    same_loop_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                  capbind capenv deref_d fuel_en capwork mask pgen ps pkey_fn pgen_fn fuel`;;

let same_loop_spec = prove
 (`(same_loop_spec (kind_fn:int32->byte) (flags_fn:int32->byte)
                   (nargs_fn:int32->int32) (args_fn:int32->int32)
                   (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
                   (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
                   (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
                   (mask:int64) (pgen:int32) 0
                   (ps:(int32#int32)list) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                   (fuel:int64) =
      (word 0xfffffffffffffffe:int64, pkey_fn, pgen_fn, fuel)) /\
   (same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                   capbind capenv deref_d fuel_en capwork mask pgen (SUC nsteps)
                   [] pkey_fn pgen_fn fuel =
      (word 1:int64, pkey_fn, pgen_fn, fuel)) /\
   (same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                   capbind capenv deref_d fuel_en capwork mask pgen (SUC nsteps)
                   (CONS (a, b) rest) pkey_fn pgen_fn fuel =
      if ~(fuel_en = word 0) /\ fuel = word 0 then
        (word 0xfffffffffffffffe:int64, pkey_fn, pgen_fn, fuel)
      else
        let fuel' = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
        let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
        let u = deref_at next a (deref_d a) in
        let v = deref_at next b (deref_d b) in
        if u = v then
          same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                         capbind capenv deref_d fuel_en capwork mask pgen nsteps rest pkey_fn pgen_fn fuel'
        else if word_and (word_or (flags_fn u) (flags_fn v)) (word 3:byte) = (word 0:byte) then
          (word 0:int64, pkey_fn, pgen_fn, fuel')
        else if ~(kind_fn u = kind_fn v) \/
                (~(kind_fn u = (word 0:byte)) /\ ~(kind_fn u = (word 8:byte))) \/
                ~(val_fn u = val_fn v) \/
                ~(nargs_fn u = nargs_fn v) then
          (word 0:int64, pkey_fn, pgen_fn, fuel')
        else
          let pa = pairs_add_spec mask pkey_fn pgen_fn pgen u v in
          let pa_rc = FST pa in
          let pkey' = FST (SND pa) in
          let pgen' = SND (SND pa) in
          if ival pa_rc < &0 then
            (pa_rc, pkey', pgen', fuel')
          else if pa_rc = word 0 then
            same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork mask pgen nsteps rest pkey' pgen' fuel'
          else if nargs_fn u = word 0 then
            same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork mask pgen nsteps rest pkey' pgen' fuel'
          else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn u) then
            (word 0xfffffffffffffffd:int64, pkey', pgen', fuel')
          else
            let ps' = push_pair_children_rec argv_fn (args_fn u) (args_fn v) 0 (val (nargs_fn u)) rest in
            same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                           capbind capenv deref_d fuel_en capwork mask pgen nsteps ps' pkey' pgen' fuel')`,
  REWRITE_TAC[same_loop_spec_def; same_loop_aux; FST; SND]);;

let same_halts_aux = new_recursive_definition num_RECURSION
 `(same_halts_aux 0 (kind_fn:int32->byte) (flags_fn:int32->byte)
                  (nargs_fn:int32->int32) (args_fn:int32->int32)
                  (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
                  (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
                  (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
                  (mask:int64) (pgen:int32)
                  (ps:(int32#int32)list) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
                  (fuel:int64) <=> F) /\
  (same_halts_aux (SUC nsteps) kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                  capbind capenv deref_d fuel_en capwork mask pgen ps pkey_fn pgen_fn fuel <=>
     match ps with
     | [] -> T
     | CONS p rest ->
         if ~(fuel_en = word 0) /\ fuel = word 0 then T
         else
           let fuel' = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
           let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
           let u = deref_at next (FST p) (deref_d (FST p)) in
           let v = deref_at next (SND p) (deref_d (SND p)) in
           if u = v then
             same_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                            capbind capenv deref_d fuel_en capwork mask pgen rest pkey_fn pgen_fn fuel'
           else if word_and (word_or (flags_fn u) (flags_fn v)) (word 3:byte) = (word 0:byte) then T
           else if ~(kind_fn u = kind_fn v) \/
                   (~(kind_fn u = (word 0:byte)) /\ ~(kind_fn u = (word 8:byte))) \/
                   ~(val_fn u = val_fn v) \/
                   ~(nargs_fn u = nargs_fn v) then T
           else
             let pa = pairs_add_spec mask pkey_fn pgen_fn pgen u v in
             let pa_rc = FST pa in
             let pkey' = FST (SND pa) in
             let pgen' = SND (SND pa) in
             if ival pa_rc < &0 then T
             else if pa_rc = word 0 then
               same_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                              capbind capenv deref_d fuel_en capwork mask pgen rest pkey' pgen' fuel'
             else if nargs_fn u = word 0 then
               same_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                              capbind capenv deref_d fuel_en capwork mask pgen rest pkey' pgen' fuel'
             else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn u) then T
             else
               let ps' = push_pair_children_rec argv_fn (args_fn u) (args_fn v) 0 (val (nargs_fn u)) rest in
               same_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                              capbind capenv deref_d fuel_en capwork mask pgen ps' pkey' pgen' fuel')`;;

let same_halts_def = new_definition
 `same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
             capbind capenv deref_d fuel_en capwork mask pgen nsteps ps pkey_fn pgen_fn fuel <=>
    same_halts_aux nsteps kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                   capbind capenv deref_d fuel_en capwork mask pgen ps pkey_fn pgen_fn fuel`;;

let same_halts = prove
 (`(same_halts (kind_fn:int32->byte) (flags_fn:int32->byte)
               (nargs_fn:int32->int32) (args_fn:int32->int32)
               (val_fn:int32->int64) (bind_fn:int64->int32) (env_fn:int64->int32)
               (argv_fn:int32->int32) (capbind:int32) (capenv:int32)
               (deref_d:int32->num) (fuel_en:int32) (capwork:int64)
               (mask:int64) (pgen:int32) 0
               (ps:(int32#int32)list) (pkey_fn:int64->int64) (pgen_fn:int64->int32)
               (fuel:int64) <=> F) /\
   (same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
               capbind capenv deref_d fuel_en capwork mask pgen (SUC nsteps)
               [] pkey_fn pgen_fn fuel <=> T) /\
   (same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
               capbind capenv deref_d fuel_en capwork mask pgen (SUC nsteps)
               (CONS (a, b) rest) pkey_fn pgen_fn fuel <=>
      if ~(fuel_en = word 0) /\ fuel = word 0 then T
      else
        let fuel' = if ~(fuel_en = word 0) then word_sub fuel (word 1) else fuel in
        let next = deref_next kind_fn val_fn bind_fn env_fn capbind capenv in
        let u = deref_at next a (deref_d a) in
        let v = deref_at next b (deref_d b) in
        if u = v then
          same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                     capbind capenv deref_d fuel_en capwork mask pgen nsteps rest pkey_fn pgen_fn fuel'
        else if word_and (word_or (flags_fn u) (flags_fn v)) (word 3:byte) = (word 0:byte) then T
        else if ~(kind_fn u = kind_fn v) \/
                (~(kind_fn u = (word 0:byte)) /\ ~(kind_fn u = (word 8:byte))) \/
                ~(val_fn u = val_fn v) \/
                ~(nargs_fn u = nargs_fn v) then T
        else
          let pa = pairs_add_spec mask pkey_fn pgen_fn pgen u v in
          let pa_rc = FST pa in
          let pkey' = FST (SND pa) in
          let pgen' = SND (SND pa) in
          if ival pa_rc < &0 then T
          else if pa_rc = word 0 then
            same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                       capbind capenv deref_d fuel_en capwork mask pgen nsteps rest pkey' pgen' fuel'
          else if nargs_fn u = word 0 then
            same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                       capbind capenv deref_d fuel_en capwork mask pgen nsteps rest pkey' pgen' fuel'
          else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn u) then T
          else
            let ps' = push_pair_children_rec argv_fn (args_fn u) (args_fn v) 0 (val (nargs_fn u)) rest in
            same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                       capbind capenv deref_d fuel_en capwork mask pgen nsteps ps' pkey' pgen' fuel')`,
  REWRITE_TAC[same_halts_def; same_halts_aux; FST; SND]);;

(* Top-level specification of tcalc_x86_same:
   returns (rc, pairgen', pkey_fn', pgen_fn', fuel'). *)
let same_spec = new_definition
 `same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
            capbind capenv deref_d fuel_en capwork mask pairgen
            nsteps x y pkey_fn pgen_fn fuel =
    let pgen = word_add pairgen (word 1) in
    if pgen = word 0 then
      (word 0xfffffffffffffffb:int64, pairgen, pkey_fn, pgen_fn, fuel)
    else if val capwork < 2 then
      (word 0xfffffffffffffffd:int64, pgen, pkey_fn, pgen_fn, fuel)
    else
      let res = same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                               capbind capenv deref_d fuel_en capwork mask pgen
                               nsteps [(x, y)] pkey_fn pgen_fn fuel in
      (FST res, pgen, FST (SND res), FST (SND (SND res)), SND (SND (SND res)))`;;

let ALL_PUSH_PAIR_CHILDREN_REC = prove
 (`!cnt argv_fn args_x args_y k ps P.
     ALL P ps /\
     (!i. k <= i /\ i < k + cnt
          ==> P (argv_fn (word_add args_x (word i)), argv_fn (word_add args_y (word i))))
     ==> ALL P (push_pair_children_rec argv_fn args_x args_y k cnt ps)`,
  INDUCT_TAC THEN REWRITE_TAC[push_pair_children_rec] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  CONJ_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC;
   X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC]);;

let PAIR_STACK_MEM_EQ_MEM = prove
 (`!work ps s s'.
     read memory s' = read memory s /\ pair_stack_mem work ps s
     ==> pair_stack_mem work ps s'`,
  REWRITE_TAC[pair_stack_mem; READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let PAIRS_MEM_EQ_MEM = prove
 (`!pairs mask pkey_fn pgen_fn s s'.
     read memory s' = read memory s /\ pairs_mem pairs mask pkey_fn pgen_fn s
     ==> pairs_mem pairs mask pkey_fn pgen_fn s'`,
  REWRITE_TAC[pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let PAIR_STACK_MEM_PRESERVED = prove
 (`!work ps s s'.
     pair_stack_mem work ps s /\
     (!j. j < LENGTH ps
          ==> read (memory :> bytes32 (word_add work (word (4 * (2 * j))))) s' =
                read (memory :> bytes32 (word_add work (word (4 * (2 * j))))) s /\
              read (memory :> bytes32 (word_add work (word (4 * (2 * j + 1))))) s' =
                read (memory :> bytes32 (word_add work (word (4 * (2 * j + 1))))) s)
     ==> pair_stack_mem work ps s'`,
  REWRITE_TAC[pair_stack_mem] THEN MESON_TAC[]);;

let PAIRS_MEM_PRESERVED = prove
 (`!pairs mask pkey_fn pgen_fn s s'.
     pairs_mem pairs mask pkey_fn pgen_fn s /\
     (!slot:int64. val slot <= val mask
          ==> let p = word_add pairs (word (16 * val slot)) in
              read (memory :> bytes64 p) s' = read (memory :> bytes64 p) s /\
              read (memory :> bytes32 (word_add p (word 8))) s' =
                read (memory :> bytes32 (word_add p (word 8))) s)
     ==> pairs_mem pairs mask pkey_fn pgen_fn s'`,
  REWRITE_TAC[pairs_mem; LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;

(* Reusable nonoverlap bundle for tcalc_x86_same over real VM arrays. *)
let same_nonoverlap = new_definition
 `same_nonoverlap (pc:num) (vm:int64) (nodes:int64) (argv:int64)
                  (bind_p:int64) (env_p:int64) (work:int64) (pairs:int64)
                  (nnodes:num) (nargv:num) (capbind:int32) (capenv:int32)
                  (capwork:int64) (mask:int64) (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 64), 64) in
    let sp_all = (word_sub stackpointer (word 64), 72) in
    let fuel_slot = (word_add vm (word 144), 8) in
    let pgen_slot = (word_add vm (word 172), 4) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let code_r = (word pc, 4793) in
    let nodes_r = (nodes, 40 * nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let bind_r = (bind_p, 4 * val capbind) in
    let env_r = (env_p, 4 * val capenv) in
    let vm_r = (vm, 232) in
    nonoverlapping code_r sp_frame /\
    nonoverlapping code_r fuel_slot /\
    nonoverlapping code_r pgen_slot /\
    nonoverlapping code_r work_r /\
    nonoverlapping code_r pairs_r /\
    nonoverlapping sp_all fuel_slot /\
    nonoverlapping sp_all pgen_slot /\
    nonoverlapping sp_all work_r /\
    nonoverlapping sp_all pairs_r /\
    nonoverlapping vm_r sp_frame /\
    nonoverlapping vm_r work_r /\
    nonoverlapping vm_r pairs_r /\
    nonoverlapping nodes_r sp_frame /\
    nonoverlapping nodes_r fuel_slot /\
    nonoverlapping nodes_r pgen_slot /\
    nonoverlapping nodes_r work_r /\
    nonoverlapping nodes_r pairs_r /\
    nonoverlapping argv_r sp_frame /\
    nonoverlapping argv_r fuel_slot /\
    nonoverlapping argv_r pgen_slot /\
    nonoverlapping argv_r work_r /\
    nonoverlapping argv_r pairs_r /\
    nonoverlapping bind_r sp_frame /\
    nonoverlapping bind_r fuel_slot /\
    nonoverlapping bind_r pgen_slot /\
    nonoverlapping bind_r work_r /\
    nonoverlapping bind_r pairs_r /\
    nonoverlapping env_r sp_frame /\
    nonoverlapping env_r fuel_slot /\
    nonoverlapping env_r pgen_slot /\
    nonoverlapping env_r work_r /\
    nonoverlapping env_r pairs_r /\
    nonoverlapping work_r fuel_slot /\
    nonoverlapping work_r pgen_slot /\
    nonoverlapping work_r pairs_r /\
    nonoverlapping pairs_r fuel_slot /\
    nonoverlapping pairs_r pgen_slot`;;

(* Word helpers for 8-bit flags/kind operations and 64-bit sign test. *)
let WORD_ZX_8_64_8 = prove
 (`!x:byte. word_zx (word_zx x:int64):byte = x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_64] THEN
  MP_TAC (ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val (x:byte) MOD 2 EXP 64 = val x` SUBST1_TAC THENL
  [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
   MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]);;

let WORD_SUBWORD_ZX_8_64 = prove
 (`!x:byte. word_subword (word_zx x:int64) (0, 8):byte = x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_ZX_GEN;
                           DIMINDEX_8; DIMINDEX_64; EXP; DIV_1; ARITH_RULE `MIN 8 8 = 8`] THEN
  MP_TAC (ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val (x:byte) MOD 2 EXP 64 = val x` SUBST1_TAC THENL
  [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
   MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC]);;

let WORD_ZX_8_64_32 = prove
 (`!x:byte. word_zx (word_zx x:int64):int32 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC (ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val (x:byte) MOD 2 EXP 64 = val x /\ val x MOD 2 EXP 32 = val x`
    (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC);;

let WORD_ZX_8_32_EQ = prove
 (`!(a:byte) (b:byte). (word_zx a:int32 = word_zx b) <=> (a = b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32] THEN
  MP_TAC (ISPEC `a:byte` VAL_BOUND) THEN MP_TAC (ISPEC `b:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `val (a:byte) MOD 2 EXP 32 = val a /\ val (b:byte) MOD 2 EXP 32 = val b`
    (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC);;

let WORD_ZX_8_32_WORD = prove
 (`!(a:byte) n. n < 256 ==> ((word_zx a:int32 = word n) <=> (a = word n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  MP_TAC (ISPEC `a:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val (a:byte) MOD 2 EXP 32 = val a /\ n MOD 2 EXP 32 = n /\ n MOD 2 EXP 8 = n`
    (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC);;

let BIT_63_EQ_IVAL_LT_0 = prove
 (`!x:int64. bit 63 x <=> ival x < &0`,
  REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]);;

let WORD_MOD256_EQ_ZX = prove
 (`!x:int64. word (val x MOD 256):byte = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_ZX_GEN; DIMINDEX_8;
                           ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL]);;

let WORD_SUBWORD_AL_SIMP = prove
 (`(!a:byte. word (val (word_zx (word_zx a:int32):int64) MOD 256):byte = a) /\
   (!a:byte. word (val (word_zx a:int64) MOD 256):byte = a) /\
   (!hi:(56)word lo:byte. word (val (word_join hi lo:int64) MOD 256):byte = lo)`,
  REWRITE_TAC[WORD_MOD256_EQ_ZX] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let WORD_ADD_4_PAIR = prove
 (`!work:int64 n.
     word_add (word_add work (word (4 * (2 * n)))) (word 4) =
     word_add work (word (4 * (2 * n + 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* Inner child-pair pushing loop: .Lsame_push (+0x15d) -> .Lsame_loop (+0x46). *)
let TCALC_X86_SAME_PUSH_CHILDREN = prove
 (`!cnt pc argv work argv_fn nargv capwork args_x args_y nargs k ps.
     1 <= cnt /\
     k + cnt = val (nargs:int32) /\
     val (args_x:int32) + val nargs <= nargv /\
     val (args_y:int32) + val nargs <= nargv /\
     nargv < 2 EXP 32 /\
     2 * LENGTH (ps:(int32#int32)list) + 2 * cnt <= val (capwork:int64) /\
     4 * val capwork <= 2 EXP 64 /\
     nonoverlapping (word pc:int64, 439) (work:int64, 4 * val capwork) /\
     nonoverlapping (argv:int64, 4 * nargv) (work:int64, 4 * val capwork)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_same_mc /\
               read RIP s = word (pc + 0x15d) /\
               read R8 s = word_zx (nargs:int32) /\
               read R9 s = word_zx (args_x:int32) /\
               read R10 s = word_zx (args_y:int32) /\
               read RCX s = argv /\
               read R11 s = work /\
               read RSI s = word k /\
               read R14 s = word (2 * LENGTH ps) /\
               (!j:int32. val j < nargv
                  ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
               pair_stack_mem work ps s)
          (\s. read RIP s = word (pc + 0x46) /\
               read R14 s = word (2 * (LENGTH ps + cnt)) /\
               pair_stack_mem work (push_pair_children_rec argv_fn args_x args_y k cnt ps) s)
          (MAYCHANGE [RIP; RAX; RSI; R14] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (work, 4 * val capwork)] ,,
           MAYCHANGE [events])`,
  INDUCT_TAC THEN REWRITE_TAC[SOME_FLAGS] THENL [
    REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `ax_idx:int32 = word_add (args_x:int32) (word k)` THEN
    ABBREV_TAC `ay_idx:int32 = word_add (args_y:int32) (word k)` THEN
    SUBGOAL_THEN `val (args_x:int32) + k = val (ax_idx:int32) /\ val ax_idx < nargv /\
                  val (args_y:int32) + k = val (ay_idx:int32) /\ val ay_idx < nargv`
      STRIP_ASSUME_TAC THENL
    [MAP_EVERY EXPAND_TAC ["ax_idx"; "ay_idx"] THEN
     SUBGOAL_THEN `val (args_x:int32) + k < 2 EXP 32 /\ val (args_y:int32) + k < 2 EXP 32`
       STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
     ASM_SIMP_TAC[VAL_WORD_ADD_32_LT] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `cnt = 0` THENL [
      (* Last iteration: k + 1 = val nargs -> jb not taken -> jmp .Lsame_loop *)
      UNDISCH_TAC `cnt = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[push_pair_children_rec] THEN
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (ax_idx:int32))))) s0 = argv_fn ax_idx /\
                      read (memory :> bytes32 (word_add argv (word (4 * val (ay_idx:int32))))) s0 = argv_fn ay_idx`
        STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
        `4 * (2 * LENGTH (ps:(int32#int32)list)) + 4 <= 4 * val (capwork:int64) /\
         4 * (2 * LENGTH ps + 1) + 4 <= 4 * val capwork`
        STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc:int64, 439) (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
         nonoverlapping (word pc:int64, 439) (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
         nonoverlapping (word_add argv (word (4 * val (ay_idx:int32))), 4)
                        (word_add work (word (4 * (2 * LENGTH ps))), 4) /\
         nonoverlapping (word_add work (word (4 * (2 * LENGTH ps))), 4)
                        (word_add work (word (4 * (2 * LENGTH ps + 1))), 4)`
        STRIP_ASSUME_TAC THENL
      [REPEAT CONJ_TAC THENL [
         NONOVERLAPPING_TAC;
         NONOVERLAPPING_TAC;
         SUBGOAL_THEN `4 * val (ay_idx:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL
         [SAFE_ARITH_TAC; NONOVERLAPPING_TAC];
         MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
         ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
       ]; ALL_TAC] THEN
      SUBGOAL_THEN `val (word (val (ax_idx:int32)):int64) = val ax_idx /\
                    val (word (val (ay_idx:int32)):int64) = val ay_idx /\
                    val (word (2 * LENGTH (ps:(int32#int32)list)):int64) = 2 * LENGTH ps`
        STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_SAME_EXEC [1] THEN
      SUBGOAL_THEN `read RAX s1 = word_zx (ax_idx:int32)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ax_idx" THEN AP_TERM_TAC THEN
       MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `read RAX s1 = word (val (ax_idx:int32)):int64`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_SAME_EXEC (2--4) THEN
      SUBGOAL_THEN `read RAX s4 = word_zx (ay_idx:int32)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ay_idx" THEN AP_TERM_TAC THEN
       MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `read RAX s4 = word (val (ay_idx:int32)):int64`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_SAME_EXEC (5--10) THEN
      SUBGOAL_THEN `val (word_add (word_subword (word k:int64) (0, 32):int32) (word 1)) = val (nargs:int32) /\
                    val (word_add (word_zx (word k:int64):int32) (word 1)) = val (nargs:int32)`
        STRIP_ASSUME_TAC THENL
      [SUBGOAL_THEN `k < 2 EXP 32` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       ASM_SIMP_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1`
         (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; LE_REFL] THEN
      X86_STEPS_TAC TCALC_X86_SAME_EXEC [11] THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `4 * 2 * n = 4 * (2 * n) /\ 4 * 2 * n + 4 = 4 * (2 * n + 1)`]) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL [
        REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
        MATCH_MP_TAC PAIR_STACK_MEM_PUSH THEN REPEAT CONJ_TAC THENL [
          MATCH_MP_TAC PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          SUBGOAL_THEN
            `nonoverlapping (word_add (work:int64) (word (4 * (2 * j))), 4)
                            (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
             nonoverlapping (word_add work (word (4 * (2 * j))), 4)
                            (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
             nonoverlapping (word_add work (word (4 * (2 * j + 1))), 4)
                            (word_add work (word (4 * (2 * LENGTH ps))), 4) /\
             nonoverlapping (word_add work (word (4 * (2 * j + 1))), 4)
                            (word_add work (word (4 * (2 * LENGTH ps + 1))), 4)`
            STRIP_ASSUME_TAC THENL
          [REPEAT CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN
           EXISTS_TAC `val (capwork:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
          ASM_REWRITE_TAC[WORD_ZX_32_64_32];
          ASM_REWRITE_TAC[WORD_ZX_32_64_32]
        ];
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      (* More iterations remain: k + 1 < val nargs -> jb taken back to pc + 0x15d *)
      REWRITE_TAC[push_pair_children_rec] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x15d`
       `\s. read R8 s = word_zx (nargs:int32) /\
            read R9 s = word_zx (args_x:int32) /\
            read R10 s = word_zx (args_y:int32) /\
            read RCX s = argv /\
            read R11 s = work /\
            read RSI s = word (SUC k) /\
            read R14 s = word (2 * LENGTH (CONS (argv_fn ax_idx, argv_fn ay_idx) ps)) /\
            (!j:int32. val j < nargv
              ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
            pair_stack_mem work (CONS (argv_fn ax_idx, argv_fn ay_idx) ps) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (ax_idx:int32))))) s0 = argv_fn ax_idx /\
                      read (memory :> bytes32 (word_add argv (word (4 * val (ay_idx:int32))))) s0 = argv_fn ay_idx`
        STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
          `4 * (2 * LENGTH (ps:(int32#int32)list)) + 4 <= 4 * val (capwork:int64) /\
           4 * (2 * LENGTH ps + 1) + 4 <= 4 * val capwork`
          STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN
          `nonoverlapping (word pc:int64, 439) (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
           nonoverlapping (word pc:int64, 439) (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
           nonoverlapping (word_add argv (word (4 * val (ay_idx:int32))), 4)
                          (word_add work (word (4 * (2 * LENGTH ps))), 4) /\
           nonoverlapping (word_add work (word (4 * (2 * LENGTH ps))), 4)
                          (word_add work (word (4 * (2 * LENGTH ps + 1))), 4)`
          STRIP_ASSUME_TAC THENL
        [REPEAT CONJ_TAC THENL [
           NONOVERLAPPING_TAC;
           NONOVERLAPPING_TAC;
           SUBGOAL_THEN `4 * val (ay_idx:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL
           [SAFE_ARITH_TAC; NONOVERLAPPING_TAC];
           MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
           ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
         ]; ALL_TAC] THEN
        SUBGOAL_THEN `val (word (val (ax_idx:int32)):int64) = val ax_idx /\
                      val (word (val (ay_idx:int32)):int64) = val ay_idx /\
                      val (word (2 * LENGTH (ps:(int32#int32)list)):int64) = 2 * LENGTH ps`
          STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC [1] THEN
        SUBGOAL_THEN `read RAX s1 = word_zx (ax_idx:int32)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ax_idx" THEN AP_TERM_TAC THEN
         MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `read RAX s1 = word (val (ax_idx:int32)):int64`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC (2--4) THEN
        SUBGOAL_THEN `read RAX s4 = word_zx (ay_idx:int32)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ay_idx" THEN AP_TERM_TAC THEN
         MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `read RAX s4 = word (val (ay_idx:int32)):int64`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC (5--10) THEN
        SUBGOAL_THEN `val (word_add (word_subword (word k:int64) (0, 32):int32) (word 1)) = k + 1 /\
                      val (word_add (word_zx (word k:int64):int32) (word 1)) = k + 1 /\
                      ~(val (nargs:int32) <= k + 1)`
          STRIP_ASSUME_TAC THENL
        [SUBGOAL_THEN `k < 2 EXP 32` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         ASM_SIMP_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
         SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1`
           (fun th -> REWRITE_TAC[th]) THENL
         [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN
        RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `4 * 2 * n = 4 * (2 * n) /\ 4 * 2 * n + 4 = 4 * (2 * n + 1)`]) THEN
        ASM_REWRITE_TAC[LENGTH] THEN
        REPEAT CONJ_TAC THENL [
          REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_64] THEN
          ASM_REWRITE_TAC[ARITH_RULE `SUC k = k + 1`] THEN
          SUBGOAL_THEN `(k + 1) MOD 2 EXP 64 = k + 1` (fun th -> REWRITE_TAC[th]) THEN
          MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC;
          REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
          MATCH_MP_TAC PAIR_STACK_MEM_PUSH THEN REPEAT CONJ_TAC THENL [
            MATCH_MP_TAC PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
            X_GEN_TAC `j:num` THEN DISCH_TAC THEN
            SUBGOAL_THEN
              `nonoverlapping (word_add (work:int64) (word (4 * (2 * j))), 4)
                              (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
               nonoverlapping (word_add work (word (4 * (2 * j))), 4)
                              (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
               nonoverlapping (word_add work (word (4 * (2 * j + 1))), 4)
                              (word_add work (word (4 * (2 * LENGTH ps))), 4) /\
               nonoverlapping (word_add work (word (4 * (2 * j + 1))), 4)
                              (word_add work (word (4 * (2 * LENGTH ps + 1))), 4)`
              STRIP_ASSUME_TAC THENL
            [REPEAT CONJ_TAC THEN MATCH_MP_TAC NONOVERLAPPING_ARRAY_SLOT THEN
             EXISTS_TAC `val (capwork:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
            CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
            ASM_REWRITE_TAC[WORD_ZX_32_64_32];
            ASM_REWRITE_TAC[WORD_ZX_32_64_32]
          ];
          SAFE_MONOTONE_MAYCHANGE_TAC
        ];
        (* Apply IH at cnt with SUC k and pushed pair stack *)
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `argv:int64`; `work:int64`; `argv_fn:int32->int32`;
           `nargv:num`; `capwork:int64`; `args_x:int32`; `args_y:int32`; `nargs:int32`;
           `SUC k`; `CONS (((argv_fn:int32->int32) (ax_idx:int32)), ((argv_fn:int32->int32) (ay_idx:int32))) ps`]) THEN
        ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; LENGTH;
                        ARITH_RULE `SUC l + cnt = l + SUC cnt`] THEN
        ANTS_TAC THENL [SAFE_ARITH_TAC; DISCH_THEN ACCEPT_TAC]
      ]
    ]
  ]);;

(* Helper: preserve vm_dag_mem across a memory write orthogonal to vm/nodes/argv/bind/env. *)
let SAME_PRESERVE_VM_DAG_TAC =
  (REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_SIMP_TAC[] THEN NO_TAC) ORELSE
  (REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF] THEN
   REPEAT CONJ_TAC THEN
   TRY (ASM_SIMP_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
   TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
   TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN
        SUBGOAL_THEN `40 * val (w:int32) + 40 <= 40 * nnodes` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
   TRY (X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
        SUBGOAL_THEN `4 * val (k:int64) + 4 <= 4 * val (capbind:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
   TRY (X_GEN_TAC `k:int64` THEN DISCH_TAC THEN
        SUBGOAL_THEN `4 * val (k:int64) + 4 <= 4 * val (capenv:int32)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
   TRY (X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
        SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC));;

let SAME_PRESERVE_MEM_PRED_EQ_TAC : tactic =
  fun (asl, w as gl) ->
    let sN = rand w in
    let mc_th = tryfind (fun (_, th) ->
      let c = concl th in
      if is_comb c && rand c = sN &&
         can (find_term (fun t -> is_const t && fst (dest_const t) = "MAYCHANGE")) c
      then th else fail()) asl in
    let s0 = rand (rator (concl mc_th)) in
    (SUBGOAL_THEN (mk_eq (mk_comb (`read memory`, sN), mk_comb (`read memory`, s0)))
       ASSUME_TAC THENL
     [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      FIRST [MATCH_MP_TAC VM_DAG_MEM_EQ_MEM; MATCH_MP_TAC PAIR_STACK_MEM_EQ_MEM;
             MATCH_MP_TAC PAIRS_MEM_EQ_MEM] THEN
      EXISTS_TAC s0 THEN ASM_REWRITE_TAC[]]) gl;;

let SAME_NONOVERLAP_SLICE = prove
 (`!(pc:num) (a:int64) n.
     nonoverlapping (word pc:int64, 4793) (a, n)
     ==> nonoverlapping (word (pc + 0x43a):int64, 439) (a, n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let UNPACK_SAME_NONOVERLAP_TAC : tactic =
  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[same_nonoverlap; LET_DEF; LET_END_DEF] o
    check (fun th -> can (find_term ((=) `same_nonoverlap`)) (concl th))) THEN
  EVERY_ASSUM (fun th ->
    if can (MATCH_MP SAME_NONOVERLAP_SLICE) th
    then ASSUME_TAC (MATCH_MP SAME_NONOVERLAP_SLICE th)
    else ALL_TAC) THEN
  TRY (FIRST_ASSUM (fun hp ->
    if is_eq (concl hp) && lhs (concl hp) = `pc + 0x43a`
    then RULE_ASSUM_TAC (fun th -> if concl th = concl hp then th else REWRITE_RULE[hp] th)
    else fail()));;

let SAME_PRESERVE_ALL_TAC =
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_s" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_s" THEN CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY (EXPAND_TAC "fuel'" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
  TRY (ASM_REWRITE_TAC[ESI; EDX; READ_COMPONENT_COMPOSE; bottom_32; bottomhalf; READ_SUBWORD; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN NO_TAC) THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY (FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
         check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
       SAME_PRESERVE_VM_DAG_TAC THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `j:num` THEN DISCH_TAC THEN
       SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\
                     4 * (2 * j + 1) + 4 <= 4 * val capwork` STRIP_ASSUME_TAC THENL
       [RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN SAFE_ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
       X_GEN_TAC `slot:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
       SUBGOAL_THEN `16 * val (slot:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
       [UNDISCH_TAC `val (slot:int64) <= val (mask:int64)` THEN ARITH_TAC; ALL_TAC] THEN
       CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
  TRY (SAFE_MONOTONE_MAYCHANGE_TAC THEN NO_TAC);;

let SAME_RO_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
  REPEAT CONJ_TAC THEN
  TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "pc_s" THEN WORD_PC_TAC THEN NO_TAC) THEN
  TRY (EXPAND_TAC "fuel'" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY SAME_PRESERVE_MEM_PRED_EQ_TAC THEN
  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[]);;

(* Main loop theorem: from .Lsame_loop (pc + 0x480) to .Lsame_ret (pc + 0x5e2),
   composing CALL tcalc_x86_deref (x2), CALL .Lpairs_add, and TCALC_X86_SAME_PUSH_CHILDREN. *)
let TCALC_X86_SAME_LOOP = prove
 (`!nsteps pc vm nodes argv bind_p env_p work pairs nnodes nargv capbind capenv
    capwork mask kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    deref_d fuel_en pgen ps pkey_fn pgen_fn fuel stackpointer.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                capbind capenv deref_d fuel_en capwork mask pgen nsteps ps pkey_fn pgen_fn fuel /\
     ALL (\p. val (FST p) < nnodes /\ val (SND p) < nnodes) ps /\
     2 * LENGTH (ps:(int32#int32)list) <= val capwork /\
     nnodes < 2 EXP 32 /\
     nargv < 2 EXP 32 /\
     4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     same_nonoverlap pc vm nodes argv bind_p env_p work pairs
                     nnodes nargv capbind capenv capwork mask stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x480) /\
               read RSP s = word_sub stackpointer (word 56) /\
               read RBX s = vm /\
               read R14 s = word (2 * LENGTH ps) /\
               read R15 s = nodes /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               pair_stack_mem work ps s /\
               pairs_mem pairs mask pkey_fn pgen_fn s)
          (\s. let res = same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                        capbind capenv deref_d fuel_en capwork mask pgen
                                        nsteps ps pkey_fn pgen_fn fuel in
               read RIP s = word (pc + 0x5e2) /\
               read RSP s = word_sub stackpointer (word 56) /\
               read RAX s = FST res /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND res)) /\
               pairs_mem pairs mask (FST (SND res)) (FST (SND (SND res))) s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; RBP; R8; R9; R10; R11; R12; R13; R14] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 64), 8);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[same_halts] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISJ_CASES_TAC (ISPEC `ps:(int32#int32)list` list_CASES) THENL [
      (* ps = []: empty work stack -> return 1 *)
      UNDISCH_TAC `ps:(int32#int32)list = []` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[same_loop_spec; LENGTH; MULT_CLAUSES; SOME_FLAGS; LET_DEF; LET_END_DEF; FST; SND] THEN
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
      ABBREV_TAC `pc_s = pc + 0x43a` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x46)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 70 = pc + 1152`]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--2) THEN
      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
      X86_STEPS_TAC TCALC_X86_SAME_EXEC (3--4) THEN
      SAME_RO_FINISH_TAC;
      (* ps = CONS (a, b) rest *)
      FIRST_X_ASSUM (X_CHOOSE_THEN `p:int32#int32` (X_CHOOSE_THEN `rest:(int32#int32)list` SUBST_ALL_TAC)) THEN
      X_CHOOSE_THEN `x:int32` (X_CHOOSE_THEN `y:int32` SUBST_ALL_TAC) (ISPEC `p:int32#int32` PAIR_SURJECTIVE) THEN
      RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN
      SUBGOAL_THEN `val (x:int32) < nnodes /\ val (y:int32) < nnodes /\
                    ALL (\p:int32#int32. val (FST p) < nnodes /\ val (SND p) < nnodes) rest`
        STRIP_ASSUME_TAC THENL
      [FIRST_ASSUM (MP_TAC o REWRITE_RULE[ALL] o
         check (fun th -> can (find_term (fun c -> is_const c && fst (dest_const c) = "ALL")) (concl th))) THEN
       BETA_TAC THEN REWRITE_TAC[FST; SND] THEN SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
      SUBGOAL_THEN `~(word (2 * LENGTH (CONS (x:int32, y:int32) rest)):int64 = word 0)` ASSUME_TAC THENL
      [REWRITE_TAC[LENGTH; GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `(2 * SUC (LENGTH (rest:(int32#int32)list))) MOD 2 EXP 64 = 2 * SUC (LENGTH rest)` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN SAFE_ARITH_TAC;
        SAFE_ARITH_TAC]; ALL_TAC] THEN
      (* Fuel check *)
      ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ (fuel:int64 = word 0)` THENL [
        (* Budget exhausted -> return -2 *)
        REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
        ABBREV_TAC `pc_s = pc + 0x43a` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x46)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 70 = pc + 1152`]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC (3--4) THEN
        RESOLVE_RIP_TAC[WORD_SUB_0; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC (5--7) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC (8--9) THEN
        SAME_RO_FINISH_TAC;
        (* Fuel OK: sequence at pc + 0x4ac (.Lsame_nofuel) *)
        ABBREV_TAC `fuel':int64 = if ~(fuel_en:int32 = word 0) then word_sub fuel (word 1) else fuel` THEN
        ENSURES_SEQUENCE_TAC `pc + 0x4ac`
         `\s. read RSP s = word_sub stackpointer (word 56) /\
              read RBX s = vm /\
              read R14 s = word (2 * LENGTH (CONS (x, y) rest)) /\
              read R15 s = nodes /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              pair_stack_mem work (CONS (x, y) rest) s /\
              pairs_mem pairs mask pkey_fn pgen_fn s` THEN
        CONJ_TAC THENL [
          ASM_CASES_TAC `fuel_en:int32 = word 0` THENL [
            (* Fuel disabled *)
            SUBGOAL_THEN `fuel':int64 = fuel` ASSUME_TAC THENL
            [EXPAND_TAC "fuel'" THEN REWRITE_TAC[ASSUME `fuel_en:int32 = word 0`]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
            ABBREV_TAC `pc_s = pc + 0x43a` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x46)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 70 = pc + 1152`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_SAME_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_WORD_0] THEN
            SAME_RO_FINISH_TAC;
            (* Fuel enabled and nonzero: decrement vm->fuel *)
            SUBGOAL_THEN `~(fuel:int64 = word 0)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
            SUBGOAL_THEN `fuel':int64 = word_sub fuel (word 1)` ASSUME_TAC THENL
            [EXPAND_TAC "fuel'" THEN REWRITE_TAC[ASSUME `~(fuel_en:int32 = word 0)`]; ALL_TAC] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
            UNPACK_SAME_NONOVERLAP_TAC THEN
            ABBREV_TAC `pc_s = pc + 0x43a` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x46)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 70 = pc + 1152`]; ALL_TAC] THEN
            X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_SAME_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[WORD_SUB_0; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_SAME_EXEC (5--7) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_TAC TCALC_X86_SAME_EXEC (8--9) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            SAME_PRESERVE_ALL_TAC
          ];
          (* Pop (x, y) and CALL tcalc_x86_deref twice -> sequence at pc + 0x4d6 *)
          ABBREV_TAC `u:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) x (deref_d x)` THEN
          ABBREV_TAC `v:int32 = deref_at (deref_next kind_fn val_fn bind_fn env_fn capbind capenv) y (deref_d y)` THEN
          SUBGOAL_THEN `val (u:int32) < nnodes /\ val (v:int32) < nnodes` STRIP_ASSUME_TAC THENL
          [FIRST_ASSUM (fun th ->
             if can (find_term ((=) `vm_dag_wf`)) (concl th)
             then let wf = REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th in
                  MP_TAC (SPEC `x:int32` wf) THEN MP_TAC (SPEC `y:int32` wf)
             else fail()) THEN
           ASM_REWRITE_TAC[] THEN
           DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
           MAP_EVERY EXPAND_TAC ["u"; "v"] THEN
           CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x4d6`
           `\s. read RSP s = word_sub stackpointer (word 56) /\
                read RBX s = vm /\
                read R12 s = word_zx (u:int32) /\
                read RAX s = word_zx (v:int32) /\
                read R14 s = word (2 * LENGTH rest) /\
                read R15 s = nodes /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                           kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                pair_stack_mem work rest s /\
                pairs_mem pairs mask pkey_fn pgen_fn s` THEN
          CONJ_TAC THENL [
            (* Subsequence at pc + 0x4c8 (after 1st deref) *)
            ENSURES_SEQUENCE_TAC `pc + 0x4c8`
             `\s. read RSP s = word_sub stackpointer (word 56) /\
                  read RBX s = vm /\
                  read RAX s = word_zx (u:int32) /\
                  read R13 s = word_zx (y:int32) /\
                  read R14 s = word (2 * LENGTH rest) /\
                  read R15 s = nodes /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                  pair_stack_mem work rest s /\
                  pairs_mem pairs mask pkey_fn pgen_fn s` THEN
            CONJ_TAC THENL [
              (* Pop (x, y) and CALL deref(vm, x) -> pc *)
              ENSURES_SEQUENCE_TAC `pc:num`
               `\s. read RSP s = word_sub stackpointer (word 64) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x4c8) /\
                    read RDI s = vm /\
                    read ESI s = x /\
                    read RBX s = vm /\
                    read R13 s = word_zx (y:int32) /\
                    read R14 s = word (2 * LENGTH rest) /\
                    read R15 s = nodes /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    pair_stack_mem work rest s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                UNPACK_SAME_NONOVERLAP_TAC THEN
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `pair_stack_mem`)) (concl th)
                  then STRIP_ASSUME_TAC (MATCH_MP PAIR_STACK_MEM_TOP th) THEN
                       ASSUME_TAC (MATCH_MP PAIR_STACK_MEM_POP th)
                  else fail()) THEN
                ABBREV_TAC `pc_s = pc + 0x43a` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x72)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 114 = pc + 1196`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC [1] THEN
                SUBGOAL_THEN `read R14 s1 = word (2 * LENGTH (rest:(int32#int32)list))`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read R14 s1` then h else th)) THENL
                [ASM_REWRITE_TAC[LENGTH; ARITH_RULE `2 * SUC l = 2 * l + 2`; WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
                SUBGOAL_THEN `val (word (2 * LENGTH (rest:(int32#int32)list)):int64) = 2 * LENGTH rest` ASSUME_TAC THENL
                [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
                 RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC (2--3) THEN
                SUBGOAL_THEN
                  `read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH (rest:(int32#int32)list)) + 4)))) s3 = y`
                  ASSUME_TAC THENL
                [ASM_REWRITE_TAC[ARITH_RULE `4 * (2 * n) + 4 = 4 * (2 * n + 1)`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--6) THEN
                X86_STEP_NORM_TAC TCALC_X86_SAME_EXEC 7 THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                SAME_PRESERVE_ALL_TAC;
                (* Apply TCALC_X86_DEREF_CORRECT on x *)
                MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                               `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`;
                               `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
                               `x:int32`; `(deref_d:int32->num) (x:int32)`;
                               `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x4c8):int64`]
                              TCALC_X86_DEREF_CORRECT) THEN
                REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                ANTS_TAC THENL [
                  FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
                  DISCH_THEN (MP_TAC o SPEC `x:int32`) THEN ASM_SIMP_TAC[];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THENL [
                      FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem] o
                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                      MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                      MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`;
                                            `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                                            `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                      ASM_REWRITE_TAC[]
                    ];
                    SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                    TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC PAIR_STACK_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                  ]
                ]
              ];
              (* CALL deref(vm, y) -> pc + 0x4d6 *)
              ENSURES_SEQUENCE_TAC `pc:num`
               `\s. read RSP s = word_sub stackpointer (word 64) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x4d6) /\
                    read RDI s = vm /\
                    read ESI s = y /\
                    read RBX s = vm /\
                    read R12 s = word_zx (u:int32) /\
                    read R14 s = word (2 * LENGTH rest) /\
                    read R15 s = nodes /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    pair_stack_mem work rest s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                UNPACK_SAME_NONOVERLAP_TAC THEN
                ABBREV_TAC `pc_s = pc + 0x43a` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x8e)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 142 = pc + 1224`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--3) THEN
                X86_STEP_NORM_TAC TCALC_X86_SAME_EXEC 4 THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                SAME_PRESERVE_ALL_TAC;
                (* Apply TCALC_X86_DEREF_CORRECT on y *)
                MP_TAC (SPECL [`pc:num`; `vm:int64`; `nodes:int64`; `bind_p:int64`; `env_p:int64`;
                               `capbind:int32`; `capenv:int32`; `kind_fn:int32->byte`;
                               `val_fn:int32->int64`; `bind_fn:int64->int32`; `env_fn:int64->int32`;
                               `y:int32`; `(deref_d:int32->num) (y:int32)`;
                               `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x4d6):int64`]
                              TCALC_X86_DEREF_CORRECT) THEN
                REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                ANTS_TAC THENL [
                  FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `vm_dag_wf`)) (concl th))) THEN
                  DISCH_THEN (MP_TAC o SPEC `y:int32`) THEN ASM_SIMP_TAC[];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THENL [
                      FIRST_ASSUM (ACCEPT_TAC o REWRITE_RULE[ADD_0] o MATCH_MP BYTES_LOADED_CORE_DEREF);
                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem] o
                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[];
                      MATCH_MP_TAC VM_DAG_MEM_IMP_DEREF_CHAIN THEN
                      MAP_EVERY EXISTS_TAC [`argv:int64`; `nnodes:num`; `nargv:num`;
                                            `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                                            `args_fn:int32->int32`; `argv_fn:int32->int32`] THEN
                      ASM_REWRITE_TAC[]
                    ];
                    SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                    SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                    [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_BYTES_LOADED_MEM_EQ_TAC THEN NO_TAC) THEN
                    TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC VM_DAG_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC PAIR_STACK_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                  ]
                ]
              ]
            ];
            (* At pc + 0x4d6: compare u and v *)
            ASM_CASES_TAC `u:int32 = v` THENL [
              (* u = v -> jmp .Lsame_loop -> IH *)
              REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x480`
               `\s. read RSP s = word_sub stackpointer (word 56) /\
                    read RBX s = vm /\
                    read R14 s = word (2 * LENGTH rest) /\
                    read R15 s = nodes /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                    pair_stack_mem work rest s /\
                    pairs_mem pairs mask pkey_fn pgen_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                ABBREV_TAC `pc_s = pc + 0x43a` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x9c)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 156 = pc + 1238`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--3) THEN
                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                SAME_RO_FINISH_TAC;
                FIRST_X_ASSUM (MP_TAC o SPECL
                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                   `work:int64`; `pairs:int64`; `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                   `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                   `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                   `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                   `deref_d:int32->num`; `fuel_en:int32`; `pgen:int32`;
                   `rest:(int32#int32)list`; `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                   `fuel':int64`; `stackpointer:int64`]) THEN
                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                ANTS_TAC THENL [
                  CONJ_TAC THENL [
                    FIRST_ASSUM (MP_TAC o REWRITE_RULE[same_halts; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `same_halts`)) (concl th))) THEN
                    ASM_REWRITE_TAC[];
                    RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN SAFE_ARITH_TAC
                  ];
                  DISCH_THEN ACCEPT_TAC
                ]
              ];
              (* u <> v: closed shortcut & kind/val/nargs check *)
              ASM_CASES_TAC `word_and (word_or (flags_fn (u:int32)) (flags_fn (v:int32))) (word 3:byte) = (word 0:byte)` THENL [
                (* Both closed and distinct IDs -> return 0 *)
                REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                ABBREV_TAC `pc_s = pc + 0x43a` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x9c)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 156 = pc + 1238`]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--3) THEN
                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--7) THEN
                SUBGOAL_THEN `read RBP s7 = node_u`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RBP s7` then h else th)) THENL
                [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC (8--11) THEN
                SUBGOAL_THEN `read RDX s11 = node_v`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s11` then h else th)) THENL
                [EXPAND_TAC "node_v" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC (12--15) THEN
                RESOLVE_RIP_TAC[WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; VAL_WORD_0] THEN
                X86_STEPS_TAC TCALC_X86_SAME_EXEC (16--17) THEN
                SAME_RO_FINISH_TAC;
                (* Open: check kind equality and APP(0)/LAM(8) *)
                ASM_CASES_TAC `~(kind_fn (u:int32) = kind_fn (v:int32)) \/
                               (~(kind_fn u = (word 0:byte)) /\ ~(kind_fn u = (word 8:byte)))` THENL [
                  (* Kind mismatch or non-compound -> return 0 *)
                  REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                  INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                  ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                  ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                  ABBREV_TAC `pc_s = pc + 0x43a` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x9c)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 156 = pc + 1238`]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--3) THEN
                  RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--7) THEN
                  SUBGOAL_THEN `read RBP s7 = node_u`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RBP s7` then h else th)) THENL
                  [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_SAME_EXEC (8--11) THEN
                  SUBGOAL_THEN `read RDX s11 = node_v`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s11` then h else th)) THENL
                  [EXPAND_TAC "node_v" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                  X86_STEPS_TAC TCALC_X86_SAME_EXEC (12--15) THEN
                  RESOLVE_RIP_TAC[WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; VAL_EQ_0] THEN
                  X86_STEPS_TAC TCALC_X86_SAME_EXEC (16--19) THEN
                  ASM_CASES_TAC `(kind_fn:int32->byte) (u:int32) = kind_fn (v:int32)` THENL [
                    (* Same kind, neither 0 nor 8 *)
                    SUBGOAL_THEN `~((kind_fn:int32->byte) (v:int32) = (word 0:byte)) /\ ~(kind_fn v = (word 8:byte))` STRIP_ASSUME_TAC THENL
                    [UNDISCH_TAC `~((kind_fn:int32->byte) (u:int32) = kind_fn (v:int32)) \/ (~(kind_fn u = (word 0:byte)) /\ ~(kind_fn u = (word 8:byte)))` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (20--21) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0;
                                    WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD;
                                    ARITH_RULE `0 < 256`] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (22--23) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0;
                                    WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD;
                                    ARITH_RULE `8 < 256`] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (24--25) THEN
                    SAME_RO_FINISH_TAC;
                    (* Different kinds *)
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (20--21) THEN
                    SAME_RO_FINISH_TAC
                  ];
                  (* Matching APP/LAM kind: sequence at pc + 0x526 *)
                  SUBGOAL_THEN `(kind_fn:int32->byte) (u:int32) = kind_fn (v:int32) /\
                                (kind_fn u = (word 0:byte) \/ kind_fn u = (word 8:byte))`
                    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL [POP_ASSUM MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x526`
                   `\s. read RSP s = word_sub stackpointer (word 56) /\
                        read RBX s = vm /\
                        read RBP s = word_add nodes (word (40 * val u)) /\
                        read RDX s = word_add nodes (word (40 * val v)) /\
                        read R12 s = word_zx (u:int32) /\
                        read R13 s = word_zx (v:int32) /\
                        read R14 s = word (2 * LENGTH rest) /\
                        read R15 s = nodes /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                        pair_stack_mem work rest s /\
                        pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                    INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                    ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                    ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                    ABBREV_TAC `pc_s = pc + 0x43a` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x9c)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 156 = pc + 1238`]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--3) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--7) THEN
                    SUBGOAL_THEN `read RBP s7 = node_u`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RBP s7` then h else th)) THENL
                    [EXPAND_TAC "node_u" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (8--11) THEN
                    SUBGOAL_THEN `read RDX s11 = node_v`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s11` then h else th)) THENL
                    [EXPAND_TAC "node_v" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (12--15) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_8_64_8; WORD_SUBWORD_ZX_8_64; WORD_SUBWORD_AL_SIMP; VAL_EQ_0] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (16--19) THEN
                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; WORD_ZX_8_32_EQ] THEN
                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (20--21) THEN
                    ASM_CASES_TAC `kind_fn (v:int32) = (word 0:byte)` THENL [
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0;
                                      WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD;
                                      ARITH_RULE `0 < 256`] THEN
                      SAME_RO_FINISH_TAC;
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0;
                                      WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD;
                                      ARITH_RULE `0 < 256`] THEN
                      SUBGOAL_THEN `(kind_fn:int32->byte) (v:int32) = (word 8:byte)` ASSUME_TAC THENL
                      [UNDISCH_TAC `(kind_fn:int32->byte) (u:int32) = (word 0:byte) \/ kind_fn u = (word 8:byte)` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_SAME_EXEC (22--23) THEN
                      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0;
                                      WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; WORD_ZX_8_32_WORD;
                                      ARITH_RULE `8 < 256`] THEN
                      SAME_RO_FINISH_TAC
                    ];
                    (* At pc + 0x526: check val_fn u = val_fn v and nargs_fn u = nargs_fn v *)
                    ASM_CASES_TAC `~((val_fn:int32->int64) (u:int32) = val_fn (v:int32)) \/ ~((nargs_fn:int32->int32) u = nargs_fn v)` THENL [
                      (* val or nargs mismatch -> return 0 *)
                      REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                      INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                      ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                      ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                      ABBREV_TAC `pc_s = pc + 0x43a` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_s + 0xec)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 236 = pc + 1318`]; ALL_TAC] THEN
                      X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--3) THEN
                      ASM_CASES_TAC `(val_fn:int32->int64) (u:int32) = val_fn (v:int32)` THENL [
                        SUBGOAL_THEN `~((nargs_fn:int32->int32) (u:int32) = nargs_fn (v:int32))` ASSUME_TAC THENL
                        [UNDISCH_TAC `~((val_fn:int32->int64) (u:int32) = val_fn (v:int32)) \/ ~((nargs_fn:int32->int32) u = nargs_fn v)` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--6) THEN
                        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_TAC TCALC_X86_SAME_EXEC (7--8) THEN
                        SAME_RO_FINISH_TAC;
                        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--5) THEN
                        SAME_RO_FINISH_TAC
                      ];
                      (* Structural head matches: CALL .Lpairs_add -> sequence at pc + 0x54e *)
                      SUBGOAL_THEN `(val_fn:int32->int64) (u:int32) = val_fn (v:int32) /\
                                    (nargs_fn:int32->int32) u = nargs_fn v`
                        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL [POP_ASSUM MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
                      SUBGOAL_THEN `~(~((kind_fn:int32->byte) (v:int32) = (word 0:byte)) /\ ~(kind_fn v = (word 8:byte)))` ASSUME_TAC THENL
                      [UNDISCH_TAC `(kind_fn:int32->byte) (u:int32) = (word 0:byte) \/ kind_fn u = (word 8:byte)` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
                      ABBREV_TAC `pa = pairs_add_spec mask pkey_fn pgen_fn pgen u v` THEN
                      ABBREV_TUPLE_TAC "pa" ["pa_rc"; "pkey'"; "pgen'"] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x54e`
                       `\s. read RSP s = word_sub stackpointer (word 56) /\
                            read RBX s = vm /\
                            read RBP s = word_add nodes (word (40 * val u)) /\
                            read RAX s = pa_rc /\
                            read R12 s = word_zx (u:int32) /\
                            read R13 s = word_zx (v:int32) /\
                            read R14 s = word (2 * LENGTH rest) /\
                            read R15 s = nodes /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                            read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                            read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                            vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                       kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                            pair_stack_mem work rest s /\
                            pairs_mem pairs mask pkey' pgen' s` THEN
                      CONJ_TAC THENL [
                        (* Setup & CALL .Lpairs_add at pc + 0xb1 *)
                        ENSURES_SEQUENCE_TAC `pc + 0xb1`
                         `\s. read RSP s = word_sub stackpointer (word 64) /\
                              read (memory :> bytes64 (word_sub stackpointer (word 64))) s = word (pc + 0x54e) /\
                              read RDI s = vm /\
                              read ESI s = u /\
                              read EDX s = v /\
                              read RBX s = vm /\
                              read RBP s = word_add nodes (word (40 * val u)) /\
                              read R12 s = word_zx (u:int32) /\
                              read R13 s = word_zx (v:int32) /\
                              read R14 s = word (2 * LENGTH rest) /\
                              read R15 s = nodes /\
                              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                              read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                              pair_stack_mem work rest s /\
                              pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                          UNPACK_SAME_NONOVERLAP_TAC THEN
                          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                          INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                          ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                          ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                          ABBREV_TAC `pc_s = pc + 0x43a` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_s + 0xec)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 236 = pc + 1318`]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--3) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--6) THEN
                          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_TAC TCALC_X86_SAME_EXEC (7--9) THEN
                          X86_STEP_NORM_TAC TCALC_X86_SAME_EXEC 10 THEN
                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
                          SAME_PRESERVE_ALL_TAC;
                          (* Apply TCALC_X86_PAIRS_ADD_CORRECT at pc + 0xb1 *)
                          MP_TAC (SPECL [`pc + 0xb1`; `vm:int64`; `pairs:int64`; `mask:int64`;
                                         `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                                         `pgen:int32`; `u:int32`; `v:int32`;
                                         `word_sub (stackpointer:int64) (word 64)`; `word (pc + 0x54e):int64`]
                                        TCALC_X86_PAIRS_ADD_CORRECT) THEN
                          REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                          ANTS_TAC THENL [
                            UNPACK_SAME_NONOVERLAP_TAC THEN
                            ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NONOVERLAPPING_TAC;
                            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                            UNPACK_SAME_NONOVERLAP_TAC THEN
                            REPEAT CONJ_TAC THENL [
                              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                              FIRST_ASSUM (ACCEPT_TAC o MATCH_MP BYTES_LOADED_CORE_PAIRS_ADD);
                              SAFE_SUBSUMED_MAYCHANGE_TAC;
                              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                              ASM_REWRITE_TAC[] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (MAP_EVERY EXPAND_TAC ["pkey'"; "pgen'"; "pa"] THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              SAME_PRESERVE_ALL_TAC
                            ]
                          ]
                        ];
                        (* At pc + 0x54e: test pa_rc *)
                        ASM_CASES_TAC `ival (pa_rc:int64) < &0` THENL [
                          (* pairs_add error (-5) -> js .Lsame_ret *)
                          REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                          ABBREV_TAC `pc_s = pc + 0x43a` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x114)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 276 = pc + 1358`]; ALL_TAC] THEN
                          X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                          SAME_RO_FINISH_TAC;
                          (* Non-negative pa_rc: check 0 (dup) vs 1 (fresh) *)
                          ASM_CASES_TAC `pa_rc:int64 = word 0` THENL [
                            (* Duplicate pair -> je .Lsame_loop -> IH *)
                            ASSUME_TAC IVAL_WORD_0_NOT_LT_0 THEN
                            REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x480`
                             `\s. read RSP s = word_sub stackpointer (word 56) /\
                                  read RBX s = vm /\
                                  read R14 s = word (2 * LENGTH rest) /\
                                  read R15 s = nodes /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                  read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                  vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                             kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                  pair_stack_mem work rest s /\
                                  pairs_mem pairs mask pkey' pgen' s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                              ABBREV_TAC `pc_s = pc + 0x43a` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x114)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 276 = pc + 1358`]; ALL_TAC] THEN
                              X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_TAC TCALC_X86_SAME_EXEC [3] THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                              SAME_RO_FINISH_TAC;
                              FIRST_X_ASSUM (MP_TAC o SPECL
                                [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                 `work:int64`; `pairs:int64`; `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                                 `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                                 `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                                 `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                                 `deref_d:int32->num`; `fuel_en:int32`; `pgen:int32`;
                                 `rest:(int32#int32)list`; `pkey':int64->int64`; `pgen':int64->int32`;
                                 `fuel':int64`; `stackpointer:int64`]) THEN
                              ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                              ANTS_TAC THENL [
                                CONJ_TAC THENL [
                                  FIRST_ASSUM (MP_TAC o REWRITE_RULE[same_halts; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `same_halts`)) (concl th))) THEN
                                  ASM_REWRITE_TAC[];
                                  RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN SAFE_ARITH_TAC
                                ];
                                DISCH_THEN ACCEPT_TAC
                              ]
                            ];
                            (* Fresh pair: check nargs_fn u = 0 *)
                            ASM_CASES_TAC `(nargs_fn:int32->int32) (v:int32) = word 0` THENL [
                              (* Zero children -> je .Lsame_loop -> IH *)
                              REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x480`
                               `\s. read RSP s = word_sub stackpointer (word 56) /\
                                    read RBX s = vm /\
                                    read R14 s = word (2 * LENGTH rest) /\
                                    read R15 s = nodes /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                    vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                               kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                    pair_stack_mem work rest s /\
                                    pairs_mem pairs mask pkey' pgen' s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                  check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                ABBREV_TAC `pc_s = pc + 0x43a` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x114)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 276 = pc + 1358`]; ALL_TAC] THEN
                                X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_TAC TCALC_X86_SAME_EXEC [3] THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--10) THEN
                                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                                SAME_RO_FINISH_TAC;
                                FIRST_X_ASSUM (MP_TAC o SPECL
                                  [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                   `work:int64`; `pairs:int64`; `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                                   `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                                   `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                                   `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                                   `deref_d:int32->num`; `fuel_en:int32`; `pgen:int32`;
                                   `rest:(int32#int32)list`; `pkey':int64->int64`; `pgen':int64->int32`;
                                   `fuel':int64`; `stackpointer:int64`]) THEN
                                ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                                ANTS_TAC THENL [
                                  CONJ_TAC THENL [
                                    FIRST_ASSUM (MP_TAC o REWRITE_RULE[same_halts; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `same_halts`)) (concl th))) THEN
                                    ASM_REWRITE_TAC[];
                                    RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN SAFE_ARITH_TAC
                                  ];
                                  DISCH_THEN ACCEPT_TAC
                                ]
                              ];
                              (* nargs > 0: check pair work-stack capacity *)
                              SUBGOAL_THEN `1 <= val ((nargs_fn:int32->int32) (v:int32)) /\
                                            2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) v) < 2 EXP 64`
                                STRIP_ASSUME_TAC THENL
                              [MP_TAC (ISPEC `(nargs_fn:int32->int32) (v:int32)` VAL_BOUND) THEN
                               REWRITE_TAC[DIMINDEX_32] THEN
                               SUBGOAL_THEN `~(val ((nargs_fn:int32->int32) (v:int32)) = 0)` ASSUME_TAC THENL
                               [ASM_REWRITE_TAC[VAL_EQ_0];
                                RULE_ASSUM_TAC (REWRITE_RULE[LENGTH]) THEN SAFE_ARITH_TAC]; ALL_TAC] THEN
                              ASM_CASES_TAC `val (capwork:int64) < 2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (v:int32))` THENL [
                                (* Work stack overflow -> return -3 *)
                                REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[FST; SND] THEN
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                  check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `nargs_fn:int32->int32`)) tm) THEN
                                ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                ABBREV_TAC `pc_s = pc + 0x43a` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x114)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 276 = pc + 1358`]; ALL_TAC] THEN
                                X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_TAC TCALC_X86_SAME_EXEC [3] THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--10) THEN
                                RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                X86_STEPS_TAC TCALC_X86_SAME_EXEC [11] THEN
                                SUBGOAL_THEN `read RAX s11 = word (2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (v:int32)))`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s11` then h else th)) THENL
                                [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64; WORD_ZX_32_64_EQ_WORD; GSYM WORD_MUL; GSYM WORD_ADD]; ALL_TAC] THEN
                                X86_STEPS_TAC TCALC_X86_SAME_EXEC (12--13) THEN
                                SUBGOAL_THEN `val (word (2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (v:int32))):int64) =
                                              2 * LENGTH rest + 2 * val ((nargs_fn:int32->int32) v)` ASSUME_TAC THENL
                                [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP; NOT_LE] THEN
                                X86_STEPS_TAC TCALC_X86_SAME_EXEC (14--15) THEN
                                SAME_RO_FINISH_TAC;
                                (* Capacity fits: push child pairs via TCALC_X86_SAME_PUSH_CHILDREN -> IH *)
                                ABBREV_TAC `ps':(int32#int32)list = push_pair_children_rec argv_fn ((args_fn:int32->int32) (u:int32)) ((args_fn:int32->int32) (v:int32)) 0 (val ((nargs_fn:int32->int32) v)) rest` THEN
                                REWRITE_TAC[same_loop_spec; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x480`
                                 `\s. read RSP s = word_sub stackpointer (word 56) /\
                                      read RBX s = vm /\
                                      read R14 s = word (2 * LENGTH ps') /\
                                      read R15 s = nodes /\
                                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                      read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                      read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                      read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                      vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                 kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                      pair_stack_mem work ps' s /\
                                      pairs_mem pairs mask pkey' pgen' s` THEN
                                CONJ_TAC THENL [
                                  (* Subsequence at pc + 0x597 (.Lsame_push) *)
                                  ENSURES_SEQUENCE_TAC `pc + 0x597`
                                   `\s. read RSP s = word_sub stackpointer (word 56) /\
                                        read RBX s = vm /\
                                        read R14 s = word (2 * LENGTH rest) /\
                                        read R15 s = nodes /\
                                        read R8 s = word_zx (nargs_fn v) /\
                                        read R9 s = word_zx (args_fn u) /\
                                        read R10 s = word_zx (args_fn v) /\
                                        read RCX s = argv /\
                                        read R11 s = work /\
                                        read RSI s = word 0 /\
                                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                        read (memory :> bytes64 (word_add vm (word 144))) s = fuel' /\
                                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                        read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                        read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
                                        vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                                                   kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
                                        pair_stack_mem work rest s /\
                                        pairs_mem pairs mask pkey' pgen' s` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN
                                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
                                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
                                      check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
                                    INST_ASSUM_TAC `u:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                INST_ASSUM_TAC `v:int32` (fun tm -> can (find_term ((=) `flags_fn:int32->byte`)) tm) THEN
                                    ABBREV_TAC `node_u:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
                                    ABBREV_TAC `node_v:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
                                    ABBREV_TAC `pc_s = pc + 0x43a` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x114)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 276 = pc + 1358`]; ALL_TAC] THEN
                                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (1--2) THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; BIT_63_EQ_IVAL_LT_0] THEN
                                    X86_STEPS_TAC TCALC_X86_SAME_EXEC [3] THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (4--7) THEN
                                    SUBGOAL_THEN `read RDX s7 = node_v`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RDX s7` then h else th)) THENL
                                    [EXPAND_TAC "node_v" THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; WORD_40_MUL_ZX]; ALL_TAC] THEN
                                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (8--10) THEN
                                    RESOLVE_RIP_TAC[WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                    X86_STEPS_TAC TCALC_X86_SAME_EXEC [11] THEN
                                    SUBGOAL_THEN `read RAX s11 = word (2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (v:int32)))`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s11` then h else th)) THENL
                                    [ASM_REWRITE_TAC[VAL_WORD_ZX_32_64; WORD_ZX_32_64_EQ_WORD; GSYM WORD_MUL; GSYM WORD_ADD]; ALL_TAC] THEN
                                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (12--13) THEN
                                    SUBGOAL_THEN `val (word (2 * LENGTH (rest:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (v:int32))):int64) =
                                                  2 * LENGTH rest + 2 * val ((nargs_fn:int32->int32) v)` ASSUME_TAC THENL
                                    [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
                                    RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; JBE_SIMP; NOT_LE] THEN
                                    X86_STEPS_TAC TCALC_X86_SAME_EXEC (14--18) THEN
                                    SAME_RO_FINISH_TAC;
                                    (* Apply TCALC_X86_SAME_PUSH_CHILDREN at pc + 0x43a *)
                                    MP_TAC (SPECL [`val ((nargs_fn:int32->int32) (v:int32))`; `pc + 0x43a`; `argv:int64`;
                                                   `work:int64`; `argv_fn:int32->int32`; `nargv:num`;
                                                   `capwork:int64`; `(args_fn:int32->int32) (u:int32)`; `(args_fn:int32->int32) (v:int32)`;
                                                   `(nargs_fn:int32->int32) (v:int32)`; `0`; `rest:(int32#int32)list`]
                                                  TCALC_X86_SAME_PUSH_CHILDREN) THEN
                                    REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ADD_CLAUSES] THEN
                                    ANTS_TAC THENL [
                                      UNPACK_SAME_NONOVERLAP_TAC THEN
                                      FIRST_ASSUM (fun th ->
                                        if can (find_term ((=) `vm_dag_wf`)) (concl th) then
                                          let wf = REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th in
                                          MP_TAC (SPEC `u:int32` wf) THEN MP_TAC (SPEC `v:int32` wf)
                                        else fail()) THEN
                                      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
                                      REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                      TRY SAFE_ARITH_TAC THEN NONOVERLAPPING_TAC;
                                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                      UNPACK_SAME_NONOVERLAP_TAC THEN
                                      REPEAT CONJ_TAC THENL [
                                        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                        REPEAT CONJ_TAC THENL [
                                          FIRST_ASSUM (ACCEPT_TAC o MATCH_MP BYTES_LOADED_CORE_SAME);
                                          REWRITE_TAC[ARITH_RULE `(pc + 1082) + 349 = pc + 1431`];
                                          FIRST_ASSUM (MP_TAC o REWRITE_RULE[vm_dag_mem] o
                                            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN SIMP_TAC[]
                                        ];
                                        SAFE_SUBSUMED_MAYCHANGE_TAC;
                                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                        ASM_REWRITE_TAC[] THEN
                                        REPEAT CONJ_TAC THEN
                                        TRY (REWRITE_TAC[ARITH_RULE `(pc + 1082) + 70 = pc + 1152`] THEN NO_TAC) THEN
                                        TRY (EXPAND_TAC "ps'" THEN REWRITE_TAC[LENGTH_PUSH_PAIR_CHILDREN_REC] THEN NO_TAC) THEN
                                        TRY (EXPAND_TAC "ps'" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                        SAME_PRESERVE_ALL_TAC
                                      ]
                                    ]
                                  ];
                                  (* Apply IH at nsteps, ps', pkey', pgen', fuel' *)
                                  FIRST_X_ASSUM (MP_TAC o SPECL
                                    [`pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`; `bind_p:int64`; `env_p:int64`;
                                     `work:int64`; `pairs:int64`; `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                                     `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`; `flags_fn:int32->byte`;
                                     `nargs_fn:int32->int32`; `args_fn:int32->int32`; `val_fn:int32->int64`;
                                     `bind_fn:int64->int32`; `env_fn:int64->int32`; `argv_fn:int32->int32`;
                                     `deref_d:int32->num`; `fuel_en:int32`; `pgen:int32`;
                                     `ps':(int32#int32)list`; `pkey':int64->int64`; `pgen':int64->int32`;
                                     `fuel':int64`; `stackpointer:int64`]) THEN
                                  ASM_REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                                  ANTS_TAC THENL [
                                    REPEAT CONJ_TAC THENL [
                                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[same_halts; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `same_halts`)) (concl th))) THEN
                                      ASM_REWRITE_TAC[];
                                      EXPAND_TAC "ps'" THEN MATCH_MP_TAC ALL_PUSH_PAIR_CHILDREN_REC THEN
                                      ASM_REWRITE_TAC[ADD_CLAUSES] THEN BETA_TAC THEN
                                      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[FST; SND] THEN
                                      FIRST_ASSUM (fun th ->
                                        if can (find_term ((=) `vm_dag_wf`)) (concl th) then
                                          let wf = REWRITE_RULE[vm_dag_wf; LET_DEF; LET_END_DEF] th in
                                          MP_TAC (SPEC `u:int32` wf) THEN MP_TAC (SPEC `v:int32` wf)
                                        else fail()) THEN
                                      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
                                      ASM_SIMP_TAC[];
                                      EXPAND_TAC "ps'" THEN REWRITE_TAC[LENGTH_PUSH_PAIR_CHILDREN_REC] THEN SAFE_ARITH_TAC
                                    ];
                                    DISCH_THEN ACCEPT_TAC
                                  ]
                                ]
                              ]
                            ]
                          ]
                        ]
                      ]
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

(* Main Theorem: Full machine-code correctness of tcalc_x86_same at pc + 0x43a. *)
let TCALC_X86_SAME_CORRECT = prove
 (`!pc vm nodes argv bind_p env_p work pairs nnodes nargv capbind capenv
    capwork mask kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
    deref_d x y fuel_en pairgen nsteps pkey_fn pgen_fn fuel stackpointer returnaddress.
     vm_dag_wf nnodes nargv capbind capenv kind_fn nargs_fn args_fn val_fn
               bind_fn env_fn argv_fn deref_d /\
     val (x:int32) < nnodes /\
     val (y:int32) < nnodes /\
     nnodes < 2 EXP 32 /\
     nargv < 2 EXP 32 /\
     4 * val capwork <= 2 EXP 64 /\
     16 * (val mask + 1) <= 2 EXP 64 /\
     (~(word_add pairgen (word 1) = word 0) /\ 2 <= val capwork
      ==> same_halts kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                     capbind capenv deref_d fuel_en capwork mask (word_add pairgen (word 1))
                     nsteps [(x, y)] pkey_fn pgen_fn fuel) /\
     same_nonoverlap pc vm nodes argv bind_p env_p work pairs
                     nnodes nargv capbind capenv capwork mask stackpointer
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_core_mc /\
               read RIP s = word (pc + 0x43a) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = vm /\
               read ESI s = x /\
               read EDX s = y /\
               read (memory :> bytes64 (word_add vm (word 48))) s = work /\
               read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
               read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
               read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
               read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
               read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
               read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
               vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                          kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
               pairs_mem pairs mask pkey_fn pgen_fn s)
          (\s. let res = same_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                   capbind capenv deref_d fuel_en capwork mask pairgen
                                   nsteps x y pkey_fn pgen_fn fuel in
               read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read RAX s = FST res /\
               read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND res) /\
               read (memory :> bytes64 (word_add vm (word 144))) s = SND (SND (SND (SND res))) /\
               pairs_mem pairs mask (FST (SND (SND res))) (FST (SND (SND (SND res)))) s)
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,,
           MAYCHANGE [memory :> bytes (word_sub stackpointer (word 64), 64);
                      memory :> bytes (word_add vm (word 144), 8);
                      memory :> bytes (word_add vm (word 172), 4);
                      memory :> bytes (work, 4 * val capwork);
                      memory :> bytes (pairs, 16 * (val mask + 1))] ,,
           MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; same_spec] THEN
  STRIP_TAC THEN
  ABBREV_TAC `pgen:int32 = word_add pairgen (word 1)` THEN
  let epilogue_tac =
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
    ABBREV_TAC `pc_s = pc + 0x43a` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_s + 0x1a8)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_s" THEN REWRITE_TAC[ARITH_RULE `(pc + 1082) + 424 = pc + 1506`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_SAME_EXEC (1--8) THEN
    RULE_ASSUM_TAC (REWRITE_RULE[LET_DEF; LET_END_DEF; PAIR]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; PAIR] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN
         ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; PAIR] THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; PAIR] THEN NO_TAC) in
  GHOST_INTRO_TAC `rbx0:int64` `read RBX` THEN
  GHOST_INTRO_TAC `rbp0:int64` `read RBP` THEN
  GHOST_INTRO_TAC `r12_0:int64` `read R12` THEN
  GHOST_INTRO_TAC `r13_0:int64` `read R13` THEN
  GHOST_INTRO_TAC `r14_0:int64` `read R14` THEN
  GHOST_INTRO_TAC `r15_0:int64` `read R15` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBX` THEN
  ENSURES_EXISTING_PRESERVED_TAC `RBP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R12` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R13` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R14` THEN
  ENSURES_EXISTING_PRESERVED_TAC `R15` THEN
  ENSURES_SEQUENCE_TAC `pc + 0x5e2`
   `\s. read RSP s = word_sub stackpointer (word 56) /\
        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        read RAX s = FST (if pgen = word 0 then (word 0xfffffffffffffffb:int64, pairgen, pkey_fn, pgen_fn, fuel)
                          else if val capwork < 2 then (word 0xfffffffffffffffd:int64, pgen, pkey_fn, pgen_fn, fuel)
                          else let res = same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                           capbind capenv deref_d fuel_en capwork mask pgen
                                           nsteps [(x, y)] pkey_fn pgen_fn fuel in
                               (FST res, pgen, FST (SND res), FST (SND (SND res)), SND (SND (SND res)))) /\
        read (memory :> bytes32 (word_add vm (word 172))) s =
          FST (SND (if pgen = word 0 then (word 0xfffffffffffffffb:int64, pairgen, pkey_fn, pgen_fn, fuel)
                    else if val capwork < 2 then (word 0xfffffffffffffffd:int64, pgen, pkey_fn, pgen_fn, fuel)
                    else let res = same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                     capbind capenv deref_d fuel_en capwork mask pgen
                                     nsteps [(x, y)] pkey_fn pgen_fn fuel in
                         (FST res, pgen, FST (SND res), FST (SND (SND res)), SND (SND (SND res))))) /\
        read (memory :> bytes64 (word_add vm (word 144))) s =
          SND (SND (SND (SND (if pgen = word 0 then (word 0xfffffffffffffffb:int64, pairgen, pkey_fn, pgen_fn, fuel)
                              else if val capwork < 2 then (word 0xfffffffffffffffd:int64, pgen, pkey_fn, pgen_fn, fuel)
                              else let res = same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                               capbind capenv deref_d fuel_en capwork mask pgen
                                               nsteps [(x, y)] pkey_fn pgen_fn fuel in
                                   (FST res, pgen, FST (SND res), FST (SND (SND res)), SND (SND (SND res))))))) /\
        pairs_mem pairs mask
          (FST (SND (SND (if pgen = word 0 then (word 0xfffffffffffffffb:int64, pairgen, pkey_fn, pgen_fn, fuel)
                          else if val capwork < 2 then (word 0xfffffffffffffffd:int64, pgen, pkey_fn, pgen_fn, fuel)
                          else let res = same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                           capbind capenv deref_d fuel_en capwork mask pgen
                                           nsteps [(x, y)] pkey_fn pgen_fn fuel in
                               (FST res, pgen, FST (SND res), FST (SND (SND res)), SND (SND (SND res)))))))
          (FST (SND (SND (SND (if pgen = word 0 then (word 0xfffffffffffffffb:int64, pairgen, pkey_fn, pgen_fn, fuel)
                               else if val capwork < 2 then (word 0xfffffffffffffffd:int64, pgen, pkey_fn, pgen_fn, fuel)
                               else let res = same_loop_spec kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn
                                                capbind capenv deref_d fuel_en capwork mask pgen
                                                nsteps [(x, y)] pkey_fn pgen_fn fuel in
                                    (FST res, pgen, FST (SND res), FST (SND (SND res)), SND (SND (SND res)))))))) s` THEN
  CONJ_TAC THENL [
    ASM_CASES_TAC `pgen:int32 = word 0` THENL [
      (* pairgen wrapped to 0 -> return -5 *)
      ASM_REWRITE_TAC[FST; SND] THEN
      GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
      GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
      ENSURES_INIT_TAC "s0" THEN
      EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
      EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
      UNPACK_SAME_NONOVERLAP_TAC THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_s = pc + 0x43a` THEN
      SUBGOAL_THEN `nonoverlapping (word pc:int64, 4793) (word_sub stackpointer (word 64), 64) /\
                    nonoverlapping (vm:int64, 232) (word_sub stackpointer (word 64), 64) /\
                    nonoverlapping (pairs:int64, 16 * (val (mask:int64) + 1)) (word_sub stackpointer (word 64), 64)`
        STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `64`; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_SAME_EXEC (1--7) THEN
      X86_STEPS_TAC TCALC_X86_SAME_EXEC (8--12) THEN
      RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_WORD_0] THEN
      X86_STEPS_TAC TCALC_X86_SAME_EXEC [13] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN
      REPEAT CONJ_TAC THEN
      TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
      TRY (EXPAND_TAC "pc_s" THEN WORD_PC_TAC THEN NO_TAC) THEN
      TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
           X_GEN_TAC `slot:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
           SUBGOAL_THEN `nonoverlapping (word_add (pairs:int64) (word (16 * val (slot:int64))), 16) (word_sub stackpointer (word 64), 64)` ASSUME_TAC THENL
           [SUBGOAL_THEN `16 * val (slot:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
            [UNDISCH_TAC `val (slot:int64) <= val (mask:int64)` THEN ARITH_TAC; STACK_NONOVERLAPPING_TAC `64`]; ALL_TAC] THEN
           CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
      TRY (STACK_MAYCHANGE_TAC `64` THEN NO_TAC);
      (* pgen <> 0: check capwork < 2 *)
      ASM_CASES_TAC `val (capwork:int64) < 2` THENL [
        (* capwork < 2 -> write pgen, return -3 *)
        ASM_REWRITE_TAC[FST; SND] THEN
        GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
        GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
        ENSURES_INIT_TAC "s0" THEN
        EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
        EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
        UNPACK_SAME_NONOVERLAP_TAC THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_s = pc + 0x43a` THEN
        SUBGOAL_THEN `nonoverlapping (word pc:int64, 4793) (word_sub stackpointer (word 64), 64) /\
                      nonoverlapping (vm:int64, 232) (word_sub stackpointer (word 64), 64) /\
                      nonoverlapping (vm:int64, 172) (word_add vm (word 172), 4) /\
                      nonoverlapping (pairs:int64, 16 * (val (mask:int64) + 1)) (word_sub stackpointer (word 64), 64)`
          STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `64`; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_SAME_EXEC (1--7) THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC (8--12) THEN
        RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_EQ_0] THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC (13--15) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `2 MOD 2 EXP 64 = 2`; NOT_LE] THEN
        X86_STEPS_TAC TCALC_X86_SAME_EXEC (16--17) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN
        RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_s" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
             X_GEN_TAC `slot:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
             SUBGOAL_THEN `nonoverlapping (word_add (pairs:int64) (word (16 * val (slot:int64))), 16) (word_sub stackpointer (word 64), 64) /\
                           nonoverlapping (word_add pairs (word (16 * val (slot:int64))), 16) (word_add vm (word 172), 4)` STRIP_ASSUME_TAC THENL
             [SUBGOAL_THEN `16 * val (slot:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
              [UNDISCH_TAC `val (slot:int64) <= val (mask:int64)` THEN ARITH_TAC;
               CONJ_TAC THENL [STACK_NONOVERLAPPING_TAC `64`; NONOVERLAPPING_TAC]]; ALL_TAC] THEN
             CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
        TRY (STACK_MAYCHANGE_TAC `64` THEN NO_TAC);
        (* Normal path: prologue -> TCALC_X86_SAME_LOOP *)
        ASM_REWRITE_TAC[FST; SND] THEN
        SUBGOAL_THEN `2 <= val (capwork:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x480`
         `\s. read RSP s = word_sub stackpointer (word 56) /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read RBX s = vm /\
              read R14 s = word (2 * LENGTH [(x, y)]) /\
              read R15 s = nodes /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 144))) s = fuel /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
              read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
              vm_dag_mem vm nodes argv bind_p env_p nnodes nargv capbind capenv
                         kind_fn flags_fn nargs_fn args_fn val_fn bind_fn env_fn argv_fn s /\
              pair_stack_mem work [(x, y)] s /\
              pairs_mem pairs mask pkey_fn pgen_fn s` THEN
        CONJ_TAC THENL [
          GHOST_INTRO_TAC `rsi_v:int64` `read RSI` THEN
          GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
          ENSURES_INIT_TAC "s0" THEN
          EXTRACT_REG32_TAC `read ESI s0` ESI `read RSI s0` THEN
          EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_CORE_SAME) THEN
          UNPACK_SAME_NONOVERLAP_TAC THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[vm_dag_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `vm_dag_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_s = pc + 0x43a` THEN
          SUBGOAL_THEN `8 <= 4 * val (capwork:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `nonoverlapping (work:int64, 4) (word_add work (word 4), 4) /\
                        nonoverlapping (word pc:int64, 4793) (word_sub stackpointer (word 64), 64) /\
                        nonoverlapping (vm:int64, 232) (word_sub stackpointer (word 64), 64) /\
                        nonoverlapping (vm:int64, 172) (word_add vm (word 172), 4) /\
                        nonoverlapping (nodes:int64, 40 * nnodes) (word_sub stackpointer (word 64), 64) /\
                        nonoverlapping (argv:int64, 4 * nargv) (word_sub stackpointer (word 64), 64) /\
                        nonoverlapping (bind_p:int64, 4 * val (capbind:int32)) (word_sub stackpointer (word 64), 64) /\
                        nonoverlapping (env_p:int64, 4 * val (capenv:int32)) (word_sub stackpointer (word 64), 64) /\
                        nonoverlapping (pairs:int64, 16 * (val (mask:int64) + 1)) (word_sub stackpointer (word 64), 64) /\
                        nonoverlapping (word pc:int64, 4793) (work, 8) /\
                        nonoverlapping (word_sub stackpointer (word 64), 72) (work, 8) /\
                        nonoverlapping (vm:int64, 232) (work, 8) /\
                        nonoverlapping (nodes:int64, 40 * nnodes) (work, 8) /\
                        nonoverlapping (argv:int64, 4 * nargv) (work, 8) /\
                        nonoverlapping (bind_p:int64, 4 * val (capbind:int32)) (work, 8) /\
                        nonoverlapping (env_p:int64, 4 * val (capenv:int32)) (work, 8) /\
                        nonoverlapping (pairs:int64, 16 * (val (mask:int64) + 1)) (work, 8)`
            STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `64`; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_SAME_EXEC (1--7) THEN
          X86_STEPS_TAC TCALC_X86_SAME_EXEC (8--12) THEN
          RESOLVE_RIP_TAC[WORD_ZX_32_64_32; VAL_EQ_0] THEN
          X86_STEPS_TAC TCALC_X86_SAME_EXEC (13--15) THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `2 MOD 2 EXP 64 = 2`; NOT_LE] THEN
          X86_STEPS_TAC TCALC_X86_SAME_EXEC (16--19) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32; LENGTH; ARITH_RULE `2 * SUC 0 = 2`] THEN
          RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `64`)) THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_s" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[vm_dag_mem; LET_DEF; LET_END_DEF; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (REWRITE_TAC[pair_stack_mem; LENGTH; REVERSE; APPEND; ARITH_RULE `j < SUC 0 <=> j = 0`] THEN
               X_GEN_TAC `j:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
               REWRITE_TAC[EL; HD; FST; SND; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
               ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (MATCH_MP_TAC PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
               X_GEN_TAC `slot:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
               SUBGOAL_THEN `nonoverlapping (word_add (pairs:int64) (word (16 * val (slot:int64))), 16) (word_sub stackpointer (word 64), 64) /\
                             nonoverlapping (word_add pairs (word (16 * val (slot:int64))), 16) (word_add vm (word 172), 4) /\
                             nonoverlapping (word_add pairs (word (16 * val (slot:int64))), 16) (work, 8)` STRIP_ASSUME_TAC THENL
               [SUBGOAL_THEN `16 * val (slot:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                [UNDISCH_TAC `val (slot:int64) <= val (mask:int64)` THEN ARITH_TAC; REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `64`]; ALL_TAC] THEN
               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
          TRY (STACK_MAYCHANGE_TAC `64` THEN NO_TAC);
          (* Apply TCALC_X86_SAME_LOOP *)
          MP_TAC (SPECL [`nsteps:num`; `pc:num`; `vm:int64`; `nodes:int64`; `argv:int64`;
                         `bind_p:int64`; `env_p:int64`; `work:int64`; `pairs:int64`;
                         `nnodes:num`; `nargv:num`; `capbind:int32`; `capenv:int32`;
                         `capwork:int64`; `mask:int64`; `kind_fn:int32->byte`;
                         `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                         `args_fn:int32->int32`; `val_fn:int32->int64`;
                         `bind_fn:int64->int32`; `env_fn:int64->int32`;
                         `argv_fn:int32->int32`; `deref_d:int32->num`;
                         `fuel_en:int32`; `pgen:int32`; `[(x:int32, y:int32)]`;
                         `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                         `fuel:int64`; `stackpointer:int64`]
                        TCALC_X86_SAME_LOOP) THEN
          REWRITE_TAC[SOME_FLAGS; LET_DEF; LET_END_DEF; ALL; FST; SND; LENGTH;
                      ARITH_RULE `2 * SUC 0 = 2`] THEN
          BETA_TAC THEN
          ANTS_TAC THENL [
            ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
            TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
            FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
            DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
            UNPACK_SAME_NONOVERLAP_TAC THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
              REWRITE_TAC (stack_frame_rews `64`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              ASM_REWRITE_TAC[] THEN
              SUBGOAL_THEN `nonoverlapping (word_sub (stackpointer:int64) (word 48), 56) (word_sub stackpointer (word 64), 8) /\
                            nonoverlapping (word_sub stackpointer (word 48), 56) (word_add (vm:int64) (word 144), 8) /\
                            nonoverlapping (word_sub stackpointer (word 48), 56) ((work:int64), 4 * val (capwork:int64)) /\
                            nonoverlapping (word_sub stackpointer (word 48), 56) ((pairs:int64), 16 * (val (mask:int64) + 1)) /\
                            nonoverlapping (word_add vm (word 172), 4) (word_sub stackpointer (word 64), 8) /\
                            nonoverlapping (word_add vm (word 172), 4) (word_add vm (word 144), 8) /\
                            nonoverlapping (word_add vm (word 172), 4) (work, 4 * val (capwork:int64)) /\
                            nonoverlapping (word_add vm (word 172), 4) (pairs, 16 * (val (mask:int64) + 1))`
                STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN STACK_NONOVERLAPPING_TAC `64`; ALL_TAC] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_CORE_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC)
            ]
          ]
        ]
      ]
    ];
    epilogue_tac
  ]);;

Printf.printf "[PROVED] TCALC_X86_SAME_CORRECT (off=0x43a, 439B, real DAG + CALL deref x2 + CALL .Lpairs_add) + core ELF link\n";;
