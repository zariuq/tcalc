(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_find_residual            *)
(* Target: build/tcalc_x86_ext.o, section .text slice [0x0087 .. 0x030f)     *)
(* Verifies 1-or-2-watch Chaff/SICStus dif/2 residual finder over real       *)
(* 40-byte tr_node DAGs, pair-memo (.Lext_pairs_add), and compositional      *)
(* indirect calls to fn_deref via .Lext_trampoline.                          *)
(* ========================================================================= *)

let tcalc_x86_find_residual_mc =
  assert_elf_slice "tcalc_x86_find_residual_mc" tcalc_x86_core_object 0x0087
[
  0x53;                                    (*  87 (+0x000): push   %rbx *)
  0x55;                                    (*  88 (+0x001): push   %rbp *)
  0x41; 0x54;                              (*  89 (+0x002): push   %r12 *)
  0x41; 0x55;                              (*  8b (+0x004): push   %r13 *)
  0x41; 0x56;                              (*  8d (+0x006): push   %r14 *)
  0x41; 0x57;                              (*  8f (+0x008): push   %r15 *)
  0x48; 0x83; 0xec; 0x28;                  (*  91 (+0x00a): sub    $0x28,%rsp *)
  0x48; 0x89; 0xfb;                        (*  95 (+0x00e): mov    %rdi,%rbx *)
  0x48; 0x89; 0xf5;                        (*  98 (+0x011): mov    %rsi,%rbp *)
  0x4c; 0x89; 0x04; 0x24;                  (*  9b (+0x014): mov    %r8,(%rsp) *)
  0x4c; 0x89; 0x4c; 0x24; 0x08;            (*  9f (+0x018): mov    %r9,0x8(%rsp) *)
  0x41; 0xc7; 0x00; 0xff; 0xff; 0xff; 0xff; (*  a4 (+0x01d): movl   $0xffffffff,(%r8) *)
  0x41; 0xc7; 0x01; 0xff; 0xff; 0xff; 0xff; (*  ab (+0x024): movl   $0xffffffff,(%r9) *)
  0xc7; 0x44; 0x24; 0x10; 0x00; 0x00; 0x00;
  0x00;                                    (*  b2 (+0x02b): movl   $0x0,0x10(%rsp) *)
  0x8b; 0x83; 0xac; 0x00; 0x00; 0x00;      (*  ba (+0x033): mov    0xac(%rbx),%eax *)
  0xff; 0xc0;                              (*  c0 (+0x039): inc    %eax *)
  0x0f; 0x84; 0x28; 0x02; 0x00; 0x00;      (*  c2 (+0x03b): je     2f0 (+0x269) *)
  0x89; 0x83; 0xac; 0x00; 0x00; 0x00;      (*  c8 (+0x041): mov    %eax,0xac(%rbx) *)
  0x48; 0x83; 0xbb; 0x80; 0x00; 0x00; 0x00;
  0x02;                                    (*  ce (+0x047): cmpq   $0x2,0x80(%rbx) *)
  0x0f; 0x82; 0x0b; 0x02; 0x00; 0x00;      (*  d6 (+0x04f): jb     2e7 (+0x260) *)
  0x48; 0x8b; 0x43; 0x30;                  (*  dc (+0x055): mov    0x30(%rbx),%rax *)
  0x89; 0x10;                              (*  e0 (+0x059): mov    %edx,(%rax) *)
  0x89; 0x48; 0x04;                        (*  e2 (+0x05b): mov    %ecx,0x4(%rax) *)
  0x49; 0xc7; 0xc6; 0x02; 0x00; 0x00; 0x00; (*  e5 (+0x05e): mov    $0x2,%r14 *)
  0x4c; 0x8b; 0x3b;                        (*  ec (+0x065): mov    (%rbx),%r15 *)
  0x4d; 0x85; 0xf6;                        (*  ef (+0x068): test   %r14,%r14 *)
  0x0f; 0x84; 0xcd; 0x01; 0x00; 0x00;      (*  f2 (+0x06b): je     2c5 (+0x23e) *)
  0x49; 0x83; 0xee; 0x02;                  (*  f8 (+0x071): sub    $0x2,%r14 *)
  0x48; 0x8b; 0x43; 0x30;                  (*  fc (+0x075): mov    0x30(%rbx),%rax *)
  0x46; 0x8b; 0x24; 0xb0;                  (* 100 (+0x079): mov    (%rax,%r14,4),%r12d *)
  0x46; 0x8b; 0x6c; 0xb0; 0x04;            (* 104 (+0x07d): mov    0x4(%rax,%r14,4),%r13d *)
  0x48; 0x89; 0xdf;                        (* 109 (+0x082): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                        (* 10c (+0x085): mov    %r12d,%esi *)
  0x4c; 0x8b; 0x5d; 0x00;                  (* 10f (+0x088): mov    0x0(%rbp),%r11 *)
  0xe8; 0xe8; 0xfe; 0xff; 0xff;            (* 113 (+0x08c): call   0 (.Lext_trampoline) *)
  0x41; 0x89; 0xc4;                        (* 118 (+0x091): mov    %eax,%r12d *)
  0x48; 0x89; 0xdf;                        (* 11b (+0x094): mov    %rbx,%rdi *)
  0x44; 0x89; 0xee;                        (* 11e (+0x097): mov    %r13d,%esi *)
  0x4c; 0x8b; 0x5d; 0x00;                  (* 121 (+0x09a): mov    0x0(%rbp),%r11 *)
  0xe8; 0xd6; 0xfe; 0xff; 0xff;            (* 125 (+0x09e): call   0 (.Lext_trampoline) *)
  0x41; 0x89; 0xc5;                        (* 12a (+0x0a3): mov    %eax,%r13d *)
  0x45; 0x39; 0xec;                        (* 12d (+0x0a6): cmp    %r13d,%r12d *)
  0x74; 0xbd;                              (* 130 (+0x0a9): je     ef (+0x068) *)
  0x44; 0x89; 0xe0;                        (* 132 (+0x0ab): mov    %r12d,%eax *)
  0x48; 0x8d; 0x0c; 0x80;                  (* 135 (+0x0ae): lea    (%rax,%rax,4),%rcx *)
  0x48; 0xc1; 0xe1; 0x03;                  (* 139 (+0x0b2): shl    $0x3,%rcx *)
  0x4c; 0x01; 0xf9;                        (* 13d (+0x0b6): add    %r15,%rcx *)
  0x48; 0x89; 0x4c; 0x24; 0x18;            (* 140 (+0x0b9): mov    %rcx,0x18(%rsp) *)
  0x44; 0x89; 0xe8;                        (* 145 (+0x0be): mov    %r13d,%eax *)
  0x48; 0x8d; 0x14; 0x80;                  (* 148 (+0x0c1): lea    (%rax,%rax,4),%rdx *)
  0x48; 0xc1; 0xe2; 0x03;                  (* 14c (+0x0c5): shl    $0x3,%rdx *)
  0x4c; 0x01; 0xfa;                        (* 150 (+0x0c9): add    %r15,%rdx *)
  0x48; 0x89; 0x54; 0x24; 0x20;            (* 153 (+0x0cc): mov    %rdx,0x20(%rsp) *)
  0x0f; 0xb6; 0x41; 0x01;                  (* 158 (+0x0d1): movzbl 0x1(%rcx),%eax *)
  0x0a; 0x42; 0x01;                        (* 15c (+0x0d5): or     0x1(%rdx),%al *)
  0xa8; 0x10;                              (* 15f (+0x0d8): test   $0x10,%al *)
  0x0f; 0x85; 0x1b; 0x01; 0x00; 0x00;      (* 161 (+0x0da): jne    282 (+0x1fb) *)
  0xa8; 0x03;                              (* 167 (+0x0e0): test   $0x3,%al *)
  0x0f; 0x84; 0x71; 0x01; 0x00; 0x00;      (* 169 (+0x0e2): je     2e0 (+0x259) *)
  0x44; 0x0f; 0xb6; 0x01;                  (* 16f (+0x0e8): movzbl (%rcx),%r8d *)
  0x44; 0x0f; 0xb6; 0x0a;                  (* 173 (+0x0ec): movzbl (%rdx),%r9d *)
  0x41; 0xba; 0xff; 0xff; 0xff; 0xff;      (* 177 (+0x0f0): mov    $0xffffffff,%r10d *)
  0x41; 0x83; 0xf8; 0x03;                  (* 17d (+0x0f6): cmp    $0x3,%r8d *)
  0x74; 0x13;                              (* 181 (+0x0fa): je     196 (+0x10f) *)
  0x41; 0x83; 0xf8; 0x04;                  (* 183 (+0x0fc): cmp    $0x4,%r8d *)
  0x75; 0x11;                              (* 187 (+0x100): jne    19a (+0x113) *)
  0x44; 0x8b; 0x51; 0x18;                  (* 189 (+0x102): mov    0x18(%rcx),%r10d *)
  0x41; 0x81; 0xca; 0x00; 0x00; 0x00; 0x80; (* 18d (+0x106): or     $0x80000000,%r10d *)
  0xeb; 0x04;                              (* 194 (+0x10d): jmp    19a (+0x113) *)
  0x44; 0x8b; 0x51; 0x18;                  (* 196 (+0x10f): mov    0x18(%rcx),%r10d *)
  0x41; 0xbb; 0xff; 0xff; 0xff; 0xff;      (* 19a (+0x113): mov    $0xffffffff,%r11d *)
  0x41; 0x83; 0xf9; 0x03;                  (* 1a0 (+0x119): cmp    $0x3,%r9d *)
  0x74; 0x13;                              (* 1a4 (+0x11d): je     1b9 (+0x132) *)
  0x41; 0x83; 0xf9; 0x04;                  (* 1a6 (+0x11f): cmp    $0x4,%r9d *)
  0x75; 0x11;                              (* 1aa (+0x123): jne    1bd (+0x136) *)
  0x44; 0x8b; 0x5a; 0x18;                  (* 1ac (+0x125): mov    0x18(%rdx),%r11d *)
  0x41; 0x81; 0xcb; 0x00; 0x00; 0x00; 0x80; (* 1b0 (+0x129): or     $0x80000000,%r11d *)
  0xeb; 0x04;                              (* 1b7 (+0x130): jmp    1bd (+0x136) *)
  0x44; 0x8b; 0x5a; 0x18;                  (* 1b9 (+0x132): mov    0x18(%rdx),%r11d *)
  0x41; 0x83; 0xfa; 0xff;                  (* 1bd (+0x136): cmp    $0xffffffff,%r10d *)
  0x0f; 0x85; 0xc8; 0x00; 0x00; 0x00;      (* 1c1 (+0x13a): jne    28f (+0x208) *)
  0x41; 0x83; 0xfb; 0xff;                  (* 1c7 (+0x140): cmp    $0xffffffff,%r11d *)
  0x0f; 0x85; 0xbe; 0x00; 0x00; 0x00;      (* 1cb (+0x144): jne    28f (+0x208) *)
  0x45; 0x39; 0xc8;                        (* 1d1 (+0x14a): cmp    %r9d,%r8d *)
  0x0f; 0x85; 0x06; 0x01; 0x00; 0x00;      (* 1d4 (+0x14d): jne    2e0 (+0x259) *)
  0x41; 0x83; 0xf8; 0x00;                  (* 1da (+0x153): cmp    $0x0,%r8d *)
  0x74; 0x0a;                              (* 1de (+0x157): je     1ea (+0x163) *)
  0x41; 0x83; 0xf8; 0x08;                  (* 1e0 (+0x159): cmp    $0x8,%r8d *)
  0x0f; 0x85; 0xf6; 0x00; 0x00; 0x00;      (* 1e4 (+0x15d): jne    2e0 (+0x259) *)
  0x48; 0x8b; 0x41; 0x18;                  (* 1ea (+0x163): mov    0x18(%rcx),%rax *)
  0x48; 0x3b; 0x42; 0x18;                  (* 1ee (+0x167): cmp    0x18(%rdx),%rax *)
  0x0f; 0x85; 0xe8; 0x00; 0x00; 0x00;      (* 1f2 (+0x16b): jne    2e0 (+0x259) *)
  0x8b; 0x41; 0x04;                        (* 1f8 (+0x171): mov    0x4(%rcx),%eax *)
  0x3b; 0x42; 0x04;                        (* 1fb (+0x174): cmp    0x4(%rdx),%eax *)
  0x0f; 0x85; 0xdc; 0x00; 0x00; 0x00;      (* 1fe (+0x177): jne    2e0 (+0x259) *)
  0x48; 0x89; 0xdf;                        (* 204 (+0x17d): mov    %rbx,%rdi *)
  0x44; 0x89; 0xe6;                        (* 207 (+0x180): mov    %r12d,%esi *)
  0x44; 0x89; 0xea;                        (* 20a (+0x183): mov    %r13d,%edx *)
  0xe8; 0xf1; 0xfd; 0xff; 0xff;            (* 20d (+0x186): call   3 (.Lext_pairs_add) *)
  0x48; 0x85; 0xc0;                        (* 212 (+0x18b): test   %rax,%rax *)
  0x0f; 0x88; 0xe5; 0x00; 0x00; 0x00;      (* 215 (+0x18e): js     300 (+0x279) *)
  0x0f; 0x84; 0xce; 0xfe; 0xff; 0xff;      (* 21b (+0x194): je     ef (+0x068) *)
  0x48; 0x8b; 0x4c; 0x24; 0x18;            (* 221 (+0x19a): mov    0x18(%rsp),%rcx *)
  0x48; 0x8b; 0x54; 0x24; 0x20;            (* 226 (+0x19f): mov    0x20(%rsp),%rdx *)
  0x44; 0x8b; 0x41; 0x04;                  (* 22b (+0x1a4): mov    0x4(%rcx),%r8d *)
  0x45; 0x85; 0xc0;                        (* 22f (+0x1a8): test   %r8d,%r8d *)
  0x0f; 0x84; 0xb7; 0xfe; 0xff; 0xff;      (* 232 (+0x1ab): je     ef (+0x068) *)
  0x4b; 0x8d; 0x04; 0x46;                  (* 238 (+0x1b1): lea    (%r14,%r8,2),%rax *)
  0x48; 0x3b; 0x83; 0x80; 0x00; 0x00; 0x00; (* 23c (+0x1b5): cmp    0x80(%rbx),%rax *)
  0x0f; 0x87; 0x9e; 0x00; 0x00; 0x00;      (* 243 (+0x1bc): ja     2e7 (+0x260) *)
  0x44; 0x8b; 0x49; 0x08;                  (* 249 (+0x1c2): mov    0x8(%rcx),%r9d *)
  0x44; 0x8b; 0x52; 0x08;                  (* 24d (+0x1c6): mov    0x8(%rdx),%r10d *)
  0x48; 0x8b; 0x4b; 0x08;                  (* 251 (+0x1ca): mov    0x8(%rbx),%rcx *)
  0x4c; 0x8b; 0x5b; 0x30;                  (* 255 (+0x1ce): mov    0x30(%rbx),%r11 *)
  0x31; 0xf6;                              (* 259 (+0x1d2): xor    %esi,%esi *)
  0x41; 0x8d; 0x04; 0x31;                  (* 25b (+0x1d4): lea    (%r9,%rsi,1),%eax *)
  0x8b; 0x04; 0x81;                        (* 25f (+0x1d8): mov    (%rcx,%rax,4),%eax *)
  0x43; 0x89; 0x04; 0xb3;                  (* 262 (+0x1db): mov    %eax,(%r11,%r14,4) *)
  0x41; 0x8d; 0x04; 0x32;                  (* 266 (+0x1df): lea    (%r10,%rsi,1),%eax *)
  0x8b; 0x04; 0x81;                        (* 26a (+0x1e3): mov    (%rcx,%rax,4),%eax *)
  0x43; 0x89; 0x44; 0xb3; 0x04;            (* 26d (+0x1e6): mov    %eax,0x4(%r11,%r14,4) *)
  0x49; 0x83; 0xc6; 0x02;                  (* 272 (+0x1eb): add    $0x2,%r14 *)
  0xff; 0xc6;                              (* 276 (+0x1ef): inc    %esi *)
  0x44; 0x39; 0xc6;                        (* 278 (+0x1f1): cmp    %r8d,%esi *)
  0x72; 0xde;                              (* 27b (+0x1f4): jb     25b (+0x1d4) *)
  0xe9; 0x6d; 0xfe; 0xff; 0xff;            (* 27d (+0x1f6): jmp    ef (+0x068) *)
  0xc7; 0x44; 0x24; 0x10; 0x01; 0x00; 0x00;
  0x00;                                    (* 282 (+0x1fb): movl   $0x1,0x10(%rsp) *)
  0xe9; 0x60; 0xfe; 0xff; 0xff;            (* 28a (+0x203): jmp    ef (+0x068) *)
  0x48; 0x8b; 0x04; 0x24;                  (* 28f (+0x208): mov    (%rsp),%rax *)
  0x83; 0x38; 0xff;                        (* 293 (+0x20c): cmpl   $0xffffffff,(%rax) *)
  0x0f; 0x85; 0x53; 0xfe; 0xff; 0xff;      (* 296 (+0x20f): jne    ef (+0x068) *)
  0x41; 0x83; 0xfa; 0xff;                  (* 29c (+0x215): cmp    $0xffffffff,%r10d *)
  0x74; 0x10;                              (* 2a0 (+0x219): je     2b2 (+0x22b) *)
  0x44; 0x89; 0x10;                        (* 2a2 (+0x21b): mov    %r10d,(%rax) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;            (* 2a5 (+0x21e): mov    0x8(%rsp),%rdx *)
  0x44; 0x89; 0x1a;                        (* 2aa (+0x223): mov    %r11d,(%rdx) *)
  0xe9; 0x3d; 0xfe; 0xff; 0xff;            (* 2ad (+0x226): jmp    ef (+0x068) *)
  0x44; 0x89; 0x18;                        (* 2b2 (+0x22b): mov    %r11d,(%rax) *)
  0x48; 0x8b; 0x54; 0x24; 0x08;            (* 2b5 (+0x22e): mov    0x8(%rsp),%rdx *)
  0xc7; 0x02; 0xff; 0xff; 0xff; 0xff;      (* 2ba (+0x233): movl   $0xffffffff,(%rdx) *)
  0xe9; 0x2a; 0xfe; 0xff; 0xff;            (* 2c0 (+0x239): jmp    ef (+0x068) *)
  0x83; 0x7c; 0x24; 0x10; 0x00;            (* 2c5 (+0x23e): cmpl   $0x0,0x10(%rsp) *)
  0x75; 0x2d;                              (* 2ca (+0x243): jne    2f9 (+0x272) *)
  0x48; 0x8b; 0x04; 0x24;                  (* 2cc (+0x245): mov    (%rsp),%rax *)
  0x83; 0x38; 0xff;                        (* 2d0 (+0x249): cmpl   $0xffffffff,(%rax) *)
  0x75; 0x04;                              (* 2d3 (+0x24c): jne    2d9 (+0x252) *)
  0x31; 0xc0;                              (* 2d5 (+0x24e): xor    %eax,%eax *)
  0xeb; 0x27;                              (* 2d7 (+0x250): jmp    300 (+0x279) *)
  0xb8; 0x02; 0x00; 0x00; 0x00;            (* 2d9 (+0x252): mov    $0x2,%eax *)
  0xeb; 0x20;                              (* 2de (+0x257): jmp    300 (+0x279) *)
  0xb8; 0x01; 0x00; 0x00; 0x00;            (* 2e0 (+0x259): mov    $0x1,%eax *)
  0xeb; 0x19;                              (* 2e5 (+0x25e): jmp    300 (+0x279) *)
  0x48; 0xc7; 0xc0; 0xfd; 0xff; 0xff; 0xff; (* 2e7 (+0x260): mov    $-3,%rax *)
  0xeb; 0x10;                              (* 2ee (+0x267): jmp    300 (+0x279) *)
  0x48; 0xc7; 0xc0; 0xfb; 0xff; 0xff; 0xff; (* 2f0 (+0x269): mov    $-5,%rax *)
  0xeb; 0x07;                              (* 2f7 (+0x270): jmp    300 (+0x279) *)
  0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; (* 2f9 (+0x272): mov    $-7,%rax *)
  0x48; 0x83; 0xc4; 0x28;                  (* 300 (+0x279): add    $0x28,%rsp *)
  0x41; 0x5f;                              (* 304 (+0x27d): pop    %r15 *)
  0x41; 0x5e;                              (* 306 (+0x27f): pop    %r14 *)
  0x41; 0x5d;                              (* 308 (+0x281): pop    %r13 *)
  0x41; 0x5c;                              (* 30a (+0x283): pop    %r12 *)
  0x5d;                                    (* 30c (+0x285): pop    %rbp *)
  0x5b;                                    (* 30d (+0x286): pop    %rbx *)
  0xc3                                     (* 30e (+0x287): ret *)
];;

let TCALC_X86_FIND_RESIDUAL_EXEC = X86_MK_EXEC_RULE tcalc_x86_find_residual_mc;;
let BYTES_LOADED_EXT_FIND_RESIDUAL =
  prove_ext_slice_loaded 0x0087 tcalc_x86_find_residual_mc;;

let ext_dag_ro_mem = new_definition
 `ext_dag_ro_mem (vm:int64) (nodes:int64) (argv:int64) (nnodes:num) (nargv:num)
                 (kind_fn:int32->byte) (flags_fn:int32->byte)
                 (nargs_fn:int32->int32) (args_fn:int32->int32)
                 (val_fn:int32->int64) (argv_fn:int32->int32) (s:x86state) <=>
    read (memory :> bytes64 vm) s = nodes /\
    read (memory :> bytes64 (word_add vm (word 8))) s = argv /\
    (!u:int32. val u < nnodes
      ==> let node = word_add nodes (word (40 * val u)) in
          read (memory :> bytes8 node) s = kind_fn u /\
          read (memory :> bytes8 (word_add node (word 1))) s = flags_fn u /\
          read (memory :> bytes32 (word_add node (word 4))) s = nargs_fn u /\
          read (memory :> bytes32 (word_add node (word 8))) s = args_fn u /\
          read (memory :> bytes64 (word_add node (word 24))) s = val_fn u /\
          read (memory :> bytes32 (word_add node (word 24))) s = word_zx (val_fn u)) /\
    (!j:int32. val j < nargv
      ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j)`;;

let ext_var_key = new_definition
 `ext_var_key (k:byte) (v:int64) : int32 =
    if k = word 3 then word_zx v
    else if k = word 4 then word_or (word_zx v) (word 0x80000000)
    else word 0xffffffff`;;

let find_residual_loop_aux = new_recursive_definition num_RECURSION
 `(find_residual_loop_aux 0 (deref_f:int32->int32)
      (kind_fn:int32->byte) (flags_fn:int32->byte) (nargs_fn:int32->int32)
      (args_fn:int32->int32) (val_fn:int32->int64) (argv_fn:int32->int32)
      (capwork:int64) (mask:int64) (pgen:int32)
      (ps:(int32#int32)list) (has_app:bool) (v1:int32) (v2:int32)
      (pkey_fn:int64->int64) (pgen_fn:int64->int32) =
      (word 0xfffffffffffffffe:int64, v1, v2, pkey_fn, pgen_fn)) /\
  (find_residual_loop_aux (SUC nsteps) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask pgen ps has_app v1 v2 pkey_fn pgen_fn =
      match ps with
      | [] ->
          let rc = if has_app then word 0xfffffffffffffff9:int64
                   else if ~(v1 = word 0xffffffff) then word 2
                   else word 0 in
          (rc, v1, v2, pkey_fn, pgen_fn)
      | CONS p rest ->
          let u = deref_f (FST p) in
          let v = deref_f (SND p) in
          if u = v then
            find_residual_loop_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capwork mask pgen rest has_app v1 v2 pkey_fn pgen_fn
          else if ~(word_and (word_or (flags_fn u) (flags_fn v)) (word 16:byte) = word 0) then
            find_residual_loop_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capwork mask pgen rest T v1 v2 pkey_fn pgen_fn
          else if word_and (word_or (flags_fn u) (flags_fn v)) (word 3:byte) = word 0 then
            (word 1:int64, v1, v2, pkey_fn, pgen_fn)
          else
            let kx = ext_var_key (kind_fn u) (val_fn u) in
            let ky = ext_var_key (kind_fn v) (val_fn v) in
            if ~(kx = word 0xffffffff) \/ ~(ky = word 0xffffffff) then
              let v1' = if ~(v1 = word 0xffffffff) then v1
                        else if ~(kx = word 0xffffffff) then kx else ky in
              let v2' = if ~(v1 = word 0xffffffff) then v2
                        else if ~(kx = word 0xffffffff) then ky else word 0xffffffff in
              find_residual_loop_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                capwork mask pgen rest has_app v1' v2' pkey_fn pgen_fn
            else if ~(kind_fn u = kind_fn v) \/
                    (~(kind_fn u = word 0:byte) /\ ~(kind_fn u = word 8:byte)) \/
                    ~(val_fn u = val_fn v) \/ ~(nargs_fn u = nargs_fn v) then
              (word 1:int64, v1, v2, pkey_fn, pgen_fn)
            else
              let pa = ext_pairs_add_spec mask pkey_fn pgen_fn pgen u v in
              let pa_rc = FST pa in
              let pkey' = FST (SND pa) in
              let pgen' = SND (SND pa) in
              if ival pa_rc < &0 then
                (pa_rc, v1, v2, pkey', pgen')
              else if pa_rc = word 0 \/ nargs_fn u = word 0 then
                find_residual_loop_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork mask pgen rest has_app v1 v2 pkey' pgen'
              else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn u) then
                (word 0xfffffffffffffffd:int64, v1, v2, pkey', pgen')
              else
                let ps' = ext_push_pair_children_rec argv_fn (args_fn u) (args_fn v) 0 (val (nargs_fn u)) rest in
                find_residual_loop_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork mask pgen ps' has_app v1 v2 pkey' pgen')`;;

let find_residual_halts_aux = new_recursive_definition num_RECURSION
 `(find_residual_halts_aux 0 (deref_f:int32->int32)
      (kind_fn:int32->byte) (flags_fn:int32->byte) (nargs_fn:int32->int32)
      (args_fn:int32->int32) (val_fn:int32->int64) (argv_fn:int32->int32)
      (capwork:int64) (mask:int64) (pgen:int32)
      (ps:(int32#int32)list) (has_app:bool) (v1:int32) (v2:int32)
      (pkey_fn:int64->int64) (pgen_fn:int64->int32) <=> F) /\
  (find_residual_halts_aux (SUC nsteps) deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
      capwork mask pgen ps has_app v1 v2 pkey_fn pgen_fn <=>
      match ps with
      | [] -> T
      | CONS p rest ->
          let u = deref_f (FST p) in
          let v = deref_f (SND p) in
          if u = v then
            find_residual_halts_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capwork mask pgen rest has_app v1 v2 pkey_fn pgen_fn
          else if ~(word_and (word_or (flags_fn u) (flags_fn v)) (word 16:byte) = word 0) then
            find_residual_halts_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
              capwork mask pgen rest T v1 v2 pkey_fn pgen_fn
          else if word_and (word_or (flags_fn u) (flags_fn v)) (word 3:byte) = word 0 then T
          else
            let kx = ext_var_key (kind_fn u) (val_fn u) in
            let ky = ext_var_key (kind_fn v) (val_fn v) in
            if ~(kx = word 0xffffffff) \/ ~(ky = word 0xffffffff) then
              let v1' = if ~(v1 = word 0xffffffff) then v1
                        else if ~(kx = word 0xffffffff) then kx else ky in
              let v2' = if ~(v1 = word 0xffffffff) then v2
                        else if ~(kx = word 0xffffffff) then ky else word 0xffffffff in
              find_residual_halts_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                capwork mask pgen rest has_app v1' v2' pkey_fn pgen_fn
            else if ~(kind_fn u = kind_fn v) \/
                    (~(kind_fn u = word 0:byte) /\ ~(kind_fn u = word 8:byte)) \/
                    ~(val_fn u = val_fn v) \/ ~(nargs_fn u = nargs_fn v) then T
            else
              let pa = ext_pairs_add_spec mask pkey_fn pgen_fn pgen u v in
              let pa_rc = FST pa in
              let pkey' = FST (SND pa) in
              let pgen' = SND (SND pa) in
              if ival pa_rc < &0 then T
              else if pa_rc = word 0 \/ nargs_fn u = word 0 then
                find_residual_halts_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork mask pgen rest has_app v1 v2 pkey' pgen'
              else if val capwork < 2 * LENGTH rest + 2 * val (nargs_fn u) then T
              else
                let ps' = ext_push_pair_children_rec argv_fn (args_fn u) (args_fn v) 0 (val (nargs_fn u)) rest in
                find_residual_halts_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork mask pgen ps' has_app v1 v2 pkey' pgen')`;;

let find_residual_spec = new_definition
 `find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                     capwork mask pairgen nsteps a b pkey_fn pgen_fn =
    let pgen = word_add pairgen (word 1) in
    if pgen = word 0 then
      (word 0xfffffffffffffffb:int64, pairgen, word 0xffffffff:int32, word 0xffffffff:int32, pkey_fn, pgen_fn)
    else if val capwork < 2 then
      (word 0xfffffffffffffffd:int64, pgen, word 0xffffffff:int32, word 0xffffffff:int32, pkey_fn, pgen_fn)
    else
      let res = find_residual_loop_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                  capwork mask pgen [(a, b)] F (word 0xffffffff) (word 0xffffffff) pkey_fn pgen_fn in
      (FST res, pgen, FST (SND res), FST (SND (SND res)),
       FST (SND (SND (SND res))), SND (SND (SND (SND res))))`;;

let ext_deref_contract = new_definition
 `ext_deref_contract (fn_deref:int64) (vm:int64) (nnodes:num)
                     (deref_f:int32->int32) (P_deref:x86state->bool) <=>
    !t:int32 sp:int64 ret:int64.
      val t < nnodes
      ==> ensures x86
            (\s. read RIP s = fn_deref /\
                 read RSP s = sp /\
                 read (memory :> bytes64 sp) s = ret /\
                 read RDI s = vm /\
                 read ESI s = t /\
                 P_deref s)
            (\s. read RIP s = ret /\
                 read RSP s = word_add sp (word 8) /\
                 read RAX s = word_zx (deref_f t))
            (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; R8; R9] ,,
             MAYCHANGE SOME_FLAGS ,,
             MAYCHANGE [events])`;;

let find_residual_nonoverlap = new_definition
 `find_residual_nonoverlap (pc:num) (vm:int64) (ext:int64) (nodes:int64) (argv:int64)
                           (work:int64) (pairs:int64) (v1_out:int64) (v2_out:int64)
                           (nnodes:num) (nargv:num) (capwork:int64) (mask:int64)
                           (stackpointer:int64) <=>
    let sp_frame = (word_sub stackpointer (word 104), 104) in
    let sp_all = (word_sub stackpointer (word 104), 112) in
    let pgen_slot = (word_add vm (word 172), 4) in
    let work_r = (work, 4 * val capwork) in
    let pairs_r = (pairs, 16 * (val mask + 1)) in
    let code_r = (word pc, 3389) in
    let nodes_r = (nodes, 40 * nnodes) in
    let argv_r = (argv, 4 * nargv) in
    let vm_r = (vm, 232) in
    let ext_r = (ext, 176) in
    let v1_r = (v1_out, 4) in
    let v2_r = (v2_out, 4) in
    nonoverlapping code_r sp_frame /\ nonoverlapping code_r pgen_slot /\
    nonoverlapping code_r work_r /\ nonoverlapping code_r pairs_r /\
    nonoverlapping code_r v1_r /\ nonoverlapping code_r v2_r /\
    nonoverlapping sp_all pgen_slot /\ nonoverlapping sp_all work_r /\
    nonoverlapping sp_all pairs_r /\ nonoverlapping sp_all v1_r /\ nonoverlapping sp_all v2_r /\
    nonoverlapping vm_r sp_frame /\ nonoverlapping vm_r work_r /\
    nonoverlapping vm_r pairs_r /\ nonoverlapping vm_r v1_r /\ nonoverlapping vm_r v2_r /\
    nonoverlapping ext_r sp_frame /\ nonoverlapping ext_r pgen_slot /\
    nonoverlapping ext_r work_r /\ nonoverlapping ext_r pairs_r /\
    nonoverlapping ext_r v1_r /\ nonoverlapping ext_r v2_r /\
    nonoverlapping nodes_r sp_frame /\ nonoverlapping nodes_r pgen_slot /\
    nonoverlapping nodes_r work_r /\ nonoverlapping nodes_r pairs_r /\
    nonoverlapping nodes_r v1_r /\ nonoverlapping nodes_r v2_r /\
    nonoverlapping argv_r sp_frame /\ nonoverlapping argv_r pgen_slot /\
    nonoverlapping argv_r work_r /\ nonoverlapping argv_r pairs_r /\
    nonoverlapping argv_r v1_r /\ nonoverlapping argv_r v2_r /\
    nonoverlapping work_r pgen_slot /\ nonoverlapping work_r pairs_r /\
    nonoverlapping work_r v1_r /\ nonoverlapping work_r v2_r /\
    nonoverlapping pairs_r pgen_slot /\ nonoverlapping pairs_r v1_r /\ nonoverlapping pairs_r v2_r /\
    nonoverlapping pgen_slot v1_r /\ nonoverlapping pgen_slot v2_r /\
    nonoverlapping v1_r v2_r`;;

let EXT_BIT_63_EQ_IVAL_LT_0 = prove
 (`!x:int64. bit 63 x <=> ival x < &0`,
  REWRITE_TAC[GSYM MSB_IVAL; DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]);;

let EXT_WORD_MOD256_EQ_ZX = prove
 (`!x:int64. word (val x MOD 256):byte = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_ZX_GEN; DIMINDEX_8;
                           ARITH_RULE `2 EXP 8 = 256`; MOD_MOD_REFL]);;

let EXT_WORD_SUBWORD_AL_SIMP = prove
 (`(!a:byte. word (val (word_zx (word_zx a:int32):int64) MOD 256):byte = a) /\
   (!a:byte. word (val (word_zx a:int64) MOD 256):byte = a) /\
   (!hi:(56)word lo:byte. word (val (word_join hi lo:int64) MOD 256):byte = lo)`,
  REWRITE_TAC[EXT_WORD_MOD256_EQ_ZX] THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let EXT_WORD_ADD_32_LT = prove
 (`!(a:int32) (k:num).
     val a + k < 2 EXP 32 ==> val (word_add a (word k)) = val a + k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k` SUBST1_TAC THENL
  [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
   MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let EXT_ALL_PUSH_PAIR_CHILDREN = prove
 (`!cnt argv_fn args_x args_y k ps P.
     ALL P ps /\
     (!i. k <= i /\ i < k + cnt
          ==> P (argv_fn (word_add args_x (word i)), argv_fn (word_add args_y (word i))))
     ==> ALL P (ext_push_pair_children_rec argv_fn args_x args_y k cnt ps)`,
  INDUCT_TAC THEN REWRITE_TAC[ext_push_pair_children_rec] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  CONJ_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC;
   X_GEN_TAC `i:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SAFE_ARITH_TAC]);;

let EXT_DAG_RO_MEM_EQ_MEM = prove
 (`!vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s s'.
     read memory s' = read memory s /\
     ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s
     ==> ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s'`,
  REWRITE_TAC[ext_dag_ro_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let EXT_PAIR_STACK_MEM_EQ_MEM = prove
 (`!work ps s s'.
     read memory s' = read memory s /\ ext_pair_stack_mem work ps s
     ==> ext_pair_stack_mem work ps s'`,
  REWRITE_TAC[ext_pair_stack_mem; READ_COMPONENT_COMPOSE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let EXT_PAIRS_MEM_EQ_MEM = prove
 (`!pairs mask pkey_fn pgen_fn s s'.
     read memory s' = read memory s /\ ext_pairs_mem pairs mask pkey_fn pgen_fn s
     ==> ext_pairs_mem pairs mask pkey_fn pgen_fn s'`,
  REWRITE_TAC[ext_pairs_mem; READ_COMPONENT_COMPOSE; LET_DEF; LET_END_DEF] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let EXT_PAIR_STACK_MEM_PRESERVED = prove
 (`!work ps s s'.
     ext_pair_stack_mem work ps s /\
     (!j. j < LENGTH ps
          ==> read (memory :> bytes32 (word_add work (word (4 * (2 * j))))) s' =
                read (memory :> bytes32 (word_add work (word (4 * (2 * j))))) s /\
              read (memory :> bytes32 (word_add work (word (4 * (2 * j + 1))))) s' =
                read (memory :> bytes32 (word_add work (word (4 * (2 * j + 1))))) s)
     ==> ext_pair_stack_mem work ps s'`,
  REWRITE_TAC[ext_pair_stack_mem] THEN MESON_TAC[]);;

let EXT_PAIRS_MEM_PRESERVED = prove
 (`!pairs mask pkey_fn pgen_fn s s'.
     ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
     (!slot:int64. val slot <= val mask
          ==> let p = word_add pairs (word (16 * val slot)) in
              read (memory :> bytes64 p) s' = read (memory :> bytes64 p) s /\
              read (memory :> bytes32 (word_add p (word 8))) s' =
                read (memory :> bytes32 (word_add p (word 8))) s)
     ==> ext_pairs_mem pairs mask pkey_fn pgen_fn s'`,
  REWRITE_TAC[ext_pairs_mem; LET_DEF; LET_END_DEF] THEN MESON_TAC[]);;

(* Sub-lemma 1: Inner child-pair pushing loop .Lfr_push (+0x1d4 -> +0x068). *)
let TCALC_X86_FR_PUSH_CHILDREN = prove
 (`!cnt pc argv work argv_fn nargv capwork args_x args_y nargs k ps.
     1 <= cnt /\
     k + cnt = val (nargs:int32) /\
     val (args_x:int32) + val nargs <= nargv /\
     val (args_y:int32) + val nargs <= nargv /\
     nargv < 2 EXP 32 /\
     2 * LENGTH (ps:(int32#int32)list) + 2 * cnt <= val (capwork:int64) /\
     4 * val capwork <= 2 EXP 64 /\
     nonoverlapping (word pc:int64, 648) (work:int64, 4 * val capwork) /\
     nonoverlapping (argv:int64, 4 * nargv) (work:int64, 4 * val capwork)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) tcalc_x86_find_residual_mc /\
               read RIP s = word (pc + 0x1d4) /\
               read R8 s = word_zx (nargs:int32) /\
               read R9 s = word_zx (args_x:int32) /\
               read R10 s = word_zx (args_y:int32) /\
               read RCX s = argv /\
               read R11 s = work /\
               read RSI s = word k /\
               read R14 s = word (2 * LENGTH ps) /\
               (!j:int32. val j < nargv
                  ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
               ext_pair_stack_mem work ps s)
          (\s. read RIP s = word (pc + 0x068) /\
               read R14 s = word (2 * (LENGTH ps + cnt)) /\
               ext_pair_stack_mem work (ext_push_pair_children_rec argv_fn args_x args_y k cnt ps) s)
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
     ASM_SIMP_TAC[EXT_WORD_ADD_32_LT] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `cnt = 0` THENL [
      UNDISCH_TAC `cnt = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
      REWRITE_TAC[ext_push_pair_children_rec] THEN
      ENSURES_INIT_TAC "s0" THEN
      SUBGOAL_THEN `read (memory :> bytes32 (word_add argv (word (4 * val (ax_idx:int32))))) s0 = argv_fn ax_idx /\
                    read (memory :> bytes32 (word_add argv (word (4 * val (ay_idx:int32))))) s0 = argv_fn ay_idx`
        STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
        `4 * (2 * LENGTH (ps:(int32#int32)list)) + 4 <= 4 * val (capwork:int64) /\
         4 * (2 * LENGTH ps + 1) + 4 <= 4 * val capwork`
        STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
        `nonoverlapping (word pc:int64, 648) (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
         nonoverlapping (word pc:int64, 648) (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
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
         MATCH_MP_TAC EXT_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
         ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
       ]; ALL_TAC] THEN
      SUBGOAL_THEN `val (word (val (ax_idx:int32)):int64) = val ax_idx /\
                    val (word (val (ay_idx:int32)):int64) = val ay_idx /\
                    val (word (2 * LENGTH (ps:(int32#int32)list)):int64) = 2 * LENGTH ps`
        STRIP_ASSUME_TAC THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC [1] THEN
      SUBGOAL_THEN `read RAX s1 = word_zx (ax_idx:int32)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ax_idx" THEN AP_TERM_TAC THEN
       MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `read RAX s1 = word (val (ax_idx:int32)):int64`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (2--4) THEN
      SUBGOAL_THEN `read RAX s4 = word_zx (ay_idx:int32)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ay_idx" THEN AP_TERM_TAC THEN
       MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `read RAX s4 = word (val (ay_idx:int32)):int64`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
      [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--10) THEN
      SUBGOAL_THEN `val (word_add (word_subword (word k:int64) (0, 32):int32) (word 1)) = val (nargs:int32) /\
                    val (word_add (word_zx (word k:int64):int32) (word 1)) = val (nargs:int32)`
        STRIP_ASSUME_TAC THENL
      [SUBGOAL_THEN `k < 2 EXP 32` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
       ASM_SIMP_TAC[WORD_SUBWORD_WORD_32; WORD_ZX_WORD_32; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
       SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ 1 MOD 2 EXP 32 = 1 /\ (k + 1) MOD 2 EXP 32 = k + 1`
         (fun th -> REWRITE_TAC[th]) THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; SAFE_ARITH_TAC]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; CMP32_CF_EQ; LE_REFL] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC [11] THEN
      ENSURES_FINAL_STATE_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[ARITH_RULE `4 * 2 * n = 4 * (2 * n) /\ 4 * 2 * n + 4 = 4 * (2 * n + 1)`]) THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL [
        REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
        MATCH_MP_TAC EXT_PAIR_STACK_MEM_PUSH THEN REPEAT CONJ_TAC THENL [
          MATCH_MP_TAC EXT_PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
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
          [REPEAT CONJ_TAC THEN MATCH_MP_TAC EXT_NONOVERLAPPING_ARRAY_SLOT THEN
           EXISTS_TAC `val (capwork:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
          ASM_REWRITE_TAC[WORD_ZX_32_64_32];
          ASM_REWRITE_TAC[WORD_ZX_32_64_32]
        ];
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      REWRITE_TAC[ext_push_pair_children_rec] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x1d4`
       `\s. read R8 s = word_zx (nargs:int32) /\
            read R9 s = word_zx (args_x:int32) /\
            read R10 s = word_zx (args_y:int32) /\
            read RCX s = argv /\
            read R11 s = work /\
            read RSI s = word (SUC k) /\
            read R14 s = word (2 * LENGTH (CONS (argv_fn ax_idx, argv_fn ay_idx) ps)) /\
            (!j:int32. val j < nargv
              ==> read (memory :> bytes32 (word_add argv (word (4 * val j)))) s = argv_fn j) /\
            ext_pair_stack_mem work (CONS (argv_fn ax_idx, argv_fn ay_idx) ps) s` THEN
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
          `nonoverlapping (word pc:int64, 648) (word_add work (word (4 * (2 * LENGTH (ps:(int32#int32)list)))), 4) /\
           nonoverlapping (word pc:int64, 648) (word_add work (word (4 * (2 * LENGTH ps + 1))), 4) /\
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
           MATCH_MP_TAC EXT_NONOVERLAPPING_ARRAY_SLOT THEN EXISTS_TAC `val (capwork:int64)` THEN
           ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC
         ]; ALL_TAC] THEN
        SUBGOAL_THEN `val (word (val (ax_idx:int32)):int64) = val ax_idx /\
                      val (word (val (ay_idx:int32)):int64) = val ay_idx /\
                      val (word (2 * LENGTH (ps:(int32#int32)list)):int64) = 2 * LENGTH ps`
          STRIP_ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC [1] THEN
        SUBGOAL_THEN `read RAX s1 = word_zx (ax_idx:int32)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ax_idx" THEN AP_TERM_TAC THEN
         MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `read RAX s1 = word (val (ax_idx:int32)):int64`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s1` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (2--4) THEN
        SUBGOAL_THEN `read RAX s4 = word_zx (ay_idx:int32)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_SX_64_32] THEN EXPAND_TAC "ay_idx" THEN AP_TERM_TAC THEN
         MATCH_MP_TAC WORD_ZX_ADD_32_64 THEN SAFE_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `read RAX s4 = word (val (ay_idx:int32)):int64`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RAX s4` then h else th)) THENL
        [ASM_REWRITE_TAC[WORD_ZX_32_64_EQ_WORD]; ALL_TAC] THEN
        X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--10) THEN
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
        REPEAT CONJ_TAC THEN
        TRY (WORD_PC_TAC THEN NO_TAC) THEN
        TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_64] THEN
             ASM_REWRITE_TAC[ADD1] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC THEN NO_TAC) THEN
        TRY (REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN ARITH_TAC THEN NO_TAC) THEN
        TRY (X_GEN_TAC `j:int32` THEN DISCH_TAC THEN
             SUBGOAL_THEN `4 * val (j:int32) + 4 <= 4 * nargv` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
             PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (MATCH_MP_TAC EXT_PAIR_STACK_MEM_PUSH THEN REPEAT CONJ_TAC THENL [
               MATCH_MP_TAC EXT_PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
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
               [REPEAT CONJ_TAC THEN MATCH_MP_TAC EXT_NONOVERLAPPING_ARRAY_SLOT THEN
                EXISTS_TAC `val (capwork:int64)` THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC; ALL_TAC] THEN
               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
               ASM_REWRITE_TAC[WORD_ZX_32_64_32];
               ASM_REWRITE_TAC[WORD_ZX_32_64_32]
             ] THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `argv:int64`; `work:int64`; `argv_fn:int32->int32`;
           `nargv:num`; `capwork:int64`; `args_x:int32`; `args_y:int32`;
           `nargs:int32`; `SUC k`;
           `CONS ((argv_fn:int32->int32) (ax_idx:int32), (argv_fn:int32->int32) (ay_idx:int32)) (ps:(int32#int32)list)`]) THEN
        ASM_REWRITE_TAC[LENGTH] THEN
        ANTS_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[ARITH_RULE `SUC l + cnt = l + SUC cnt`] THEN
        DISCH_THEN (fun th ->
          MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH];
            REWRITE_TAC[SOME_FLAGS] THEN MATCH_ACCEPT_TAC SUBSUMED_REFL;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH]
          ])
      ]
    ]
  ]);;

(* Sub-lemma 2: Compute r8d = kind(x), r9d = kind(y), r10d = var_key(x) (+0x0e8 -> +0x113). *)
let TCALC_X86_FR_VAR_KEY_X = prove
 (`!pc nx ny kx ky vx.
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_find_residual_mc /\
            read RIP s = word (pc + 0x0e8) /\
            read RCX s = nx /\
            read RDX s = ny /\
            read (memory :> bytes8 nx) s = kx /\
            read (memory :> bytes8 ny) s = ky /\
            read (memory :> bytes32 (word_add nx (word 24))) s = word_zx (vx:int64))
       (\s. read RIP s = word (pc + 0x113) /\
            read R8 s = word_zx kx /\
            read R9 s = word_zx ky /\
            read R10 s = word_zx (ext_var_key kx vx))
       (MAYCHANGE [RIP; R8; R9; R10] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; ext_var_key] THEN
  ASM_CASES_TAC `kx:byte = word 3` THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--5) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
    X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC [6] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_32_64] THEN TRY (CONV_TAC WORD_BLAST);
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `kx:byte = word 4` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--5) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (6--7) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `4 < 256`] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (8--10) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_32_64] THEN TRY (CONV_TAC WORD_BLAST);
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--5) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (6--7) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `4 < 256`] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST
    ]
  ]);;

(* Sub-lemma 3: Compute r11d = var_key(y) (+0x113 -> +0x136). *)
let TCALC_X86_FR_VAR_KEY_Y = prove
 (`!pc ny ky vy.
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_find_residual_mc /\
            read RIP s = word (pc + 0x113) /\
            read RDX s = ny /\
            read R9 s = word_zx ky /\
            read (memory :> bytes32 (word_add ny (word 24))) s = word_zx (vy:int64))
       (\s. read RIP s = word (pc + 0x136) /\
            read R11 s = word_zx (ext_var_key ky vy))
       (MAYCHANGE [RIP; R11] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS; ext_var_key] THEN
  ASM_CASES_TAC `ky:byte = word 3` THENL [
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--3) THEN
    RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
    X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC [4] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_32_64] THEN TRY (CONV_TAC WORD_BLAST);
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ky:byte = word 4` THENL [
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (4--5) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `4 < 256`] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (6--8) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_32_64] THEN TRY (CONV_TAC WORD_BLAST);
      ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--3) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `3 < 256`] THEN
      X86_STEPS_TAC TCALC_X86_FIND_RESIDUAL_EXEC (4--5) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `4 < 256`] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_BLAST
    ]
  ]);;

(* Sub-lemma 4: Shared epilogue at +0x279 -> ret. *)
let TCALC_X86_FR_EPILOGUE = prove
 (`!pc stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0 rv.
     ensures x86
       (\s. bytes_loaded s (word pc) tcalc_x86_find_residual_mc /\
            read RIP s = word (pc + 0x279) /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RAX s = rv /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = rv /\
            read RBX s = rbx0 /\ read RBP s = rbp0 /\
            read R12 s = r12_0 /\ read R13 s = r13_0 /\
            read R14 s = r14_0 /\ read R15 s = r15_0)
       (MAYCHANGE [RSP; RIP; RBX; RBP; R12; R13; R14; R15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;

let EXT_NODE_OFFSET_40 = prove
 (`!(nodes:int64) (u:int32).
     word_add (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3) nodes =
     word_add nodes (word (40 * val u)) /\
     word_add nodes (word_shl (word_add (word_zx u:int64) (word (4 * val (word_zx u:int64)))) 3) =
     word_add nodes (word (40 * val u)) /\
     word_add (word_shl (word_add (word_zx u:int64) (word_mul (word 4) (word_zx u:int64))) 3) nodes =
     word_add nodes (word (40 * val u)) /\
     word_add nodes (word_shl (word_add (word_zx u:int64) (word_mul (word 4) (word_zx u:int64))) 3) =
     word_add nodes (word (40 * val u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_32_64; WORD_ZX_32_64_EQ_WORD] THEN
  REPEAT CONJ_TAC THEN
  (SUBGOAL_THEN `!x:int64. word_shl x 3 = word_mul (word 8) x`
     (fun th -> REWRITE_TAC[th]) THENL
   [CONV_TAC WORD_BLAST;
    REWRITE_TAC[GSYM WORD_ADD; GSYM WORD_MUL] THEN CONV_TAC WORD_RULE]));;

let EXT_FR_FLAGS_OR_SIMP = prove
 (`!(hi:(56)word) (lo:byte).
     word_subword (word_join hi lo:int64) (0,8) = lo /\
     word (val (word_join hi lo:int64) MOD 256):byte = lo`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXT_WORD_SUBWORD_AL_SIMP] THEN CONV_TAC WORD_BLAST);;

let EXT_FR_OR_BYTE_64 = prove
 (`!(a:byte) (b:byte).
     word_or (word (val (word_zx (word_zx a:int32):int64) MOD 256):byte) b = word_or a b /\
     word_or (word_subword (word_zx (word_zx a:int32):int64) (0,8):byte) b = word_or a b /\
     word_or (word (val (word_zx a:int64) MOD 256):byte) b = word_or a b /\
     word_or (word_subword (word_zx a:int64) (0,8):byte) b = word_or a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXT_WORD_SUBWORD_AL_SIMP] THEN CONV_TAC WORD_BLAST);;

let EXT_FR_WORK_CAP_CMP = prove
 (`!(n:num) (m:num) (cap:int64).
     2 * n <= val cap /\ val cap < 2 EXP 62 /\ m < 2 EXP 32
     ==> (val (word_add (word (2 * n):int64) (word (2 * val (word_zx (word m:int32):int64)))) = 2 * n + 2 * m) /\
         (val (word_add (word (2 * n):int64) (word_mul (word 2) (word_zx (word m:int32):int64))) = 2 * n + 2 * m) /\
         (val (word_add (word (2 * n):int64) (word (2 * m))) = 2 * n + 2 * m)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_32_64; VAL_WORD_ADD; VAL_WORD_MUL; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  SUBGOAL_THEN `m MOD 2 EXP 32 = m /\ (2 * n) MOD 2 EXP 64 = 2 * n /\
                2 MOD 2 EXP 64 = 2 /\ m MOD 2 EXP 64 = m /\
                (2 * m) MOD 2 EXP 64 = 2 * m /\ (2 * n + 2 * m) MOD 2 EXP 64 = 2 * n + 2 * m`
    (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC);;

(* Shared write frame for find_residual loop + entry. *)
let fr_write_frame = new_definition
 `fr_write_frame (stackpointer:int64) (vm:int64) (work:int64) (pairs:int64)
                 (v1_out:int64) (v2_out:int64) (capwork:int64) (mask:int64) =
    (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 104), 104);
                memory :> bytes (word_add vm (word 172), 4);
                memory :> bytes (work, 4 * val capwork);
                memory :> bytes (pairs, 16 * (val mask + 1));
                memory :> bytes (v1_out, 4);
                memory :> bytes (v2_out, 4)] ,,
     MAYCHANGE [events])`;;

let FR_NONOVERLAP_SLICE =
  prove_ext_slice_nonoverlap 0x0087 tcalc_x86_find_residual_mc;;

let FR_SP_SUB_NONOVERLAP = prove_sp_subframe_nonoverlap 104 88;;
let UNPACK_FR_NONOVERLAP_TAC =
  UNPACK_EXT_NONOVERLAP_TAC find_residual_nonoverlap FR_NONOVERLAP_SLICE FR_SP_SUB_NONOVERLAP `pc + 0x087`;;
let UNPACK_FR_UV_NONOVERLAP_TAC =
  SUBGOAL_THEN
    `nonoverlapping (word_add (nodes:int64) (word (40 * val (u:int32))), 40) (word_sub (stackpointer:int64) (word 88), 88) /\
     nonoverlapping (word_add (nodes:int64) (word (40 * val (v:int32))), 40) (word_sub (stackpointer:int64) (word 88), 88)`
    STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN MATCH_MP_TAC EXT_NODE40_NONOVERLAP THEN
   EXISTS_TAC `nnodes:num` THEN ASM_REWRITE_TAC[]; ALL_TAC];;
let FOLD_NX_NY_TAC : tactic =
  EVERY_ASSUM (fun th ->
    let c = concl th in
    if is_eq c && (rhs c = `nx:int64` || rhs c = `ny:int64`) then
      RULE_ASSUM_TAC (fun a -> if concl a = c then a else REWRITE_RULE[th] a)
    else ALL_TAC);;

(* Loop invariant theorem: from .Lfr_loop (pc + 0x0ef) to ret. *)
let TCALC_X86_FR_LOOP = prove
 (`!nsteps pc vm ext nodes argv work pairs v1_out v2_out
    nnodes nargv capwork mask fn_deref deref_f P_deref
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    pgen ps has_app v1 v2 pkey_fn pgen_fn
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      find_residual_halts_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
        capwork mask pgen ps has_app v1 v2 pkey_fn pgen_fn /\
      ext_deref_contract fn_deref vm nnodes deref_f P_deref /\
      (!s s'. fr_write_frame stackpointer vm work pairs v1_out v2_out capwork mask s s'
              ==> P_deref s ==> P_deref s') /\
      (!t:int32. val t < nnodes ==> val (deref_f t) < nnodes) /\
      (!u:int32. val u < nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
      (!j:int32. val j < nargv ==> val (argv_fn j) < nnodes) /\
      ALL (\(x,y). val x < nnodes /\ val y < nnodes) ps /\
      2 * LENGTH ps <= val capwork /\
      val capwork < 2 EXP 62 /\
      4 * val capwork <= 2 EXP 64 /\
      16 * (val mask + 1) <= 2 EXP 64 /\
      nnodes < 2 EXP 32 /\
      nargv < 2 EXP 32 /\
      40 * nnodes <= 2 EXP 64 /\
      4 * nargv <= 2 EXP 64 /\
      find_residual_nonoverlap pc vm ext nodes argv work pairs v1_out v2_out
                               nnodes nargv capwork mask stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x0ef) /\
                 read RSP s = word_sub stackpointer (word 88) /\
                 read RBX s = vm /\
                 read RBP s = ext /\
                 read R14 s = word (2 * LENGTH ps) /\
                 read R15 s = nodes /\
                 read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                 read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                 read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                   (if has_app then word 1 else word 0) /\
                 read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                 read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read (memory :> bytes32 v1_out) s = v1 /\
                 read (memory :> bytes32 v2_out) s = v2 /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                 read (memory :> bytes64 ext) s = fn_deref /\
                 ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                 ext_pair_stack_mem work ps s /\
                 ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                 P_deref s)
            (\s. let res = find_residual_loop_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capwork mask pgen ps has_app v1 v2 pkey_fn pgen_fn in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST res /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 read (memory :> bytes32 v1_out) s = FST (SND res) /\
                 read (memory :> bytes32 v2_out) s = FST (SND (SND res)) /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                 ext_pairs_mem pairs mask (FST (SND (SND (SND res)))) (SND (SND (SND (SND res)))) s)
            (fr_write_frame stackpointer vm work pairs v1_out v2_out capwork mask)`,
  let FR_PRESERVE_ALL_TAC =
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
    TRY (CONV_TAC WORD_RULE THEN NO_TAC) THEN
    TRY (STACK_MAYCHANGE_TAC `104` THEN NO_TAC) THEN
    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun th ->
          if can (find_term ((=) `P_deref:x86state->bool`)) (concl th) && is_forall (concl th) then
            MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] th) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
            STACK_MAYCHANGE_TAC `104`
          else fail()) THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC EXT_DAG_RO_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
    TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
         TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
         RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
         FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
           check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
         ASM_SIMP_TAC[] THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC EXT_PAIR_STACK_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC EXT_PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         X_GEN_TAC `j:num` THEN DISCH_TAC THEN
         SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\ 4 * (2 * j + 1) + 4 <= 4 * val capwork`
           STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
         CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
    TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
         X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
         SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
         [SAFE_ARITH_TAC; ALL_TAC] THEN
         CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) in
  let FR_EPILOGUE_DISCHARGE_TAC =
    MP_TAC (SPECL [`pc + 0x087`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                  TCALC_X86_FR_EPILOGUE) THEN
    DISCH_THEN (fun th ->
      W (fun (_, w) ->
        let pre = lhand (rator w) in
        let rv = find_term (fun t -> is_eq t && lhs t = `read RAX s`) pre in
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (SPEC (rhs rv) th)))) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`] THEN
      MATCH_MP_TAC BYTES_LOADED_EXT_FIND_RESIDUAL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
      REPEAT CONJ_TAC THEN
      TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
    ] in
  let FR_IH_DISCHARGE_TAC =
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
      REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
    ] in
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[find_residual_halts_aux];
    REPEAT GEN_TAC THEN REWRITE_TAC[find_residual_halts_aux; find_residual_loop_aux; LET_DEF; LET_END_DEF; fr_write_frame; SOME_FLAGS] THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `h:int32#int32` (X_CHOOSE_THEN `t:(int32#int32)list` SUBST_ALL_TAC))
      (ISPEC `ps:(int32#int32)list` list_CASES) THENL [
      (* ps = []: check has_app, v1, then epilogue *)
      ASM_REWRITE_TAC[LENGTH; MULT_CLAUSES; FST; SND] THEN STRIP_TAC THEN
      ABBREV_TAC `rc_done:int64 = if has_app then word 0xfffffffffffffff9
                                  else if ~(v1:int32 = word 0xffffffff) then word 2 else word 0` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x300`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RAX s = rc_done /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes32 v1_out) s = v1 /\
            read (memory :> bytes32 v2_out) s = v2 /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
            ext_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
      CONJ_TAC THENL [
        ASM_CASES_TAC `has_app:bool` THENL [
          ASM_REWRITE_TAC[] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
          UNPACK_FR_NONOVERLAP_TAC THEN
          ABBREV_TAC `pc_fr = pc + 0x087` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x068)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 104 = pc + 239`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--4) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_1; VAL_WORD_0; ARITH_RULE `~(1 = 0)`] THEN
          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC [5] THEN
          ENSURES_FINAL_STATE_TAC THEN
          UNABBREV_TAC "rc_done" THEN ASM_REWRITE_TAC[] THEN
          TRY_CONJS_TAC [
            PRESERVE_EXT_BYTES_TAC;
            EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`];
            ALL_TAC
          ] THEN
          FR_PRESERVE_ALL_TAC;
          ASM_REWRITE_TAC[] THEN
          ASM_CASES_TAC `v1:int32 = word 0xffffffff` THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
            UNPACK_FR_NONOVERLAP_TAC THEN
            ABBREV_TAC `pc_fr = pc + 0x087` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x068)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 104 = pc + 239`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--7) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (8--9) THEN
            ENSURES_FINAL_STATE_TAC THEN
            UNABBREV_TAC "rc_done" THEN ASM_REWRITE_TAC[] THEN
            TRY_CONJS_TAC [
              PRESERVE_EXT_BYTES_TAC;
              EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`];
              ALL_TAC
            ] THEN
            FR_PRESERVE_ALL_TAC;
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
            UNPACK_FR_NONOVERLAP_TAC THEN
            ABBREV_TAC `pc_fr = pc + 0x087` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x068)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 104 = pc + 239`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--4) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--7) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (8--9) THEN
            ENSURES_FINAL_STATE_TAC THEN
            UNABBREV_TAC "rc_done" THEN ASM_REWRITE_TAC[] THEN
            TRY_CONJS_TAC [
              PRESERVE_EXT_BYTES_TAC;
              EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`];
              ALL_TAC
            ] THEN
            FR_PRESERVE_ALL_TAC
          ]
        ];
        FR_EPILOGUE_DISCHARGE_TAC
      ];
      (* ps = CONS p rest *)
      SPEC_TAC (`h:int32#int32`, `p:int32#int32`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`a0:int32`; `b0:int32`] THEN
      REWRITE_TAC[ALL; FST; SND; LENGTH] THEN STRIP_TAC THEN
      ABBREV_TAC `u:int32 = deref_f (a0:int32)` THEN
      ABBREV_TAC `v:int32 = deref_f (b0:int32)` THEN
      SUBGOAL_THEN `val (u:int32) < nnodes /\ val (v:int32) < nnodes` STRIP_ASSUME_TAC THENL
      [EXPAND_TAC "u" THEN EXPAND_TAC "v" THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      (* Phase A: pop (a0, b0) + call fn_deref(a0) + call fn_deref(b0) -> pc + 0x12d (pc_fr + 0x0a6) *)
      ENSURES_SEQUENCE_TAC `pc + 0x12d`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\
            read RBP s = ext /\
            read R12 s = word_zx (u:int32) /\
            read R13 s = word_zx (v:int32) /\
            read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
            read R15 s = nodes /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
            read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
              (if has_app then word 1 else word 0) /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes32 v1_out) s = v1 /\
            read (memory :> bytes32 v2_out) s = v2 /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
            read (memory :> bytes64 ext) s = fn_deref /\
            ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            ext_pair_stack_mem work t s /\
            ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
            P_deref s` THEN
      CONJ_TAC THENL [
        (* Step to first trampoline call (pc + 0) *)
        ENSURES_SEQUENCE_TAC `pc + 0x118`
         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RAX s = word_zx (u:int32) /\
              read RBX s = vm /\
              read RBP s = ext /\
              read R13 s = word_zx (b0:int32) /\
              read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
              read R15 s = nodes /\
              read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
              read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                (if has_app then word 1 else word 0) /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              read (memory :> bytes32 v1_out) s = v1 /\
              read (memory :> bytes32 v2_out) s = v2 /\
              read (memory :> bytes64 (word_add vm (word 48))) s = work /\
              read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
              read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
              read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
              read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
              read (memory :> bytes64 ext) s = fn_deref /\
              ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
              ext_pair_stack_mem work t s /\
              ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
              P_deref s` THEN
        CONJ_TAC THENL [
          ENSURES_SEQUENCE_TAC `pc:num`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub (stackpointer:int64) (word 96) /\
                read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x118) /\
                read R11 s = fn_deref /\
                read RDI s = vm /\
                read ESI s = a0 /\
                read RBX s = vm /\
                read RBP s = ext /\
                read R13 s = word_zx (b0:int32) /\
                read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                read R15 s = nodes /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                  (if has_app then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 v1_out) s = v1 /\
                read (memory :> bytes32 v2_out) s = v2 /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                read (memory :> bytes64 ext) s = fn_deref /\
                ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                ext_pair_stack_mem work t s /\
                ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                P_deref s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
            UNPACK_FR_NONOVERLAP_TAC THEN
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `ext_pair_stack_mem`)) (concl th) then
                STRIP_ASSUME_TAC (MATCH_MP EXT_PAIR_STACK_MEM_TOP th) THEN
                ASSUME_TAC (MATCH_MP EXT_PAIR_STACK_MEM_POP th)
              else fail()) THEN
            SUBGOAL_THEN `~(val (word (2 * SUC (LENGTH (t:(int32#int32)list))):int64) = 0) /\
                          word_sub (word (2 * SUC (LENGTH t)):int64) (word 2) = word (2 * LENGTH t) /\
                          val (word (2 * LENGTH t):int64) = 2 * LENGTH t`
              STRIP_ASSUME_TAC THENL
            [REPEAT CONJ_TAC THENL [
               REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
               SUBGOAL_THEN `(2 * SUC (LENGTH (t:(int32#int32)list))) MOD 2 EXP 64 = 2 * SUC (LENGTH t)`
                 SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC; ARITH_TAC];
               REWRITE_TAC[ARITH_RULE `2 * SUC n = 2 * n + 2`; GSYM WORD_ADD] THEN CONV_TAC WORD_RULE;
               REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN SAFE_ARITH_TAC
             ]; ALL_TAC] THEN
            ABBREV_TAC `pc_fr = pc + 0x087` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x068)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 104 = pc + 239`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--4) THEN
            SUBGOAL_THEN `word_add (work:int64) (word (4 * val (word (2 * LENGTH (t:(int32#int32)list)):int64))) =
                            word_add work (word (4 * (2 * LENGTH t))) /\
                          word_add (word_add work (word (4 * val (word (2 * LENGTH t):int64)))) (word 4) =
                            word_add work (word (4 * (2 * LENGTH t + 1))) /\
                          read (memory :> bytes32 (word_add work (word (4 * 2 * LENGTH t + 4)))) s4 = b0 /\
                          read (memory :> bytes32 (word_add work (word (4 * (2 * LENGTH t) + 4)))) s4 = b0`
              STRIP_ASSUME_TAC THENL
            [REPEAT CONJ_TAC THEN
             ASM_REWRITE_TAC[ARITH_RULE `4 * 2 * n + 4 = 4 * (2 * n + 1)`;
                             ARITH_RULE `4 * (2 * n) + 4 = 4 * (2 * n + 1)`] THEN
             REWRITE_TAC[WORD_ADD; ARITH_RULE `4 * (2 * n + 1) = 4 * (2 * n) + 4`] THEN
             CONV_TAC WORD_RULE; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--10) THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            TRY_CONJS_TAC [
              PRESERVE_EXT_BYTES_TAC;
              EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
              EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 145 = pc + 280`];
              PRESERVE_REG32_TAC ESI;
              ALL_TAC
            ] THEN FR_PRESERVE_ALL_TAC;
            (* Trampoline -> fn_deref(a0) *)
            UNPACK_FR_NONOVERLAP_TAC THEN
            MP_TAC (SPECL [`pc:num`; `fn_deref:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x118):int64`]
                          EXT_TRAMPOLINE_DISPATCH) THEN
            DISCH_THEN (fun dth ->
              FIRST_ASSUM (fun cth ->
                if can (find_term ((=) `ext_deref_contract`)) (concl cth) then
                  let dc = MP (SPECL [`a0:int32`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x118):int64`]
                                     (REWRITE_RULE[ext_deref_contract] cth))
                              (ASSUME `val (a0:int32) < nnodes`) in
                  MP_TAC (ISPECL
                    [`\s. read RDI s = vm /\ read ESI s = a0 /\ P_deref s`;
                     `\s. read RIP s = word (pc + 0x118) /\
                          read RSP s = word_sub (stackpointer:int64) (word 88) /\
                          read RAX s = word_zx ((deref_f:int32->int32) (a0:int32))`;
                     `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; R8; R9] ,,
                       MAYCHANGE SOME_FLAGS ,,
                       MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                  ANTS_TAC THENL [
                    REPEAT CONJ_TAC THENL [
                      NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `104`) THEN NONOVERLAPPING_TAC;
                      NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `104`) THEN NONOVERLAPPING_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                      REPEAT CONJ_TAC THENL [
                        PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                        PRESERVE_REG32_TAC ESI;
                        FIRST_ASSUM (fun pth ->
                          if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                            MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                            NORM_STACK_ASSUMS_TAC THEN STACK_MAYCHANGE_TAC `104`
                          else fail())
                      ];
                      BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE dc))
                    ];
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                  ]
                else fail())) THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
              NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `104`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (fun pth ->
                    if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                      MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                      STACK_MAYCHANGE_TAC `104`
                    else fail()) THEN NO_TAC) THEN
              TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                   TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                   RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                     check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                   ASM_SIMP_TAC[] THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                   X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                   SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\ 4 * (2 * j + 1) + 4 <= 4 * val capwork`
                     STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                   CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
              TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                   X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                   SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                   [SAFE_ARITH_TAC; ALL_TAC] THEN
                   CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC)
            ]
          ];
          (* Second call: mov %eax,%r12d; ...; call trampoline -> fn_deref(b0) -> mov %eax,%r13d *)
          ENSURES_SEQUENCE_TAC `pc + 0x12a`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RAX s = word_zx (v:int32) /\
                read RBX s = vm /\
                read RBP s = ext /\
                read R12 s = word_zx (u:int32) /\
                read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                read R15 s = nodes /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                  (if has_app then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 v1_out) s = v1 /\
                read (memory :> bytes32 v2_out) s = v2 /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                read (memory :> bytes64 ext) s = fn_deref /\
                ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                ext_pair_stack_mem work t s /\
                ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                P_deref s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc:num`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub (stackpointer:int64) (word 96) /\
                  read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x12a) /\
                  read R11 s = fn_deref /\
                  read RDI s = vm /\
                  read ESI s = b0 /\
                  read RBX s = vm /\
                  read RBP s = ext /\
                  read R12 s = word_zx (u:int32) /\
                  read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                  read R15 s = nodes /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                  read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                    (if has_app then word 1 else word 0) /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes32 v1_out) s = v1 /\
                  read (memory :> bytes32 v2_out) s = v2 /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                  read (memory :> bytes64 ext) s = fn_deref /\
                  ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  ext_pair_stack_mem work t s /\
                  ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  P_deref s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
              UNPACK_FR_NONOVERLAP_TAC THEN
              ABBREV_TAC `pc_fr = pc + 0x087` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x091)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 145 = pc + 280`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--5) THEN
              ENSURES_FINAL_STATE_TAC THEN
              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
              TRY_CONJS_TAC [
                PRESERVE_EXT_BYTES_TAC;
                EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
                EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 163 = pc + 298`];
                PRESERVE_REG32_TAC ESI;
                ALL_TAC
              ] THEN FR_PRESERVE_ALL_TAC;
              (* Trampoline -> fn_deref(b0) *)
              UNPACK_FR_NONOVERLAP_TAC THEN
              MP_TAC (SPECL [`pc:num`; `fn_deref:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x12a):int64`]
                            EXT_TRAMPOLINE_DISPATCH) THEN
              DISCH_THEN (fun dth ->
                FIRST_ASSUM (fun cth ->
                  if can (find_term ((=) `ext_deref_contract`)) (concl cth) then
                    let dc = MP (SPECL [`b0:int32`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x12a):int64`]
                                       (REWRITE_RULE[ext_deref_contract] cth))
                                (ASSUME `val (b0:int32) < nnodes`) in
                    MP_TAC (ISPECL
                      [`\s. read RDI s = vm /\ read ESI s = b0 /\ P_deref s`;
                       `\s. read RIP s = word (pc + 0x12a) /\
                            read RSP s = word_sub (stackpointer:int64) (word 88) /\
                            read RAX s = word_zx ((deref_f:int32->int32) (b0:int32))`;
                       `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; R8; R9] ,,
                         MAYCHANGE SOME_FLAGS ,,
                         MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                    ANTS_TAC THENL [
                      REPEAT CONJ_TAC THENL [
                        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `104`) THEN NONOVERLAPPING_TAC;
                        NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `104`) THEN NONOVERLAPPING_TAC;
                        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                        REPEAT CONJ_TAC THENL [
                          PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                          PRESERVE_REG32_TAC ESI;
                          FIRST_ASSUM (fun pth ->
                            if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                              MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                              NORM_STACK_ASSUMS_TAC THEN STACK_MAYCHANGE_TAC `104`
                            else fail())
                        ];
                        BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE dc))
                      ];
                      DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                    ]
                  else fail())) THEN
              REPEAT CONJ_TAC THENL [
                X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_EXT_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
                NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC (stack_frame_rews `104`) THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                NORM_STACK_ASSUMS_TAC THEN ASM_REWRITE_TAC[] THEN
                REPEAT CONJ_TAC THEN
                TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (FIRST_ASSUM (fun pth ->
                      if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                        MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                        STACK_MAYCHANGE_TAC `104`
                      else fail()) THEN NO_TAC) THEN
                TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                     TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                     RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                     FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                       check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                     ASM_SIMP_TAC[] THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                     X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                     SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\ 4 * (2 * j + 1) + 4 <= 4 * val capwork`
                       STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                     CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                TRY (MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                     X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                     SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                     [SAFE_ARITH_TAC; ALL_TAC] THEN
                     CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC)
              ]
            ];
            (* mov %eax, %r13d (+0x0a3 -> +0x0a6) *)
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
            ABBREV_TAC `pc_fr = pc + 0x087` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x0a3)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 163 = pc + 298`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC [1] THEN
            ENSURES_FINAL_STATE_TAC THEN
            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
            TRY_CONJS_TAC [
              PRESERVE_EXT_BYTES_TAC;
              EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 166 = pc + 301`];
              ALL_TAC
            ] THEN FR_PRESERVE_ALL_TAC
          ]
        ];
        (* Phase B: from pc + 0x12d (pc_fr + 0x0a6): cmp %r13d, %r12d; je .Lfr_loop *)
        ASM_CASES_TAC `u:int32 = v` THENL [
          (* u = v: jump back to pc + 0x0ef and apply IH *)
          ASM_REWRITE_TAC[] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0ef`
           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = ext /\
                read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                read R15 s = nodes /\
                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                  (if has_app then word 1 else word 0) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read (memory :> bytes32 v1_out) s = v1 /\
                read (memory :> bytes32 v2_out) s = v2 /\
                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                read (memory :> bytes64 ext) s = fn_deref /\
                ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                ext_pair_stack_mem work t s /\
                ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                P_deref s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
            ABBREV_TAC `pc_fr = pc + 0x087` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x0a6)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 166 = pc + 301`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            TRY_CONJS_TAC [
              PRESERVE_EXT_BYTES_TAC;
              EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
              ALL_TAC
            ] THEN FR_PRESERVE_ALL_TAC;
            SIMP_HALTS_ASSUM_TAC "find_residual_halts_aux" THEN
            FIRST_X_ASSUM (MP_TAC o SPECL
              [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
               `v1_out:int64`; `v2_out:int64`; `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`;
               `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
               `pgen:int32`; `t:(int32#int32)list`; `has_app:bool`; `v1:int32`; `v2:int32`;
               `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
               `stackpointer:int64`; `returnaddress:int64`;
               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
            ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
            ANTS_TAC THENL [SAFE_ARITH_TAC; FR_IH_DISCHARGE_TAC]
          ];
          (* ~(u = v): compute nx, ny and inspect flags(u) | flags(v) *)
          ASM_REWRITE_TAC[] THEN
          ABBREV_TAC `nx:int64 = word_add nodes (word (40 * val (u:int32)))` THEN
          ABBREV_TAC `ny:int64 = word_add nodes (word (40 * val (v:int32)))` THEN
          ABBREV_TAC `f_or:byte = word_or (flags_fn (u:int32)) (flags_fn (v:int32))` THEN
          (* Step through flag checks: bit 4 (HAS_APPLY) then bits 0..1 (HAS_VAR) *)
          ASM_CASES_TAC `word_and (f_or:byte) (word 16) = word 0` THENL [
            ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `word_and (f_or:byte) (word 3) = word 0` THENL [
              (* Closed distinct: return 1 via +0x259 -> +0x279 *)
              ASM_REWRITE_TAC[FST; SND] THEN
              ENSURES_SEQUENCE_TAC `pc + 0x300`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub stackpointer (word 88) /\
                    read RAX s = word 1 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes32 v1_out) s = v1 /\
                    read (memory :> bytes32 v2_out) s = v2 /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                    ext_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                UNPACK_FR_NONOVERLAP_TAC THEN
                UNPACK_FR_UV_NONOVERLAP_TAC THEN
                FIRST_ASSUM (fun th ->
                  if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                    let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                    STRIP_ASSUME_TAC d THEN
                    STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (u:int32) < nnodes`)) THEN
                    STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (v:int32) < nnodes`))
                  else fail()) THEN
                  FOLD_NX_NY_TAC THEN
                ABBREV_TAC `pc_fr = pc + 0x087` THEN
                SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x0a6)`
                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 166 = pc + 301`]; ALL_TAC] THEN
                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--12) THEN
                RULE_ASSUM_TAC (REWRITE_RULE[EXT_NODE_OFFSET_40; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                FOLD_NX_NY_TAC THEN
                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (13--16) THEN
                RESOLVE_RIP_TAC[EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP; WORD_SUBWORD_ZX32; VAL_WORD_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (17--18) THEN
                RESOLVE_RIP_TAC[EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP; WORD_SUBWORD_ZX32; VAL_WORD_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (19--20) THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                TRY_CONJS_TAC [
                  PRESERVE_EXT_BYTES_TAC;
                  EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`];
                  ALL_TAC
                ] THEN
                REPEAT CONJ_TAC THEN
                TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                TRY (STACK_MAYCHANGE_TAC `104` THEN NO_TAC) THEN
                MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                [SAFE_ARITH_TAC; ALL_TAC] THEN
                CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                FR_EPILOGUE_DISCHARGE_TAC
              ];
              (* Reach +0x0e8 -> run VAR_KEY_X (+0x0e8 -> +0x113) -> VAR_KEY_Y (+0x113 -> +0x136) *)
              ASM_REWRITE_TAC[] THEN
              ABBREV_TAC `kx:int32 = ext_var_key (kind_fn (u:int32)) (val_fn u)` THEN
              ABBREV_TAC `ky:int32 = ext_var_key (kind_fn (v:int32)) (val_fn v)` THEN
              ENSURES_SEQUENCE_TAC `pc + 0x1bd`
               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                    read RSP s = word_sub stackpointer (word 88) /\
                    read RBX s = vm /\ read RBP s = ext /\
                    read RCX s = nx /\ read RDX s = ny /\
                    read R8 s = word_zx (kind_fn u) /\
                    read R9 s = word_zx (kind_fn v) /\
                    read R10 s = word_zx (kx:int32) /\
                    read R11 s = word_zx (ky:int32) /\
                    read R12 s = word_zx (u:int32) /\
                    read R13 s = word_zx (v:int32) /\
                    read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                    read R15 s = nodes /\
                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                    read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                      (if has_app then word 1 else word 0) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 64))) s = nx /\
                    read (memory :> bytes64 (word_sub stackpointer (word 56))) s = ny /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    read (memory :> bytes32 v1_out) s = v1 /\
                    read (memory :> bytes32 v2_out) s = v2 /\
                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                    read (memory :> bytes64 ext) s = fn_deref /\
                    ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                    ext_pair_stack_mem work t s /\
                    ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                    P_deref s` THEN
              CONJ_TAC THENL [
                ENSURES_SEQUENCE_TAC `pc + 0x16f`
                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                      read RSP s = word_sub stackpointer (word 88) /\
                      read RBX s = vm /\ read RBP s = ext /\
                      read RCX s = nx /\ read RDX s = ny /\
                      read R12 s = word_zx (u:int32) /\
                      read R13 s = word_zx (v:int32) /\
                      read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                      read R15 s = nodes /\
                      read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                      read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                        (if has_app then word 1 else word 0) /\
                      read (memory :> bytes64 (word_sub stackpointer (word 64))) s = nx /\
                      read (memory :> bytes64 (word_sub stackpointer (word 56))) s = ny /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      read (memory :> bytes32 v1_out) s = v1 /\
                      read (memory :> bytes32 v2_out) s = v2 /\
                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                      read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                      read (memory :> bytes64 ext) s = fn_deref /\
                      ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                      ext_pair_stack_mem work t s /\
                      ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                      P_deref s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                  UNPACK_FR_NONOVERLAP_TAC THEN
                  UNPACK_FR_UV_NONOVERLAP_TAC THEN
                  FIRST_ASSUM (fun th ->
                    if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                      let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                      STRIP_ASSUME_TAC d THEN
                      STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (u:int32) < nnodes`)) THEN
                      STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (v:int32) < nnodes`))
                    else fail()) THEN
                    FOLD_NX_NY_TAC THEN
                  ABBREV_TAC `pc_fr = pc + 0x087` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x0a6)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 166 = pc + 301`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--12) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[EXT_NODE_OFFSET_40; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
                  FOLD_NX_NY_TAC THEN
                  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (13--16) THEN
                  RESOLVE_RIP_TAC[EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP; WORD_SUBWORD_ZX32; VAL_EQ_0; VAL_WORD_0] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (17--18) THEN
                  RESOLVE_RIP_TAC[EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP; WORD_SUBWORD_ZX32; VAL_EQ_0; VAL_WORD_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  TRY_CONJS_TAC [
                    PRESERVE_EXT_BYTES_TAC;
                    EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 232 = pc + 367`];
                    ALL_TAC
                  ] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (STACK_MAYCHANGE_TAC `104` THEN NO_TAC) THEN
                  TRY (FIRST_ASSUM (fun pth ->
                        if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                          MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                          STACK_MAYCHANGE_TAC `104`
                        else fail()) THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                       TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                       RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                       FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                         check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                       ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (MATCH_MP_TAC EXT_PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                       X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                       SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\ 4 * (2 * j + 1) + 4 <= 4 * val capwork`
                         STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                       CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                  MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                  X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                  SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                  [SAFE_ARITH_TAC; ALL_TAC] THEN
                  CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                  (* Invoke VAR_KEY_X then VAR_KEY_Y *)
                  ENSURES_SEQUENCE_TAC `pc + 0x19a`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub stackpointer (word 88) /\
                        read RBX s = vm /\ read RBP s = ext /\
                        read RCX s = nx /\ read RDX s = ny /\
                        read R8 s = word_zx (kind_fn u) /\
                        read R9 s = word_zx (kind_fn v) /\
                        read R10 s = word_zx (kx:int32) /\
                        read R12 s = word_zx (u:int32) /\
                        read R13 s = word_zx (v:int32) /\
                        read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                        read R15 s = nodes /\
                        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                        read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                          (if has_app then word 1 else word 0) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 64))) s = nx /\
                        read (memory :> bytes64 (word_sub stackpointer (word 56))) s = ny /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read (memory :> bytes32 v1_out) s = v1 /\
                        read (memory :> bytes32 v2_out) s = v2 /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                        read (memory :> bytes64 ext) s = fn_deref /\
                        ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        ext_pair_stack_mem work t s /\
                        ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                        P_deref s` THEN
                  CONJ_TAC THENL [
                    MP_TAC (SPECL [`pc + 0x087`; `nx:int64`; `ny:int64`; `(kind_fn:int32->byte) (u:int32)`; `(kind_fn:int32->byte) (v:int32)`; `(val_fn:int32->int64) (u:int32)`]
                                  TCALC_X86_FR_VAR_KEY_X) THEN
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                      FIRST_ASSUM (fun th ->
                        if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                          let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                          STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (u:int32) < nnodes`)) THEN
                          STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (v:int32) < nnodes`))
                        else fail()) THEN
                      FOLD_NX_NY_TAC THEN
                      ASM_REWRITE_TAC[ARITH_RULE `(pc + 135) + 232 = pc + 367`] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (MATCH_MP_TAC BYTES_LOADED_EXT_FIND_RESIDUAL THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ARITH_TAC THEN NO_TAC);
                      SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                      SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                      ASM_REWRITE_TAC[ARITH_RULE `(pc + 135) + 275 = pc + 410`] THEN
                      FR_PRESERVE_ALL_TAC
                    ];
                    MP_TAC (SPECL [`pc + 0x087`; `ny:int64`; `(kind_fn:int32->byte) (v:int32)`; `(val_fn:int32->int64) (v:int32)`]
                                  TCALC_X86_FR_VAR_KEY_Y) THEN
                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                    REPEAT CONJ_TAC THENL [
                      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                      FIRST_ASSUM (fun th ->
                        if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                          let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                          STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (v:int32) < nnodes`))
                        else fail()) THEN
                      FOLD_NX_NY_TAC THEN
                      ASM_REWRITE_TAC[ARITH_RULE `(pc + 135) + 275 = pc + 410`] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (MATCH_MP_TAC BYTES_LOADED_EXT_FIND_RESIDUAL THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                      TRY (ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN ARITH_TAC THEN NO_TAC);
                      SAFE_SUBSUMED_MAYCHANGE_TAC;
                      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                      SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
                      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
                      ASM_REWRITE_TAC[ARITH_RULE `(pc + 135) + 310 = pc + 445`] THEN
                      FR_PRESERVE_ALL_TAC
                    ]
                  ]
                ];
                (* From pc + 0x1bd (pc_fr + 0x136): variable vs rigid-rigid *)
                ASM_CASES_TAC `~(kx:int32 = word 0xffffffff) \/ ~(ky:int32 = word 0xffffffff)` THENL [
                  (* At least one side is a variable -> record first residual pair, loop back *)
                  ASM_REWRITE_TAC[] THEN
                  ABBREV_TAC `v1':int32 = if ~(v1:int32 = word 0xffffffff) then v1
                                          else if ~(kx:int32 = word 0xffffffff) then kx else ky` THEN
                  ABBREV_TAC `v2':int32 = if ~(v1:int32 = word 0xffffffff) then v2
                                          else if ~(kx:int32 = word 0xffffffff) then ky else word 0xffffffff` THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x0ef`
                   `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                        read RSP s = word_sub stackpointer (word 88) /\
                        read RBX s = vm /\ read RBP s = ext /\
                        read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                        read R15 s = nodes /\
                        read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                        read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                          (if has_app then word 1 else word 0) /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        read (memory :> bytes32 v1_out) s = v1' /\
                        read (memory :> bytes32 v2_out) s = v2' /\
                        read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                        read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                        read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                        read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                        read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                        read (memory :> bytes64 ext) s = fn_deref /\
                        ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                        ext_pair_stack_mem work t s /\
                        ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                        P_deref s` THEN
                  CONJ_TAC THENL [
                    (* Step from pc+0x1bd -> pc+0x28f (+0x208) -> pc+0x0ef *)
                    (let FR_VAR_STORE_TAC =
                      ASM_CASES_TAC `v1:int32 = word 0xffffffff` THENL [
                        ASM_CASES_TAC `kx:int32 = word 0xffffffff` THENL [
                          (* kx = -1, ky != -1, v1 = -1 *)
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                          UNPACK_FR_NONOVERLAP_TAC THEN
                          ABBREV_TAC `pc_fr = pc + 0x087` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x136)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 310 = pc + 445`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--4) THEN
                          SUBGOAL_THEN `~(ky:int32 = word 0xffffffff)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--7) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (8--9) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (10--13) THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          UNABBREV_TAC "v1'" THEN UNABBREV_TAC "v2'" THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_EXT_BYTES_TAC;
                            EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
                            ALL_TAC
                          ] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (STACK_MAYCHANGE_TAC `104` THEN NO_TAC) THEN
                          TRY (FIRST_ASSUM (fun pth ->
                                if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                                  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                                  STACK_MAYCHANGE_TAC `104`
                                else fail()) THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                               TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                               PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                               FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                                 check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                               ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          TRY (MATCH_MP_TAC EXT_PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                               X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                               SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\ 4 * (2 * j + 1) + 4 <= 4 * val capwork`
                                 STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                          MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                          X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                          SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                          [SAFE_ARITH_TAC; ALL_TAC] THEN
                          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
                          (* kx != -1, v1 = -1 *)
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                          UNPACK_FR_NONOVERLAP_TAC THEN
                          ABBREV_TAC `pc_fr = pc + 0x087` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x136)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 310 = pc + 445`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--5) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (6--7) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (8--11) THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          UNABBREV_TAC "v1'" THEN UNABBREV_TAC "v2'" THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_EXT_BYTES_TAC;
                            EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
                            ALL_TAC
                          ] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (STACK_MAYCHANGE_TAC `104` THEN NO_TAC) THEN
                          TRY (FIRST_ASSUM (fun pth ->
                                if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                                  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                                  STACK_MAYCHANGE_TAC `104`
                                else fail()) THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                               TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                               PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                               FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                                 check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                               ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          TRY (MATCH_MP_TAC EXT_PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                               X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                               SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\ 4 * (2 * j + 1) + 4 <= 4 * val capwork`
                                 STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                               CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC THEN NO_TAC) THEN
                          MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                          X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                          SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                          [SAFE_ARITH_TAC; ALL_TAC] THEN
                          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
                        ];
                        (* v1 != -1: skip recording *)
                        ASM_CASES_TAC `kx:int32 = word 0xffffffff` THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                          ABBREV_TAC `pc_fr = pc + 0x087` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x136)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 310 = pc + 445`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--4) THEN
                          SUBGOAL_THEN `~(ky:int32 = word 0xffffffff)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--7) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          UNABBREV_TAC "v1'" THEN UNABBREV_TAC "v2'" THEN ASM_REWRITE_TAC[] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_EXT_BYTES_TAC;
                            EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
                            ALL_TAC
                          ] THEN FR_PRESERVE_ALL_TAC;
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                          ABBREV_TAC `pc_fr = pc + 0x087` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x136)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 310 = pc + 445`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--5) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          UNABBREV_TAC "v1'" THEN UNABBREV_TAC "v2'" THEN ASM_REWRITE_TAC[] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_EXT_BYTES_TAC;
                            EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
                            ALL_TAC
                          ] THEN FR_PRESERVE_ALL_TAC
                        ]
                      ] in
                    FR_VAR_STORE_TAC);
                    SIMP_HALTS_ASSUM_TAC "find_residual_halts_aux" THEN
                    FIRST_X_ASSUM (MP_TAC o SPECL
                      [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
                       `v1_out:int64`; `v2_out:int64`; `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`;
                       `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
                       `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                       `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                       `pgen:int32`; `t:(int32#int32)list`; `has_app:bool`; `v1':int32`; `v2':int32`;
                       `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                       `stackpointer:int64`; `returnaddress:int64`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                    ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                    ANTS_TAC THENL [SAFE_ARITH_TAC; FR_IH_DISCHARGE_TAC]
                  ];
                  (* Neither side is a var (kx = -1 /\ ky = -1): structural check + pairs_add + push children *)
                  SUBGOAL_THEN `kx:int32 = word 0xffffffff /\ ky:int32 = word 0xffffffff` STRIP_ASSUME_TAC THENL
                  [ASM_MESON_TAC[]; ALL_TAC] THEN
                  ASM_REWRITE_TAC[] THEN
                  ASM_CASES_TAC `~((kind_fn:int32->byte) (u:int32) = kind_fn (v:int32)) \/
                                 (~(kind_fn u = word 0:byte) /\ ~(kind_fn u = word 8:byte)) \/
                                 ~((val_fn:int32->int64) u = val_fn v) \/
                                 ~((nargs_fn:int32->int32) u = nargs_fn v)` THENL [
                    (* Structural clash -> return 1 via +0x259 -> +0x279 *)
                    ASM_REWRITE_TAC[FST; SND] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x300`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub stackpointer (word 88) /\
                          read RAX s = word 1 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          read (memory :> bytes32 v1_out) s = v1 /\
                          read (memory :> bytes32 v2_out) s = v2 /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                          ext_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
                    CONJ_TAC THENL [
                      (let CLASH_SETUP_TAC =
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                        FIRST_ASSUM (fun th ->
                          if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                            let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                            STRIP_ASSUME_TAC d THEN
                            STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (u:int32) < nnodes`)) THEN
                            STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (v:int32) < nnodes`))
                          else fail()) THEN
                          FOLD_NX_NY_TAC THEN
                        ABBREV_TAC `pc_fr = pc + 0x087` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x136)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 310 = pc + 445`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--4) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] in
                      let CLASH_FINISH_TAC =
                        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) in
                      let _ = CLASH_FINISH_TAC in
                      let FINISH_RET1_TAC n1 n2 =
                        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (n1--n2) THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        TRY_CONJS_TAC [
                          PRESERVE_EXT_BYTES_TAC;
                          EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`];
                          ALL_TAC
                        ] THEN
                        FR_PRESERVE_ALL_TAC in
                      ASM_CASES_TAC `(kind_fn:int32->byte) (u:int32) = kind_fn (v:int32)` THENL [
                        ASM_CASES_TAC `(kind_fn:int32->byte) (v:int32) = word 0:byte` THENL [
                          ASM_CASES_TAC `(val_fn:int32->int64) (u:int32) = val_fn (v:int32)` THENL [
                            SUBGOAL_THEN `~((nargs_fn:int32->int32) (u:int32) = nargs_fn (v:int32))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                            CLASH_SETUP_TAC THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--6) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (7--8) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (9--11) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (12--14) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            FINISH_RET1_TAC 15 16;
                            CLASH_SETUP_TAC THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--6) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (7--8) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (9--11) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            FINISH_RET1_TAC 12 13
                          ];
                          ASM_CASES_TAC `(kind_fn:int32->byte) (v:int32) = word 8:byte` THENL [
                            ASM_CASES_TAC `(val_fn:int32->int64) (u:int32) = val_fn (v:int32)` THENL [
                              SUBGOAL_THEN `~((nargs_fn:int32->int32) (u:int32) = nargs_fn (v:int32))` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                              CLASH_SETUP_TAC THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--6) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (7--8) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (9--10) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `8 < 256`] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (11--13) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (14--16) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              FINISH_RET1_TAC 17 18;
                              CLASH_SETUP_TAC THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--6) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (7--8) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (9--10) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `8 < 256`] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (11--13) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              FINISH_RET1_TAC 14 15
                            ];
                            CLASH_SETUP_TAC THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--6) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (7--8) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (9--10) THEN
                            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `8 < 256`] THEN
                            FINISH_RET1_TAC 11 12
                          ]
                        ];
                        CLASH_SETUP_TAC THEN
                        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--6) THEN
                        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        FINISH_RET1_TAC 7 8
                      ]);
                      FR_EPILOGUE_DISCHARGE_TAC
                    ];
                    (* Matching rigid constructors: call .Lext_pairs_add -> check rc -> push children *)
                    SUBGOAL_THEN
                      `(kind_fn:int32->byte) (u:int32) = kind_fn (v:int32) /\
                       (kind_fn u = word 0:byte \/ kind_fn u = word 8:byte) /\
                       (val_fn:int32->int64) u = val_fn v /\
                       (nargs_fn:int32->int32) u = nargs_fn v`
                      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
                    ASM_REWRITE_TAC[] THEN
                    ABBREV_TAC `pa = ext_pairs_add_spec mask pkey_fn pgen_fn pgen u v` THEN
                    ABBREV_TUPLE_TAC "pa" ["pa_rc"; "pkey'"; "pgen'"] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x212`
                     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                          read RSP s = word_sub stackpointer (word 88) /\
                          read RAX s = pa_rc /\
                          read RBX s = vm /\ read RBP s = ext /\
                          read R12 s = word_zx (u:int32) /\
                          read R13 s = word_zx (v:int32) /\
                          read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                          read R15 s = nodes /\
                          read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                          read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                            (if has_app then word 1 else word 0) /\
                          read (memory :> bytes64 (word_sub stackpointer (word 64))) s = nx /\
                          read (memory :> bytes64 (word_sub stackpointer (word 56))) s = ny /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          read (memory :> bytes32 v1_out) s = v1 /\
                          read (memory :> bytes32 v2_out) s = v2 /\
                          read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                          read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                          read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                          read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                          read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                          read (memory :> bytes64 ext) s = fn_deref /\
                          ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                          ext_pair_stack_mem work t s /\
                          ext_pairs_mem pairs mask pkey' pgen' s /\
                          P_deref s` THEN
                    CONJ_TAC THENL [
                      ENSURES_SEQUENCE_TAC `pc + 3`
                       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                            read RSP s = word_sub (stackpointer:int64) (word 96) /\
                            read (memory :> bytes64 (word_sub (stackpointer:int64) (word 96))) s = word (pc + 0x212) /\
                            read RDI s = vm /\ read ESI s = u /\ read EDX s = v /\
                            read RBX s = vm /\ read RBP s = ext /\
                            read R12 s = word_zx (u:int32) /\
                            read R13 s = word_zx (v:int32) /\
                            read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                            read R15 s = nodes /\
                            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                            read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                              (if has_app then word 1 else word 0) /\
                            read (memory :> bytes64 (word_sub stackpointer (word 64))) s = nx /\
                            read (memory :> bytes64 (word_sub stackpointer (word 56))) s = ny /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            read (memory :> bytes32 v1_out) s = v1 /\
                            read (memory :> bytes32 v2_out) s = v2 /\
                            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                            read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                            read (memory :> bytes64 ext) s = fn_deref /\
                            ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                            ext_pair_stack_mem work t s /\
                            ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                            P_deref s` THEN
                      CONJ_TAC THENL [
                        (let STEP_TO_PAIRS_TAC is_kind0 =
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                          UNPACK_FR_NONOVERLAP_TAC THEN
                          FIRST_ASSUM (fun th ->
                            if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                              let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                              STRIP_ASSUME_TAC d THEN
                              STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (u:int32) < nnodes`)) THEN
                              STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (v:int32) < nnodes`))
                            else fail()) THEN
                            FOLD_NX_NY_TAC THEN
                          ABBREV_TAC `pc_fr = pc + 0x087` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x136)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 310 = pc + 445`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--4) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (5--6) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_8_64_32; WORD_ZX_8_32_INJ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (7--8) THEN
                          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `0 < 256`] THEN
                          (if is_kind0 then
                             X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (9--11) THEN
                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (12--14) THEN
                             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (15--18)
                           else
                             X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (9--10) THEN
                             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_ZX_8_64_32; WORD_SUB_0; VAL_EQ_0; WORD_ZX_8_32_EQ_0; WORD_SUB_ZX_BYTE; WORD_SUB_ZX_BYTE_EQ; ARITH_RULE `8 < 256`] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (11--13) THEN
                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (14--16) THEN
                             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                             X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (17--20)) THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_EXT_BYTES_TAC;
                            EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
                            EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 395 = pc + 530`];
                            PRESERVE_REG32_TAC ESI;
                            PRESERVE_REG32_TAC EDX;
                            ALL_TAC
                          ] THEN FR_PRESERVE_ALL_TAC in
                        ASM_CASES_TAC `(kind_fn:int32->byte) (v:int32) = word 0:byte` THENL
                        [STEP_TO_PAIRS_TAC true;
                         SUBGOAL_THEN `(kind_fn:int32->byte) (v:int32) = word 8:byte` ASSUME_TAC THENL [ASM_MESON_TAC[]; STEP_TO_PAIRS_TAC false]]);
                        (* Call TCALC_X86_EXT_PAIRS_ADD_CORRECT *)
                        UNPACK_FR_NONOVERLAP_TAC THEN
                        MP_TAC (SPECL [`pc + 3`; `vm:int64`; `pairs:int64`; `mask:int64`;
                                       `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                                       `pgen:int32`; `u:int32`; `v:int32`;
                                       `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x212):int64`]
                                      TCALC_X86_EXT_PAIRS_ADD_CORRECT) THEN
                        ANTS_TAC THENL [
                          ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
                          REWRITE_TAC (stack_frame_rews `104`) THEN NONOVERLAPPING_TAC;
                          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                        ] THEN
                        REPEAT CONJ_TAC THENL [
                          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                          MATCH_MP_TAC BYTES_LOADED_EXT_PAIRS_ADD THEN ASM_REWRITE_TAC[];
                          SAFE_SUBSUMED_MAYCHANGE_TAC;
                          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN
                          BETA_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN BETA_TAC THEN STRIP_TAC THEN
                          NORM_STACK_ASSUMS_TAC THEN MAP_EVERY EXPAND_TAC ["pa_rc"; "pkey'"; "pgen'"; "pa"] THEN ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_EXT_BYTES_TAC THEN NO_TAC) THEN
                          TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (FIRST_ASSUM (fun pth ->
                                if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                                  MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                                  STACK_MAYCHANGE_TAC `104`
                                else fail()) THEN NO_TAC) THEN
                          TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                               TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                               PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                               FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                                 check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                               ASM_SIMP_TAC[] THEN NO_TAC) THEN
                          MATCH_MP_TAC EXT_PAIR_STACK_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                          X_GEN_TAC `j:num` THEN DISCH_TAC THEN
                          SUBGOAL_THEN `4 * (2 * j) + 4 <= 4 * val (capwork:int64) /\ 4 * (2 * j + 1) + 4 <= 4 * val capwork`
                            STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
                          CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
                        ]
                      ];
                      (* After pairs_add (+0x18b): test %rax,%rax; js epilogue; je loop; else push children *)
                      ASM_CASES_TAC `ival (pa_rc:int64) < &0` THENL [
                        ASM_REWRITE_TAC[FST; SND] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x300`
                         `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                              read RSP s = word_sub stackpointer (word 88) /\
                              read RAX s = pa_rc /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              read (memory :> bytes32 v1_out) s = v1 /\
                              read (memory :> bytes32 v2_out) s = v2 /\
                              read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                              ext_pairs_mem pairs mask pkey' pgen' s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                          ABBREV_TAC `pc_fr = pc + 0x087` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x18b)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 395 = pc + 530`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                          TRY_CONJS_TAC [
                            PRESERVE_EXT_BYTES_TAC;
                            EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`];
                            ALL_TAC
                          ] THEN
                          FR_PRESERVE_ALL_TAC;
                          FR_EPILOGUE_DISCHARGE_TAC
                        ];
                        ASM_REWRITE_TAC[] THEN
                        ASM_CASES_TAC `pa_rc:int64 = word 0` THENL [
                          ASM_REWRITE_TAC[] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x0ef`
                           `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                read RSP s = word_sub stackpointer (word 88) /\
                                read RBX s = vm /\ read RBP s = ext /\
                                read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                                read R15 s = nodes /\
                                read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                                read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                                  (if has_app then word 1 else word 0) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                read (memory :> bytes32 v1_out) s = v1 /\
                                read (memory :> bytes32 v2_out) s = v2 /\
                                read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                read (memory :> bytes64 ext) s = fn_deref /\
                                ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                ext_pair_stack_mem work t s /\
                                ext_pairs_mem pairs mask pkey' pgen' s /\
                                P_deref s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                            ABBREV_TAC `pc_fr = pc + 0x087` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x18b)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 395 = pc + 530`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC [3] THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                            TRY_CONJS_TAC [
                              PRESERVE_EXT_BYTES_TAC;
                              EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
                              ALL_TAC
                            ] THEN FR_PRESERVE_ALL_TAC;
                            SIMP_HALTS_ASSUM_TAC "find_residual_halts_aux" THEN
                            FIRST_X_ASSUM (MP_TAC o SPECL
                              [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
                               `v1_out:int64`; `v2_out:int64`; `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`;
                               `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
                               `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                               `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                               `pgen:int32`; `t:(int32#int32)list`; `has_app:bool`; `v1:int32`; `v2:int32`;
                               `pkey':int64->int64`; `pgen':int64->int32`;
                               `stackpointer:int64`; `returnaddress:int64`;
                               `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                            ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                            ANTS_TAC THENL [SAFE_ARITH_TAC; FR_IH_DISCHARGE_TAC]
                          ];
                          (* pa_rc > 0: check nargs = 0, check capwork, then push children *)
                          ASM_REWRITE_TAC[] THEN
                          ASM_CASES_TAC `(nargs_fn:int32->int32) (v:int32) = word 0` THENL [
                            ASM_REWRITE_TAC[] THEN
                            ENSURES_SEQUENCE_TAC `pc + 0x0ef`
                             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                  read RSP s = word_sub stackpointer (word 88) /\
                                  read RBX s = vm /\ read RBP s = ext /\
                                  read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                                  read R15 s = nodes /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                                    (if has_app then word 1 else word 0) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  read (memory :> bytes32 v1_out) s = v1 /\
                                  read (memory :> bytes32 v2_out) s = v2 /\
                                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                  read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                  read (memory :> bytes64 ext) s = fn_deref /\
                                  ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                  ext_pair_stack_mem work t s /\
                                  ext_pairs_mem pairs mask pkey' pgen' s /\
                                  P_deref s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                              FIRST_ASSUM (fun th ->
                                if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                                  let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                                  STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (u:int32) < nnodes`))
                                else fail()) THEN
                                FOLD_NX_NY_TAC THEN
                              ABBREV_TAC `pc_fr = pc + 0x087` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x18b)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 395 = pc + 530`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC [3] THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (4--8) THEN
                              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_WORD_0] THEN
                              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                              TRY_CONJS_TAC [
                                PRESERVE_EXT_BYTES_TAC;
                                EXPAND_TAC "pc_fr" THEN WORD_PC_TAC;
                                ALL_TAC
                              ] THEN FR_PRESERVE_ALL_TAC;
                              SIMP_HALTS_ASSUM_TAC "find_residual_halts_aux" THEN
                              FIRST_X_ASSUM (MP_TAC o SPECL
                                [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
                                 `v1_out:int64`; `v2_out:int64`; `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`;
                                 `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
                                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                                 `pgen:int32`; `t:(int32#int32)list`; `has_app:bool`; `v1:int32`; `v2:int32`;
                                 `pkey':int64->int64`; `pgen':int64->int32`;
                                 `stackpointer:int64`; `returnaddress:int64`;
                                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                              ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                              ANTS_TAC THENL [SAFE_ARITH_TAC; FR_IH_DISCHARGE_TAC]
                            ];
                            (* nargs > 0: check capwork < 2*len + 2*nargs *)
                            ASM_REWRITE_TAC[] THEN
                            SUBGOAL_THEN `val (word_add (word (2 * LENGTH (t:(int32#int32)list)):int64)
                                                        (word (2 * val (word_zx ((nargs_fn:int32->int32) (v:int32)):int64)))) =
                                          2 * LENGTH t + 2 * val (nargs_fn v)` ASSUME_TAC THENL
                            [MP_TAC (SPECL [`LENGTH (t:(int32#int32)list)`; `val ((nargs_fn:int32->int32) (v:int32))`; `capwork:int64`]
                                           EXT_FR_WORK_CAP_CMP) THEN
                             REWRITE_TAC[WORD_VAL] THEN ANTS_TAC THENL
                             [MP_TAC (ISPEC `(nargs_fn:int32->int32) (v:int32)` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN SAFE_ARITH_TAC;
                              SIMP_TAC[]]; ALL_TAC] THEN
                            ASM_CASES_TAC `val (capwork:int64) < 2 * LENGTH (t:(int32#int32)list) + 2 * val ((nargs_fn:int32->int32) (v:int32))` THENL [
                              (* Need work grow (-3) *)
                              ASM_REWRITE_TAC[FST; SND] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x300`
                               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                    read RSP s = word_sub stackpointer (word 88) /\
                                    read RAX s = word 0xfffffffffffffffd /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    read (memory :> bytes32 v1_out) s = v1 /\
                                    read (memory :> bytes32 v2_out) s = v2 /\
                                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                    ext_pairs_mem pairs mask pkey' pgen' s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                                FIRST_ASSUM (fun th ->
                                  if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                                    let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                                    STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (u:int32) < nnodes`))
                                  else fail()) THEN
                                  FOLD_NX_NY_TAC THEN
                                ABBREV_TAC `pc_fr = pc + 0x087` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x18b)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 395 = pc + 530`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC [3] THEN
                                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (4--8) THEN
                                RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (9--11) THEN
                                RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; ARITH_RULE `!a b. ~(a < b \/ a = b) <=> b < a`] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (12--13) THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                TRY_CONJS_TAC [
                                  PRESERVE_EXT_BYTES_TAC;
                                  EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`];
                                  ALL_TAC
                                ] THEN
                                FR_PRESERVE_ALL_TAC;
                                FR_EPILOGUE_DISCHARGE_TAC
                              ];
                              (* Room in work: setup + TCALC_X86_FR_PUSH_CHILDREN + IH *)
                              ASM_REWRITE_TAC[] THEN
                              ABBREV_TAC `ps' = ext_push_pair_children_rec argv_fn (args_fn (u:int32)) (args_fn (v:int32)) 0 (val ((nargs_fn:int32->int32) (v:int32))) t` THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x0ef`
                               `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                    read RSP s = word_sub stackpointer (word 88) /\
                                    read RBX s = vm /\ read RBP s = ext /\
                                    read R14 s = word (2 * LENGTH ps') /\
                                    read R15 s = nodes /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                                      (if has_app then word 1 else word 0) /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    read (memory :> bytes32 v1_out) s = v1 /\
                                    read (memory :> bytes32 v2_out) s = v2 /\
                                    read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                    read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                    read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                    read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                    read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                    read (memory :> bytes64 ext) s = fn_deref /\
                                    ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                    ext_pair_stack_mem work ps' s /\
                                    ext_pairs_mem pairs mask pkey' pgen' s /\
                                    P_deref s` THEN
                              CONJ_TAC THENL [
                                ENSURES_SEQUENCE_TAC `pc + 0x25b`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                                      read RSP s = word_sub stackpointer (word 88) /\
                                      read RBX s = vm /\ read RBP s = ext /\
                                      read R8 s = word_zx ((nargs_fn:int32->int32) (v:int32)) /\
                                      read R9 s = word_zx (args_fn u) /\
                                      read R10 s = word_zx (args_fn v) /\
                                      read RCX s = argv /\ read R11 s = work /\
                                      read RSI s = word 0 /\
                                      read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                                      read R15 s = nodes /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 72))) s =
                                        (if has_app then word 1 else word 0) /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      read (memory :> bytes32 v1_out) s = v1 /\
                                      read (memory :> bytes32 v2_out) s = v2 /\
                                      read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                                      read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                                      read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                                      read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                                      read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                                      read (memory :> bytes64 ext) s = fn_deref /\
                                      ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                                      ext_pair_stack_mem work t s /\
                                      ext_pairs_mem pairs mask pkey' pgen' s /\
                                      P_deref s` THEN
                                CONJ_TAC THENL [
                                  ENSURES_INIT_TAC "s0" THEN
                                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
                                  FIRST_ASSUM (fun th ->
                                    if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                                      let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                                      STRIP_ASSUME_TAC d THEN
                                      STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (u:int32) < nnodes`)) THEN
                                      STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (v:int32) < nnodes`))
                                    else fail()) THEN
                                    FOLD_NX_NY_TAC THEN
                                  ABBREV_TAC `pc_fr = pc + 0x087` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x18b)`
                                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 395 = pc + 530`]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; EXT_BIT_63_EQ_IVAL_LT_0] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC [3] THEN
                                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (4--8) THEN
                                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_AND_IDEM32; VAL_EQ_0] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (9--11) THEN
                                  RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; ARITH_RULE `!a b. ~(a < b \/ a = b) <=> b < a`] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (12--16) THEN
                                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                  TRY_CONJS_TAC [
                                    PRESERVE_EXT_BYTES_TAC;
                                    EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 468 = pc + 603`];
                                    ALL_TAC
                                  ] THEN FR_PRESERVE_ALL_TAC;
                                  (* Invoke TCALC_X86_FR_PUSH_CHILDREN *)
                                  UNPACK_FR_NONOVERLAP_TAC THEN
                                  MP_TAC (SPECL [`val ((nargs_fn:int32->int32) (v:int32))`; `pc + 0x087`; `argv:int64`; `work:int64`;
                                                 `argv_fn:int32->int32`; `nargv:num`; `capwork:int64`;
                                                 `(args_fn:int32->int32) (u:int32)`; `(args_fn:int32->int32) (v:int32)`; `(nargs_fn:int32->int32) (v:int32)`;
                                                 `0`; `t:(int32#int32)list`]
                                                TCALC_X86_FR_PUSH_CHILDREN) THEN
                                  ANTS_TAC THENL [
                                    ASM_REWRITE_TAC[ADD_CLAUSES] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (UNDISCH_TAC `~((nargs_fn:int32->int32) (v:int32) = word 0)` THEN
                                         REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ARITH_TAC THEN NO_TAC) THEN
                                    TRY (FIRST_ASSUM (fun th ->
                                      if is_forall (concl th) &&
                                         can (find_term ((=) `args_fn:int32->int32`)) (concl th) &&
                                         can (find_term ((=) `(<=):num->num->bool`)) (concl th) then
                                        ((MATCH_MP_TAC th ORELSE
                                          (REWRITE_TAC[GSYM (ASSUME `(nargs_fn:int32->int32) (u:int32) = nargs_fn (v:int32)`)] THEN
                                           MATCH_MP_TAC th)) THEN
                                         ASM_REWRITE_TAC[] THEN TRY (ASM_MESON_TAC[]))
                                      else fail()) THEN NO_TAC) THEN
                                    TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
                                    NONOVERLAPPING_TAC;
                                    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                                  ] THEN
                                  REPEAT CONJ_TAC THENL [
                                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                                    ASM_REWRITE_TAC[ARITH_RULE `(pc + 135) + 468 = pc + 603`] THEN
                                    CONJ_TAC THENL [
                                      MATCH_MP_TAC BYTES_LOADED_EXT_FIND_RESIDUAL THEN ASM_REWRITE_TAC[];
                                      FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                                        check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                                      SIMP_TAC[]
                                    ];
                                    SAFE_SUBSUMED_MAYCHANGE_TAC;
                                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                                    ASM_REWRITE_TAC[ARITH_RULE `(pc + 135) + 104 = pc + 239`] THEN
                                    TRY_CONJS_TAC [
                                      PRESERVE_EXT_BYTES_TAC;
                                      PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                                      PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                                      PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[];
                                      EXPAND_TAC "ps'" THEN REWRITE_TAC[LENGTH_EXT_PUSH_PAIR_CHILDREN_REC];
                                      ALL_TAC
                                    ] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (EXPAND_TAC "ps'" THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                    TRY (FIRST_ASSUM (fun pth ->
                                          if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                                            MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                                            STACK_MAYCHANGE_TAC `104`
                                          else fail()) THEN NO_TAC) THEN
                                    TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
                                         TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
                                         PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                                         FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
                                           check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
                                         ASM_SIMP_TAC[] THEN NO_TAC) THEN
                                    MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
                                    X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
                                    SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
                                    [SAFE_ARITH_TAC; ALL_TAC] THEN
                                    CONJ_TAC THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC
                                  ]
                                ];
                                (* Apply IH on ps' *)
                                SIMP_HALTS_ASSUM_TAC "find_residual_halts_aux" THEN
                                FIRST_X_ASSUM (MP_TAC o SPECL
                                  [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
                                   `v1_out:int64`; `v2_out:int64`; `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`;
                                   `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
                                   `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                                   `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                                   `pgen:int32`; `ps':(int32#int32)list`; `has_app:bool`; `v1:int32`; `v2:int32`;
                                   `pkey':int64->int64`; `pgen':int64->int32`;
                                   `stackpointer:int64`; `returnaddress:int64`;
                                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
                                ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
                                ANTS_TAC THENL [
                                  EXPAND_TAC "ps'" THEN
                                  REWRITE_TAC[LENGTH_EXT_PUSH_PAIR_CHILDREN_REC] THEN
                                  CONJ_TAC THENL [
                                    MATCH_MP_TAC EXT_ALL_PUSH_PAIR_CHILDREN THEN ASM_REWRITE_TAC[] THEN
                                    X_GEN_TAC `i:num` THEN STRIP_TAC THEN CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[ADD_CLAUSES] THEN
                                    SUBGOAL_THEN `val ((args_fn:int32->int32) (u:int32)) + val ((nargs_fn:int32->int32) (v:int32)) <= nargv /\
                                                  val ((args_fn:int32->int32) (v:int32)) + val ((nargs_fn:int32->int32) (v:int32)) <= nargv`
                                      STRIP_ASSUME_TAC THENL
                                    [CONJ_TAC THEN FIRST_ASSUM (fun th ->
                                       if is_forall (concl th) &&
                                          can (find_term ((=) `args_fn:int32->int32`)) (concl th) &&
                                          can (find_term ((=) `(<=):num->num->bool`)) (concl th) then
                                         ((MATCH_MP_TAC th ORELSE
                                           (REWRITE_TAC[GSYM (ASSUME `(nargs_fn:int32->int32) (u:int32) = nargs_fn (v:int32)`)] THEN
                                            MATCH_MP_TAC th)) THEN
                                          ASM_REWRITE_TAC[] THEN TRY (ASM_MESON_TAC[]))
                                       else fail()); ALL_TAC] THEN
                                    CONJ_TAC THEN FIRST_ASSUM (fun th ->
                                      if is_forall (concl th) && can (find_term ((=) `argv_fn:int32->int32`)) (concl th) then
                                        MATCH_MP_TAC th THEN
                                        SUBGOAL_THEN `val ((args_fn:int32->int32) (u:int32)) + i < 2 EXP 32 /\ val ((args_fn:int32->int32) (v:int32)) + i < 2 EXP 32`
                                          STRIP_ASSUME_TAC THENL [SAFE_ARITH_TAC; ASM_SIMP_TAC[EXT_WORD_ADD_32_LT] THEN SAFE_ARITH_TAC]
                                      else fail());
                                    SAFE_ARITH_TAC
                                  ];
                                  FR_IH_DISCHARGE_TAC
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
            ];
            (* HAS_APPLY bit set -> set has_app = 1 at [sp+0x10] and jump back to pc + 0x0ef *)
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0ef`
             `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read RBP s = ext /\
                  read R14 s = word (2 * LENGTH (t:(int32#int32)list)) /\
                  read R15 s = nodes /\
                  read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
                  read (memory :> bytes32 (word_sub stackpointer (word 72))) s = word 1 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read (memory :> bytes32 v1_out) s = v1 /\
                  read (memory :> bytes32 v2_out) s = v2 /\
                  read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                  read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                  read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                  read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                  read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
                  read (memory :> bytes64 ext) s = fn_deref /\
                  ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                  ext_pair_stack_mem work t s /\
                  ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                  P_deref s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
              UNPACK_FR_NONOVERLAP_TAC THEN
              UNPACK_FR_UV_NONOVERLAP_TAC THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
                  let d = REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC d THEN
                  STRIP_ASSUME_TAC (MP (SPEC `u:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (u:int32) < nnodes`)) THEN
                  STRIP_ASSUME_TAC (MP (SPEC `v:int32` (CONJUNCT1 (CONJUNCT2 (CONJUNCT2 d)))) (ASSUME `val (v:int32) < nnodes`))
                else fail()) THEN
                FOLD_NX_NY_TAC THEN
              ABBREV_TAC `pc_fr = pc + 0x087` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_fr + 0x0a6)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 166 = pc + 301`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (3--12) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[EXT_NODE_OFFSET_40; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32]) THEN
              FOLD_NX_NY_TAC THEN
              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (13--16) THEN
              RESOLVE_RIP_TAC[EXT_FR_OR_BYTE_64; EXT_FR_FLAGS_OR_SIMP; WORD_SUBWORD_ZX32; VAL_EQ_0; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (17--18) THEN
              ENSURES_FINAL_STATE_TAC THEN
              RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN
              ASM_REWRITE_TAC (stack_frame_rews `104`) THEN
              TRY_CONJS_TAC [
                PRESERVE_EXT_BYTES_TAC;
                EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 104 = pc + 239`];
                ALL_TAC
              ] THEN
              FR_PRESERVE_ALL_TAC;
              SIMP_HALTS_ASSUM_TAC "find_residual_halts_aux" THEN
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
                 `v1_out:int64`; `v2_out:int64`; `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`;
                 `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
                 `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
                 `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
                 `pgen:int32`; `t:(int32#int32)list`; `T`; `v1:int32`; `v2:int32`;
                 `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
              ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; COND_CLAUSES] THEN
              ANTS_TAC THENL [
                SAFE_ARITH_TAC;
                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                  SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
                ]
              ]
            ]
          ]
        ]
      ]
    ]
  ]);;

(* Full entry-to-ret specification of tcalc_x86_find_residual (off=0x087, 648B). *)
let TCALC_X86_FIND_RESIDUAL_CORRECT = prove
 (`!pc vm ext nodes argv work pairs v1_out v2_out
    nnodes nargv capwork mask fn_deref deref_f P_deref
    kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
    pairgen nsteps a b pkey_fn pgen_fn
    stackpointer returnaddress rbx0 rbp0 r12_0 r13_0 r14_0 r15_0.
      (~(word_add pairgen (word 1):int32 = word 0) /\ 2 <= val capwork
       ==> find_residual_halts_aux nsteps deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
             capwork mask (word_add pairgen (word 1)) [(a, b)] F (word 0xffffffff) (word 0xffffffff) pkey_fn pgen_fn) /\
      ext_deref_contract fn_deref vm nnodes deref_f P_deref /\
      (!s s'. fr_write_frame stackpointer vm work pairs v1_out v2_out capwork mask s s'
              ==> P_deref s ==> P_deref s') /\
      (!t:int32. val t < nnodes ==> val (deref_f t) < nnodes) /\
      (!u:int32. val u < nnodes /\ (kind_fn u = word 0 \/ kind_fn u = word 8)
                 ==> val (args_fn u) + val (nargs_fn u) <= nargv) /\
      (!j:int32. val j < nargv ==> val (argv_fn j) < nnodes) /\
      val a < nnodes /\ val b < nnodes /\
      val capwork < 2 EXP 62 /\
      4 * val capwork <= 2 EXP 64 /\
      16 * (val mask + 1) <= 2 EXP 64 /\
      nnodes < 2 EXP 32 /\
      nargv < 2 EXP 32 /\
      40 * nnodes <= 2 EXP 64 /\
      4 * nargv <= 2 EXP 64 /\
      find_residual_nonoverlap pc vm ext nodes argv work pairs v1_out v2_out
                               nnodes nargv capwork mask stackpointer
      ==> ensures x86
            (\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
                 read RIP s = word (pc + 0x087) /\
                 read RSP s = stackpointer /\
                 read (memory :> bytes64 stackpointer) s = returnaddress /\
                 read RDI s = vm /\ read RSI s = ext /\
                 read EDX s = a /\ read ECX s = b /\
                 read R8 s = v1_out /\ read R9 s = v2_out /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 read (memory :> bytes64 (word_add vm (word 48))) s = work /\
                 read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
                 read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
                 read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
                 read (memory :> bytes64 ext) s = fn_deref /\
                 ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
                 ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
                 P_deref s)
            (\s. let res = find_residual_spec deref_f kind_fn flags_fn nargs_fn args_fn val_fn argv_fn
                             capwork mask pairgen nsteps a b pkey_fn pgen_fn in
                 read RIP s = returnaddress /\
                 read RSP s = word_add stackpointer (word 8) /\
                 read RAX s = FST res /\
                 read RBX s = rbx0 /\ read RBP s = rbp0 /\
                 read R12 s = r12_0 /\ read R13 s = r13_0 /\
                 read R14 s = r14_0 /\ read R15 s = r15_0 /\
                 read (memory :> bytes32 (word_add vm (word 172))) s = FST (SND res) /\
                 read (memory :> bytes32 v1_out) s = FST (SND (SND res)) /\
                 read (memory :> bytes32 v2_out) s = FST (SND (SND (SND res))) /\
                 ext_pairs_mem pairs mask (FST (SND (SND (SND (SND res))))) (SND (SND (SND (SND (SND res))))) s)
            (fr_write_frame stackpointer vm work pairs v1_out v2_out capwork mask)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[find_residual_spec; LET_DEF; LET_END_DEF; fr_write_frame; SOME_FLAGS] THEN
  STRIP_TAC THEN
  ABBREV_TAC `pgen:int32 = word_add (pairgen:int32) (word 1)` THEN
  let ENTRY_EPILOGUE_TAC =
    MP_TAC (SPECL [`pc + 0x087`; `stackpointer:int64`; `returnaddress:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                  TCALC_X86_FR_EPILOGUE) THEN
    DISCH_THEN (fun th ->
      W (fun (_, w) ->
        let pre = lhand (rator w) in
        let rv = find_term (fun t -> is_eq t && lhs t = `read RAX s`) pre in
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL (SPEC (rhs rv) th)))) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`] THEN
      MATCH_MP_TAC BYTES_LOADED_EXT_FIND_RESIDUAL THEN ASM_REWRITE_TAC[];
      SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `read memory s1 = read memory s0` ASSUME_TAC THENL
      [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
      RULE_ASSUM_TAC (REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
      ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
      MATCH_MP_TAC EXT_PAIRS_MEM_EQ_MEM THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[]
    ] in
  ASM_CASES_TAC `pgen:int32 = word 0` THENL [
    (* pairgen wrapped to 0 -> return -5 *)
    ASM_REWRITE_TAC[FST; SND] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x300`
     `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RAX s = word 0xfffffffffffffffb /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          read (memory :> bytes32 (word_add vm (word 172))) s = pairgen /\
          read (memory :> bytes32 v1_out) s = word 0xffffffff /\
          read (memory :> bytes32 v2_out) s = word 0xffffffff /\
          ext_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
      UNPACK_FR_NONOVERLAP_TAC THEN
      ABBREV_TAC `pc_fr = pc + 0x087` THEN
      X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--17) THEN
      RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_0; VAL_EQ_0] THEN
      X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (18--19) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY_CONJS_TAC [
        PRESERVE_EXT_BYTES_TAC;
        EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`];
        ALL_TAC
      ] THEN
      REPEAT CONJ_TAC THEN
      TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY (STACK_MAYCHANGE_TAC `104` THEN NO_TAC) THEN
      MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
      SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
      [SAFE_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
      ENTRY_EPILOGUE_TAC
    ];
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `val (capwork:int64) < 2` THENL [
      (* capwork < 2 -> return -3 *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x300`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RAX s = word 0xfffffffffffffffd /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
            read (memory :> bytes32 v1_out) s = word 0xffffffff /\
            read (memory :> bytes32 v2_out) s = word 0xffffffff /\
            ext_pairs_mem pairs mask pkey_fn pgen_fn s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
        UNPACK_FR_NONOVERLAP_TAC THEN
        ABBREV_TAC `pc_fr = pc + 0x087` THEN
        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--17) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_0; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (18--20) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `2 MOD 2 EXP 64 = 2`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (21--22) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        TRY_CONJS_TAC [
          PRESERVE_EXT_BYTES_TAC;
          EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 633 = pc + 768`];
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (STACK_MAYCHANGE_TAC `104` THEN NO_TAC) THEN
        MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
        SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
        [SAFE_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
        ENTRY_EPILOGUE_TAC
      ];
      (* Normal entry: push (a, b) into work[0..1], set r14 = 2, r15 = nodes, jump to loop *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0ef`
       `\s. bytes_loaded s (word pc) tcalc_x86_ext_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\ read RBP s = ext /\
            read R14 s = word (2 * LENGTH [(a:int32, b:int32)]) /\
            read R15 s = nodes /\
            read (memory :> bytes64 (word_sub stackpointer (word 88))) s = v1_out /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = v2_out /\
            read (memory :> bytes32 (word_sub stackpointer (word 72))) s = word 0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            read (memory :> bytes32 v1_out) s = word 0xffffffff /\
            read (memory :> bytes32 v2_out) s = word 0xffffffff /\
            read (memory :> bytes64 (word_add vm (word 48))) s = work /\
            read (memory :> bytes64 (word_add vm (word 104))) s = pairs /\
            read (memory :> bytes64 (word_add vm (word 128))) s = capwork /\
            read (memory :> bytes64 (word_add vm (word 152))) s = mask /\
            read (memory :> bytes32 (word_add vm (word 172))) s = pgen /\
            read (memory :> bytes64 ext) s = fn_deref /\
            ext_dag_ro_mem vm nodes argv nnodes nargv kind_fn flags_fn nargs_fn args_fn val_fn argv_fn s /\
            ext_pair_stack_mem work [(a, b)] s /\
            ext_pairs_mem pairs mask pkey_fn pgen_fn s /\
            P_deref s` THEN
      CONJ_TAC THENL [
        GHOST_INTRO_TAC `rdx_v:int64` `read RDX` THEN
        GHOST_INTRO_TAC `rcx_v:int64` `read RCX` THEN
        ENSURES_INIT_TAC "s0" THEN
        EXTRACT_REG32_TAC `read EDX s0` EDX `read RDX s0` THEN
        EXTRACT_REG32_TAC `read ECX s0` ECX `read RCX s0` THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_EXT_FIND_RESIDUAL) THEN
        UNPACK_FR_NONOVERLAP_TAC THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `ext_dag_ro_mem`)) (concl th) then
            STRIP_ASSUME_TAC (REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] th)
          else fail()) THEN
        SUBGOAL_THEN `8 <= 4 * val (capwork:int64)` ASSUME_TAC THENL [SAFE_ARITH_TAC; ALL_TAC] THEN
        ABBREV_TAC `pc_fr = pc + 0x087` THEN
        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (1--17) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_0; VAL_EQ_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (18--20) THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD; DIMINDEX_64; ARITH_RULE `2 MOD 2 EXP 64 = 2`] THEN
        X86_STEPS_NORM_TAC TCALC_X86_FIND_RESIDUAL_EXEC (21--25) THEN
        ENSURES_FINAL_STATE_TAC THEN
        ASM_REWRITE_TAC[LENGTH; ARITH_RULE `2 * SUC 0 = 2`; WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
        TRY_CONJS_TAC [
          PRESERVE_EXT_BYTES_TAC;
          EXPAND_TAC "pc_fr" THEN REWRITE_TAC[ARITH_RULE `(pc + 135) + 104 = pc + 239`];
          ALL_TAC
        ] THEN
        REPEAT CONJ_TAC THEN
        TRY (RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY (STACK_MAYCHANGE_TAC `104` THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun pth ->
              if can (find_term ((=) `P_deref:x86state->bool`)) (concl pth) && is_forall (concl pth) then
                MATCH_MP_TAC (REWRITE_RULE[IMP_IMP] pth) THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS] THEN
                STACK_MAYCHANGE_TAC `104`
              else fail()) THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ext_dag_ro_mem; LET_DEF; LET_END_DEF] THEN REPEAT CONJ_TAC THEN
             TRY (X_GEN_TAC `w:int32` THEN DISCH_TAC THEN REPEAT CONJ_TAC) THEN
             RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
             FIRST_ASSUM (MP_TAC o REWRITE_RULE[ext_dag_ro_mem; LET_DEF; LET_END_DEF] o
               check (fun th -> can (find_term ((=) `ext_dag_ro_mem`)) (concl th))) THEN
             STRIP_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
        TRY (REWRITE_TAC[ext_pair_stack_mem; LENGTH; ARITH_RULE `!j. j < SUC 0 <=> j = 0`] THEN
             X_GEN_TAC `j:num` THEN DISCH_THEN SUBST1_TAC THEN
             REWRITE_TAC[REVERSE; APPEND; EL; HD; FST; SND; MULT_CLAUSES; ADD_CLAUSES;
                         ARITH_RULE `4 * 0 = 0`; ARITH_RULE `4 * 1 = 4`; WORD_ADD_0] THEN
             ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        MATCH_MP_TAC EXT_PAIRS_MEM_PRESERVED THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `sl:int64` THEN DISCH_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
        SUBGOAL_THEN `16 * val (sl:int64) + 16 <= 16 * (val (mask:int64) + 1)` ASSUME_TAC THENL
        [SAFE_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE (stack_frame_rews `104`)) THEN REWRITE_TAC (stack_frame_rews `104`) THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC;
        (* Invoke TCALC_X86_FR_LOOP *)
        MP_TAC (SPECL
          [`nsteps:num`; `pc:num`; `vm:int64`; `ext:int64`; `nodes:int64`; `argv:int64`; `work:int64`; `pairs:int64`;
           `v1_out:int64`; `v2_out:int64`; `nnodes:num`; `nargv:num`; `capwork:int64`; `mask:int64`;
           `fn_deref:int64`; `deref_f:int32->int32`; `P_deref:x86state->bool`;
           `kind_fn:int32->byte`; `flags_fn:int32->byte`; `nargs_fn:int32->int32`;
           `args_fn:int32->int32`; `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `pgen:int32`; `[(a:int32, b:int32)]`; `F`; `word 0xffffffff:int32`; `word 0xffffffff:int32`;
           `pkey_fn:int64->int64`; `pgen_fn:int64->int32`;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
          TCALC_X86_FR_LOOP) THEN
        ASM_REWRITE_TAC[fr_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF; ALL; LENGTH; FST; SND; COND_CLAUSES] THEN
        ANTS_TAC THENL [
          CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN SAFE_ARITH_TAC;
          DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN ASM_REWRITE_TAC[LENGTH; COND_CLAUSES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
            SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
            REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          ]
        ]
      ]
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_FIND_RESIDUAL_CORRECT (off=0x087, 648B)\n%!";;
