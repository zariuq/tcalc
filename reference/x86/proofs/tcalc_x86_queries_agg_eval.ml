(* ========================================================================= *)
(* HOL Light machine-code verification of tcalc_x86_agg_eval                 *)
(* in build/tcalc_x86_queries.o                                              *)
(*   - Slice 8: tcalc_x86_agg_eval [0x04a3 .. 0x077f) (732 bytes)            *)
(* ========================================================================= *)

let tcalc_x86_agg_eval_mc =
  assert_elf_slice "tcalc_x86_agg_eval_mc" tcalc_x86_core_object 0x04a3
[
  0x53; 0x55; 0x41; 0x54; 0x41; 0x55; 0x41; 0x56; 0x41; 0x57; 0x48; 0x83; 0xec; 0x28; 0x48; 0x89;
  0xfb; 0x48; 0x89; 0xf5; 0x49; 0x89; 0xd4; 0x48; 0xc7; 0x44; 0x24; 0x08; 0x00; 0x00; 0x00; 0x00;
  0x48; 0xc7; 0x44; 0x24; 0x10; 0x00; 0x00; 0x00; 0x00; 0xc7; 0x44; 0x24; 0x18; 0x00; 0x00; 0x00;
  0x00; 0xc7; 0x44; 0x24; 0x1c; 0x00; 0x00; 0x00; 0x00; 0x41; 0x8b; 0x44; 0x24; 0x0c; 0x89; 0x44;
  0x24; 0x20; 0x83; 0xf8; 0x04; 0x75; 0x2f; 0x49; 0x8b; 0x4c; 0x24; 0x30; 0x48; 0x85; 0xc9; 0x74;
  0x25; 0x48; 0x8b; 0x7d; 0x38; 0x48; 0x85; 0xff; 0x0f; 0x84; 0x5f; 0x02; 0x00; 0x00; 0x48; 0x3b;
  0x4d; 0x40; 0x0f; 0x87; 0x55; 0x02; 0x00; 0x00; 0x31; 0xc0; 0xc6; 0x04; 0x07; 0x00; 0x48; 0xff;
  0xc0; 0x48; 0x39; 0xc8; 0x72; 0xf4; 0x44; 0x8b; 0xab; 0xb8; 0x00; 0x00; 0x00; 0x41; 0x83; 0xfd;
  0xff; 0x0f; 0x84; 0xa8; 0x01; 0x00; 0x00; 0x48; 0x89; 0xdf; 0xe8; 0xd1; 0xfa; 0xff; 0xff; 0x85;
  0xc0; 0x0f; 0x84; 0x1d; 0x02; 0x00; 0x00; 0x44; 0x89; 0xe8; 0x4c; 0x8d; 0x3c; 0x80; 0x49; 0xc1;
  0xe7; 0x03; 0x4c; 0x03; 0x7b; 0x58; 0x41; 0x8b; 0x4c; 0x24; 0x04; 0x83; 0xf9; 0xff; 0x74; 0x0a;
  0x41; 0x3b; 0x4f; 0x10; 0x0f; 0x85; 0x5d; 0x01; 0x00; 0x00; 0x48; 0x89; 0xdf; 0x48; 0x89; 0xee;
  0x4c; 0x89; 0xe2; 0x44; 0x89; 0xe9; 0xe8; 0x66; 0xfc; 0xff; 0xff; 0x48; 0x85; 0xc0; 0x0f; 0x88;
  0xf9; 0x01; 0x00; 0x00; 0x83; 0xf8; 0x00; 0x0f; 0x84; 0x3a; 0x01; 0x00; 0x00; 0x83; 0xf8; 0x02;
  0x0f; 0x84; 0xbc; 0x01; 0x00; 0x00; 0x83; 0xf8; 0x03; 0x0f; 0x84; 0x20; 0x01; 0x00; 0x00; 0x48;
  0xff; 0x44; 0x24; 0x10; 0x8b; 0x44; 0x24; 0x20; 0x83; 0xf8; 0x00; 0x0f; 0x84; 0x16; 0x01; 0x00;
  0x00; 0x83; 0xf8; 0x04; 0x0f; 0x84; 0xa5; 0x00; 0x00; 0x00; 0x44; 0x89; 0xe8; 0x4c; 0x8d; 0x3c;
  0x80; 0x49; 0xc1; 0xe7; 0x03; 0x4c; 0x03; 0x7b; 0x58; 0x48; 0x89; 0xdf; 0x48; 0x89; 0xee; 0x41;
  0x8b; 0x57; 0x08; 0x41; 0x8b; 0x4c; 0x24; 0x40; 0x4c; 0x8d; 0x04; 0x24; 0xe8; 0xfe; 0xfc; 0xff;
  0xff; 0x48; 0x83; 0xf8; 0xff; 0x0f; 0x8c; 0x92; 0x01; 0x00; 0x00; 0x0f; 0x84; 0xce; 0x00; 0x00;
  0x00; 0x48; 0x85; 0xc0; 0x0f; 0x84; 0x58; 0x01; 0x00; 0x00; 0x48; 0x8b; 0x0c; 0x24; 0x8b; 0x44;
  0x24; 0x20; 0x83; 0xf8; 0x01; 0x74; 0x0f; 0x83; 0xf8; 0x02; 0x74; 0x22; 0x83; 0xf8; 0x03; 0x74;
  0x3e; 0xe9; 0x60; 0x01; 0x00; 0x00; 0x48; 0x8b; 0x54; 0x24; 0x08; 0x48; 0x01; 0xca; 0x0f; 0x80;
  0x9b; 0x00; 0x00; 0x00; 0x48; 0x89; 0x54; 0x24; 0x08; 0xe9; 0x99; 0x00; 0x00; 0x00; 0x83; 0x7c;
  0x24; 0x18; 0x00; 0x74; 0x0b; 0x48; 0x3b; 0x4c; 0x24; 0x08; 0x0f; 0x8d; 0x87; 0x00; 0x00; 0x00;
  0x48; 0x89; 0x4c; 0x24; 0x08; 0xc7; 0x44; 0x24; 0x18; 0x01; 0x00; 0x00; 0x00; 0xeb; 0x78; 0x83;
  0x7c; 0x24; 0x18; 0x00; 0x74; 0xea; 0x48; 0x3b; 0x4c; 0x24; 0x08; 0x7e; 0x6a; 0xeb; 0xe1; 0x44;
  0x89; 0xe8; 0x4c; 0x8d; 0x3c; 0x80; 0x49; 0xc1; 0xe7; 0x03; 0x4c; 0x03; 0x7b; 0x58; 0x45; 0x8b;
  0x7f; 0x08; 0x45; 0x31; 0xf6; 0x4d; 0x3b; 0x74; 0x24; 0x30; 0x0f; 0x83; 0xd2; 0x00; 0x00; 0x00;
  0x48; 0x8b; 0x45; 0x38; 0x42; 0x80; 0x3c; 0x30; 0x00; 0x75; 0x24; 0x49; 0x8b; 0x4c; 0x24; 0x28;
  0x42; 0x8b; 0x14; 0xb1; 0x48; 0x8b; 0x7d; 0x20; 0x44; 0x89; 0xfe; 0x4c; 0x8b; 0x5d; 0x08; 0xe8;
  0x69; 0xf9; 0xff; 0xff; 0x48; 0x85; 0xc0; 0x0f; 0x88; 0xd0; 0x00; 0x00; 0x00; 0x75; 0x05; 0x49;
  0xff; 0xc6; 0xeb; 0xc1; 0x48; 0x8b; 0x45; 0x38; 0x42; 0xc6; 0x04; 0x30; 0x01; 0xeb; 0x08; 0xc7;
  0x44; 0x24; 0x1c; 0x01; 0x00; 0x00; 0x00; 0x44; 0x89; 0xe8; 0x4c; 0x8d; 0x3c; 0x80; 0x49; 0xc1;
  0xe7; 0x03; 0x4c; 0x03; 0x7b; 0x58; 0x45; 0x8b; 0x6f; 0x18; 0xe9; 0x4e; 0xfe; 0xff; 0xff; 0x83;
  0x7c; 0x24; 0x1c; 0x00; 0x75; 0x75; 0x8b; 0x44; 0x24; 0x20; 0x83; 0xf8; 0x00; 0x74; 0x16; 0x83;
  0xf8; 0x01; 0x74; 0x24; 0x83; 0xf8; 0x02; 0x74; 0x2d; 0x83; 0xf8; 0x03; 0x74; 0x28; 0x83; 0xf8;
  0x04; 0x74; 0x38; 0xeb; 0x71; 0x49; 0x8b; 0x4c; 0x24; 0x10; 0x48; 0x85; 0xc9; 0x78; 0x43; 0x48;
  0x3b; 0x4c; 0x24; 0x10; 0x75; 0x3c; 0xeb; 0x31; 0x49; 0x8b; 0x4c; 0x24; 0x10; 0x48; 0x3b; 0x4c;
  0x24; 0x08; 0x75; 0x2e; 0xeb; 0x23; 0x83; 0x7c; 0x24; 0x18; 0x00; 0x74; 0x25; 0x49; 0x8b; 0x4c;
  0x24; 0x10; 0x48; 0x3b; 0x4c; 0x24; 0x08; 0x75; 0x19; 0xeb; 0x0e; 0x49; 0x8b; 0x4c; 0x24; 0x30;
  0x48; 0x3b; 0x4c; 0x24; 0x10; 0x75; 0x0b; 0xeb; 0x00; 0x48; 0xc7; 0xc0; 0x01; 0x00; 0x00; 0x00;
  0xeb; 0x2b; 0x48; 0xc7; 0xc0; 0x00; 0x00; 0x00; 0x00; 0xeb; 0x22; 0x48; 0xc7; 0xc0; 0xff; 0xff;
  0xff; 0xff; 0xeb; 0x19; 0x48; 0xc7; 0xc0; 0xfe; 0xff; 0xff; 0xff; 0xeb; 0x10; 0x48; 0xc7; 0xc0;
  0xef; 0xff; 0xff; 0xff; 0xeb; 0x07; 0x48; 0xc7; 0xc0; 0xf9; 0xff; 0xff; 0xff; 0x48; 0x83; 0xc4;
  0x28; 0x41; 0x5f; 0x41; 0x5e; 0x41; 0x5d; 0x41; 0x5c; 0x5d; 0x5b; 0xc3
];;

let TCALC_X86_AGG_EVAL_EXEC = X86_MK_EXEC_RULE tcalc_x86_agg_eval_mc;;
let BYTES_LOADED_Q_AGG_EVAL = prove_queries_slice_loaded 0x04a3 tcalc_x86_agg_eval_mc;;

(* Abstract final verdict, bag-matching loop, and main loop specs for tcalc_x86_agg_eval. *)
let agg_eval_final_spec = new_definition
 `agg_eval_final_spec (agg_kind:int32) (agg_expected:int64) (agg_nbag:int64)
                      (accum:int64) (count:int64) (has_val:int32) (undet_ovf:int32) : int64 =
    if ~(undet_ovf = word 0) then word 0xffffffffffffffff
    else if agg_kind = word 0 then
      if ~(ival agg_expected < &0) /\ count = agg_expected then word 1 else word 0
    else if agg_kind = word 1 then
      if accum = agg_expected then word 1 else word 0
    else if agg_kind = word 2 \/ agg_kind = word 3 then
      if ~(has_val = word 0) /\ accum = agg_expected then word 1 else word 0
    else if agg_kind = word 4 then
      if count = agg_nbag then word 1 else word 0
    else word 0xfffffffffffffff9`;;

let agg_bag_match_spec = new_recursive_definition num_RECURSION
 `(agg_bag_match_spec 0 (same_f:A->int32->int32->int64#A)
      (bag_fn:num->int32) (used_fn:num->byte) (lbl:int32) (j:num) (st:A) =
      (word 0:int64, used_fn, st)) /\
  (agg_bag_match_spec (SUC rem_n) same_f bag_fn used_fn lbl j st =
      if ~(used_fn j = word 0) then
        agg_bag_match_spec rem_n same_f bag_fn used_fn lbl (SUC j) st
      else
        let sr = same_f st lbl (bag_fn j) in
        let src = FST sr in
        let st1 = SND sr in
        if ival src < &0 then (src, used_fn, st1)
        else if ~(src = word 0) then
          (word 1:int64, (\k. if k = j then word 1 else used_fn k), st1)
        else
          agg_bag_match_spec rem_n same_f bag_fn used_fn lbl (SUC j) st1)`;;

let agg_eval_loop_halts = new_recursive_definition num_RECURSION
 `(agg_eval_loop_halts 0
      (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (cls_f:A->int32->int64#A) (score_f:A->int32->int64#int64#A)
      (same_f:A->int32->int32->int64#A)
      (sl_label:int32->int32) (sl_space:int32->int32) (sl_next:int32->int32)
      (g_space:int32) (agg_kind:int32) (agg_nbag:int64) (bag_fn:num->int32)
      (accum:int64) (count:int64) (has_val:int32) (undet_ovf:int32)
      (used_fn:num->byte) (cur:int32) (st:A) = F) /\
  (agg_eval_loop_halts (SUC nsteps)
      fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f sl_label sl_space sl_next
      g_space agg_kind agg_nbag bag_fn accum count has_val undet_ovf used_fn cur st =
      if cur = word 0xffffffff then T
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then T
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
            sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
            accum count has_val undet_ovf used_fn nxt st1
        else
          let cr = cls_f st1 cur in
          let crc = FST cr in
          let st2 = SND cr in
          if ival crc < &0 then T
          else if word_subword crc (0, 32):int32 = word 0 then
            agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
              sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
              accum count has_val undet_ovf used_fn nxt st2
          else if word_subword crc (0, 32):int32 = word 2 then T
          else if word_subword crc (0, 32):int32 = word 3 then
            agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
              sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
              accum count has_val (word 1) used_fn nxt st2
          else
            let count' = word_add count (word 1) in
            if agg_kind = word 0 then
              agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
                accum count' has_val undet_ovf used_fn nxt st2
            else if agg_kind = word 4 then
              let bm = agg_bag_match_spec (val agg_nbag) same_f bag_fn used_fn (sl_label cur) 0 st2 in
              let brc = FST bm in
              let used' = FST (SND bm) in
              let st3 = SND (SND bm) in
              if brc = word 1 then
                agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                  sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
                  accum count' has_val undet_ovf used' nxt st3
              else T
            else
              let sr = score_f st2 (sl_label cur) in
              let src = FST sr in
              let sv = FST (SND sr) in
              let st3 = SND (SND sr) in
              if ival src < --(&1) then T
              else if src = word 0xffffffffffffffff then
                agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                  sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
                  accum count' has_val (word 1) used_fn nxt st3
              else if src = word 0 then T
              else if agg_kind = word 1 then
                if ival accum + ival sv = ival (word_add accum sv) then
                  agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
                    (word_add accum sv) count' has_val undet_ovf used_fn nxt st3
                else
                  agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
                    accum count' has_val (word 1) used_fn nxt st3
              else if agg_kind = word 2 then
                if has_val = word 0 \/ ival sv < ival accum then
                  agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
                    sv count' (word 1) undet_ovf used_fn nxt st3
                else
                  agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
                    accum count' has_val undet_ovf used_fn nxt st3
              else if agg_kind = word 3 then
                if has_val = word 0 \/ ival accum < ival sv then
                  agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
                    sv count' (word 1) undet_ovf used_fn nxt st3
                else
                  agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
                    accum count' has_val undet_ovf used_fn nxt st3
              else T)`;;

let agg_eval_loop_spec = new_recursive_definition num_RECURSION
 `(agg_eval_loop_spec 0
      (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
      (cls_f:A->int32->int64#A) (score_f:A->int32->int64#int64#A)
      (same_f:A->int32->int32->int64#A)
      (sl_label:int32->int32) (sl_space:int32->int32) (sl_next:int32->int32)
      (g_space:int32) (agg_kind:int32) (agg_expected:int64) (agg_nbag:int64) (bag_fn:num->int32)
      (accum:int64) (count:int64) (has_val:int32) (undet_ovf:int32)
      (used_fn:num->byte) (cur:int32) (st:A) =
      (word 0xfffffffffffffffe:int64, st)) /\
  (agg_eval_loop_spec (SUC nsteps)
      fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f sl_label sl_space sl_next
      g_space agg_kind agg_expected agg_nbag bag_fn accum count has_val undet_ovf used_fn cur st =
      if cur = word 0xffffffff then
        (agg_eval_final_spec agg_kind agg_expected agg_nbag accum count has_val undet_ovf, st)
      else if ~(fuel_en = word 0) /\ vm_fuel st = word 0 then
        (word 0xfffffffffffffffe:int64, st)
      else
        let st1 = if ~(fuel_en = word 0) then vm_fuel_dec st else st in
        let nxt = sl_next cur in
        if ~(g_space = word 0xffffffff) /\ ~(sl_space cur = g_space) then
          agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
            sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
            accum count has_val undet_ovf used_fn nxt st1
        else
          let cr = cls_f st1 cur in
          let crc = FST cr in
          let st2 = SND cr in
          if ival crc < &0 then (crc, st2)
          else if word_subword crc (0, 32):int32 = word 0 then
            agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
              sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
              accum count has_val undet_ovf used_fn nxt st2
          else if word_subword crc (0, 32):int32 = word 2 then (word 0:int64, st2)
          else if word_subword crc (0, 32):int32 = word 3 then
            agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
              sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
              accum count has_val (word 1) used_fn nxt st2
          else
            let count' = word_add count (word 1) in
            if agg_kind = word 0 then
              agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                accum count' has_val undet_ovf used_fn nxt st2
            else if agg_kind = word 4 then
              let bm = agg_bag_match_spec (val agg_nbag) same_f bag_fn used_fn (sl_label cur) 0 st2 in
              let brc = FST bm in
              let used' = FST (SND bm) in
              let st3 = SND (SND bm) in
              if brc = word 1 then
                agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                  sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                  accum count' has_val undet_ovf used' nxt st3
              else (brc, st3)
            else
              let sr = score_f st2 (sl_label cur) in
              let src = FST sr in
              let sv = FST (SND sr) in
              let st3 = SND (SND sr) in
              if ival src < --(&1) then (src, st3)
              else if src = word 0xffffffffffffffff then
                agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                  sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                  accum count' has_val (word 1) used_fn nxt st3
              else if src = word 0 then (word 0:int64, st3)
              else if agg_kind = word 1 then
                if ival accum + ival sv = ival (word_add accum sv) then
                  agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                    (word_add accum sv) count' has_val undet_ovf used_fn nxt st3
                else
                  agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                    accum count' has_val (word 1) used_fn nxt st3
              else if agg_kind = word 2 then
                if has_val = word 0 \/ ival sv < ival accum then
                  agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                    sv count' (word 1) undet_ovf used_fn nxt st3
                else
                  agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                    accum count' has_val undet_ovf used_fn nxt st3
              else if agg_kind = word 3 then
                if has_val = word 0 \/ ival accum < ival sv then
                  agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                    sv count' (word 1) undet_ovf used_fn nxt st3
                else
                  agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                    sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                    accum count' has_val undet_ovf used_fn nxt st3
              else (word 0xfffffffffffffff9:int64, st3))`;;

let agg_eval_spec = new_definition
 `agg_eval_spec (nsteps:num) (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
                (cls_f:A->int32->int64#A) (score_f:A->int32->int64#int64#A)
                (same_f:A->int32->int32->int64#A)
                (sl_label:int32->int32) (sl_space:int32->int32) (sl_next:int32->int32)
                (g_space:int32) (agg_kind:int32) (agg_expected:int64) (agg_nbag:int64)
                (bag_used:int64) (cap_bag_used:int64) (bag_fn:num->int32)
                (first_occ:int32) (st:A) =
    if agg_kind = word 4 /\ ~(agg_nbag = word 0) /\
       (bag_used = word 0 \/ val cap_bag_used < val agg_nbag) then
      (word 0xffffffffffffffef:int64, st)
    else
      agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
        sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
        (word 0) (word 0) (word 0) (word 0) (\k:num. word 0:byte) first_occ st`;;

(* Soundness property: once undet_ovf != 0 (e.g. from signed 64-bit SUM overflow),
   agg_eval_loop_spec can NEVER return TC_TRUE (word 1). *)
let AGG_SUM_OVERFLOW_NO_SILENT_WRAP = prove
 (`!(nsteps:num) (fuel_en:int32) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
   (cls_f:A->int32->int64#A) (score_f:A->int32->int64#int64#A)
   (same_f:A->int32->int32->int64#A)
   (sl_label:int32->int32) (sl_space:int32->int32) (sl_next:int32->int32)
   (g_space:int32) (agg_kind:int32) (agg_expected:int64) (agg_nbag:int64) (bag_fn:num->int32)
   (accum:int64) (count:int64) (has_val:int32) (undet_ovf:int32)
   (used_fn:num->byte) (cur:int32) (st:A).
     ~(undet_ovf = word 0)
     ==> ~(FST (agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                  sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                  accum count has_val undet_ovf used_fn cur st) = word 1)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[agg_eval_loop_spec; agg_eval_final_spec; LET_DEF; LET_END_DEF] THEN
  CONV_TAC (DEPTH_CONV BETA_CONV) THENL [
    DISCH_TAC THEN REWRITE_TAC[FST; GSYM VAL_EQ; VAL_WORD_1; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_TAC THEN
    ASM_CASES_TAC `fuel_en:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
    REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC[FST]) THEN
    TRY (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD_1; VAL_WORD; DIMINDEX_64] THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    TRY (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
         REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD_1] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    TRY (PURE_ONCE_REWRITE_TAC[TAUT `~p <=> (p ==> F)`] THEN
         DISCH_THEN (fun eq ->
           FIRST_ASSUM (fun h ->
             if can (find_term (fun t -> is_const t && fst (dest_const t) = "ival")) (concl h) &&
                not (is_neg (concl h)) then
               MP_TAC (REWRITE_RULE[eq; ival; VAL_WORD_1; DIMINDEX_64] h) THEN
               CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC
             else fail())) THEN NO_TAC) THEN
    ASM_REWRITE_TAC[]
  ]);;

let q_guard_agg_ro_mem = new_definition
 `q_guard_agg_ro_mem (vm:int64) (qvm:int64) (g:int64) (fuel_en:int32) (first_occ:int32)
                     (g_space:int32) (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
                     (agg_kind:int32) (agg_expected:int64) (agg_bag:int64) (agg_nbag:int64)
                     (score_arg:int32) (bag_used:int64) (cap_bag_used:int64) (bag_fn:num->int32) s <=>
    read (memory :> bytes32 (word_add vm (word 176))) s = fuel_en /\
    read (memory :> bytes32 (word_add vm (word 184))) s = first_occ /\
    read (memory :> bytes64 (word_add qvm (word 56))) s = bag_used /\
    read (memory :> bytes64 (word_add qvm (word 64))) s = cap_bag_used /\
    read (memory :> bytes32 (word_add g (word 4))) s = g_space /\
    read (memory :> bytes32 (word_add g (word 8))) s = g_pat /\
    read (memory :> bytes32 (word_add g (word 12))) s = agg_kind /\
    read (memory :> bytes64 (word_add g (word 16))) s = agg_expected /\
    read (memory :> bytes64 (word_add g (word 40))) s = agg_bag /\
    read (memory :> bytes64 (word_add g (word 48))) s = agg_nbag /\
    read (memory :> bytes32 (word_add g (word 64))) s = score_arg /\
    read (memory :> bytes32 (word_add g (word 72))) s = g_pat_wild /\
    read (memory :> bytes32 (word_add g (word 76))) s = g_wild_sym /\
    (agg_kind = word 4 ==> !j:num. j < val agg_nbag ==>
       read (memory :> bytes32 (word_add agg_bag (word (4 * j)))) s = bag_fn j)`;;

let q_bag_used_mem = new_definition
 `q_bag_used_mem (agg_kind:int32) (bag_used:int64) (agg_nbag:int64) (used_fn:num->byte) s <=>
    agg_kind = word 4 ==> !j:num. j < val agg_nbag ==>
      read (memory :> bytes8 (word_add bag_used (word j))) s = used_fn j`;;

let () = q_ro_mem_defs := q_guard_agg_ro_mem :: q_bag_used_mem :: !q_ro_mem_defs;;

let agg_eval_write_frame = new_definition
 `agg_eval_write_frame (stackpointer:int64) (vm:int64) (agg_kind:int32)
                       (bag_used:int64) (agg_nbag:int64) (ws_frame:x86state->x86state->bool) =
    (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
     MAYCHANGE SOME_FLAGS ,,
     MAYCHANGE [memory :> bytes (word_sub stackpointer (word 5760), 5760)] ,,
     MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
     MAYCHANGE [memory :> bytes (bag_used, if agg_kind = word 4 then val agg_nbag else 0)] ,,
     ws_frame ,,
     MAYCHANGE [events])`;;

let TCALC_X86_AGG_EVAL_EPILOGUE = prove
 (`!(pc:num) (stackpointer:int64) (returnaddress:int64) (rv:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x04a3)) tcalc_x86_agg_eval_mc /\
            read RIP s = word (pc + 0x0770) /\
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
       (MAYCHANGE [RSP; RIP; RBX; RBP; R12; R13; R14; R15] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
  SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x2cd)`
    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 717 = pc + 1904`]; ALL_TAC] THEN
  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOME_FLAGS] THEN TRY (CONJ_TAC THENL [WORD_PC_TAC; ALL_TAC]) THEN SAFE_MONOTONE_MAYCHANGE_TAC);;

let TCALC_X86_AGG_EVAL_FINAL = prove
 (`!(pc:num) (stackpointer:int64) (returnaddress:int64) (g:int64)
   (agg_kind:int32) (agg_expected:int64) (agg_nbag:int64)
   (accum:int64) (count:int64) (has_val:int32) (undet_ovf:int32)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     ensures x86
       (\s. bytes_loaded s (word (pc + 0x04a3)) tcalc_x86_agg_eval_mc /\
            read RIP s = word (pc + 0x06d2) /\
            read RSP s = word_sub stackpointer (word 88) /\
            read R12 s = g /\
            read (memory :> bytes64 (word_add g (word 16))) s = agg_expected /\
            read (memory :> bytes64 (word_add g (word 48))) s = agg_nbag /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress)
       (\s. read RIP s = returnaddress /\
            read RSP s = word_add stackpointer (word 8) /\
            read RAX s = agg_eval_final_spec agg_kind agg_expected agg_nbag accum count has_val undet_ovf /\
            read RBX s = rbx0 /\ read RBP s = rbp0 /\
            read R12 s = r12_0 /\ read R13 s = r13_0 /\
            read R14 s = r14_0 /\ read R15 s = r15_0)
       (MAYCHANGE [RSP; RIP; RAX; RCX; RBX; RBP; R12; R13; R14; R15] ,,
        MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[agg_eval_final_spec] THEN
  let AE_FIN_TAC steps =
    ENSURES_INIT_TAC "s0" THEN
    ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x22f)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 559 = pc + 1746`]; ALL_TAC] THEN
    steps THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOME_FLAGS] THEN TRY (CONJ_TAC THENL [WORD_PC_TAC; ALL_TAC]) THEN SAFE_MONOTONE_MAYCHANGE_TAC in
  ASM_CASES_TAC `undet_ovf:int32 = word 0` THENL [
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `agg_kind:int32 = word 0` THENL [
      ASM_CASES_TAC `ival (agg_expected:int64) < &0` THENL [
        ASM_REWRITE_TAC[] THEN
        AE_FIN_TAC
          (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
           RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--8) THEN
           RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
           X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (9--18));
        ASM_CASES_TAC `count:int64 = agg_expected` THENL [
          ASM_REWRITE_TAC[] THEN
          AE_FIN_TAC
            (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--8) THEN
             RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (9--10) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (11--21));
          ASM_REWRITE_TAC[] THEN
          AE_FIN_TAC
            (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--8) THEN
             RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (9--10) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (11--20))
        ]
      ];
      ASM_CASES_TAC `agg_kind:int32 = word 1` THENL [
        ASM_CASES_TAC `accum:int64 = agg_expected` THENL [
          ASM_REWRITE_TAC[] THEN
          AE_FIN_TAC
            (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--10) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (11--21));
          ASM_REWRITE_TAC[] THEN
          AE_FIN_TAC
            (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
             RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--10) THEN
             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (11--20))
        ];
        ASM_CASES_TAC `agg_kind:int32 = word 2` THENL [
          ASM_REWRITE_TAC[] THEN
          ASM_CASES_TAC `has_val:int32 = word 0` THENL [
            ASM_REWRITE_TAC[] THEN
            AE_FIN_TAC
              (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
               RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
               RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--9) THEN
               RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--21));
            ASM_CASES_TAC `accum:int64 = agg_expected` THENL [
              ASM_REWRITE_TAC[] THEN
              AE_FIN_TAC
                (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--9) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--14) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (15--25));
              ASM_REWRITE_TAC[] THEN
              AE_FIN_TAC
                (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--9) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--14) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (15--24))
            ]
          ];
          ASM_CASES_TAC `agg_kind:int32 = word 3` THENL [
            ASM_REWRITE_TAC[] THEN
            ASM_CASES_TAC `has_val:int32 = word 0` THENL [
              ASM_REWRITE_TAC[] THEN
              AE_FIN_TAC
                (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--9) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--23));
              ASM_CASES_TAC `accum:int64 = agg_expected` THENL [
                ASM_REWRITE_TAC[] THEN
                AE_FIN_TAC
                  (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--9) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--16) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (17--27));
                ASM_REWRITE_TAC[] THEN
                AE_FIN_TAC
                  (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--9) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--16) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (17--26))
              ]
            ];
            ASM_CASES_TAC `agg_kind:int32 = word 4` THENL [
              ASM_CASES_TAC `count:int64 = agg_nbag` THENL [
                ASM_REWRITE_TAC[] THEN
                AE_FIN_TAC
                  (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--9) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--16) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (17--27));
                ASM_REWRITE_TAC[] THEN
                AE_FIN_TAC
                  (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--9) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                   RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--16) THEN
                   RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                   X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (17--26))
              ];
              (* Unknown agg_kind -> -7 (TC_NEEDS_HOST) *)
              ASM_REWRITE_TAC[] THEN
              AE_FIN_TAC
                (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                 RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (8--9) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                 RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                 X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--23))
            ]
          ]
        ]
      ]
    ];
    (* undet_ovf != 0 -> return -1 *)
    ASM_REWRITE_TAC[] THEN
    AE_FIN_TAC
      (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
       RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
       X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--12))
  ]);;

let q_zbag_mem = new_definition
 `q_zbag_mem (bag_used:int64) (n:num) s <=>
    !j:num. j < n ==> read (memory :> bytes8 (word_add bag_used (word j))) s = word 0`;;

let q_bag_arr_mem = new_definition
 `q_bag_arr_mem (agg_bag:int64) (agg_nbag:int64) (bag_fn:num->int32) s <=>
    !k:num. k < val agg_nbag ==>
      read (memory :> bytes32 (word_add agg_bag (word (4 * k)))) s = bag_fn k`;;

let Q_NONOVERLAPPING_BYTE_SLOT = prove
 (`!(a:int64) n i j.
     n <= 2 EXP 64 /\ i < n /\ j < n /\ ~(i = j)
     ==> nonoverlapping (word_add a (word i), 1) (word_add a (word j), 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_64_OFFSET_BOTH THEN ASM_ARITH_TAC);;

let TCALC_X86_AGG_ZBAG_LOOP = prove
 (`!(rem_n:num) (i:num) (pc:num) (bag_used:int64) (agg_nbag:int64).
     i + rem_n = val agg_nbag /\ 0 < rem_n /\
     nonoverlapping (word (pc + 0x04a3), 732) (bag_used, val agg_nbag)
     ==> ensures x86
           (\s. bytes_loaded s (word (pc + 0x04a3)) tcalc_x86_agg_eval_mc /\
                read RIP s = word (pc + 0x050d) /\
                read RDI s = bag_used /\
                read RCX s = agg_nbag /\
                read RAX s = word i /\
                (!j:num. j < i ==> read (memory :> bytes8 (word_add bag_used (word j))) s = word 0))
           (\s. read RIP s = word (pc + 0x0519) /\
                (!j:num. j < val agg_nbag ==> read (memory :> bytes8 (word_add bag_used (word j))) s = word 0))
           (MAYCHANGE [RIP; RAX] ,, MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (bag_used, val agg_nbag)] ,, MAYCHANGE [events])`,
  REWRITE_TAC[SOME_FLAGS] THEN
  INDUCT_TAC THENL [
    REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `rem_n = 0` THENL [
      (* Last byte: i + 1 = val agg_nbag -> falls through to 0x0519 *)
      ENSURES_INIT_TAC "s0" THEN
      RULE_ASSUM_TAC (REWRITE_RULE[GSYM q_zbag_mem]) THEN
      ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
      SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x06a)`
        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 106 = pc + 1293`]; ALL_TAC] THEN
      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--4) THEN
      SUBGOAL_THEN `val (word_add (word i:int64) (word 1)) = val (agg_nbag:int64)` ASSUME_TAC THENL
      [REWRITE_TAC[GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
       SUBGOAL_THEN `(i + 1) MOD 2 EXP 64 = i + 1` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN
        REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
      RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `a <= a`] THEN
      SUBGOAL_THEN `val (word i:int64) = i` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h; MULT_CLAUSES]) THEN ASSUME_TAC h) THENL
      [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
       MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      REPEAT CONJ_TAC THENL [
        EXPAND_TAC "pc_ae" THEN WORD_PC_TAC;
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        ASM_CASES_TAC `j = i` THENL [
          ASM_REWRITE_TAC[];
          SUBGOAL_THEN `j < i /\ nonoverlapping (word_add bag_used (word j), 1) (word_add bag_used (word i), 1)` STRIP_ASSUME_TAC THENL
          [CONJ_TAC THENL
           [ASM_ARITH_TAC;
            MATCH_MP_TAC Q_NONOVERLAPPING_BYTE_SLOT THEN EXISTS_TAC `val (agg_nbag:int64)` THEN
            MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
          PRESERVE_READ_BY_MAYCHANGE_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[q_zbag_mem]) THEN ASM_SIMP_TAC[]
        ];
        SAFE_MONOTONE_MAYCHANGE_TAC
      ];
      (* rem > 0: write byte i, loop back to 0x050d with i+1, then IH *)
      ENSURES_SEQUENCE_TAC `pc + 0x050d`
       `\s. bytes_loaded s (word (pc + 0x04a3)) tcalc_x86_agg_eval_mc /\
            read RDI s = bag_used /\
            read RCX s = agg_nbag /\
            read RAX s = word (SUC i) /\
            (!j:num. j < SUC i ==> read (memory :> bytes8 (word_add bag_used (word j))) s = word 0)` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        RULE_ASSUM_TAC (REWRITE_RULE[GSYM q_zbag_mem]) THEN
        ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x06a)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 106 = pc + 1293`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--4) THEN
        SUBGOAL_THEN `val (word_add (word i:int64) (word 1)) = i + 1` ASSUME_TAC THENL
        [REWRITE_TAC[GSYM WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
         MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN
         REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `~(b <= a) <=> a < b`; ARITH_RULE `i + SUC r = n /\ ~(r = 0) ==> i + 1 < n`] THEN
        SUBGOAL_THEN `val (word i:int64) = i` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h; MULT_CLAUSES]) THEN ASSUME_TAC h) THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
         MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        ENSURES_FINAL_STATE_TAC THEN
        SUBGOAL_THEN `word (SUC i):int64 = word_add (word i) (word 1)` (fun h -> ASM_REWRITE_TAC[h; MULT_CLAUSES]) THENL
        [REWRITE_TAC[ADD1; WORD_ADD]; ALL_TAC] THEN
        REPEAT CONJ_TAC THEN
        TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (X_GEN_TAC `j:num` THEN DISCH_TAC THEN
             ASM_CASES_TAC `j = i` THENL [
               ASM_REWRITE_TAC[];
               SUBGOAL_THEN `j < i /\ nonoverlapping (word_add bag_used (word j), 1) (word_add bag_used (word i), 1)` STRIP_ASSUME_TAC THENL
               [CONJ_TAC THENL
                [ASM_ARITH_TAC;
                 MATCH_MP_TAC Q_NONOVERLAPPING_BYTE_SLOT THEN EXISTS_TAC `val (agg_nbag:int64)` THEN
                 MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
               PRESERVE_READ_BY_MAYCHANGE_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE[q_zbag_mem]) THEN ASM_SIMP_TAC[]
             ] THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        FIRST_X_ASSUM (MP_TAC o SPECL [`SUC i`; `pc:num`; `bag_used:int64`; `agg_nbag:int64`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; IH_ENSURES_TAC]
      ]
    ]
  ]);;

let TCALC_X86_AGG_BAG_MATCH_LOOP = prove
 (`!(rem_n:num) (j:num) (pc:num) (vm:int64) (qvm:int64) (g:int64)
   (fn_deref:int64) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
   (cb_ctx:int64) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
   (agg_bag:int64) (agg_nbag:int64) (bag_used:int64) (bag_fn:num->int32)
   (same_f:A->int32->int32->int64#A) (vm_mem:A->x86state->bool) (ws_frame:x86state->x86state->bool)
   (used_fn:num->byte) (lbl:int32) (cur:int32) (st:A)
   (accum:int64) (count:int64) (has_val:int32) (undet_ovf:int32) (agg_kind:int32)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     j + rem_n = val agg_nbag /\
     agg_kind = word 4 /\
     4 * val agg_nbag <= 2 EXP 64 /\
     q_ws_frame_ok ws_frame /\
     q_same_contract fn_same cb_ctx same_f vm_mem ws_frame /\
     (!stk_p:int64 k:num s s'.
        k <= 5760 /\
        nonoverlapping (word_sub stk_p (word k), k) (word_sub stackpointer (word 5760), 0) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word k), k)] ,,
         MAYCHANGE [memory :> bytes (bag_used, val agg_nbag)] ,,
         MAYCHANGE [events]) s s' ==> !st0:A. vm_mem st0 s ==> vm_mem st0 s') /\
     (!s s'. ws_frame s s' ==>
               read (memory :> bytes (word pc, 2395)) s' = read (memory :> bytes (word pc, 2395)) s /\
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s' =
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s /\
               read (memory :> bytes (g, 96)) s' = read (memory :> bytes (g, 96)) s /\
               read (memory :> bytes (qvm, 96)) s' = read (memory :> bytes (qvm, 96)) s /\
               read (memory :> bytes (agg_bag, 4 * val agg_nbag)) s' =
               read (memory :> bytes (agg_bag, 4 * val agg_nbag)) s /\
               read (memory :> bytes (bag_used, val agg_nbag)) s' =
               read (memory :> bytes (bag_used, val agg_nbag)) s) /\
     nonoverlapping (word pc, 2395) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (word pc, 2395) (bag_used, val agg_nbag) /\
     nonoverlapping (bag_used, val agg_nbag) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (bag_used, val agg_nbag) /\
     nonoverlapping (g, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (g, 96) (bag_used, val agg_nbag) /\
     nonoverlapping (agg_bag, 4 * val agg_nbag) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (agg_bag, 4 * val agg_nbag) (bag_used, val agg_nbag)
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x0668) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                read R13 s = word_zx cur /\ read R14 s = word j /\ read R15 s = word_zx lbl /\
                read (memory :> bytes64 (word_add qvm (word 8))) s = fn_same /\
                read (memory :> bytes64 (word_add qvm (word 32))) s = cb_ctx /\
                read (memory :> bytes64 (word_add qvm (word 56))) s = bag_used /\
                read (memory :> bytes64 (word_add g (word 40))) s = agg_bag /\
                read (memory :> bytes64 (word_add g (word 48))) s = agg_nbag /\
                (!k:num. k < val agg_nbag ==>
                   read (memory :> bytes32 (word_add agg_bag (word (4 * k)))) s = bag_fn k) /\
                q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                vm_mem st s)
           (\s. let bm = agg_bag_match_spec rem_n same_f bag_fn used_fn lbl j st in
                let brc = FST bm in
                let used' = FST (SND bm) in
                let st' = SND (SND bm) in
                bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\ read R13 s = word_zx cur /\
                (if brc = word 1 then
                   read RIP s = word (pc + 0x06ba) /\
                   q_bag_used_mem agg_kind bag_used agg_nbag used' s /\
                   read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                   read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                   read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                   read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                   read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind
                 else
                   read RIP s = word (pc + 0x0770) /\ read RAX s = brc) /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                vm_mem st' s)
           (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R14] ,,
            MAYCHANGE SOME_FLAGS ,,
            MAYCHANGE [memory :> bytes (word_sub stackpointer (word 5760), 5672)] ,,
            MAYCHANGE [memory :> bytes (bag_used, val agg_nbag)] ,,
            ws_frame ,,
            MAYCHANGE [events])`,
  PURE_REWRITE_TAC[SOME_FLAGS] THEN
  INDUCT_TAC THENL [
    (* rem = 0: j == val agg_nbag -> jae .Lae_false -> .Lae_ret with RAX = 0 *)
    REPEAT GEN_TAC THEN REWRITE_TAC[agg_bag_match_spec; LET_DEF; LET_END_DEF; FST; SND] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
    ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
    SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x1c5)`
      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 453 = pc + 1640`]; ALL_TAC] THEN
    X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
    SUBGOAL_THEN `val (word j:int64) = val (agg_nbag:int64)` ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
     SUBGOAL_THEN `j MOD 2 EXP 64 = j` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
    RESOLVE_RIP_TAC[CMP64_CF_EQ; ARITH_RULE `a <= a`] THEN
    X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--4) THEN
    ENSURES_FINAL_STATE_TAC THEN
    SUBGOAL_THEN `~(word 0:int64 = word 1)` (fun h -> ASM_REWRITE_TAC[h]) THENL
    [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; VAL_WORD_1] THEN ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (FIRST_ASSUM (fun h ->
           if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
             MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
             EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
             REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
           else fail()) THEN NO_TAC) THEN
    SAFE_MONOTONE_MAYCHANGE_TAC;

    (* SUC rem: j < val agg_nbag *)
    REPEAT GEN_TAC THEN REWRITE_TAC[agg_bag_match_spec; LET_DEF; LET_END_DEF] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `j < val (agg_nbag:int64)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `used_fn (j:num):byte = word 0` THENL [
      (* Unused slot j: call fn_same(cb_ctx, lbl, bag_fn j) via trampoline -> pc + 0x0697 *)
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `sr:int64#A = (same_f:A->int32->int32->int64#A) st lbl ((bag_fn:num->int32) (j:num))` THEN
      ABBREV_TUPLE_TAC "sr" ["src"; "st1"] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0697`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RAX s = src /\
            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
            read R13 s = word_zx cur /\ read R14 s = word j /\ read R15 s = word_zx lbl /\
            read (memory :> bytes64 (word_add qvm (word 8))) s = fn_same /\
            read (memory :> bytes64 (word_add qvm (word 32))) s = cb_ctx /\
            read (memory :> bytes64 (word_add qvm (word 56))) s = bag_used /\
            read (memory :> bytes64 (word_add g (word 40))) s = agg_bag /\
            read (memory :> bytes64 (word_add g (word 48))) s = agg_nbag /\
            (!k:num. k < val agg_nbag ==>
               read (memory :> bytes32 (word_add agg_bag (word (4 * k)))) s = bag_fn k) /\
            q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st1:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc:num`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 96) /\
              read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0697) /\
              read R11 s = fn_same /\ read RDI s = cb_ctx /\ read ESI s = lbl /\ read EDX s = bag_fn j /\
              read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
              read R13 s = word_zx cur /\ read R14 s = word j /\ read R15 s = word_zx lbl /\
              read (memory :> bytes64 (word_add qvm (word 8))) s = fn_same /\
              read (memory :> bytes64 (word_add qvm (word 32))) s = cb_ctx /\
              read (memory :> bytes64 (word_add qvm (word 56))) s = bag_used /\
              read (memory :> bytes64 (word_add g (word 40))) s = agg_bag /\
              read (memory :> bytes64 (word_add g (word 48))) s = agg_nbag /\
              (!k:num. k < val agg_nbag ==>
                 read (memory :> bytes32 (word_add agg_bag (word (4 * k)))) s = bag_fn k) /\
              q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
              read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
          (fun (asl, _ as gl) ->
            FIRST_ASSUM (fun th ->
              if can (find_term ((=) `q_bag_used_mem`)) (concl th) then
                let u = REWRITE_RULE[q_bag_used_mem] th in
                let u' = if is_imp (concl u) then MP u (q_find_ant asl (lhand (concl u))) else u in
                ASSUME_TAC (MP (SPEC `j:num` u') (q_find_ant asl `j < val (agg_nbag:int64)`))
              else fail()) gl) THEN
          (fun (asl, _ as gl) ->
            FIRST_ASSUM (fun th ->
              if is_forall (concl th) && can (find_term ((=) `bag_fn:num->int32`)) (concl th) &&
                 not (can (find_term (fun t -> is_const t && fst (dest_const t) = "ensures")) (concl th)) then
                ASSUME_TAC (MP (SPEC `j:num` th) (q_find_ant asl `j < val (agg_nbag:int64)`))
              else fail()) gl) THEN
          RULE_ASSUM_TAC (REWRITE_RULE[GSYM q_bag_arr_mem]) THEN
          ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x1c5)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 453 = pc + 1640`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
          SUBGOAL_THEN `val (word j:int64) = j` ASSUME_TAC THENL
          [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
           MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
          RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
          FIRST_ASSUM (fun th ->
            if is_eq (concl th) && can (find_term ((=) `used_fn:num->byte`)) (rhs (concl th)) then
              ASSUME_TAC (CONV_RULE (LAND_CONV (ONCE_REWRITE_CONV[ARITH_RULE `j = 1 * j`])) th)
            else fail()) THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0; MULT_CLAUSES] THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--11) THEN
          ENSURES_FINAL_STATE_TAC THEN
          ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_4_MUL_WORD; MULT_CLAUSES] THEN
          TRY_CONJS_TAC [
            PRESERVE_QUERIES_BYTES_TAC;
            EXPAND_TAC "pc_ae" THEN WORD_PC_TAC;
            EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 500 = pc + 1687`];
            PRESERVE_REG32_TAC ESI;
            PRESERVE_REG32_TAC EDX;
            ALL_TAC
          ] THEN
          REPEAT CONJ_TAC THEN
          TRY (REWRITE_TAC[q_bag_used_mem] THEN REPEAT STRIP_TAC THEN
               RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (X_GEN_TAC `k:num` THEN DISCH_TAC THEN
               RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN
               RULE_ASSUM_TAC (REWRITE_RULE[q_bag_arr_mem]) THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
          TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                   MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
                   EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                   REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; STACK_MAYCHANGE_TAC `5760`]
                 else fail()) THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5760`;
          (* Trampoline -> fn_same(cb_ctx, lbl, bag_fn j) *)
          MP_TAC (SPECL [`pc:num`; `fn_same:int64`; `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0697):int64`]
                        Q_TRAMPOLINE_DISPATCH) THEN
          DISCH_THEN (fun dth ->
            FIRST_ASSUM (fun cth ->
              if can (find_term (fun t -> is_const t && fst (dest_const t) = "q_same_contract")) (concl cth) then
                let sc_th = SPECL [`st:A`; `lbl:int32`; `(bag_fn:num->int32) j`;
                                   `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0697):int64`]
                                  (REWRITE_RULE[q_same_contract] cth) in
                MP_TAC (ISPECL
                  [`\s. read RDI s = cb_ctx /\ read ESI s = lbl /\ read EDX s = (bag_fn:num->int32) (j:num) /\ vm_mem (st:A) s`;
                   `\s. read RIP s = word (pc + 0x0697) /\
                        read RSP s = word_sub (stackpointer:int64) (word 88) /\
                        read RAX s = FST ((same_f:A->int32->int32->int64#A) (st:A) (lbl:int32) ((bag_fn:num->int32) (j:num))) /\
                        (vm_mem:A->x86state->bool) (SND ((same_f:A->int32->int32->int64#A) (st:A) (lbl:int32) ((bag_fn:num->int32) (j:num)))) s`;
                   `(MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
                     MAYCHANGE SOME_FLAGS ,,
                     MAYCHANGE [memory :> bytes (word_sub (word_sub (stackpointer:int64) (word 96)) (word 384), 384)] ,,
                     ws_frame ,,
                     MAYCHANGE [events]):x86state->x86state->bool`] dth) THEN
                ANTS_TAC THENL [
                  REPEAT CONJ_TAC THENL [
                    NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC;
                    NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                    TRY (PRESERVE_REG32_TAC ESI THEN NO_TAC) THEN
                    TRY (PRESERVE_REG32_TAC EDX THEN NO_TAC) THEN
                    FIRST_ASSUM (fun h ->
                      if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                        MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
                        EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                        REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; STACK_MAYCHANGE_TAC `5760`]
                      else fail());
                    BETA_TAC THEN NORM_STACK_ASSUMS_TAC THEN REWRITE_TAC[CONJ_ASSOC; SOME_FLAGS] THEN
                    ACCEPT_TAC (REWRITE_RULE[CONJ_ASSOC; SOME_FLAGS] (NORM_STACK_RULE sc_th))
                  ];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                ]
              else fail())) THEN
          REPEAT CONJ_TAC THENL [
            X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC (REWRITE_RULE[ADD_0] BYTES_LOADED_Q_TRAMPOLINE) THEN ASM_REWRITE_TAC[];
            NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN
            REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
            MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
            NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["src"; "st1"; "sr"] THEN ASM_REWRITE_TAC[] THEN
            Q_PM_TRAMPOLINE_PRES_TAC
          ]
        ];
        (* Dispatch on src at pc + 0x0697 *)
        ASM_CASES_TAC `ival (src:int64) < &0` THENL [
          ASM_REWRITE_TAC[FST; SND] THEN
          SUBGOAL_THEN `~(src:int64 = word 1)` (fun h -> REWRITE_TAC[h]) THENL
          [DISCH_THEN SUBST_ALL_TAC THEN
           FIRST_ASSUM (fun h ->
             if concl h = `ival (word 1:int64) < &0` then
               MP_TAC h THEN REWRITE_TAC[ival; VAL_WORD_1; DIMINDEX_64] THEN
               CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC
             else fail()); ALL_TAC] THEN
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
          ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x1f4)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 500 = pc + 1687`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (FIRST_ASSUM (fun h ->
                 if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                   MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
                   EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                   REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
                 else fail()) THEN NO_TAC) THEN
          SAFE_MONOTONE_MAYCHANGE_TAC;
          ASM_CASES_TAC `src:int64 = word 0` THENL [
            (* No match at j -> inc r14 -> loop back to pc + 0x0668 -> IH *)
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x0668`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                  read R13 s = word_zx cur /\ read R14 s = word (SUC j) /\ read R15 s = word_zx lbl /\
                  read (memory :> bytes64 (word_add qvm (word 8))) s = fn_same /\
                  read (memory :> bytes64 (word_add qvm (word 32))) s = cb_ctx /\
                  read (memory :> bytes64 (word_add qvm (word 56))) s = bag_used /\
                  read (memory :> bytes64 (word_add g (word 40))) s = agg_bag /\
                  read (memory :> bytes64 (word_add g (word 48))) s = agg_nbag /\
                  (!k:num. k < val agg_nbag ==>
                     read (memory :> bytes32 (word_add agg_bag (word (4 * k)))) s = bag_fn k) /\
                  q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                  read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              RULE_ASSUM_TAC (REWRITE_RULE[GSYM q_bag_arr_mem]) THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
              ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x1f4)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 500 = pc + 1687`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [3] THEN
              RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (4--5) THEN
              ENSURES_FINAL_STATE_TAC THEN
              SUBGOAL_THEN `word (SUC j):int64 = word_add (word j) (word 1)` (fun h -> ASM_REWRITE_TAC[h]) THENL
              [REWRITE_TAC[ADD1; WORD_ADD]; ALL_TAC] THEN
              REWRITE_TAC[GSYM q_bag_arr_mem] THEN
              SUBGOAL_THEN `read memory s5 = read memory s0`
                (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; q_bag_used_mem; q_bag_arr_mem; READ_COMPONENT_COMPOSE] THEN
                           PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM q_bag_arr_mem; GSYM q_bag_used_mem; GSYM bytes_loaded]) THENL
              [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
              ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (FIRST_ASSUM (fun h ->
                     if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                       MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
                       EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                       REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
                     else fail()) THEN NO_TAC) THEN
              SAFE_MONOTONE_MAYCHANGE_TAC;
              FIRST_X_ASSUM (MP_TAC o SPECL
                [`SUC j`; `pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
                 `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                 `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                 `agg_bag:int64`; `agg_nbag:int64`; `bag_used:int64`; `bag_fn:num->int32`;
                 `same_f:A->int32->int32->int64#A`; `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                 `used_fn:num->byte`; `lbl:int32`; `cur:int32`; `st1:A`;
                 `accum:int64`; `count:int64`; `has_val:int32`; `undet_ovf:int32`; `agg_kind:int32`;
                 `stackpointer:int64`; `returnaddress:int64`;
                 `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
              ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[]; IH_ENSURES_TAC]
            ];
            (* Match at j! Write bag_used[j] = 1 -> jump to .Lae_next (pc + 0x06ba) *)
            ASM_REWRITE_TAC[FST; SND] THEN
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
            ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x1f4)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 500 = pc + 1687`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [3] THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (4--6) THEN
            SUBGOAL_THEN `val (word j:int64) = j` (fun h -> RULE_ASSUM_TAC (REWRITE_RULE[h; MULT_CLAUSES]) THEN ASSUME_TAC h) THENL
            [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
             MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (REWRITE_TAC[q_bag_used_mem] THEN TRY DISCH_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN BETA_TAC THEN
                 ASM_CASES_TAC `k = j` THENL [
                   ASM_REWRITE_TAC[];
                   ASM_REWRITE_TAC[] THEN
                   SUBGOAL_THEN `nonoverlapping (word_add bag_used (word k), 1) (word_add bag_used (word j), 1)` ASSUME_TAC THENL
                   [MATCH_MP_TAC Q_NONOVERLAPPING_BYTE_SLOT THEN EXISTS_TAC `val (agg_nbag:int64)` THEN
                    MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
                   PRESERVE_READ_BY_MAYCHANGE_TAC THEN
                   FIRST_ASSUM (MP_TAC o REWRITE_RULE[q_bag_used_mem] o
                     check (fun th -> can (find_term ((=) `q_bag_used_mem`)) (concl th))) THEN
                   ASM_SIMP_TAC[]
                 ] THEN NO_TAC) THEN
            TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
            TRY (FIRST_ASSUM (fun h ->
                   if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                     MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
                     EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                     REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
                   else fail()) THEN NO_TAC) THEN
            SAFE_MONOTONE_MAYCHANGE_TAC
          ]
        ]
      ];
      (* Already used: used_fn j != 0 -> inc r14 -> loop back to pc + 0x0668 -> IH *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0668`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
            read R13 s = word_zx cur /\ read R14 s = word (SUC j) /\ read R15 s = word_zx lbl /\
            read (memory :> bytes64 (word_add qvm (word 8))) s = fn_same /\
            read (memory :> bytes64 (word_add qvm (word 32))) s = cb_ctx /\
            read (memory :> bytes64 (word_add qvm (word 56))) s = bag_used /\
            read (memory :> bytes64 (word_add g (word 40))) s = agg_bag /\
            read (memory :> bytes64 (word_add g (word 48))) s = agg_nbag /\
            (!k:num. k < val agg_nbag ==>
               read (memory :> bytes32 (word_add agg_bag (word (4 * k)))) s = bag_fn k) /\
            q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        RULE_ASSUM_TAC (REWRITE_RULE[GSYM q_bag_arr_mem]) THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
        (fun (asl, _ as gl) ->
          FIRST_ASSUM (fun th ->
            if can (find_term ((=) `q_bag_used_mem`)) (concl th) then
              let u = REWRITE_RULE[q_bag_used_mem] th in
              let u' = if is_imp (concl u) then MP u (q_find_ant asl (lhand (concl u))) else u in
              ASSUME_TAC (MP (SPEC `j:num` u') (q_find_ant asl `j < val (agg_nbag:int64)`))
            else fail()) gl) THEN
        ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x1c5)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 453 = pc + 1640`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
        SUBGOAL_THEN `val (word j:int64) = j` ASSUME_TAC THENL
        [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
         MP_TAC (ISPEC `agg_nbag:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC; ALL_TAC] THEN
        RESOLVE_RIP_TAC[CMP64_CF_EQ; GSYM NOT_LT] THEN
        FIRST_ASSUM (fun th ->
          if is_eq (concl th) && can (find_term ((=) `used_fn:num->byte`)) (rhs (concl th)) then
            ASSUME_TAC (CONV_RULE (LAND_CONV (ONCE_REWRITE_CONV[ARITH_RULE `j = 1 * j`])) th)
          else fail()) THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--5) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0; MULT_CLAUSES] THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
        ENSURES_FINAL_STATE_TAC THEN
        SUBGOAL_THEN `word (SUC j):int64 = word_add (word j) (word 1)` (fun h -> ASM_REWRITE_TAC[h]) THENL
        [REWRITE_TAC[ADD1; WORD_ADD]; ALL_TAC] THEN
        REWRITE_TAC[GSYM q_bag_arr_mem] THEN
        SUBGOAL_THEN `read memory s7 = read memory s0`
          (fun th -> ASSUME_TAC th THEN PURE_REWRITE_TAC[bytes_loaded; q_bag_used_mem; q_bag_arr_mem; READ_COMPONENT_COMPOSE] THEN
                     PURE_REWRITE_TAC[th] THEN PURE_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM q_bag_arr_mem; GSYM q_bag_used_mem; GSYM bytes_loaded]) THENL
        [PRESERVE_READ_BY_MAYCHANGE_TAC THEN REFL_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (FIRST_ASSUM (fun h ->
               if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) then
                 MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
                 EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                 REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
               else fail()) THEN NO_TAC) THEN
        SAFE_MONOTONE_MAYCHANGE_TAC;
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`SUC j`; `pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
           `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
           `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
           `agg_bag:int64`; `agg_nbag:int64`; `bag_used:int64`; `bag_fn:num->int32`;
           `same_f:A->int32->int32->int64#A`; `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
           `used_fn:num->byte`; `lbl:int32`; `cur:int32`; `st:A`;
           `accum:int64`; `count:int64`; `has_val:int32`; `undet_ovf:int32`; `agg_kind:int32`;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN ASM_SIMP_TAC[]; IH_ENSURES_TAC]
      ]
    ]
  ]);;

let TCALC_X86_AGG_EVAL_LOOP = prove
 (`!(nsteps:num) (pc:num) (vm:int64) (qvm:int64) (g:int64)
   (nodes:int64) (argv:int64) (slots:int64)
   (nnodes:num) (nargv:num) (nslots:num)
   (fn_deref:int64) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
   (cb_ctx:int64) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
   (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
   (val_fn:int32->int64) (argv_fn:int32->int32)
   (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
   (sl_space:int32->int32) (sl_next:int32->int32)
   (fuel_en:int32) (first_occ:int32) (g_space:int32) (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
   (agg_kind:int32) (agg_expected:int64) (agg_bag:int64) (agg_nbag:int64)
   (score_arg:int32) (bag_used:int64) (cap_bag_used:int64) (bag_fn:num->int32)
   (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A)
   (poss_f:A->int32->int32->int64#A) (arith_f:A->int32->int64#int64#A)
   (vm_mem:A->x86state->bool) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
   (ws_frame:x86state->x86state->bool)
   (accum:int64) (count:int64) (has_val:int32) (undet_ovf:int32) (used_fn:num->byte)
   (cur:int32) (st:A)
   (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     let cls_f = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                   sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym in
     let score_f = \st0 lbl. q_score_spec deref_f arith_f kind_fn nargs_fn args_fn argv_fn st0 lbl score_arg in
     agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
       sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
       accum count has_val undet_ovf used_fn cur st /\
     (cur = word 0xffffffff \/ val cur < nslots) /\
     (!i:int32. val i < nslots ==> sl_next i = word 0xffffffff \/ val (sl_next i) < nslots) /\
     q_ws_frame_ok ws_frame /\
     q_deref_contract fn_deref cb_ctx deref_f vm_mem ws_frame /\
     q_same_contract fn_same cb_ctx same_f vm_mem ws_frame /\
     q_possible_contract fn_poss cb_ctx poss_f vm_mem ws_frame /\
     q_eval_arith_contract fn_arith cb_ctx arith_f vm_mem ws_frame /\
     (!st0:A t:int32. ~(ival (FST (deref_f st0 t)) < &0)
        ==> val (word_subword (FST (deref_f st0 t)) (0, 32):int32) < nnodes) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 0
        ==> val (args_fn u) + val (nargs_fn u) <= nargv /\
            val (args_fn u) + val (nargs_fn u) < 2 EXP 32) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 8
        ==> val (args_fn u) < nargv) /\
     (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
     (!stk_p:int64 k:num s s'.
        k <= 5760 /\
        nonoverlapping (word_sub stk_p (word k), k) (word_sub stackpointer (word 5760), 0) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word k), k)] ,,
         MAYCHANGE [memory :> bytes (bag_used, if agg_kind = word 4 then val agg_nbag else 0)] ,,
         MAYCHANGE [events]) s s' ==> !st0:A. vm_mem st0 s ==> vm_mem st0 s') /\
     (!st0:A s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 5760), 5760)] ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s' ==> vm_mem (vm_fuel_dec st0) s') /\
     (!s s'. ws_frame s s' ==>
               read (memory :> bytes (word pc, 2395)) s' = read (memory :> bytes (word pc, 2395)) s /\
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s' =
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s /\
               read (memory :> bytes (g, 96)) s' = read (memory :> bytes (g, 96)) s /\
               read (memory :> bytes (qvm, 96)) s' = read (memory :> bytes (qvm, 96)) s /\
               (agg_kind = word 4 ==>
                  read (memory :> bytes (agg_bag, 4 * val agg_nbag)) s' =
                  read (memory :> bytes (agg_bag, 4 * val agg_nbag)) s /\
                  read (memory :> bytes (bag_used, val agg_nbag)) s' =
                  read (memory :> bytes (bag_used, val agg_nbag)) s) /\
               (q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s ==>
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s') /\
               (q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s ==>
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s') /\
               (q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s ==>
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s') /\
               (q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                  agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s ==>
                q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                  agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s')) /\
     40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\ 40 * nslots <= 2 EXP 64 /\
     4 * val nsl <= 2 EXP 64 /\ 4 * val agg_nbag <= 2 EXP 64 /\
     nonoverlapping (word pc, 2395) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (word pc, 2395) (word_add vm (word 144), 8) /\
     nonoverlapping (word_add vm (word 144), 8) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (g, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (g, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (vm, 192) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (vm, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (word_add vm (word 176), 16) (word_add vm (word 144), 8) /\
     nonoverlapping (nodes, 40 * nnodes) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (nodes, 40 * nnodes) (word_add vm (word 144), 8) /\
     nonoverlapping (argv, 4 * nargv) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (argv, 4 * nargv) (word_add vm (word 144), 8) /\
     nonoverlapping (slots, 40 * nslots) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (slots, 40 * nslots) (word_add vm (word 144), 8) /\
     (~(slot_opened = word 0) ==>
        nonoverlapping (slot_opened, 4 * val nsl) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (slot_opened, 4 * val nsl) (word_add vm (word 144), 8)) /\
     (agg_kind = word 4 ==>
        nonoverlapping (word pc, 2395) (bag_used, val agg_nbag) /\
        nonoverlapping (bag_used, val agg_nbag) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (bag_used, val agg_nbag) (word_add vm (word 144), 8) /\
        nonoverlapping (qvm, 96) (bag_used, val agg_nbag) /\
        nonoverlapping (g, 96) (bag_used, val agg_nbag) /\
        nonoverlapping (vm, 192) (bag_used, val agg_nbag) /\
        nonoverlapping (nodes, 40 * nnodes) (bag_used, val agg_nbag) /\
        nonoverlapping (argv, 4 * nargv) (bag_used, val agg_nbag) /\
        nonoverlapping (slots, 40 * nslots) (bag_used, val agg_nbag) /\
        (~(slot_opened = word 0) ==> nonoverlapping (slot_opened, 4 * val nsl) (bag_used, val agg_nbag)) /\
        nonoverlapping (agg_bag, 4 * val agg_nbag) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (agg_bag, 4 * val agg_nbag) (word_add vm (word 144), 8) /\
        nonoverlapping (agg_bag, 4 * val agg_nbag) (bag_used, val agg_nbag))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x0520) /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                read R13 s = word_zx cur /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                  agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                vm_mem st s)
           (\s. let res = agg_eval_loop_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                            sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag bag_fn
                            accum count has_val undet_ovf used_fn cur st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND res) s)
           (agg_eval_write_frame stackpointer vm agg_kind bag_used agg_nbag ws_frame)`,
  REWRITE_TAC[SOME_FLAGS] THEN
  INDUCT_TAC THENL [
    REPEAT GEN_TAC THEN REWRITE_TAC[agg_eval_loop_halts; LET_DEF; LET_END_DEF];
    REPEAT GEN_TAC THEN REWRITE_TAC[agg_eval_loop_halts; agg_eval_loop_spec; agg_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
    BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    let AE_VM_PRES_TAC =
      FIRST_ASSUM (fun h ->
        if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
           not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
           not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
          MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
          EXISTS_TAC `s0:x86state` THEN REPEAT CONJ_TAC THENL [
            ARITH_TAC;
            NONOVERLAPPING_TAC;
            ASM_REWRITE_TAC[SOME_FLAGS] THEN STACK_MAYCHANGE_TAC `5760`;
            FIRST_X_ASSUM (fun vh ->
              if is_comb (concl vh) && is_comb (rator (concl vh)) &&
                 rator (rator (concl vh)) = `vm_mem:A->x86state->bool` && rand (concl vh) = `s0:x86state`
              then MP_TAC vh THEN ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC
              else fail())
          ]
        else fail()) in
    let AE_RO_PRES_TAC = Q_RO_PRES_STACK_TAC `5760` in
    let AE_EPILOGUE_TAC =
      W (fun (_, w) ->
        let pre = lhand (rator w) in
        let rv = find_term (fun t -> is_eq t && is_comb (lhs t) && rator (lhs t) = `read RAX`) pre in
        let th = SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; rhs rv;
                        `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                       TCALC_X86_AGG_EVAL_EPILOGUE in
        MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
      REPEAT CONJ_TAC THENL [
        X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC BYTES_LOADED_Q_AGG_EVAL THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
        MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        FIRST_ASSUM (fun h ->
          if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
             not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
             not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
            MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
            EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
            REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
          else fail())
      ] in
    let AE_NEXT_AND_IH_TAC ac_tm cnt_tm hv_tm uo_tm used_tm st_tm =
      ENSURES_SEQUENCE_TAC `pc + 0x0520`
       (mk_abs (`s:x86state`, list_mk_conj [
         `bytes_loaded s (word pc) tcalc_x86_queries_mc`;
         `read RSP s = word_sub stackpointer (word 88)`;
         `read RBX s = vm`; `read RBP s = qvm`; `read R12 s = g`;
         `read R13 s = word_zx (sl_next (cur:int32))`;
         mk_eq (`read (memory :> bytes64 (word_sub stackpointer (word 80))) s`, ac_tm);
         mk_eq (`read (memory :> bytes64 (word_sub stackpointer (word 72))) s`, cnt_tm);
         mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 64))) s`, hv_tm);
         mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 60))) s`, uo_tm);
         `read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind`;
         `read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0`;
         `read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0`;
         `read (memory :> bytes64 stackpointer) s = returnaddress`;
         `q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s`;
         `q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s`;
         `q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s`;
         `q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s`;
         list_mk_comb (`q_bag_used_mem`, [`agg_kind:int32`; `bag_used:int64`; `agg_nbag:int64`; used_tm; `s:x86state`]);
         mk_comb (mk_comb (`vm_mem:A->x86state->bool`, st_tm), `s:x86state`)])) THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
        FIRST_ASSUM (fun th ->
          if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
            let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
            STRIP_ASSUME_TAC dth THEN
            STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
          else fail()) THEN
        ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x217)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 535 = pc + 1722`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--4) THEN
        RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (5--6) THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
        TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `5760`;
        SIMP_HALTS_ASSUM_TAC "agg_eval_loop_halts" THEN
        FIRST_X_ASSUM (MP_TAC o SPECL
          [`pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
           `nodes:int64`; `argv:int64`; `slots:int64`;
           `nnodes:num`; `nargv:num`; `nslots:num`;
           `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
           `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
           `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
           `val_fn:int32->int64`; `argv_fn:int32->int32`;
           `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
           `sl_space:int32->int32`; `sl_next:int32->int32`;
           `fuel_en:int32`; `first_occ:int32`; `g_space:int32`; `g_pat:int32`; `g_pat_wild:int32`; `g_wild_sym:int32`;
           `agg_kind:int32`; `agg_expected:int64`; `agg_bag:int64`; `agg_nbag:int64`;
           `score_arg:int32`; `bag_used:int64`; `cap_bag_used:int64`; `bag_fn:num->int32`;
           `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`;
           `poss_f:A->int32->int32->int64#A`; `arith_f:A->int32->int64#int64#A`;
           `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
           `ws_frame:x86state->x86state->bool`;
           ac_tm; cnt_tm; hv_tm; uo_tm; used_tm; `(sl_next:int32->int32) (cur:int32)`; st_tm;
           `stackpointer:int64`; `returnaddress:int64`;
           `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]) THEN
        ASM_REWRITE_TAC[agg_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
        TRY (ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN LIGHT_MESON_TAC[]; ALL_TAC]) THEN
        IH_ENSURES_TAC
      ] in
    ASM_CASES_TAC `cur:int32 = word 0xffffffff` THENL [
      (* End of slot list -> .Lae_done (pc + 0x06d2) -> TCALC_X86_AGG_EVAL_FINAL *)
      ASM_REWRITE_TAC[FST; SND] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x06d2`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read R12 s = g /\
            read (memory :> bytes64 (word_add g (word 16))) s = agg_expected /\
            read (memory :> bytes64 (word_add g (word 48))) s = agg_nbag /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
        SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x07d)`
          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 125 = pc + 1312`]; ALL_TAC] THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
        RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THEN
        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
        TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
        TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
        STACK_MAYCHANGE_TAC `5760`;
        MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `g:int64`;
                       `agg_kind:int32`; `agg_expected:int64`; `agg_nbag:int64`;
                       `accum:int64`; `count:int64`; `has_val:int32`; `undet_ovf:int32`;
                       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                      TCALC_X86_AGG_EVAL_FINAL) THEN
        DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
        REPEAT CONJ_TAC THENL [
          X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC BYTES_LOADED_Q_AGG_EVAL THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
          MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
          ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM (fun h ->
            if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
               not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
               not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
              MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
              EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
              REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
            else fail())
        ]
      ];
      (* cur != TR_NIL: call .Lq_fuel_tick(vm) -> pc + 0x0532 *)
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `val (cur:int32) < nslots` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `ft_ok:int64 = if ~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) st = word 0 then word 0 else word 1` THEN
      ABBREV_TAC `st1:A = if ~(fuel_en:int32 = word 0) /\ ~((vm_fuel:A->int64) st = word 0) then vm_fuel_dec st else st` THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0532`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RAX s = ft_ok /\
            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
            read R13 s = word_zx cur /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
            q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
            q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
            q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
              agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
            q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
            (vm_mem:A->x86state->bool) (st1:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_SEQUENCE_TAC `pc + 0x0003`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 96) /\
              read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x0532) /\
              read RDI s = vm /\
              read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
              read R13 s = word_zx cur /\
              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
              read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
              q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
              q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
              q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
              q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
          ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
          SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x07d)`
            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 125 = pc + 1312`]; ALL_TAC] THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
          RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--4) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT CONJ_TAC THEN
          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
          TRY (EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 143 = pc + 1330`] THEN NO_TAC) THEN
          TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
          TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
          TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
          STACK_MAYCHANGE_TAC `5760`;
          ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ ~((vm_fuel:A->int64) st = word 0)` THENL [
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `(vm_fuel:A->int64) st`;
                           `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0532):int64`]
                          TCALC_X86_Q_FUEL_TICK_CORRECT) THEN
            ANTS_TAC THENL [
              CONJ_TAC THEN NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC;
              DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
            ] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THENL [
                MATCH_MP_TAC BYTES_LOADED_Q_FUEL_TICK THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (fun h ->
                  if is_forall (concl h) && can (find_term ((=) `vm_fuel:A->int64`)) (concl h) &&
                     not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) then
                    MATCH_MP_TAC h THEN ASM_REWRITE_TAC[]
                  else fail())
              ];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
              FIRST_ASSUM (fun h ->
                if is_forall (concl h) && can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h) then
                  MATCH_MP_TAC h THEN EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                  STACK_MAYCHANGE_TAC `5760`
                else fail())
            ];
            MP_TAC (SPECL [`pc:num`; `vm:int64`; `fuel_en:int32`; `(vm_fuel:A->int64) st`;
                           `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x0532):int64`]
                          TCALC_X86_Q_FUEL_TICK_NOCHANGE) THEN
            ANTS_TAC THENL [LIGHT_MESON_TAC[]; DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))] THEN
            REPEAT CONJ_TAC THENL [
              X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THENL [
                MATCH_MP_TAC BYTES_LOADED_Q_FUEL_TICK THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[];
                FIRST_ASSUM (fun h ->
                  if is_forall (concl h) && can (find_term ((=) `vm_fuel:A->int64`)) (concl h) &&
                     not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) then
                    MATCH_MP_TAC h THEN ASM_REWRITE_TAC[]
                  else fail())
              ];
              REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
              MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
              NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
              TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
              AE_VM_PRES_TAC
            ]
          ]
        ];
        (* Fuel exhausted vs OK *)
        ASM_CASES_TAC `~(fuel_en:int32 = word 0) /\ (vm_fuel:A->int64) st = word 0` THENL [
          FIRST_ASSUM STRIP_ASSUME_TAC THEN
          ASM_REWRITE_TAC[FST; SND] THEN
          SUBGOAL_THEN `ft_ok:int64 = word 0 /\ st1:A = st` STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0770`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RAX s = word 0xfffffffffffffffe /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (vm_mem:A->x86state->bool) (st:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
            ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
            SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x08f)`
              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 143 = pc + 1330`]; ALL_TAC] THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
            RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_AND_IDEM32; VAL_WORD_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--4) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
            REPEAT CONJ_TAC THEN
            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
            TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
            TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
            STACK_MAYCHANGE_TAC `5760`;
            AE_EPILOGUE_TAC
          ];
          (* Fuel OK *)
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `ft_ok:int64 = word 1 /\ (if ~(fuel_en:int32 = word 0) then vm_fuel_dec st else st) = st1:A`
            STRIP_ASSUME_TAC THENL
          [MAP_EVERY UNABBREV_TAC ["ft_ok"; "st1"] THEN ASM_REWRITE_TAC[] THEN
           ASM_CASES_TAC `fuel_en:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
           SUBGOAL_THEN `~((vm_fuel:A->int64) st = word 0)` (fun h -> REWRITE_TAC[h] THEN NO_TAC) THEN
           LIGHT_MESON_TAC[] THEN NO_TAC; ALL_TAC] THEN
          ASM_CASES_TAC `~(g_space:int32 = word 0xffffffff) /\ ~(sl_space (cur:int32) = g_space)` THENL [
            FIRST_ASSUM STRIP_ASSUME_TAC THEN
            SUBGOAL_THEN `~(g_space:int32 = sl_space (cur:int32))` ASSUME_TAC THENL
            [ASM_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x06ba`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                  read R13 s = word_zx cur /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                  read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                  q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                  q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                  q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                    agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                  q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                  (vm_mem:A->x86state->bool) (st1:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
              FIRST_ASSUM (fun th ->
                if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                  let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                  STRIP_ASSUME_TAC dth THEN
                  STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                else fail()) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x08f)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 143 = pc + 1330`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--6) THEN
              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (7--9) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
              RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
              REPEAT CONJ_TAC THEN
              TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
              TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
              TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
              TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
              STACK_MAYCHANGE_TAC `5760`;
              AE_NEXT_AND_IH_TAC `accum:int64` `count:int64` `has_val:int32` `undet_ovf:int32` `used_fn:num->byte` `st1:A`
            ];
            (* Space matches -> call .Lq_classify(vm, qvm, g, cur) -> pc + 0x056e *)
            SUBGOAL_THEN `g_space:int32 = word 0xffffffff \/ sl_space (cur:int32) = g_space` ASSUME_TAC THENL
            [LIGHT_MESON_TAC[]; ALL_TAC] THEN
            ASM_REWRITE_TAC[] THEN
            ABBREV_TAC `cr = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                               sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym (st1:A) cur` THEN
            ABBREV_TUPLE_TAC "cr" ["crc"; "st2"] THEN
            ENSURES_SEQUENCE_TAC `pc + 0x056e`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RAX s = crc /\
                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                  read R13 s = word_zx cur /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                  read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                  q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                  q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                  q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                    agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                  q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x01d4`
               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                    read RSP s = word_sub stackpointer (word 96) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x056e) /\
                    read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\ read ECX s = cur /\
                    read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                    read R13 s = word_zx cur /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                    read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                    q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                    q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                    q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                      agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                    q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                    (vm_mem:A->x86state->bool) (st1:A) s` THEN
              CONJ_TAC THENL [
                ASM_CASES_TAC `g_space:int32 = word 0xffffffff` THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                  FIRST_ASSUM (fun th ->
                    if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                      let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                      STRIP_ASSUME_TAC dth THEN
                      STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                    else fail()) THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
                  ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x08f)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 143 = pc + 1330`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--6) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (7--9) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--14) THEN
                  ENSURES_FINAL_STATE_TAC THEN
                  ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                  TRY_CONJS_TAC [
                    PRESERVE_QUERIES_BYTES_TAC;
                    EXPAND_TAC "pc_ae" THEN WORD_PC_TAC;
                    EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 203 = pc + 1390`];
                    PRESERVE_REG32_TAC ECX;
                    ALL_TAC
                  ] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
                  TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `5760`;
                  SUBGOAL_THEN `sl_space (cur:int32) = g_space` ASSUME_TAC THENL [LIGHT_MESON_TAC[]; ALL_TAC] THEN
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                  FIRST_ASSUM (fun th ->
                    if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                      let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                      STRIP_ASSUME_TAC dth THEN
                      STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                    else fail()) THEN
                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                    check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
                  ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x08f)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 143 = pc + 1330`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_WORD_32; WORD_AND_IDEM32; VAL_WORD_1; ARITH_RULE `~(1 = 0)`] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--6) THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (7--9) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                  RESOLVE_RIP_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--16) THEN
                  ENSURES_FINAL_STATE_TAC THEN
                  ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32] THEN
                  TRY_CONJS_TAC [
                    PRESERVE_QUERIES_BYTES_TAC;
                    EXPAND_TAC "pc_ae" THEN WORD_PC_TAC;
                    EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 203 = pc + 1390`];
                    PRESERVE_REG32_TAC ECX;
                    ALL_TAC
                  ] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
                  TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `5760`
                ];
                (* Call TCALC_X86_Q_CLASSIFY_CORRECT *)
                MP_TAC (GEN `r14_any:int64` (SPECL
                  [`pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
                   `nodes:int64`; `argv:int64`; `slots:int64`;
                   `nnodes:num`; `nargv:num`; `nslots:num`;
                   `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                   `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                   `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                   `val_fn:int32->int64`; `argv_fn:int32->int32`;
                   `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
                   `sl_space:int32->int32`; `sl_next:int32->int32`;
                   `g_pat:int32`; `g_pat_wild:int32`; `g_wild_sym:int32`;
                   `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`;
                   `poss_f:A->int32->int32->int64#A`;
                   `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                   `st1:A`; `cur:int32`;
                   `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x056e):int64`;
                   `vm:int64`; `qvm:int64`; `g:int64`; `word_zx (cur:int32):int64`; `r14_any:int64`]
                  TCALC_X86_Q_CLASSIFY_CORRECT)) THEN
                DISCH_THEN (fun gth ->
                  MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
                  EXISTS_TAC `\s. ?r14_any:int64.
                    bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                    read RIP s = word (pc + 0x01d4) /\
                    read RSP s = word_sub stackpointer (word 96) /\
                    read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x056e) /\
                    read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\ read ECX s = cur /\
                    read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                    read R13 s = word_zx cur /\ read R14 s = r14_any /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                    read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                    q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                    q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                    q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                      agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                    q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                    (vm_mem:A->x86state->bool) (st1:A) s` THEN
                  CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                    EXISTS_TAC `read R14 s` THEN ASM_REWRITE_TAC[];
                    ENSURES_EXISTS_LEFT_TAC THEN X_GEN_TAC `r14_any:int64` THEN
                    MP_TAC (SPEC `r14_any:int64` gth)
                  ]) THEN
                ANTS_TAC THENL [
                  REPEAT CONJ_TAC THEN
                  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
                  TRY (DISCH_TAC THEN NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN
                       FIRST_ASSUM (fun h -> if is_imp (concl h) && lhand (concl h) = `~(slot_opened:int64 = word 0)` then
                         STRIP_ASSUME_TAC (MP h (ASSUME `~(slot_opened:int64 = word 0)`)) else fail()) THEN
                       NONOVERLAPPING_TAC THEN NO_TAC) THEN
                  TRY (MAP_EVERY X_GEN_TAC [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] THEN
                       STRIP_TAC THEN X_GEN_TAC `st0:A` THEN DISCH_TAC THEN
                       RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
                       FIRST_X_ASSUM (fun h ->
                         if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
                            not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
                            not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
                           MP_TAC (SPECL [`stk_p0:int64`; `k0:num`; `s0_v:x86state`; `s1_v:x86state`] h)
                         else fail()) THEN
                       ASM_REWRITE_TAC[SOME_FLAGS; NONOVERLAPPING_EMPTY] THEN
                       ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN TRY (NONOVERLAPPING_TAC THEN NO_TAC) THEN SAFE_MONOTONE_MAYCHANGE_TAC;
                                       DISCH_THEN (MP_TAC o SPEC `st0:A`) THEN ASM_REWRITE_TAC[]] THEN NO_TAC) THEN
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN DISCH_TAC THEN
                  FIRST_ASSUM (fun h ->
                    if is_ws_pres_term `ws_frame:x86state->x86state->bool` (concl h) then
                      STRIP_ASSUME_TAC (MP (SPECL [`s0:x86state`; `s1:x86state`] h) (ASSUME `(ws_frame:x86state->x86state->bool) s0 s1`))
                    else fail()) THEN
                  ASM_REWRITE_TAC[] THEN NORM_STACK_ASSUMS_TAC THEN
                  MATCH_MP_TAC (SPEC `16` READ_BYTES_EQ_SUBRANGE) THEN
                  EXISTS_TAC `word_sub (stackpointer:int64) (word 5760)` THEN EXISTS_TAC `5768` THEN
                  ASM_REWRITE_TAC[] THEN
                  CONJ_TAC THENL [CONV_TAC WORD_RULE; ARITH_TAC];
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                  REPEAT CONJ_TAC THENL [
                    X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                    FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                      check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN ASM_REWRITE_TAC[];
                    REWRITE_TAC[q_classify_write_frame; SOME_FLAGS] THEN
                    NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                    MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                    REWRITE_TAC[q_classify_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                    NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["crc"; "st2"; "cr"] THEN ASM_REWRITE_TAC[] THEN
                    Q_PM_TRAMPOLINE_PRES_TAC
                  ]
                ]
              ];
              (* Dispatch on crc at pc + 0x056e *)
              ASM_CASES_TAC `ival (crc:int64) < &0` THENL [
                ASM_REWRITE_TAC[FST; SND] THEN
                ENSURES_SEQUENCE_TAC `pc + 0x0770`
                 `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                      read RSP s = word_sub stackpointer (word 88) /\
                      read RAX s = crc /\
                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                      (vm_mem:A->x86state->bool) (st2:A) s` THEN
                CONJ_TAC THENL [
                  ENSURES_INIT_TAC "s0" THEN
                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                  ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                  SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x0cb)`
                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 203 = pc + 1390`]; ALL_TAC] THEN
                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                  RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                  TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                  TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                  STACK_MAYCHANGE_TAC `5760`;
                  AE_EPILOGUE_TAC
                ];
                ABBREV_TAC `crc32:int32 = word_subword (crc:int64) (0, 32)` THEN
                ASM_CASES_TAC `crc32:int32 = word 0` THENL [
                  (* CLS_NO -> .Lae_next *)
                  ASM_REWRITE_TAC[] THEN
                  ENSURES_SEQUENCE_TAC `pc + 0x06ba`
                   `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                        read RSP s = word_sub stackpointer (word 88) /\
                        read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                        read R13 s = word_zx cur /\
                        read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                        read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                        read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                        read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                        read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                        q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                        q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                        q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                        q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                          agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                        q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                        (vm_mem:A->x86state->bool) (st2:A) s` THEN
                  CONJ_TAC THENL [
                    ENSURES_INIT_TAC "s0" THEN
                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                    ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                    SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x0cb)`
                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 203 = pc + 1390`]; ALL_TAC] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                    X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--4) THEN
                    RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                    REPEAT CONJ_TAC THEN
                    TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                    TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                    TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
                    TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                    STACK_MAYCHANGE_TAC `5760`;
                    AE_NEXT_AND_IH_TAC `accum:int64` `count:int64` `has_val:int32` `undet_ovf:int32` `used_fn:num->byte` `st2:A`
                  ];
                  ASM_CASES_TAC `crc32:int32 = word 2` THENL [
                    (* CLS_POSSIBLE -> return 0 *)
                    ASM_REWRITE_TAC[FST; SND] THEN
                    ENSURES_SEQUENCE_TAC `pc + 0x0770`
                     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                          read RSP s = word_sub stackpointer (word 88) /\
                          read RAX s = word 0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                          read (memory :> bytes64 stackpointer) s = returnaddress /\
                          (vm_mem:A->x86state->bool) (st2:A) s` THEN
                    CONJ_TAC THENL [
                      ENSURES_INIT_TAC "s0" THEN
                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                      ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                      SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x0cb)`
                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 203 = pc + 1390`]; ALL_TAC] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--4) THEN
                      RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (5--6) THEN
                      RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (7--8) THEN
                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                      REPEAT CONJ_TAC THEN
                      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                      TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                      TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                      STACK_MAYCHANGE_TAC `5760`;
                      AE_EPILOGUE_TAC
                    ];
                    ASM_CASES_TAC `crc32:int32 = word 3` THENL [
                      (* CLS_UNDET -> undet_ovf = 1 -> .Lae_next *)
                      ASM_REWRITE_TAC[] THEN
                      ENSURES_SEQUENCE_TAC `pc + 0x06ba`
                       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                            read RSP s = word_sub stackpointer (word 88) /\
                            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                            read R13 s = word_zx cur /\
                            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count /\
                            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = word 1 /\
                            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                            read (memory :> bytes64 stackpointer) s = returnaddress /\
                            q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                            q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                            q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                            q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                              agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                            q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                            (vm_mem:A->x86state->bool) (st2:A) s` THEN
                      CONJ_TAC THENL [
                        ENSURES_INIT_TAC "s0" THEN
                        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                        ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                        SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x0cb)`
                          (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                        [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 203 = pc + 1390`]; ALL_TAC] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                        RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--4) THEN
                        RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (5--6) THEN
                        RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (7--8) THEN
                        RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [9] THEN
                        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                        REPEAT CONJ_TAC THEN
                        TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                        TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                        TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                        TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
                        TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                        STACK_MAYCHANGE_TAC `5760`;
                        AE_NEXT_AND_IH_TAC `accum:int64` `count:int64` `has_val:int32` `word 1:int32` `used_fn:num->byte` `st2:A`
                      ];
                      (* CLS_DEFINITE: count' = count + 1 *)
                      ABBREV_TAC `count':int64 = word_add (count:int64) (word 1)` THEN
                      ASM_CASES_TAC `agg_kind:int32 = word 0` THENL [
                        (* AGG_SIZE -> .Lae_next *)
                        ASM_REWRITE_TAC[] THEN
                        ENSURES_SEQUENCE_TAC `pc + 0x06ba`
                         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                              read RSP s = word_sub stackpointer (word 88) /\
                              read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                              read R13 s = word_zx cur /\
                              read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                              read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count' /\
                              read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                              read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                              read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                              q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                              q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                              q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                              q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                                agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                              q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                              (vm_mem:A->x86state->bool) (st2:A) s` THEN
                        CONJ_TAC THENL [
                          ENSURES_INIT_TAC "s0" THEN
                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                          ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                          SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x0cb)`
                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 203 = pc + 1390`]; ALL_TAC] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--4) THEN
                          RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (5--6) THEN
                          RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (7--8) THEN
                          RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (9--12) THEN
                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                          ENSURES_FINAL_STATE_TAC THEN
                          ASM_REWRITE_TAC[ASSUME `word_add (count:int64) (word 1) = count'`] THEN
                          REPEAT CONJ_TAC THEN
                          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                          TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                          TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                          TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
                          TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                          STACK_MAYCHANGE_TAC `5760`;
                          AE_NEXT_AND_IH_TAC `accum:int64` `count':int64` `has_val:int32` `undet_ovf:int32` `used_fn:num->byte` `st2:A`
                        ];
                        ASM_CASES_TAC `agg_kind:int32 = word 4` THENL [
                          (* AGG_BAG: call TCALC_X86_AGG_BAG_MATCH_LOOP *)
                          ASM_REWRITE_TAC[] THEN
                          ABBREV_TAC `bm = agg_bag_match_spec (val (agg_nbag:int64)) same_f bag_fn used_fn ((sl_label:int32->int32) (cur:int32)) 0 (st2:A)` THEN
                          ABBREV_TUPLE_TAC "bm" ["brc"; "used'"; "st3"] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x0668`
                           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                read RSP s = word_sub stackpointer (word 88) /\
                                read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                                read R13 s = word_zx cur /\ read R14 s = word 0 /\ read R15 s = word_zx (sl_label cur) /\
                                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count' /\
                                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                                read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                                  agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                                q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                                (vm_mem:A->x86state->bool) (st2:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_INIT_TAC "s0" THEN
                            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                            FIRST_ASSUM (fun th ->
                              if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                                let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                                STRIP_ASSUME_TAC dth THEN
                                STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                              else fail()) THEN
                            ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                            SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x0cb)`
                              (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                            [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 203 = pc + 1390`]; ALL_TAC] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                            RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--4) THEN
                            RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (5--6) THEN
                            RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (7--8) THEN
                            RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (9--12) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (13--14) THEN
                            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (15--18) THEN
                            RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (19--20) THEN
                            ENSURES_FINAL_STATE_TAC THEN
                            ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; WORD_XOR_REFL;
                                            ASSUME `word_add (count:int64) (word 1) = count'`] THEN
                            REPEAT CONJ_TAC THEN
                            TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                            TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                            TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                            TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
                            TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                            STACK_MAYCHANGE_TAC `5760`;
                            (* Run bag_match_loop -> branches on brc = word 1 *)
                            ASM_CASES_TAC `brc:int64 = word 1` THENL [
                              ASM_REWRITE_TAC[] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x06ba`
                               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                    read RSP s = word_sub stackpointer (word 88) /\
                                    read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                                    read R13 s = word_zx cur /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count' /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                    q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                                    q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                    q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                                      agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                                    q_bag_used_mem agg_kind bag_used agg_nbag used' s /\
                                    (vm_mem:A->x86state->bool) (st3:A) s` THEN
                              CONJ_TAC THENL [
                                MP_TAC (SPECL
                                  [`val (agg_nbag:int64)`; `0`; `pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
                                   `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                                   `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                                   `agg_bag:int64`; `agg_nbag:int64`; `bag_used:int64`; `bag_fn:num->int32`;
                                   `same_f:A->int32->int32->int64#A`; `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                                   `used_fn:num->byte`; `(sl_label:int32->int32) (cur:int32)`; `cur:int32`; `st2:A`;
                                   `accum:int64`; `count':int64`; `has_val:int32`; `undet_ovf:int32`; `agg_kind:int32`;
                                   `stackpointer:int64`; `returnaddress:int64`;
                                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                                  TCALC_X86_AGG_BAG_MATCH_LOOP) THEN
                                ANTS_TAC THENL [
                                  REWRITE_TAC[SOME_FLAGS] THEN Q_UNLOCK_COND_NONOVERLAP_TAC THEN
                                  REPEAT CONJ_TAC THEN
                                  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                  TRY (ARITH_TAC THEN NO_TAC) THEN
                                  TRY (FIRST_ASSUM (fun h ->
                                    if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
                                       not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
                                       not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
                                      ACCEPT_TAC (REWRITE_RULE[ASSUME `agg_kind:int32 = word 4`; SOME_FLAGS] h)
                                    else fail()) THEN NO_TAC) THEN
                                  TRY (MAP_EVERY X_GEN_TAC [`s0_w:x86state`; `s1_w:x86state`] THEN DISCH_TAC THEN
                                    FIRST_ASSUM (fun h ->
                                      if is_ws_pres_term `ws_frame:x86state->x86state->bool` (concl h) then
                                        STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `agg_kind:int32 = word 4`]
                                          (MP (SPECL [`s0_w:x86state`; `s1_w:x86state`] h)
                                              (ASSUME `(ws_frame:x86state->x86state->bool) s0_w s1_w`))) THEN
                                        ASM_REWRITE_TAC[]
                                      else fail()) THEN NO_TAC) THEN
                                  TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN LIGHT_MESON_TAC[];
                                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                                ] THEN
                                REPEAT CONJ_TAC THENL [
                                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
                                    check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
                                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                                    check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
                                  ASM_SIMP_TAC[];
                                  REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                                  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                                  NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["brc"; "used'"; "st3"; "bm"] THEN
                                  FIRST_ASSUM (fun hc ->
                                    if is_eq (concl hc) && rand (concl hc) = `word 1:int64` &&
                                       can (find_term (fun t -> is_const t && fst (dest_const t) = "agg_bag_match_spec")) (lhs (concl hc)) then
                                      FIRST_X_ASSUM (fun h ->
                                        if is_cond (concl h) then
                                          STRIP_ASSUME_TAC (REWRITE_RULE[hc; ASSUME `agg_kind:int32 = word 4`] h)
                                        else fail())
                                    else fail()) THEN
                                  ASM_REWRITE_TAC[] THEN
                                  Q_PM_TRAMPOLINE_PRES_TAC
                                ];
                                AE_NEXT_AND_IH_TAC `accum:int64` `count':int64` `has_val:int32` `undet_ovf:int32` `used':num->byte` `st3:A`
                              ];
                              (* brc != word 1 -> bag_match_loop landed at 0x0770 with RAX = brc -> epilogue *)
                              ASM_REWRITE_TAC[FST; SND] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x0770`
                               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                    read RSP s = word_sub stackpointer (word 88) /\
                                    read RAX s = brc /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    (vm_mem:A->x86state->bool) (st3:A) s` THEN
                              CONJ_TAC THENL [
                                MP_TAC (SPECL
                                  [`val (agg_nbag:int64)`; `0`; `pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
                                   `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                                   `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                                   `agg_bag:int64`; `agg_nbag:int64`; `bag_used:int64`; `bag_fn:num->int32`;
                                   `same_f:A->int32->int32->int64#A`; `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                                   `used_fn:num->byte`; `(sl_label:int32->int32) (cur:int32)`; `cur:int32`; `st2:A`;
                                   `accum:int64`; `count':int64`; `has_val:int32`; `undet_ovf:int32`; `agg_kind:int32`;
                                   `stackpointer:int64`; `returnaddress:int64`;
                                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                                  TCALC_X86_AGG_BAG_MATCH_LOOP) THEN
                                ANTS_TAC THENL [
                                  REWRITE_TAC[SOME_FLAGS] THEN Q_UNLOCK_COND_NONOVERLAP_TAC THEN
                                  REPEAT CONJ_TAC THEN
                                  TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                  TRY (ARITH_TAC THEN NO_TAC) THEN
                                  TRY (FIRST_ASSUM (fun h ->
                                    if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
                                       not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
                                       not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
                                      ACCEPT_TAC (REWRITE_RULE[ASSUME `agg_kind:int32 = word 4`; SOME_FLAGS] h)
                                    else fail()) THEN NO_TAC) THEN
                                  TRY (MAP_EVERY X_GEN_TAC [`s0_w:x86state`; `s1_w:x86state`] THEN DISCH_TAC THEN
                                    FIRST_ASSUM (fun h ->
                                      if is_ws_pres_term `ws_frame:x86state->x86state->bool` (concl h) then
                                        STRIP_ASSUME_TAC (REWRITE_RULE[ASSUME `agg_kind:int32 = word 4`]
                                          (MP (SPECL [`s0_w:x86state`; `s1_w:x86state`] h)
                                              (ASSUME `(ws_frame:x86state->x86state->bool) s0_w s1_w`))) THEN
                                        ASM_REWRITE_TAC[]
                                      else fail()) THEN NO_TAC) THEN
                                  TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN LIGHT_MESON_TAC[];
                                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                                ] THEN
                                REPEAT CONJ_TAC THENL [
                                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_vm_ro_mem; LET_DEF; LET_END_DEF] o
                                    check (fun th -> can (find_term ((=) `q_vm_ro_mem`)) (concl th))) THEN
                                  FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                                    check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
                                  ASM_SIMP_TAC[];
                                  REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                                  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                                  MAP_EVERY UNABBREV_TAC ["brc"; "used'"; "st3"; "bm"] THEN
                                  FIRST_ASSUM (fun hc ->
                                    if is_neg (concl hc) && is_eq (rand (concl hc)) &&
                                       rand (rand (concl hc)) = `word 1:int64` &&
                                       can (find_term (fun t -> is_const t && fst (dest_const t) = "agg_bag_match_spec")) (lhs (rand (concl hc))) then
                                      FIRST_X_ASSUM (fun h ->
                                        if is_cond (concl h) then STRIP_ASSUME_TAC (REWRITE_RULE[hc] h) else fail())
                                    else fail()) THEN
                                  ASM_REWRITE_TAC[]
                                ];
                                AE_EPILOGUE_TAC
                              ]
                            ]
                          ];
                          (* Score-based agg (SUM=1, MIN=2, MAX=3, or unknown): call .Lq_score -> pc + 0x05d4 *)
                          ASM_REWRITE_TAC[] THEN
                          ABBREV_TAC `sr = q_score_spec deref_f arith_f kind_fn nargs_fn args_fn argv_fn (st2:A) ((sl_label:int32->int32) (cur:int32)) score_arg` THEN
                          ABBREV_TUPLE_TAC "sr" ["src"; "sv"; "st3"] THEN
                          ENSURES_SEQUENCE_TAC `pc + 0x05d4`
                           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                read RSP s = word_sub stackpointer (word 88) /\
                                read RAX s = src /\
                                (~(ival src < &0) /\ ~(src = word 0)
                                 ==> read (memory :> bytes64 (word_sub stackpointer (word 88))) s = sv) /\
                                read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                                read R13 s = word_zx cur /\
                                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count' /\
                                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                                read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                read (memory :> bytes64 stackpointer) s = returnaddress /\
                                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                                  agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                                q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                                (vm_mem:A->x86state->bool) (st3:A) s` THEN
                          CONJ_TAC THENL [
                            ENSURES_SEQUENCE_TAC `pc + 0x02d2`
                             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                  read RSP s = word_sub stackpointer (word 96) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x05d4) /\
                                  read RDI s = vm /\ read RSI s = qvm /\
                                  read EDX s = sl_label cur /\ read ECX s = score_arg /\
                                  read R8 s = word_sub stackpointer (word 88) /\
                                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                                  read R13 s = word_zx cur /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count' /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                  q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                                  q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                  q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                                    agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                                  q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
                            CONJ_TAC THENL [
                              ENSURES_INIT_TAC "s0" THEN
                              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                              FIRST_ASSUM (fun th ->
                                if can (find_term ((=) `q_slots_ro_mem`)) (concl th) then
                                  let dth = REWRITE_RULE[q_slots_ro_mem; LET_DEF; LET_END_DEF] th in
                                  STRIP_ASSUME_TAC dth THEN
                                  STRIP_ASSUME_TAC (MP (SPEC `cur:int32` (CONJUNCT2 dth)) (ASSUME `val (cur:int32) < nslots`))
                                else fail()) THEN
                              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                                check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
                              ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                              SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x0cb)`
                                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 203 = pc + 1390`]; ALL_TAC] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                              RESOLVE_RIP_TAC[WORD_AND_IDEM64; Q_BIT63_EQ_IVAL_LT_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (3--4) THEN
                              RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (5--6) THEN
                              RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (7--8) THEN
                              RESOLVE_RIP_TAC[ASSUME `word_subword (crc:int64) (0, 32) = (crc32:int32)`; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (9--12) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (13--14) THEN
                              RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (15--18) THEN
                              RULE_ASSUM_TAC (REWRITE_RULE[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32; Q_NODE40_ADDR]) THEN
                              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (19--24) THEN
                              ENSURES_FINAL_STATE_TAC THEN
                              ASM_REWRITE_TAC[WORD_SUBWORD_ZX32; WORD_ZX_32_64_32;
                                              ASSUME `word_add (count:int64) (word 1) = count'`] THEN
                              TRY_CONJS_TAC [
                                PRESERVE_QUERIES_BYTES_TAC;
                                EXPAND_TAC "pc_ae" THEN WORD_PC_TAC;
                                EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 305 = pc + 1492`];
                                PRESERVE_REG32_TAC EDX;
                                PRESERVE_REG32_TAC ECX;
                                ALL_TAC
                              ] THEN
                              REPEAT CONJ_TAC THEN
                              TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                              TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
                              TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                              STACK_MAYCHANGE_TAC `5760`;
                              (* Call TCALC_X86_Q_SCORE_CORRECT *)
                              MP_TAC (GEN `r14_any:int64` (SPECL
                                [`pc:num`; `vm:int64`; `qvm:int64`; `nodes:int64`; `argv:int64`;
                                 `nnodes:num`; `nargv:num`;
                                 `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
                                 `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
                                 `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
                                 `val_fn:int32->int64`; `argv_fn:int32->int32`;
                                 `deref_f:A->int32->int64#A`; `arith_f:A->int32->int64#int64#A`;
                                 `vm_mem:A->x86state->bool`; `ws_frame:x86state->x86state->bool`;
                                 `st2:A`; `(sl_label:int32->int32) (cur:int32)`; `score_arg:int32`;
                                 `word_sub (stackpointer:int64) (word 88)`;
                                 `word_sub (stackpointer:int64) (word 96)`; `word (pc + 0x05d4):int64`;
                                 `vm:int64`; `qvm:int64`; `g:int64`; `word_zx (cur:int32):int64`; `r14_any:int64`]
                                TCALC_X86_Q_SCORE_CORRECT)) THEN
                              DISCH_THEN (fun gth ->
                                MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
                                EXISTS_TAC `\s. ?r14_any:int64.
                                  bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                  read RIP s = word (pc + 0x02d2) /\
                                  read RSP s = word_sub stackpointer (word 96) /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 96))) s = word (pc + 0x05d4) /\
                                  read RDI s = vm /\ read RSI s = qvm /\
                                  read EDX s = sl_label (cur:int32) /\ read ECX s = score_arg /\
                                  read R8 s = word_sub stackpointer (word 88) /\
                                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                                  read R13 s = word_zx (cur:int32) /\ read R14 s = r14_any /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count' /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 60))) s = undet_ovf /\
                                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                                  q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                  q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                                  q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                  q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                                    agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                                  q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                                  (vm_mem:A->x86state->bool) (st2:A) s` THEN
                                CONJ_TAC THENL [
                                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN
                                  EXISTS_TAC `read R14 s` THEN ASM_REWRITE_TAC[];
                                  ENSURES_EXISTS_LEFT_TAC THEN X_GEN_TAC `r14_any:int64` THEN
                                  MP_TAC (SPEC `r14_any:int64` gth)
                                ]) THEN
                              ANTS_TAC THENL [
                                REPEAT CONJ_TAC THEN
                                TRY (ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                TRY (NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
                                TRY (DISCH_TAC THEN
                                     FIRST_ASSUM (fun h ->
                                       if is_imp (concl h) && lhand (concl h) = `~(slot_opened:int64 = word 0)` then
                                         STRIP_ASSUME_TAC (MP h (ASSUME `~(slot_opened:int64 = word 0)`))
                                       else fail()) THEN
                                     NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN NONOVERLAPPING_TAC THEN NO_TAC) THEN
                                TRY (REPEAT STRIP_TAC THEN
                                     RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
                                     FIRST_ASSUM (fun h ->
                                       if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
                                          not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
                                          not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
                                         MATCH_MP_TAC (SPECL [`word_sub (stackpointer:int64) (word 96)`; `440`] h) THEN
                                         EXISTS_TAC `s:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                                         REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
                                       else fail()) THEN NO_TAC) THEN
                                MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN DISCH_TAC THEN
                                FIRST_ASSUM (fun h ->
                                  if is_ws_pres_term `ws_frame:x86state->x86state->bool` (concl h) then
                                    STRIP_ASSUME_TAC (MP (SPECL [`s0:x86state`; `s1:x86state`] h) (ASSUME `(ws_frame:x86state->x86state->bool) s0 s1`))
                                  else fail()) THEN
                                ASM_REWRITE_TAC[] THEN NORM_STACK_ASSUMS_TAC THEN
                                MATCH_MP_TAC (SPEC `5624` READ_BYTES_EQ_SUBRANGE) THEN
                                EXISTS_TAC `word_sub (stackpointer:int64) (word 5760)` THEN EXISTS_TAC `5768` THEN
                                ASM_REWRITE_TAC[] THEN
                                CONJ_TAC THENL [CONV_TAC WORD_RULE; ARITH_TAC];
                                DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
                                REPEAT CONJ_TAC THENL [
                                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                                  REWRITE_TAC[q_score_write_frame; SOME_FLAGS] THEN
                                  NORM_STACK_ASSUMS_TAC THEN STACK_FRAME_TAC `5760` THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN
                                  REWRITE_TAC[q_score_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
                                  NORM_STACK_ASSUMS_TAC THEN MAP_EVERY UNABBREV_TAC ["src"; "sv"; "st3"; "sr"] THEN ASM_REWRITE_TAC[] THEN
                                  Q_PM_TRAMPOLINE_PRES_TAC
                                ]
                              ]
                            ];
                            (* Dispatch on src at pc + 0x05d4 *)
                            ASM_CASES_TAC `ival (src:int64) < --(&1)` THENL [
                              ASM_REWRITE_TAC[FST; SND] THEN
                              ENSURES_SEQUENCE_TAC `pc + 0x0770`
                               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                    read RSP s = word_sub stackpointer (word 88) /\
                                    read RAX s = src /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                                    (vm_mem:A->x86state->bool) (st3:A) s` THEN
                              CONJ_TAC THENL [
                                ENSURES_INIT_TAC "s0" THEN
                                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                                ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                                SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x131)`
                                  (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 305 = pc + 1492`]; ALL_TAC] THEN
                                X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                                RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; IVAL_WORD_NEG1; INT_NOT_LE] THEN
                                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                REPEAT CONJ_TAC THEN
                                TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                                STACK_MAYCHANGE_TAC `5760`;
                                AE_EPILOGUE_TAC
                              ];
                              ASM_CASES_TAC `src:int64 = word 0xffffffffffffffff` THENL [
                                (* Score overflow -> undet_ovf = 1 -> .Lae_next *)
                                ASM_REWRITE_TAC[] THEN
                                ENSURES_SEQUENCE_TAC `pc + 0x06ba`
                                 `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                      read RSP s = word_sub stackpointer (word 88) /\
                                      read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                                      read R13 s = word_zx cur /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 80))) s = accum /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count' /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 64))) s = has_val /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 60))) s = word 1 /\
                                      read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                      read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                      read (memory :> bytes64 stackpointer) s = returnaddress /\
                                      q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                                      q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                                      q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                                      q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                                        agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                                      q_bag_used_mem agg_kind bag_used agg_nbag used_fn s /\
                                      (vm_mem:A->x86state->bool) (st3:A) s` THEN
                                CONJ_TAC THENL [
                                  ENSURES_INIT_TAC "s0" THEN
                                  FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                                  ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                                  SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x131)`
                                    (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                  [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 305 = pc + 1492`]; ALL_TAC] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                                  RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; INT_LE_REFL] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [3] THEN
                                  RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                  X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [4] THEN
                                  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                  REPEAT CONJ_TAC THEN
                                  TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                  TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                  TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                  TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
                                  TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                                  STACK_MAYCHANGE_TAC `5760`;
                                  AE_NEXT_AND_IH_TAC `accum:int64` `count':int64` `has_val:int32` `word 1:int32` `used_fn:num->byte` `st3:A`
                                ];
                                ASM_CASES_TAC `src:int64 = word 0` THENL [
                                  (* NotInt -> return 0 *)
                                  ASM_REWRITE_TAC[FST; SND] THEN
                                  ENSURES_SEQUENCE_TAC `pc + 0x0770`
                                   `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                        read RSP s = word_sub stackpointer (word 88) /\
                                        read RAX s = word 0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                        read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                        read (memory :> bytes64 stackpointer) s = returnaddress /\
                                        (vm_mem:A->x86state->bool) (st3:A) s` THEN
                                  CONJ_TAC THENL [
                                    ENSURES_INIT_TAC "s0" THEN
                                    FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                                    ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                                    SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x131)`
                                      (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                    [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 305 = pc + 1492`]; ALL_TAC] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                                    RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; IVAL_WORD_0; IVAL_WORD_NEG1; INT_ARITH `--(&1) <= &0`] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [3] THEN
                                    RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (4--5) THEN
                                    RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
                                    X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--7) THEN
                                    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                    REPEAT CONJ_TAC THEN
                                    TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                    TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                    TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                                    STACK_MAYCHANGE_TAC `5760`;
                                    AE_EPILOGUE_TAC
                                  ];
                                  (* Valid integer score sv: update accum/has_val/undet_ovf according to agg_kind *)
                                  ASM_REWRITE_TAC[] THEN
                                  SUBGOAL_THEN `--(&1) <= ival (src:int64) /\ ~(ival src < &0)` STRIP_ASSUME_TAC THENL
                                  [CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM INT_NOT_LT];
                                    DISCH_TAC THEN
                                    SUBGOAL_THEN `ival (src:int64) = ival (word 0xffffffffffffffff:int64)` MP_TAC THENL
                                    [REWRITE_TAC[IVAL_WORD_NEG1] THEN SAFE_INT_ARITH_TAC;
                                     ASM_REWRITE_TAC[IVAL_EQ]]]; ALL_TAC] THEN
                                  let AE_SCORE_STEP_TAC ac_tm hv_tm uo_tm steps =
                                    ENSURES_SEQUENCE_TAC `pc + 0x06ba`
                                     (mk_abs (`s:x86state`, list_mk_conj [
                                       `bytes_loaded s (word pc) tcalc_x86_queries_mc`;
                                       `read RSP s = word_sub stackpointer (word 88)`;
                                       `read RBX s = vm`; `read RBP s = qvm`; `read R12 s = g`;
                                       `read R13 s = word_zx cur`;
                                       mk_eq (`read (memory :> bytes64 (word_sub stackpointer (word 80))) s`, ac_tm);
                                       `read (memory :> bytes64 (word_sub stackpointer (word 72))) s = count'`;
                                       mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 64))) s`, hv_tm);
                                       mk_eq (`read (memory :> bytes32 (word_sub stackpointer (word 60))) s`, uo_tm);
                                       `read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind`;
                                       `read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0`;
                                       `read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0`;
                                       `read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0`;
                                       `read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0`;
                                       `read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0`;
                                       `read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0`;
                                       `read (memory :> bytes64 stackpointer) s = returnaddress`;
                                       `q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s`;
                                       `q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s`;
                                       `q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s`;
                                       `q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s`;
                                       `q_bag_used_mem agg_kind bag_used agg_nbag used_fn s`;
                                       `(vm_mem:A->x86state->bool) (st3:A) s`])) THEN
                                    CONJ_TAC THENL [
                                      ENSURES_INIT_TAC "s0" THEN
                                      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                                      TRY (fun (asl, _ as gl) ->
                                        FIRST_ASSUM (fun th ->
                                          if is_imp (concl th) && can (find_term ((=) `sv:int64`)) (concl th) then
                                            ASSUME_TAC (MP th (q_find_ant asl (lhand (concl th))))
                                          else fail()) gl) THEN
                                      ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                                      SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x131)`
                                        (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                      [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 305 = pc + 1492`]; ALL_TAC] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                                      RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; IVAL_WORD_NEG1] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [3] THEN
                                      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (4--5) THEN
                                      RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                      steps THEN
                                      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                      REPEAT CONJ_TAC THEN
                                      TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                      TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                      TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                                      TRY (AE_RO_PRES_TAC THEN NO_TAC) THEN
                                      TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                                      STACK_MAYCHANGE_TAC `5760`;
                                      AE_NEXT_AND_IH_TAC ac_tm `count':int64` hv_tm uo_tm `used_fn:num->byte` `st3:A`
                                    ] in
                                  ASM_CASES_TAC `agg_kind:int32 = word 1` THENL [
                                    (* AGG_SUM *)
                                    ASM_CASES_TAC `ival (accum:int64) + ival (sv:int64) = ival (word_add accum sv)` THENL [
                                      ASM_REWRITE_TAC[] THEN
                                      AE_SCORE_STEP_TAC `word_add (accum:int64) sv` `has_val:int32` `undet_ovf:int32`
                                        (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--9) THEN
                                         RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                         X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--12) THEN
                                         RESOLVE_RIP_TAC[INT_ADD_SYM; WORD_ADD_SYM] THEN
                                         X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (13--14));
                                      ASM_REWRITE_TAC[] THEN
                                      AE_SCORE_STEP_TAC `accum:int64` `has_val:int32` `word 1:int32`
                                        (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--9) THEN
                                         RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                         X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--12) THEN
                                         RESOLVE_RIP_TAC[INT_ADD_SYM; WORD_ADD_SYM] THEN
                                         X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [13])
                                    ];
                                    ASM_CASES_TAC `agg_kind:int32 = word 2` THENL [
                                      (* AGG_MIN *)
                                      ASM_CASES_TAC `has_val:int32 = word 0` THENL [
                                        ASM_REWRITE_TAC[] THEN
                                        AE_SCORE_STEP_TAC `sv:int64` `word 1:int32` `undet_ovf:int32`
                                          (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--9) THEN
                                           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                           X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                                           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                           X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                                           RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                                           X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--16));
                                        ASM_CASES_TAC `ival (sv:int64) < ival (accum:int64)` THENL [
                                          ASM_REWRITE_TAC[] THEN
                                          AE_SCORE_STEP_TAC `sv:int64` `word 1:int32` `undet_ovf:int32`
                                            (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--9) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--15) THEN
                                             RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; INT_NOT_LE] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (16--18));
                                          ASM_REWRITE_TAC[] THEN
                                          SUBGOAL_THEN `ival (accum:int64) <= ival (sv:int64)` ASSUME_TAC THENL
                                          [ASM_REWRITE_TAC[GSYM INT_NOT_LT]; ALL_TAC] THEN
                                          AE_SCORE_STEP_TAC `accum:int64` `has_val:int32` `undet_ovf:int32`
                                            (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--9) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--15) THEN
                                             RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64])
                                        ]
                                      ];
                                      ASM_CASES_TAC `agg_kind:int32 = word 3` THENL [
                                        (* AGG_MAX *)
                                        ASM_CASES_TAC `has_val:int32 = word 0` THENL [
                                          ASM_REWRITE_TAC[] THEN
                                          AE_SCORE_STEP_TAC `sv:int64` `word 1:int32` `undet_ovf:int32`
                                            (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--9) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--15) THEN
                                             RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_0] THEN
                                             X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (16--18));
                                          ASM_CASES_TAC `ival (accum:int64) < ival (sv:int64)` THENL [
                                            ASM_REWRITE_TAC[] THEN
                                            SUBGOAL_THEN `~(sv:int64 = accum)` ASSUME_TAC THENL
                                            [DISCH_THEN SUBST_ALL_TAC THEN
                                             FIRST_ASSUM (fun h ->
                                               let h' = REWRITE_RULE[INT_LT_REFL] h in
                                               if concl h' = `F` then CONTR_TAC h' else fail()) THEN NO_TAC; ALL_TAC] THEN
                                            AE_SCORE_STEP_TAC `sv:int64` `word 1:int32` `undet_ovf:int32`
                                              (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--9) THEN
                                               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                                               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                                               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--15) THEN
                                               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                                               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (16--17) THEN
                                               RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; VAL_WORD_SUB_EQ_0; VAL_EQ; INT_LT_IMP_LE] THEN
                                               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (18--21));
                                            ASM_REWRITE_TAC[] THEN
                                            SUBGOAL_THEN `ival (sv:int64) <= ival (accum:int64)` ASSUME_TAC THENL
                                            [ASM_REWRITE_TAC[GSYM INT_NOT_LT]; ALL_TAC] THEN
                                            AE_SCORE_STEP_TAC `accum:int64` `has_val:int32` `undet_ovf:int32`
                                              (X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--9) THEN
                                               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                                               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                                               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--15) THEN
                                               RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ; VAL_WORD_0; VAL_EQ_0] THEN
                                               X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (16--17) THEN
                                               RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; VAL_WORD_SUB_EQ_0; VAL_EQ; INT_LE_LT; IVAL_EQ])
                                          ]
                                        ];
                                        (* Unknown agg_kind -> -7 (TC_NEEDS_HOST) -> epilogue *)
                                        ASM_REWRITE_TAC[FST; SND] THEN
                                        ENSURES_SEQUENCE_TAC `pc + 0x0770`
                                         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                                              read RSP s = word_sub stackpointer (word 88) /\
                                              read RAX s = word 0xfffffffffffffff9 /\
                                              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                                              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                                              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                                              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                                              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                                              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                                              read (memory :> bytes64 stackpointer) s = returnaddress /\
                                              (vm_mem:A->x86state->bool) (st3:A) s` THEN
                                        CONJ_TAC THENL [
                                          ENSURES_INIT_TAC "s0" THEN
                                          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                                          TRY (fun (asl, _ as gl) ->
                                            FIRST_ASSUM (fun th ->
                                              if is_imp (concl th) && can (find_term ((=) `sv:int64`)) (concl th) then
                                                ASSUME_TAC (MP th (q_find_ant asl (lhand (concl th))))
                                              else fail()) gl) THEN
                                          ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                                          SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x131)`
                                            (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
                                          [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 305 = pc + 1492`]; ALL_TAC] THEN
                                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--2) THEN
                                          RESOLVE_RIP_TAC[Q_SIGNED_LT_CMP64; IVAL_WORD_NEG1] THEN
                                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [3] THEN
                                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (4--5) THEN
                                          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (6--9) THEN
                                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (10--11) THEN
                                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (12--13) THEN
                                          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                                          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (14--15) THEN
                                          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
                                          REPEAT CONJ_TAC THEN
                                          TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                                          TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
                                          TRY (AE_VM_PRES_TAC THEN NO_TAC) THEN
                                          STACK_MAYCHANGE_TAC `5760`;
                                          AE_EPILOGUE_TAC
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
        ]
      ]
    ]
  ]);;

let TCALC_X86_AGG_EVAL_CORRECT = prove
 (`!(nsteps:num) (pc:num) (vm:int64) (qvm:int64) (g:int64)
   (nodes:int64) (argv:int64) (slots:int64)
   (nnodes:num) (nargv:num) (nslots:num)
   (fn_deref:int64) (fn_same:int64) (fn_poss:int64) (fn_arith:int64)
   (cb_ctx:int64) (slot_opened:int64) (nsl:int64) (opened_fn:int32->int32)
   (kind_fn:int32->byte) (nargs_fn:int32->int32) (args_fn:int32->int32)
   (val_fn:int32->int64) (argv_fn:int32->int32)
   (sl_id:int32->int64) (sl_label:int32->int32) (sl_schema:int32->int32)
   (sl_space:int32->int32) (sl_next:int32->int32)
   (fuel_en:int32) (first_occ:int32) (g_space:int32) (g_pat:int32) (g_pat_wild:int32) (g_wild_sym:int32)
   (agg_kind:int32) (agg_expected:int64) (agg_bag:int64) (agg_nbag:int64)
   (score_arg:int32) (bag_used:int64) (cap_bag_used:int64) (bag_fn:num->int32)
   (deref_f:A->int32->int64#A) (same_f:A->int32->int32->int64#A)
   (poss_f:A->int32->int32->int64#A) (arith_f:A->int32->int64#int64#A)
   (vm_mem:A->x86state->bool) (vm_fuel:A->int64) (vm_fuel_dec:A->A)
   (ws_frame:x86state->x86state->bool)
   (st:A) (stackpointer:int64) (returnaddress:int64)
   (rbx0:int64) (rbp0:int64) (r12_0:int64) (r13_0:int64) (r14_0:int64) (r15_0:int64).
     let cls_f = q_classify_spec deref_f same_f poss_f kind_fn nargs_fn args_fn val_fn argv_fn
                   sl_label sl_schema slot_opened nsl opened_fn g_pat g_pat_wild g_wild_sym in
     let score_f = \st0 lbl. q_score_spec deref_f arith_f kind_fn nargs_fn args_fn argv_fn st0 lbl score_arg in
     (~(agg_kind = word 4 /\ ~(agg_nbag = word 0) /\
        (bag_used = word 0 \/ val cap_bag_used < val agg_nbag))
      ==> agg_eval_loop_halts nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
            sl_label sl_space sl_next g_space agg_kind agg_nbag bag_fn
            (word 0) (word 0) (word 0) (word 0) (\k:num. word 0:byte) first_occ st) /\
     (first_occ = word 0xffffffff \/ val first_occ < nslots) /\
     (!i:int32. val i < nslots ==> sl_next i = word 0xffffffff \/ val (sl_next i) < nslots) /\
     q_ws_frame_ok ws_frame /\
     q_deref_contract fn_deref cb_ctx deref_f vm_mem ws_frame /\
     q_same_contract fn_same cb_ctx same_f vm_mem ws_frame /\
     q_possible_contract fn_poss cb_ctx poss_f vm_mem ws_frame /\
     q_eval_arith_contract fn_arith cb_ctx arith_f vm_mem ws_frame /\
     (!st0:A t:int32. ~(ival (FST (deref_f st0 t)) < &0)
        ==> val (word_subword (FST (deref_f st0 t)) (0, 32):int32) < nnodes) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 0
        ==> val (args_fn u) + val (nargs_fn u) <= nargv /\
            val (args_fn u) + val (nargs_fn u) < 2 EXP 32) /\
     (!u:int32. val u < nnodes /\ kind_fn u = word 8
        ==> val (args_fn u) < nargv) /\
     (!st0:A s. vm_mem st0 s ==> read (memory :> bytes64 (word_add vm (word 144))) s = vm_fuel st0) /\
     (!stk_p:int64 k:num s s'.
        k <= 5760 /\
        nonoverlapping (word_sub stk_p (word k), k) (word_sub stackpointer (word 5760), 0) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stk_p (word k), k)] ,,
         MAYCHANGE [memory :> bytes (bag_used, if agg_kind = word 4 then val agg_nbag else 0)] ,,
         MAYCHANGE [events]) s s' ==> !st0:A. vm_mem st0 s ==> vm_mem st0 s') /\
     (!st0:A s s'.
        vm_mem st0 s /\
        read (memory :> bytes64 (word_add vm (word 144))) s' = word_sub (vm_fuel st0) (word 1) /\
        (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11; R12; R13; R14; R15; RBX; RBP] ,,
         MAYCHANGE SOME_FLAGS ,,
         MAYCHANGE [memory :> bytes (word_sub stackpointer (word 5760), 5760)] ,,
         MAYCHANGE [memory :> bytes (word_add vm (word 144), 8)] ,,
         MAYCHANGE [events]) s s' ==> vm_mem (vm_fuel_dec st0) s') /\
     (!s s'. ws_frame s s' ==>
               read (memory :> bytes (word pc, 2395)) s' = read (memory :> bytes (word pc, 2395)) s /\
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s' =
               read (memory :> bytes (word_sub stackpointer (word 5760), 5768)) s /\
               read (memory :> bytes (g, 96)) s' = read (memory :> bytes (g, 96)) s /\
               read (memory :> bytes (qvm, 96)) s' = read (memory :> bytes (qvm, 96)) s /\
               (agg_kind = word 4 ==>
                  read (memory :> bytes (agg_bag, 4 * val agg_nbag)) s' =
                  read (memory :> bytes (agg_bag, 4 * val agg_nbag)) s /\
                  read (memory :> bytes (bag_used, val agg_nbag)) s' =
                  read (memory :> bytes (bag_used, val agg_nbag)) s) /\
               (q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s ==>
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s') /\
               (q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s ==>
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s') /\
               (q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s ==>
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s') /\
               (q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                  agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s ==>
                q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                  agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s')) /\
     40 * nnodes <= 2 EXP 64 /\ 4 * nargv <= 2 EXP 64 /\ 40 * nslots <= 2 EXP 64 /\
     4 * val nsl <= 2 EXP 64 /\ 4 * val agg_nbag <= 2 EXP 64 /\
     nonoverlapping (word pc, 2395) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (word pc, 2395) (word_add vm (word 144), 8) /\
     nonoverlapping (word_add vm (word 144), 8) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (qvm, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (g, 96) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (g, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (vm, 192) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (vm, 96) (word_add vm (word 144), 8) /\
     nonoverlapping (word_add vm (word 176), 16) (word_add vm (word 144), 8) /\
     nonoverlapping (nodes, 40 * nnodes) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (nodes, 40 * nnodes) (word_add vm (word 144), 8) /\
     nonoverlapping (argv, 4 * nargv) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (argv, 4 * nargv) (word_add vm (word 144), 8) /\
     nonoverlapping (slots, 40 * nslots) (word_sub stackpointer (word 5760), 5768) /\
     nonoverlapping (slots, 40 * nslots) (word_add vm (word 144), 8) /\
     (~(slot_opened = word 0) ==>
        nonoverlapping (slot_opened, 4 * val nsl) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (slot_opened, 4 * val nsl) (word_add vm (word 144), 8)) /\
     (agg_kind = word 4 ==>
        nonoverlapping (word pc, 2395) (bag_used, val agg_nbag) /\
        nonoverlapping (bag_used, val agg_nbag) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (bag_used, val agg_nbag) (word_add vm (word 144), 8) /\
        nonoverlapping (qvm, 96) (bag_used, val agg_nbag) /\
        nonoverlapping (g, 96) (bag_used, val agg_nbag) /\
        nonoverlapping (vm, 192) (bag_used, val agg_nbag) /\
        nonoverlapping (nodes, 40 * nnodes) (bag_used, val agg_nbag) /\
        nonoverlapping (argv, 4 * nargv) (bag_used, val agg_nbag) /\
        nonoverlapping (slots, 40 * nslots) (bag_used, val agg_nbag) /\
        (~(slot_opened = word 0) ==> nonoverlapping (slot_opened, 4 * val nsl) (bag_used, val agg_nbag)) /\
        nonoverlapping (agg_bag, 4 * val agg_nbag) (word_sub stackpointer (word 5760), 5768) /\
        nonoverlapping (agg_bag, 4 * val agg_nbag) (word_add vm (word 144), 8) /\
        nonoverlapping (agg_bag, 4 * val agg_nbag) (bag_used, val agg_nbag))
     ==> ensures x86
           (\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RIP s = word (pc + 0x04a3) /\
                read RSP s = stackpointer /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                read RDI s = vm /\ read RSI s = qvm /\ read RDX s = g /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                  agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                vm_mem st s)
           (\s. let res = agg_eval_spec nsteps fuel_en vm_fuel vm_fuel_dec cls_f score_f same_f
                            sl_label sl_space sl_next g_space agg_kind agg_expected agg_nbag
                            bag_used cap_bag_used bag_fn first_occ st in
                read RIP s = returnaddress /\
                read RSP s = word_add stackpointer (word 8) /\
                read RAX s = FST res /\
                read RBX s = rbx0 /\ read RBP s = rbp0 /\
                read R12 s = r12_0 /\ read R13 s = r13_0 /\
                read R14 s = r14_0 /\ read R15 s = r15_0 /\
                vm_mem (SND res) s)
           (agg_eval_write_frame stackpointer vm agg_kind bag_used agg_nbag ws_frame)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[agg_eval_spec; agg_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN
  BETA_TAC THEN DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  let AE_ENTER_LOOP_TAC =
    MP_TAC (SPECL
      [`nsteps:num`; `pc:num`; `vm:int64`; `qvm:int64`; `g:int64`;
       `nodes:int64`; `argv:int64`; `slots:int64`;
       `nnodes:num`; `nargv:num`; `nslots:num`;
       `fn_deref:int64`; `fn_same:int64`; `fn_poss:int64`; `fn_arith:int64`;
       `cb_ctx:int64`; `slot_opened:int64`; `nsl:int64`; `opened_fn:int32->int32`;
       `kind_fn:int32->byte`; `nargs_fn:int32->int32`; `args_fn:int32->int32`;
       `val_fn:int32->int64`; `argv_fn:int32->int32`;
       `sl_id:int32->int64`; `sl_label:int32->int32`; `sl_schema:int32->int32`;
       `sl_space:int32->int32`; `sl_next:int32->int32`;
       `fuel_en:int32`; `first_occ:int32`; `g_space:int32`; `g_pat:int32`; `g_pat_wild:int32`; `g_wild_sym:int32`;
       `agg_kind:int32`; `agg_expected:int64`; `agg_bag:int64`; `agg_nbag:int64`;
       `score_arg:int32`; `bag_used:int64`; `cap_bag_used:int64`; `bag_fn:num->int32`;
       `deref_f:A->int32->int64#A`; `same_f:A->int32->int32->int64#A`;
       `poss_f:A->int32->int32->int64#A`; `arith_f:A->int32->int64#int64#A`;
       `vm_mem:A->x86state->bool`; `vm_fuel:A->int64`; `vm_fuel_dec:A->A`;
       `ws_frame:x86state->x86state->bool`;
       `word 0:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`; `\k:num. word 0:byte`;
       `first_occ:int32`; `st:A`;
       `stackpointer:int64`; `returnaddress:int64`;
       `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
      TCALC_X86_AGG_EVAL_LOOP) THEN
    REWRITE_TAC[agg_eval_write_frame; SOME_FLAGS; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
    ANTS_TAC THENL [
      REPEAT CONJ_TAC THEN
      TRY (FIRST_ASSUM ACCEPT_TAC) THEN
      TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN LIGHT_MESON_TAC[];
      IH_ENSURES_TAC
    ] in
  let AE_PROLOGUE_EPILOGUE_TAC =
    MP_TAC (SPECL [`pc:num`; `stackpointer:int64`; `returnaddress:int64`; `word 0xffffffffffffffef:int64`;
                   `rbx0:int64`; `rbp0:int64`; `r12_0:int64`; `r13_0:int64`; `r14_0:int64`; `r15_0:int64`]
                  TCALC_X86_AGG_EVAL_EPILOGUE) THEN
    DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th)) THEN
    REPEAT CONJ_TAC THENL [
      X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC BYTES_LOADED_Q_AGG_EVAL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
      MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
      RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM (fun h ->
        if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
           not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
           not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
          MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
          EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
          REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
        else fail())
    ] in
  let AE_PROLOGUE_POST_TAC =
    REPEAT CONJ_TAC THEN
    TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
    TRY (EXPAND_TAC "pc_ae" THEN WORD_PC_TAC THEN NO_TAC) THEN
    TRY (RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY (Q_RO_PRES_STACK_TAC `5760` THEN NO_TAC) THEN
    TRY ((fun (_, w as gl) ->
           if can (find_term ((=) `q_bag_used_mem`)) w then
             (REWRITE_TAC[q_bag_used_mem; VAL_WORD_0; LT; LET_DEF; LET_END_DEF] THEN
              REPEAT STRIP_TAC THEN TRY (Q_CONTR_WORD_TAC THEN NO_TAC) THEN TRY (ASM_SIMP_TAC[] THEN NO_TAC) THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
              RULE_ASSUM_STACK_FRAME_TAC `5760` THEN STACK_FRAME_TAC `5760` THEN PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_SIMP_TAC[] THEN NO_TAC) gl
           else fail())) THEN
    TRY (FIRST_ASSUM (fun h ->
           if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
              not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
              not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
             MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
             EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
             REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; STACK_MAYCHANGE_TAC `5760`]
           else fail()) THEN NO_TAC) THEN
    STACK_MAYCHANGE_TAC `5760` in
  ASM_CASES_TAC `agg_kind:int32 = word 4` THENL [
    ASM_CASES_TAC `agg_nbag:int64 = word 0` THENL [
      (* AGG_BAG with nbag = 0 -> jump to 0x519 -> 0x520 *)
      ASM_REWRITE_TAC[] THEN
      ENSURES_SEQUENCE_TAC `pc + 0x0520`
       `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
            read RSP s = word_sub stackpointer (word 88) /\
            read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
            read R13 s = word_zx first_occ /\
            read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word 0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
            read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 0 /\
            read (memory :> bytes32 (word_sub stackpointer (word 60))) s = word 0 /\
            read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
            read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
            read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
            read (memory :> bytes64 stackpointer) s = returnaddress /\
            q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
            q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
            q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
            q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
              agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
            q_bag_used_mem agg_kind bag_used agg_nbag (\k:num. word 0:byte) s /\
            (vm_mem:A->x86state->bool) (st:A) s` THEN
      CONJ_TAC THENL [
        ENSURES_INIT_TAC "s0" THEN
        FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
        FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
          check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
        ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--18) THEN
        RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (19--21) THEN
        RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
        X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [22] THEN
        ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN AE_PROLOGUE_POST_TAC;
        AE_ENTER_LOOP_TAC
      ];
      ASM_CASES_TAC `bag_used:int64 = word 0` THENL [
        (* bag_used == 0 -> -17 -> epilogue *)
        ASM_REWRITE_TAC[FST; SND] THEN
        ENSURES_SEQUENCE_TAC `pc + 0x0770`
         `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
              read RSP s = word_sub stackpointer (word 88) /\
              read RAX s = word 0xffffffffffffffef /\
              read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
              read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
              read (memory :> bytes64 stackpointer) s = returnaddress /\
              (vm_mem:A->x86state->bool) (st:A) s` THEN
        CONJ_TAC THENL [
          ENSURES_INIT_TAC "s0" THEN
          FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
          FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
            check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
          ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--18) THEN
          RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (19--21) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (22--24) THEN
          RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_WORD_0] THEN
          X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (25--26) THEN
          ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN AE_PROLOGUE_POST_TAC;
          AE_PROLOGUE_EPILOGUE_TAC
        ];
        ASM_CASES_TAC `val (cap_bag_used:int64) < val (agg_nbag:int64)` THENL [
          (* cap_bag_used < agg_nbag -> -17 -> epilogue *)
          ASM_REWRITE_TAC[FST; SND] THEN
          SUBGOAL_THEN `~(agg_nbag:int64 = cap_bag_used)` ASSUME_TAC THENL
          [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0770`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RAX s = word 0xffffffffffffffef /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                (vm_mem:A->x86state->bool) (st:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_INIT_TAC "s0" THEN
            FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
            FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
              check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
            ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--18) THEN
            RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (19--21) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (22--24) THEN
            RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (25--26) THEN
            RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; VAL_EQ; LT_IMP_LE; ARITH_RULE `a < b ==> ~(b <= a)`] THEN
            X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (27--28) THEN
            ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN AE_PROLOGUE_POST_TAC;
            AE_PROLOGUE_EPILOGUE_TAC
          ];
          (* AGG_BAG with nbag > 0, valid bag_used: zero bag_used[0..nbag) via TCALC_X86_AGG_ZBAG_LOOP -> 0x519 -> 0x520 *)
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `0 < val (agg_nbag:int64) /\ val (agg_nbag:int64) <= val (cap_bag_used:int64)` STRIP_ASSUME_TAC THENL
          [CONJ_TAC THENL [
             MP_TAC (ASSUME `~(agg_nbag:int64 = word 0)`) THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ARITH_TAC;
             ASM_ARITH_TAC
           ]; ALL_TAC] THEN
          ENSURES_SEQUENCE_TAC `pc + 0x0520`
           `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                read RSP s = word_sub stackpointer (word 88) /\
                read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                read R13 s = word_zx first_occ /\
                read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word 0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
                read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 0 /\
                read (memory :> bytes32 (word_sub stackpointer (word 60))) s = word 0 /\
                read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                read (memory :> bytes64 stackpointer) s = returnaddress /\
                q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                  agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                q_bag_used_mem agg_kind bag_used agg_nbag (\k:num. word 0:byte) s /\
                (vm_mem:A->x86state->bool) (st:A) s` THEN
          CONJ_TAC THENL [
            ENSURES_SEQUENCE_TAC `pc + 0x0519`
             `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                  read RSP s = word_sub stackpointer (word 88) /\
                  read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                  read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word 0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
                  read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 0 /\
                  read (memory :> bytes32 (word_sub stackpointer (word 60))) s = word 0 /\
                  read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                  read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                  read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                  q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                  q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                  q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                    agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                  q_bag_used_mem agg_kind bag_used agg_nbag (\k:num. word 0:byte) s /\
                  (vm_mem:A->x86state->bool) (st:A) s` THEN
            CONJ_TAC THENL [
              ENSURES_SEQUENCE_TAC `pc + 0x050d`
               `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
                    read RSP s = word_sub stackpointer (word 88) /\
                    read RDI s = bag_used /\ read RCX s = agg_nbag /\ read RAX s = word 0 /\
                    read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
                    read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word 0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
                    read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 0 /\
                    read (memory :> bytes32 (word_sub stackpointer (word 60))) s = word 0 /\
                    read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
                    read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
                    read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
                    read (memory :> bytes64 stackpointer) s = returnaddress /\
                    q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
                    q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
                    q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
                    q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
                      agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
                    (vm_mem:A->x86state->bool) (st:A) s` THEN
              CONJ_TAC THENL [
                ENSURES_INIT_TAC "s0" THEN
                FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
                FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                  check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
                ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
                X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--18) THEN
                RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (19--21) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (22--24) THEN
                RESOLVE_RIP_TAC[WORD_AND_IDEM64; VAL_EQ_0] THEN
                X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (25--26) THEN
                SUBGOAL_THEN `val (agg_nbag:int64) < val (cap_bag_used:int64) \/ agg_nbag = cap_bag_used` ASSUME_TAC THENL
                [MP_TAC (ASSUME `val (agg_nbag:int64) <= val (cap_bag_used:int64)`) THEN REWRITE_TAC[GSYM VAL_EQ] THEN ARITH_TAC; ALL_TAC] THEN
                RESOLVE_RIP_TAC[CMP64_CF_EQ; VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
                X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [27] THEN
                ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_XOR_REFL] THEN AE_PROLOGUE_POST_TAC;
                (* Call TCALC_X86_AGG_ZBAG_LOOP *)
                MP_TAC (SPECL [`val (agg_nbag:int64)`; `0`; `pc:num`; `bag_used:int64`; `agg_nbag:int64`]
                              TCALC_X86_AGG_ZBAG_LOOP) THEN
                ANTS_TAC THENL [
                  REPEAT CONJ_TAC THEN TRY (SAFE_ARITH_TAC THEN NO_TAC) THEN
                  Q_UNLOCK_COND_NONOVERLAP_TAC THEN NONOVERLAPPING_TAC;
                  DISCH_THEN (fun th -> MATCH_MP_TAC (MATCH_MP ENSURES_SUBLEMMA_CALL th))
                ] THEN
                REPEAT CONJ_TAC THENL [
                  X_GEN_TAC `s:x86state` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
                  CONJ_TAC THENL [MATCH_MP_TAC BYTES_LOADED_Q_AGG_EVAL THEN ASM_REWRITE_TAC[]; ARITH_TAC];
                  REWRITE_TAC[SOME_FLAGS] THEN SAFE_SUBSUMED_MAYCHANGE_TAC;
                  MAP_EVERY X_GEN_TAC [`s0:x86state`; `s1:x86state`] THEN BETA_TAC THEN STRIP_TAC THEN
                  RULE_ASSUM_TAC (REWRITE_RULE[SOME_FLAGS]) THEN
                  Q_UNLOCK_COND_NONOVERLAP_TAC THEN ASM_REWRITE_TAC[] THEN
                  REPEAT CONJ_TAC THEN
                  TRY (PRESERVE_QUERIES_BYTES_TAC THEN NO_TAC) THEN
                  TRY (PRESERVE_READ_BY_MAYCHANGE_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
                  TRY (REWRITE_TAC[q_bag_used_mem] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
                  TRY (Q_RO_PRES_TAC THEN NO_TAC) THEN
                  FIRST_ASSUM (fun h ->
                    if is_forall (concl h) && can (find_term ((=) `vm_mem:A->x86state->bool`)) (concl h) &&
                       not (can (find_term ((=) `vm_fuel_dec:A->A`)) (concl h)) &&
                       not (can (find_term ((=) `vm_fuel:A->int64`)) (concl h)) then
                      MATCH_MP_TAC (SPECL [`stackpointer:int64`; `5760`] h) THEN
                      EXISTS_TAC `s0:x86state` THEN ASM_REWRITE_TAC[SOME_FLAGS] THEN
                      REPEAT CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC; SAFE_MONOTONE_MAYCHANGE_TAC]
                    else fail())
                ]
              ];
              (* 0x519 -> 0x520: mov 0xb8(%rbx), %r13d *)
              ENSURES_INIT_TAC "s0" THEN
              FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
              FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
                check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
              ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
              SUBGOAL_THEN `read RIP s0 = word (pc_ae + 0x076)`
                (fun h -> RULE_ASSUM_TAC (fun th -> if is_eq (concl th) && lhs (concl th) = `read RIP s0` then h else th)) THENL
              [ASM_REWRITE_TAC[] THEN EXPAND_TAC "pc_ae" THEN REWRITE_TAC[ARITH_RULE `(pc + 1187) + 118 = pc + 1305`]; ALL_TAC] THEN
              X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [1] THEN
              ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN AE_PROLOGUE_POST_TAC
            ];
            AE_ENTER_LOOP_TAC
          ]
        ]
      ]
    ];
    (* agg_kind != 4: skip bag_used init directly to 0x519 -> 0x520 *)
    ASM_REWRITE_TAC[] THEN
    ENSURES_SEQUENCE_TAC `pc + 0x0520`
     `\s. bytes_loaded s (word pc) tcalc_x86_queries_mc /\
          read RSP s = word_sub stackpointer (word 88) /\
          read RBX s = vm /\ read RBP s = qvm /\ read R12 s = g /\
          read R13 s = word_zx first_occ /\
          read (memory :> bytes64 (word_sub stackpointer (word 80))) s = word 0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 72))) s = word 0 /\
          read (memory :> bytes32 (word_sub stackpointer (word 64))) s = word 0 /\
          read (memory :> bytes32 (word_sub stackpointer (word 60))) s = word 0 /\
          read (memory :> bytes32 (word_sub stackpointer (word 56))) s = agg_kind /\
          read (memory :> bytes64 (word_sub stackpointer (word 48))) s = r15_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 40))) s = r14_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 32))) s = r13_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 24))) s = r12_0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 16))) s = rbp0 /\
          read (memory :> bytes64 (word_sub stackpointer (word 8))) s = rbx0 /\
          read (memory :> bytes64 stackpointer) s = returnaddress /\
          q_dag_ro_mem vm nodes argv nnodes nargv kind_fn nargs_fn args_fn val_fn argv_fn s /\
          q_slots_ro_mem vm slots nslots sl_id sl_label sl_schema sl_space sl_next s /\
          q_vm_ro_mem qvm fn_deref fn_same fn_poss fn_arith cb_ctx slot_opened nsl opened_fn s /\
          q_guard_agg_ro_mem vm qvm g fuel_en first_occ g_space g_pat g_pat_wild g_wild_sym
            agg_kind agg_expected agg_bag agg_nbag score_arg bag_used cap_bag_used bag_fn s /\
          q_bag_used_mem agg_kind bag_used agg_nbag (\k:num. word 0:byte) s /\
          (vm_mem:A->x86state->bool) (st:A) s` THEN
    CONJ_TAC THENL [
      ENSURES_INIT_TAC "s0" THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP BYTES_LOADED_Q_AGG_EVAL) THEN
      FIRST_ASSUM (STRIP_ASSUME_TAC o REWRITE_RULE[q_guard_agg_ro_mem; LET_DEF; LET_END_DEF] o
        check (fun th -> can (find_term ((=) `q_guard_agg_ro_mem`)) (concl th))) THEN
      ABBREV_TAC `pc_ae = pc + 0x04a3` THEN
      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC (1--18) THEN
      RESOLVE_RIP_TAC[VAL_WORD_SUB_EQ_0; VAL_EQ] THEN
      X86_STEPS_NORM_TAC TCALC_X86_AGG_EVAL_EXEC [19] THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_32_64_32] THEN AE_PROLOGUE_POST_TAC;
      AE_ENTER_LOOP_TAC
    ]
  ]);;

Printf.printf "[PROVED] TCALC_X86_AGG_EVAL_CORRECT (off=0x4a3, 732B) + AGG_SUM_OVERFLOW_NO_SILENT_WRAP\n%!";;
