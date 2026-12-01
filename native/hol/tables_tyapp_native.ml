(* Relate the TYAPP proof to the ABI memory returned by the linked driver. *)
needs "native/hol/tables_tyapp_images.ml";;
needs "native/hol/tables_tyapp_readback.ml";;

let TYAPP_RETURN_READBACK = REWRITE_RULE[TYAPP_X86_PROGS;TYAPP_X86_LEAVES]
  (SPEC `tyapp_progs:num->tisa_prog` TYAPP_RETURN_READBACK_GENERAL);;

let TYAPP_HANDLER_OVER_BUDGET = prove
 (`!progs bw ctl budget cfr m used res.
     val budget < val used /\ drv_sem progs bw ctl budget cfr pl_handler_tyapp 0 m used res
     ==> res = (word 3,0,m,used)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[TYAPP_HANDLER_WORDS;drv_sem] THEN ASM_REWRITE_TAC[]);;

let TYAPP_HANDLER_X86 = GEN_ALL(REWRITE_RULE[TYAPP_X86_PROGS;TYAPP_X86_LEAVES]
  (INST [`tyapp_progs:num->tisa_prog`,`progs:num->tisa_prog`;
         `tyapp_pcs internpc packpc unpackpc eqpc rowpc livepc appendpc typc curpc lebpc idspc incpc`,`lpc:num->num`;
         `tyapp_mcs:num->byte list`,`lmc:num->byte list`]
    (SPEC_ALL TYAPP_HANDLER_X86_GENERAL)));;
