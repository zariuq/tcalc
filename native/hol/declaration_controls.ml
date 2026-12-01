needs "native/hol/declaration_records.ml";;

(* The reference transition rejects the same registered names and dropped
   type operands that distinguish the native guard mutations. *)
let NAT_NEW_TYPE_ADMISSION = prove
 (`!ctx nms tys ntms dbs ths nmap ymap drops pol n a s'.
      nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RNewType n a) s' <=>
      n < LENGTH nmap /\ hlookup (htype_list ctx) (EL (EL n nmap) nms) = NONE /\
      s' = (CONS (HNewType (EL (EL n nmap) nms) a) ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[nat_step_CASES] THEN
  REWRITE_TAC[HOLR_RECORD_DISTINCT;HOLR_RECORD_INJ;PAIR_EQ] THEN MESON_TAC[]);;

let NAT_NEW_CONSTANT_ADMISSION = prove
 (`!ctx nms tys ntms dbs ths nmap ymap drops pol n y s'.
      nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RNewConstant n y) s' <=>
      holr_live 1 y (LENGTH ymap) drops /\ n < LENGTH nmap /\
      hlookup (hconst_list ctx) (EL (EL n nmap) nms) = NONE /\
      ?ty. fdty nms tys (EL y ymap) ty /\
           s' = (CONS (HNewConst (EL (EL n nmap) nms) ty) ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[nat_step_CASES] THEN
  REWRITE_TAC[HOLR_RECORD_DISTINCT;HOLR_RECORD_INJ;PAIR_EQ;nat_ops_live;holr_operands;ALL;FST;SND] THEN
  MESON_TAC[]);;

let DECLARATION_MUTATION_REFUSED = prove
 (`(!ctx nms tys ntms dbs ths nmap ymap drops pol n a s'.
       ~(hlookup (htype_list ctx) (EL (EL n nmap) nms) = NONE)
       ==> ~nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RNewType n a) s') /\
   (!ctx nms tys ntms dbs ths nmap ymap drops pol n y s'.
       ~(hlookup (hconst_list ctx) (EL (EL n nmap) nms) = NONE) \/ MEM (1,y) drops
       ==> ~nat_step (ctx,nms,tys,ntms,dbs,ths,nmap,ymap,drops,pol) (RNewConstant n y) s')`,
  REWRITE_TAC[NAT_NEW_TYPE_ADMISSION;NAT_NEW_CONSTANT_ADMISSION;holr_live] THEN MESON_TAC[]);;
