needs "native/leaves/common/leaf_lib.ml";;
needs "native/hol/intern16_table.ml";;
needs "native/hol/tisa_wp_early.ml";;

(* Source replay of the hypothesis-list scan and lookup invariants. *)



let hf_big = new_definition
 `hf_big q nq r nr wN wJ body = (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&wN))) (TSeq (TInstr (TShift ShiftRightU TyU64 nq 10 31)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TSeq (TInstr (TBin BinAdd TyU64 nq nq 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&wJ) 10)) (TSeq (TInstr (TImm TyBool 9 (word 1))) (TEarlyLoop q nq 9 4294967295 (TSeq (TInstr (TImm TyU64 nr (word 2147483648))) (TEarlyLoop r nr 9 4294967295 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&wJ))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&wN))) (TSeq (TInstr (TCmp CondUlt TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq body (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&wJ))) (TSeq (TInstr (TImm TyU64 11 (word 1))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TStore 8 7 11 (&wJ) 10)))))))) (TInstr (TImm TyBool 9 (word 0)))))))))))))))))))`;;

let hf_probe = new_definition
 `hf_probe = (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&136:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&80:int))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&152:int))) (TSeq (TInstr (TBin BinAnd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 2)) (TSeq (TInstr (TAddr 1 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 1 10 11 (&0:int))) (TSeq (TInstr (TCmp CondEq TyU64 11 10 (OpImm (word 0)))) (TSeq (TIf 11 (TReturn 0 11) TSkip) (TSeq (TInstr (TImm TyU64 11 (word 1))) (TSeq (TInstr (TBin BinSub TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&160:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&88:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 10 (OpReg 11))) (TIf 11 (TSeq (TInstr (TShift ShiftLeft TyU64 10 10 1)) (TSeq (TInstr (TLoadFrame TyPtr 11 0)) (TSeq (TInstr (TAddr 0 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 0 10 11 (&0:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&168:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&48:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&168:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&160:int))) (TSeq (TInstr (TShift ShiftLeft TyU64 10 10 1)) (TSeq (TInstr (TLoadFrame TyPtr 11 0)) (TSeq (TInstr (TAddr 0 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 0 10 11 (&8:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&168:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&56:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&168:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&160:int))) (TSeq (TInstr (TStore 8 7 11 (&64:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TSeq (TInstr (TStore 8 7 11 (&72:int) 10)) (TInstr (TImm TyBool 9 (word 0)))))))) TSkip)))))))))))) TSkip)))))))))) TSkip)))))))))))))))))))`;;

let hf_lookup = new_definition
 `hf_lookup = (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&48:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&56:int))) (TSeq (TInstr (TBin BinXor TyU64 10 10 11)) (TSeq (TInstr (TImm TyU64 11 (word 11400714819323198485))) (TSeq (TInstr (TBin BinMulLo TyU64 10 10 11)) (TSeq (TInstr (TShift ShiftRightU TyU64 11 10 29)) (TSeq (TInstr (TBin BinXor TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&80:int) 10)) (TSeq (TInstr (TLoadFrame TyU64 10 3)) (TSeq (TInstr (TShift ShiftRightU TyU64 10 10 3)) (TSeq (TInstr (TStore 8 7 11 (&128:int) 10)) (TSeq (TInstr (TImm TyU64 11 (word 1))) (TSeq (TInstr (TBin BinSub TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&152:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&72:int) 10)) (TSeq (hf_big 5 6 7 8 128 136 hf_probe) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&72:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpImm (word 0)))) (TIf 10 (TReturn 0 10) TSkip))))))))))))))))))))))))`;;

let hf_step = new_definition
 `hf_step = (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&120:int))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 12)) (TSeq (TInstr (TAddr 6 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 6 10 11 (&0:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&160:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&144:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 10 (OpReg 11))) (TSeq (TIf 11 TSkip (TReturn 0 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 10)) (TSeq (TInstr (TAddr 5 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 5 11 11 (&0:int))) (TSeq (TInstr (TCmp CondEq TyU64 11 11 (OpImm (word 0)))) (TSeq (TIf 11 TSkip (TReturn 0 11)) (TSeq (TInstr (TShift ShiftLeft TyU64 11 10 2)) (TSeq (TInstr (TBin BinAdd TyU64 10 11 10)) (TSeq (TInstr (TLoadFrame TyPtr 11 6)) (TSeq (TInstr (TAddr 3 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 3 10 11 (&24:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpImm (word 1)))) (TSeq (TIf 10 TSkip (TReturn 0 10)) (TSeq (TInstr (TLoad TyU64 8 3 10 11 (&32:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 10 (OpImm (word 2305843009213693952)))) (TSeq (TIf 11 TSkip (TReturn 0 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&168:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&24:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 10 (OpReg 11))) (TIf 11 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&40:int))) (TSeq (TInstr (TCmp CondEq TyU64 11 11 (OpImm (word 0)))) (TIf 11 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&32:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TInstr (TStore 8 7 11 (&40:int) 10))))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&32:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 11 (OpReg 10))) (TIf 11 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TStore 8 7 11 (&32:int) 10))) TSkip)))))))) TSkip))))))))))))))))))))))))))))))))`;;

let hf_scan = new_definition
 `hf_scan = (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&40:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&8:int))) (TSeq (TInstr (TStore 8 7 11 (&112:int) 10)) (hf_big 5 6 7 8 112 120 hf_step))))))`;;

let hf_round = new_definition
 `hf_round = (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&176:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpImm (word 0)))) (TSeq (TIf 10 (TSeq (TInstr (TImm TyU64 10 (word 5))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&48:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&56:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TInstr (TStore 8 7 11 (&176:int) 10)))))))) (TSeq hf_scan (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&40:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpImm (word 0)))) (TIf 10 (TInstr (TImm TyBool 9 (word 0))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&32:int))) (TSeq (TInstr (TShift ShiftLeft TyU64 10 10 3)) (TSeq (TInstr (TImm TyU64 11 (word 6))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&48:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&16:int))) (TSeq (TInstr (TStore 8 7 11 (&56:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&32:int))) (TSeq (TInstr (TStore 8 7 11 (&24:int) 10)) (TInstr (TImm TyBool 9 (word 1)))))))))))))))))))) (TIf 9 (TSeq hf_lookup (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&64:int))) (TSeq (TInstr (TStore 8 7 11 (&16:int) 10)) (TInstr (TImm TyBool 9 (word 1))))))) TSkip)))))`;;

let hf_start = new_definition
 `hf_start = (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoadFrame TyU64 10 22)) (TSeq (TInstr (TStore 8 7 11 (&0:int) 10)) (TSeq (TInstr (TLoadFrame TyU64 10 23)) (TSeq (TInstr (TStore 8 7 11 (&8:int) 10)) (TSeq (TInstr (TLoadFrame TyPtr 11 8)) (TSeq (TInstr (TLoad TyU64 8 4 10 11 (&0:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&144:int) 10)) (TSeq (TInstr (TLoadFrame TyPtr 11 4)) (TSeq (TInstr (TLoad TyU64 8 2 10 11 (&0:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&88:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&176:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 2305843009213693952))) (TSeq (TInstr (TStore 8 7 11 (&24:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&8:int))) (TSeq (TInstr (TImm TyU64 11 (word 2))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TStore 8 7 11 (&96:int) 10)))))))))))))))))))))))`;;

let hyps_find = new_definition
 `hyps_find = TProg [(1,16,8); (1,8,8); (1,8,8); (1,0,8); (1,8,8); (1,0,8); (1,0,8); (2,256,8)] [] (TSeq hf_start (TSeq (hf_big 1 2 3 4 96 104 hf_round) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&16:int))) (TReturn 1 10)))))`;;

let HYPS_FIND_TERM = prove
 (`hyps_find = (TProg [(1,16,8); (1,8,8); (1,8,8); (1,0,8); (1,8,8); (1,0,8); (1,0,8); (2,256,8)] [] (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoadFrame TyU64 10 22)) (TSeq (TInstr (TStore 8 7 11 (&0:int) 10)) (TSeq (TInstr (TLoadFrame TyU64 10 23)) (TSeq (TInstr (TStore 8 7 11 (&8:int) 10)) (TSeq (TInstr (TLoadFrame TyPtr 11 8)) (TSeq (TInstr (TLoad TyU64 8 4 10 11 (&0:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&144:int) 10)) (TSeq (TInstr (TLoadFrame TyPtr 11 4)) (TSeq (TInstr (TLoad TyU64 8 2 10 11 (&0:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&88:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&176:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 2305843009213693952))) (TSeq (TInstr (TStore 8 7 11 (&24:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&8:int))) (TSeq (TInstr (TImm TyU64 11 (word 2))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TStore 8 7 11 (&96:int) 10))))))))))))))))))))))) (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&96:int))) (TSeq (TInstr (TShift ShiftRightU TyU64 2 10 31)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TSeq (TInstr (TBin BinAdd TyU64 2 2 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&104:int) 10)) (TSeq (TInstr (TImm TyBool 9 (word 1))) (TEarlyLoop 1 2 9 4294967295 (TSeq (TInstr (TImm TyU64 4 (word 2147483648))) (TEarlyLoop 3 4 9 4294967295 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&104:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&96:int))) (TSeq (TInstr (TCmp CondUlt TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&176:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpImm (word 0)))) (TSeq (TIf 10 (TSeq (TInstr (TImm TyU64 10 (word 5))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&48:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&56:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TInstr (TStore 8 7 11 (&176:int) 10)))))))) (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&40:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&8:int))) (TSeq (TInstr (TStore 8 7 11 (&112:int) 10)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&112:int))) (TSeq (TInstr (TShift ShiftRightU TyU64 6 10 31)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TSeq (TInstr (TBin BinAdd TyU64 6 6 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&120:int) 10)) (TSeq (TInstr (TImm TyBool 9 (word 1))) (TEarlyLoop 5 6 9 4294967295 (TSeq (TInstr (TImm TyU64 8 (word 2147483648))) (TEarlyLoop 7 8 9 4294967295 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&120:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&112:int))) (TSeq (TInstr (TCmp CondUlt TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&120:int))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 12)) (TSeq (TInstr (TAddr 6 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 6 10 11 (&0:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&160:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&144:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 10 (OpReg 11))) (TSeq (TIf 11 TSkip (TReturn 0 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 10)) (TSeq (TInstr (TAddr 5 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 5 11 11 (&0:int))) (TSeq (TInstr (TCmp CondEq TyU64 11 11 (OpImm (word 0)))) (TSeq (TIf 11 TSkip (TReturn 0 11)) (TSeq (TInstr (TShift ShiftLeft TyU64 11 10 2)) (TSeq (TInstr (TBin BinAdd TyU64 10 11 10)) (TSeq (TInstr (TLoadFrame TyPtr 11 6)) (TSeq (TInstr (TAddr 3 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 3 10 11 (&24:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpImm (word 1)))) (TSeq (TIf 10 TSkip (TReturn 0 10)) (TSeq (TInstr (TLoad TyU64 8 3 10 11 (&32:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 10 (OpImm (word 2305843009213693952)))) (TSeq (TIf 11 TSkip (TReturn 0 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&168:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&24:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 10 (OpReg 11))) (TIf 11 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&40:int))) (TSeq (TInstr (TCmp CondEq TyU64 11 11 (OpImm (word 0)))) (TIf 11 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&32:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TInstr (TStore 8 7 11 (&40:int) 10))))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&32:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 11 (OpReg 10))) (TIf 11 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TStore 8 7 11 (&32:int) 10))) TSkip)))))))) TSkip)))))))))))))))))))))))))))))))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&120:int))) (TSeq (TInstr (TImm TyU64 11 (word 1))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TStore 8 7 11 (&120:int) 10)))))))) (TInstr (TImm TyBool 9 (word 0)))))))))))))))))))))))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&40:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpImm (word 0)))) (TIf 10 (TInstr (TImm TyBool 9 (word 0))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&32:int))) (TSeq (TInstr (TShift ShiftLeft TyU64 10 10 3)) (TSeq (TInstr (TImm TyU64 11 (word 6))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&48:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&16:int))) (TSeq (TInstr (TStore 8 7 11 (&56:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&32:int))) (TSeq (TInstr (TStore 8 7 11 (&24:int) 10)) (TInstr (TImm TyBool 9 (word 1)))))))))))))))))))) (TIf 9 (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&48:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&56:int))) (TSeq (TInstr (TBin BinXor TyU64 10 10 11)) (TSeq (TInstr (TImm TyU64 11 (word 11400714819323198485))) (TSeq (TInstr (TBin BinMulLo TyU64 10 10 11)) (TSeq (TInstr (TShift ShiftRightU TyU64 11 10 29)) (TSeq (TInstr (TBin BinXor TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&80:int) 10)) (TSeq (TInstr (TLoadFrame TyU64 10 3)) (TSeq (TInstr (TShift ShiftRightU TyU64 10 10 3)) (TSeq (TInstr (TStore 8 7 11 (&128:int) 10)) (TSeq (TInstr (TImm TyU64 11 (word 1))) (TSeq (TInstr (TBin BinSub TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&152:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&72:int) 10)) (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&128:int))) (TSeq (TInstr (TShift ShiftRightU TyU64 6 10 31)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TSeq (TInstr (TBin BinAdd TyU64 6 6 10)) (TSeq (TInstr (TImm TyU64 10 (word 0))) (TSeq (TInstr (TStore 8 7 11 (&136:int) 10)) (TSeq (TInstr (TImm TyBool 9 (word 1))) (TEarlyLoop 5 6 9 4294967295 (TSeq (TInstr (TImm TyU64 8 (word 2147483648))) (TEarlyLoop 7 8 9 4294967295 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&136:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&128:int))) (TSeq (TInstr (TCmp CondUlt TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&136:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&80:int))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&152:int))) (TSeq (TInstr (TBin BinAnd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 2)) (TSeq (TInstr (TAddr 1 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 1 10 11 (&0:int))) (TSeq (TInstr (TCmp CondEq TyU64 11 10 (OpImm (word 0)))) (TSeq (TIf 11 (TReturn 0 11) TSkip) (TSeq (TInstr (TImm TyU64 11 (word 1))) (TSeq (TInstr (TBin BinSub TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&160:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&88:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 10 (OpReg 11))) (TIf 11 (TSeq (TInstr (TShift ShiftLeft TyU64 10 10 1)) (TSeq (TInstr (TLoadFrame TyPtr 11 0)) (TSeq (TInstr (TAddr 0 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 0 10 11 (&0:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&168:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&48:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&168:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&160:int))) (TSeq (TInstr (TShift ShiftLeft TyU64 10 10 1)) (TSeq (TInstr (TLoadFrame TyPtr 11 0)) (TSeq (TInstr (TAddr 0 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 0 10 11 (&8:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&168:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&56:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&168:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&160:int))) (TSeq (TInstr (TStore 8 7 11 (&64:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TSeq (TInstr (TStore 8 7 11 (&72:int) 10)) (TInstr (TImm TyBool 9 (word 0)))))))) TSkip)))))))))))) TSkip)))))))))) TSkip))))))))))))))))))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&136:int))) (TSeq (TInstr (TImm TyU64 11 (word 1))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TStore 8 7 11 (&136:int) 10)))))))) (TInstr (TImm TyBool 9 (word 0))))))))))))))))))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&72:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpImm (word 0)))) (TIf 10 (TReturn 0 10) TSkip)))))))))))))))))))))))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&64:int))) (TSeq (TInstr (TStore 8 7 11 (&16:int) 10)) (TInstr (TImm TyBool 9 (word 1))))))) TSkip))))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&104:int))) (TSeq (TInstr (TImm TyU64 11 (word 1))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TInstr (TStore 8 7 11 (&104:int) 10)))))))) (TInstr (TImm TyBool 9 (word 0))))))))))))))))))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&16:int))) (TReturn 1 10))))))`,
  REWRITE_TAC[hyps_find; hf_start; hf_round; hf_scan; hf_step; hf_lookup; hf_probe; hf_big]);;

(* The probe after its empty-slot check, as one block. *)
let hf_probe_b = new_definition
 `hf_probe_b = (TSeq (TInstr (TImm TyU64 11 (word 1))) (TSeq (TInstr (TBin BinSub TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&160:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&88:int))) (TSeq (TInstr (TCmp CondUlt TyU64 11 10 (OpReg 11))) (TIf 11 (TSeq (TInstr (TShift ShiftLeft TyU64 10 10 1)) (TSeq (TInstr (TLoadFrame TyPtr 11 0)) (TSeq (TInstr (TAddr 0 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 0 10 11 (&0:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&168:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&48:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&168:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&160:int))) (TSeq (TInstr (TShift ShiftLeft TyU64 10 10 1)) (TSeq (TInstr (TLoadFrame TyPtr 11 0)) (TSeq (TInstr (TAddr 0 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 0 10 11 (&8:int))) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TStore 8 7 11 (&168:int) 10)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&56:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&168:int))) (TSeq (TInstr (TCmp CondEq TyU64 10 10 (OpReg 11))) (TIf 10 (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&160:int))) (TSeq (TInstr (TStore 8 7 11 (&64:int) 10)) (TSeq (TInstr (TImm TyU64 10 (word 1))) (TSeq (TInstr (TStore 8 7 11 (&72:int) 10)) (TInstr (TImm TyBool 9 (word 0)))))))) TSkip)))))))))))) TSkip)))))))))) TSkip)))))))`;;

let HF_PROBE_SPLIT = prove
 (`hf_probe = (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 10 11 (&136:int))) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&80:int))) (TSeq (TInstr (TBin BinAdd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 14)) (TSeq (TInstr (TLoad TyU64 8 7 11 11 (&152:int))) (TSeq (TInstr (TBin BinAnd TyU64 10 10 11)) (TSeq (TInstr (TLoadFrame TyPtr 11 2)) (TSeq (TInstr (TAddr 1 11 11 (SOME 10) 3 (&0:int))) (TSeq (TInstr (TLoad TyU64 8 1 10 11 (&0:int))) (TSeq (TInstr (TCmp CondEq TyU64 11 10 (OpImm (word 0)))) (TSeq (TIf 11 (TReturn 0 11) TSkip) hf_probe_b))))))))))))`,
  REWRITE_TAC[hf_probe; hf_probe_b]);;

(* Work word i (byte offset) of the entry state's work region, in state s. *)
let hf_w = new_definition
 `hf_w t s i = tisa_read s (word_add (tisa_base t 7) (word i)) 8`;;

(* s is t outside t's work region, with t's frame register. *)
let hf_ro = new_definition
 `hf_ro t s <=>
    tregs s 0 = tregs t 0 /\
    (!a:int64. ~(val(tisa_base t 7) <= val a /\ val a < val(tisa_base t 7) + val(tisa_len t 7))
               ==> tmem s a = tmem t a)`;;

let HF_RO_REFL = prove(`!t. hf_ro t t`, REWRITE_TAC[hf_ro]);;

let HF_RO_SETREG = prove
 (`!t s x v. hf_ro t s /\ ~(x = 0) ==> hf_ro t (tisa_setreg x v s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_ro; TISA_TREGS_SETREG; TISA_TMEM_SETREG] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let HF_RO_READ = prove
 (`!t s (a:int64) w.
     hf_ro t s /\ val a + w <= 2 EXP 64 /\
     (val a + w <= val(tisa_base t 7) \/ val(tisa_base t 7) + val(tisa_len t 7) <= val a)
     ==> tisa_read s a w = tisa_read t a w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_ro; tisa_read] THEN STRIP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[READ_BYTES_EQ] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `i:num`] TISA_VAL_OFFSET) THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC]));;

(* hf_ro across a store inside the work region. *)
let HF_RO_STORE = prove
 (`!t s (a:int64) (v:int64).
     hf_ro t s /\ val(tisa_base t 7) <= val a /\
     val a + 8 <= val(tisa_base t 7) + val(tisa_len t 7) /\
     val(tisa_base t 7) + val(tisa_len t 7) < 2 EXP 64
     ==> hf_ro t (tisa_store a 8 v s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hf_ro; TISA_TREGS_STORE; TISA_TMEM_STORE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `b:int64` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP th (ASSUME
    `~(val(tisa_base t 7) <= val(b:int64) /\ val b < val(tisa_base t 7) + val(tisa_len t 7))`))]) THEN
  MATCH_MP_TAC TISA_WRITE_BYTES_OUTSIDE THEN ASM_ARITH_TAC);;

(* Reads of s that lie outside the work region are reads of t: rewrite every *)
(* tisa_read s a w of the goal for which arithmetic shows the range apart.  *)
let HF_RO_TAC : tactic = fun (asl,w) ->
  let ros = mapfilter (fun (_,th) -> match concl th with
              Comb(Comb(Const("hf_ro",_),t),s) when is_var s -> (t,s) | _ -> failwith "") asl in
  if ros = [] then ALL_TAC (asl,w) else
  let reads = setify (find_terms (fun tm -> match tm with
       Comb(Comb(Comb(Const("tisa_read",_),s),_),_) -> exists (fun (_,s') -> s' = s) ros
     | _ -> false) w) in
  let step tm =
    let s = rand(rator(rator tm)) and a = rand(rator tm) and wd = rand tm in
    let t = fst(find (fun (_,s') -> s' = s) ros) in
    TRY(MP_TAC(ISPECL [t; s; a; wd] HF_RO_READ) THEN ANTS_TAC THENL
          [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
           TISA_STATE_NORM_BASE_TAC THEN CONJ_TAC THEN TISA_ARITH_DECIDE_TAC;
           DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
  MAP_EVERY step reads (asl,w);;

(* What entry validation gives of t (HYPS_FIND_ENTRY's conclusion). *)
let hf_ctx = new_definition
 `hf_ctx t <=>
    val(tregs t 0) + 192 <= 2 EXP 64 /\
    (!r. r < 8 ==> val(tisa_base t r) + val(tisa_len t r) < 2 EXP 64) /\
    16 <= val(tisa_len t 0) /\ 8 <= val(tisa_len t 1) /\ 8 <= val(tisa_len t 2) /\
    8 <= val(tisa_len t 4) /\ 256 <= val(tisa_len t 7) /\
    (val(tisa_base t 7) + val(tisa_len t 7) <= val(tregs t 0) \/
     val(tregs t 0) + 192 <= val(tisa_base t 7)) /\
    (!r. r < 7 ==> val(tisa_len t r) = 0 \/
                   val(tisa_base t r) + val(tisa_len t r) <= val(tisa_base t 7) \/
                   val(tisa_base t 7) + val(tisa_len t 7) <= val(tisa_base t r))`;;


(* Work words kept from s to s'. *)
let hf_keep = new_definition
 `hf_keep (l:num list) t s s' <=> !off. MEM off l ==> hf_w t s' off = hf_w t s off`;;

(* The facts of hf_ctx, hf_ante and hf_frame t s as plain assumptions: one *)
(* per region (bounds and separations), the antecedent's bounds, and the     *)
(* bases and lengths of s as t's.                                           *)
let HF_EXPAND_CTX = prove
 (`!t. hf_ctx t ==>
       val(tregs t 0) + 192 <= 2 EXP 64 /\
       val(tisa_base t 0) + val(tisa_len t 0) < 2 EXP 64 /\
       val(tisa_base t 1) + val(tisa_len t 1) < 2 EXP 64 /\
       val(tisa_base t 2) + val(tisa_len t 2) < 2 EXP 64 /\
       val(tisa_base t 3) + val(tisa_len t 3) < 2 EXP 64 /\
       val(tisa_base t 4) + val(tisa_len t 4) < 2 EXP 64 /\
       val(tisa_base t 5) + val(tisa_len t 5) < 2 EXP 64 /\
       val(tisa_base t 6) + val(tisa_len t 6) < 2 EXP 64 /\
       val(tisa_base t 7) + val(tisa_len t 7) < 2 EXP 64 /\
       16 <= val(tisa_len t 0) /\ 8 <= val(tisa_len t 1) /\ 8 <= val(tisa_len t 2) /\
       8 <= val(tisa_len t 4) /\ 256 <= val(tisa_len t 7) /\
       (val(tisa_base t 7) + val(tisa_len t 7) <= val(tregs t 0) \/
        val(tregs t 0) + 192 <= val(tisa_base t 7)) /\
       (val(tisa_len t 0) = 0 \/ val(tisa_base t 0) + val(tisa_len t 0) <= val(tisa_base t 7) \/
        val(tisa_base t 7) + val(tisa_len t 7) <= val(tisa_base t 0)) /\
       (val(tisa_len t 1) = 0 \/ val(tisa_base t 1) + val(tisa_len t 1) <= val(tisa_base t 7) \/
        val(tisa_base t 7) + val(tisa_len t 7) <= val(tisa_base t 1)) /\
       (val(tisa_len t 2) = 0 \/ val(tisa_base t 2) + val(tisa_len t 2) <= val(tisa_base t 7) \/
        val(tisa_base t 7) + val(tisa_len t 7) <= val(tisa_base t 2)) /\
       (val(tisa_len t 3) = 0 \/ val(tisa_base t 3) + val(tisa_len t 3) <= val(tisa_base t 7) \/
        val(tisa_base t 7) + val(tisa_len t 7) <= val(tisa_base t 3)) /\
       (val(tisa_len t 4) = 0 \/ val(tisa_base t 4) + val(tisa_len t 4) <= val(tisa_base t 7) \/
        val(tisa_base t 7) + val(tisa_len t 7) <= val(tisa_base t 4)) /\
       (val(tisa_len t 5) = 0 \/ val(tisa_base t 5) + val(tisa_len t 5) <= val(tisa_base t 7) \/
        val(tisa_base t 7) + val(tisa_len t 7) <= val(tisa_base t 5)) /\
       (val(tisa_len t 6) = 0 \/ val(tisa_base t 6) + val(tisa_len t 6) <= val(tisa_base t 7) \/
        val(tisa_base t 7) + val(tisa_len t 7) <= val(tisa_base t 6))`,
  GEN_TAC THEN REWRITE_TAC[hf_ctx] THEN
  REWRITE_TAC[ARITH_RULE `r < 8 <=> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7`;
              ARITH_RULE `r < 7 <=> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6`] THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`; FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  SIMP_TAC[]);;

let HYPS_FIND_DECLS = prove
 (`tisa_decls hyps_find =
   [(1,16,8); (1,8,8); (1,8,8); (1,0,8); (1,8,8); (1,0,8); (1,0,8); (2,256,8)]`,
  REWRITE_TAC[hyps_find; tisa_decls]);;

let HYPS_FIND_LEAF_WF = prove(`tisa_leaf_wf hyps_find`, LEAF_WF_TAC HYPS_FIND_DECLS HYPS_FIND_TERM);;

(* Entry validation gives the context: the frame; every region below 2^64; *)
(* the minimum lengths; the work region apart from the frame and from every *)
(* other region.                                                             *)
let HYPS_FIND_ENTRY = prove
 (`!t. tisa_entry_ok hyps_find t ==> hf_ctx t`,
  GEN_TAC THEN
  REWRITE_TAC[hf_ctx; hyps_find; tisa_entry_ok; tisa_decls_ok; tisa_pairs_ok; tisa_init_ok;
              tisa_region_ok; tisa_pair_ok; tisa_frame; tisa_base; tisa_len] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ARITH_RULE `r < 8 <=> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/ r = 7`;
              ARITH_RULE `r < 7 <=> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6`] THEN
  REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`; FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TISA_FOCUS_ARITH_TAC);;

(* The list rows of the entry state's table: a chain of cells (6, a, b),    *)
(* held as the words 6 + 8a and b, down to the nil row (5, 0, 0), every row *)
(* below the count.                                                          *)
let hf_list = define
 `(hf_list t l [] <=> l < val(intern_count t) /\
                      intern_word t (2 * l) = word 5 /\ intern_word t (2 * l + 1) = word 0) /\
  (hf_list t l (CONS a ids) <=>
     l < val(intern_count t) /\ a < 2 EXP 61 /\ intern_word t (2 * l) = word(6 + 8 * a) /\
     hf_list t (val(intern_word t (2 * l + 1))) ids)`;;

(* One row per key: two rows of one list are one row. *)
let HF_LIST_UNIQUE = prove
 (`!t ids l1 l2. intern_ok t /\ hf_list t l1 ids /\ hf_list t l2 ids ==> l1 = l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[hf_list] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [intern_ok] o
    check (fun th -> try fst(dest_const(rator(concl th))) = "intern_ok" with _ -> false)) THEN
  REWRITE_TAC[intern_distinct; intern_has] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A list's tails are lists. *)
let HF_LIST_APPEND = prove
 (`!t p q l. hf_list t l (APPEND p q) ==> ?l'. hf_list t l' q`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND] THENL
   [MESON_TAC[];
    REWRITE_TAC[hf_list] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `val(intern_word t (2 * l + 1))` THEN ASM_REWRITE_TAC[]]);;

(* A list's elements are below 2^61. *)
let HF_LIST_ELEMENTS = prove
 (`!t ids l. hf_list t l ids ==> ALL (\a. a < 2 EXP 61) ids`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[hf_list; ALL] THEN BETA_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `val(intern_word t (2 * l + 1))` THEN ASM_REWRITE_TAC[]);;

(* Two increasing lists with the same elements are one list. *)
let HF_SORTED_UNIQUE = prove
 (`!l1 l2:num list. PAIRWISE (<) l1 /\ PAIRWISE (<) l2 /\ (!x. MEM x l1 <=> MEM x l2) ==> l1 = l2`,
  LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; NOT_CONS_NIL; PAIRWISE] THENL
   [MESON_TAC[]; MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM; CONS_11] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h = h':num` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `h:num` th) THEN MP_TAC(SPEC `h':num` th)) THEN
    REWRITE_TAC[] THEN ASM_MESON_TAC[LT_ANTISYM; LT_REFL];
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
    ASM_MESON_TAC[LT_REFL]]);;

(* Distinct elements of a list are no more than its length. *)
let HF_DISTINCT_LENGTH = prove
 (`!l m:num list. PAIRWISE (<) l /\ ALL (\x. MEM x m) l ==> LENGTH l <= LENGTH m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `set_of_list (l:num list) HAS_SIZE LENGTH l` MP_TAC THENL
   [REWRITE_TAC[HAS_SIZE_SET_OF_LIST] THEN MATCH_MP_TAC PAIRWISE_IMPLIES THEN
    EXISTS_TAC `(<):num->num->bool` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(set_of_list(m:num list))` THEN
  REWRITE_TAC[CARD_SET_OF_LIST_LE] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CARD_SUBSET THEN REWRITE_TAC[FINITE_SET_OF_LIST; SUBSET; IN_SET_OF_LIST] THEN
  ASM_MESON_TAC[ALL_MEM]);;

(* An increasing list ends with its elements at or above b, when those are *)
(* an increasing list b :: asc.                                              *)
let HF_SORTED_SUFFIX = prove
 (`!ids:num list b asc.
     PAIRWISE (<) ids /\ PAIRWISE (<) (CONS b asc) /\
     (!x. MEM x ids /\ b <= x <=> MEM x (CONS b asc))
     ==> ?pre. ids = APPEND pre (CONS b asc)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM] THEN MESON_TAC[LE_REFL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pw")
               (CONJUNCTS_THEN2 (LABEL_TAC "pwb") (LABEL_TAC "mem"))) THEN
  ASM_CASES_TAC `h < b` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`b:num`; `asc:num list`]) THEN ANTS_TAC THENL
     [USE_THEN "pw" (fun th -> REWRITE_TAC[CONJUNCT2(GEN_REWRITE_RULE I [PAIRWISE] th)]) THEN
      USE_THEN "pwb" (fun th -> REWRITE_TAC[th]) THEN
      X_GEN_TAC `x:num` THEN REMOVE_THEN "mem" (MP_TAC o SPEC `x:num`) THEN
      REWRITE_TAC[MEM] THEN ASM_MESON_TAC[NOT_LE];
      DISCH_THEN(X_CHOOSE_THEN `pre:num list` SUBST1_TAC) THEN
      EXISTS_TAC `CONS (h:num) pre` THEN REWRITE_TAC[APPEND]];
    EXISTS_TAC `[]:num list` THEN REWRITE_TAC[APPEND] THEN
    MATCH_MP_TAC HF_SORTED_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:num` THEN REMOVE_THEN "mem" (MP_TAC o SPEC `x:num`) THEN
    USE_THEN "pw" (MP_TAC o CONJUNCT1 o REWRITE_RULE[PAIRWISE; GSYM ALL_MEM]) THEN
    REWRITE_TAC[MEM] THEN ASM_MESON_TAC[NOT_LT; LT_IMP_LE; LE_TRANS; LT_REFL]]);;

(* What the run is about, over the entry state t (pl_w written out).        *)

(* Operand j: word s + j of the stack (region 6); s = arg0, n = arg1.       *)
let hf_op = new_definition
 `hf_op t j = val(tisa_read t (word_add (tisa_base t 6) (word(8 * (val(tisa_fword t 22) + j)))) 8)`;;

(* The operands, as pl_oplist t 6 s n. *)
let hf_ops = new_definition
 `hf_ops t = list_of_seq (hf_op t) (val(tisa_fword t 23))`;;

(* A term's image (word 4 of its row) and type row (word 3). *)
let hf_img = new_definition
 `hf_img t x = val(tisa_read t (word_add (tisa_base t 3) (word(8 * (5 * x + 4)))) 8)`;;

(* A listed term must be live (below the count, mark 0) and of type bool.   *)
let hf_valid = new_definition
 `hf_valid t x <=>
    x < val(tisa_read t (word_add (tisa_base t 4) (word(8 * 0))) 8) /\
    tisa_read t (word_add (tisa_base t 5) (word(8 * x))) 8 = word 0 /\
    tisa_read t (word_add (tisa_base t 3) (word(8 * (5 * x + 3)))) 8 = word 1`;;

(* The specification's antecedent and condition. *)
let hf_ante = new_definition
 `hf_ante t <=>
    intern_ok t /\
    8 * (val(tisa_fword t 22) + val(tisa_fword t 23)) <= val(tisa_len t 6) /\
    40 * val(tisa_read t (word_add (tisa_base t 4) (word(8 * 0))) 8) <= val(tisa_len t 3) /\
    8 * val(tisa_read t (word_add (tisa_base t 4) (word(8 * 0))) 8) <= val(tisa_len t 5)`;;

let hf_found = new_definition
 `hf_found t l <=>
    ?ids. hf_list t l ids /\ PAIRWISE (<) ids /\
          (!x. MEM x ids <=> MEM x (MAP (hf_img t) (hf_ops t)))`;;

let hf_cond = new_definition
 `hf_cond t <=> ALL (hf_valid t) (hf_ops t) /\ ?L. hf_found t L`;;

(* What every run leaves. *)
let hyps_find_post = new_definition
 `hyps_find_post t k u <=>
    tisa_fword u 18 = word k /\ tisa_fword u 21 = tisa_fword t 21 /\
    (hf_ante t ==> if hf_cond t then k = 1 /\ hf_found t (val(tisa_fword u 19)) else k = 0)`;;

(* One probe of the key (k0, k1) that went on: the slot was used, and the   *)
(* row it names, if below the count, is not the key.                        *)
let hf_probed = new_definition
 `hf_probed t (k0:int64) (k1:int64) e <=>
    let p = intern_slot t (intern_pos t (intern_hash k0 k1) e) in
    ~(p = word 0) /\
    (val(word_sub p (word 1)) < val(intern_count t) ==> ~intern_has t (val(word_sub p (word 1))) k0 k1)`;;

(* Probing that met an empty slot, or probed every slot, without the key:   *)
(* the key is in no row below the count (the table finds every row).        *)
let HF_ABSENT = prove
 (`!t k0 k1 D.
     intern_ok t /\ (!e. e < D ==> hf_probed t k0 k1 e) /\
     (D = val(intern_slots t) \/
      D < val(intern_slots t) /\ intern_slot t (intern_pos t (intern_hash k0 k1) D) = word 0)
     ==> !i. i < val(intern_count t) ==> ~intern_has t i k0 k1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[intern_ok; intern_complete] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "cnt") (CONJUNCTS_THEN2 (LABEL_TAC "cmp") (K ALL_TAC)))
    (CONJUNCTS_THEN2 (LABEL_TAC "prb") (LABEL_TAC "end"))) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[intern_has] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  SUBGOAL_THEN `i + 1 < 2 EXP 64` ASSUME_TAC THENL
   [REMOVE_THEN "cnt" MP_TAC THEN MP_TAC(ISPEC `tisa_len t 0` VAL_BOUND_64) THEN
    MP_TAC(SPECL [`val(tisa_len t 0)`; `16`] DIV_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "cmp" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "slot") (LABEL_TAC "before")))) THEN
  ASM_CASES_TAC `d < D` THENL
   [REMOVE_THEN "prb" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[hf_probed] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    USE_THEN "slot" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[INTERN_WORD_SUC_PRED; INTERN_WORD_SUC_NZ; intern_has];
    ALL_TAC] THEN
  REMOVE_THEN "end" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `D:num = d` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "slot" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_MESON_TAC[INTERN_WORD_SUC_NZ];
    REMOVE_THEN "before" (MP_TAC o SPEC `D:num`) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
