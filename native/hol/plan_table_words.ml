(* Word and row observations over the machine state. *)

needs "native/hol/tisa_wp.ml";;

(* Word i of region r. *)
let pl_w = new_definition
 `pl_w t r i = tisa_read t (word_add (tisa_base t r) (word(8 * i))) 8`;;

(* The rows of an interned table: row i is (k0 MOD 8, k0 DIV 8, k1). *)
let pl_rows3 = new_definition
 `pl_rows3 t r c = list_of_seq (\i. (val(pl_w t r (2 * i)) MOD 8, val(pl_w t r (2 * i)) DIV 8,
                                     val(pl_w t r (2 * i + 1)))) c`;;
