#!/bin/sh
# Replay HOL Light / s2n-bignum proofs against a private copy of the x86 object.
# The base cache holds compiled source. Its inferences are replayed every run.
# Usage: ./run_proof.sh <proof1.ml> [proof2.ml ...]
set -eu

[ "$#" -gt 0 ] || { echo "usage: $0 proof.ml [proof.ml ...]" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
refdir=$(cd "$here/../.." && pwd)
HOLDIR=$(cd "${HOLDIR:-$refdir/../../repos/hol-light}" && pwd)
S2N=$(cd "${S2N:-$refdir/../../repos/s2n-bignum}" && pwd)
export HOLLIGHT_DIR="$HOLDIR"
export OCAMLRUNPARAM=l=2000000000

out=${TCALC_HOL_OUT:-$refdir/build/proofs}
mkdir -p "$out"
out=$(cd "$out" && pwd)
run=$(mktemp -d "$out/run.XXXXXX")
trap 'rm -rf -- "$run"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

# Make supplies the object it links. A standalone proof prefix assembles its
# own object, so it cannot overwrite another invocation's image.
obj="$run/tcalc_x86_core.o"
if [ -n "${TCALC_HOL_OBJECT:-}" ]; then
  cp -- "$TCALC_HOL_OBJECT" "$obj"
else
  "${CC:-cc}" -c "$refdir/x86/tcalc_x86_core.S" -o "$obj"
fi
image=$(sha256sum "$obj")
printf '[HOL-LIGHT IMAGE] %s\n' "${image%% *}"

# Fingerprint the inlined source, HOL library and compiler before reuse.
# Lock publishing a cache entry, while allowing independent proof replays.
pp=$("$HOLDIR/hol.sh" -pp)
(cd "$S2N" && ocaml "$HOLDIR/inline_load.ml" x86/proofs/base.ml "$run/s2n_x86_base.ml")
src_hash=$(sha256sum "$run/s2n_x86_base.ml")
hol_hash=$(sha256sum "$HOLDIR/hol_lib.cmxa" "$HOLDIR/hol_lib.a" \
  "$HOLDIR/hol_lib.cmi" "$HOLDIR/pa_j.cmo")
compiler=$(ocamlopt.byte -version)
key=$(printf '%s\n' "${src_hash%% *}" "$hol_hash" "$pp" "$compiler" |
  sha256sum | cut -d ' ' -f 1)
base="$out/base-$key"
mkdir -p "$base"
(
  flock 9
  if [ ! -f "$base/complete" ] || [ ! -s "$base/s2n_x86_base.cmi" ] ||
     [ ! -s "$base/s2n_x86_base.cmx" ] || [ ! -s "$base/s2n_x86_base.o" ]; then
    printf '[HOL-LIGHT COMPILE] s2n x86 base\n'
    ocamlopt.byte -pp "$pp" -I "$HOLDIR" -I +unix -w -a \
      -c "$run/s2n_x86_base.ml" -o "$run/s2n_x86_base.cmx"
    mv -- "$run/s2n_x86_base.cmi" "$run/s2n_x86_base.cmx" "$run/s2n_x86_base.o" "$base/"
    touch "$base/complete"
  else
    printf '[HOL-LIGHT CACHE] s2n x86 base\n'
  fi
) 9>"$base/compile.lock"

wrapped="$run/tcalc_x86_suite_driver.ml"
{
  cat <<'OCAML'
open Hol_lib;;
open S2n_x86_base;;
let tcalc_x86_core_object = Sys.argv.(1);;
let tcalc_proof_start = ref (Unix.gettimeofday ());;
Printf.printf "[HOL-LIGHT BASE] %.2fs\n%!"
  (!tcalc_proof_start -. float_of_string Sys.argv.(2));;
let tcalc_checkpoint i =
  let now = Unix.gettimeofday () in
  Printf.printf "[HOL-LIGHT PROOF] %s %.2fs\n%!"
    (Filename.basename Sys.argv.(i + 2)) (now -. !tcalc_proof_start);
  tcalc_proof_start := now;;
OCAML
  i=0
  for pf in "$@"; do
    case "$pf" in
      /*) src="$pf" ;;
      *)  src="$here/$pf" ;;
    esac
    printf '#1 "%s"\n' "$src"
    cat "$src"
    i=$((i + 1))
    printf '\ntcalc_checkpoint %d;;\n' "$i"
  done
  if [ "${TCALC_HOL_COMPLETE:-0}" = 1 ]; then
    cat "$here/${TCALC_HOL_CONTRACT:-suite_contract.ml}"
  fi
  printf 'check_axioms ();;\n'
  printf 'Printf.printf "[HOL-LIGHT VERIFIED] %%d proof file(s), standard HOL axioms\\n%%!" %s;;\n' "$#"
} > "$wrapped"

ocamlopt.byte -pp "$pp" -I "$HOLDIR" -I "$base" -I +unix \
  -c "$wrapped" -o "$run/tcalc_x86_suite_driver.cmx" -w -a
ocamlfind ocamlopt -package zarith,unix -linkpkg "$HOLDIR/hol_lib.cmxa" \
  -I "$HOLDIR" -I "$base" "$base/s2n_x86_base.cmx" "$run/tcalc_x86_suite_driver.cmx" \
  -o "$run/tcalc_x86_suite.native"
"$run/tcalc_x86_suite.native" "$obj" "$(date +%s.%N)" "$@"
