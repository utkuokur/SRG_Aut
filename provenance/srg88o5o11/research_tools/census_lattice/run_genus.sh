#!/bin/bash
# The census by lattice over every class of the genus (Gram matrices GENUSDIR/gen_K.txt from genus_phi.jl).
#   run_genus.sh GENUSDIR OUTDIR [JOBS]     (needs Sage's Python for PARI and the project venv for CP-SAT)
"$(cd "$(dirname "$0")/../../../.." && pwd)/srg88o5o11/tools/python_env.sh" || exit 1   # builds .venv if it is missing
here="$(cd "$(dirname "$0")" && pwd)"; gdir="$(cd "$1" && pwd)"; mkdir -p "$2"; out="$(cd "$2" && pwd)"; jobs="${3:-8}"
export here out SAGEPY="${SAGEPY:-sage -python}" VENV="$here/../../../../srg88o5o11/.venv/bin/python"
one() {
  g="$1"; k=$(basename "$g" .txt)
  [ -f "$out/$k.done" ] && return 0
  $SAGEPY "$here/dump_candidates.py" "$g" "$out/$k.json" 2>"$out/$k.err" | grep -v "PARI stack" > "$out/$k.sizes"
  $VENV "$here/census_cpsat.py" "$out/$k.json" "$out/$k.txt" > "$out/$k.log" 2>&1 && touch "$out/$k.done"
}
export -f one
ls "$gdir"/gen_*.txt | xargs -P "$jobs" -I{} bash -c 'one "$0"' {}
