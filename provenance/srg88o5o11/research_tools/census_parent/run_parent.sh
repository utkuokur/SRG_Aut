#!/bin/bash
# The census inside every given parent lattice: candidates (dump_parent.py), then the solver (census_parent_cpsat.py).
#   run_parent.sh OUTDIR JOBS GRAM.txt ...       (Sage's Python for PARI, the project venv for CP-SAT)
"$(cd "$(dirname "$0")/../../../.." && pwd)/srg88o5o11/tools/python_env.sh" || exit 1   # builds .venv if it is missing
here="$(cd "$(dirname "$0")" && pwd)"; mkdir -p "$1"; out="$(cd "$1" && pwd)"; jobs="$2"; shift 2
export here out SAGEPY="${SAGEPY:-sage -python}" VENV="$here/../../../../srg88o5o11/.venv/bin/python"
one() {
  g="$1"; k=$(basename "$g" .txt)
  [ -f "$out/$k.done" ] && return 0
  $SAGEPY -u "$here/dump_parent.py" "$g" "$out/$k.json" > "$out/$k.dump.log" 2>&1 || return 1
  $VENV -u "$here/census_parent_cpsat.py" "$out/$k.json" "$out/$k.txt" > "$out/$k.search.log" 2>&1 && touch "$out/$k.done"
}
export -f one
printf '%s\n' "$@" | xargs -P "$jobs" -I{} bash -c 'one "$0"' {}
