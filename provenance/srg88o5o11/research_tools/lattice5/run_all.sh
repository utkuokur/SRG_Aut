#!/bin/bash
# All orbit matrices of order 5 with three fixed vertices on every class of the genus; restartable.
#   run_all.sh CLASSDIR OUTDIR [JOBS]      CLASSDIR holds class_K.json and class_K.vec (from export_classes.jl)
here="$(cd "$(dirname "$0")" && pwd)"; cls="$1"; out="$2"; jobs="${3:-12}"; om="$here/data/om_p5_f3.json"; mkdir -p "$out"
n=$(python3 -c "import json,sys; print(len(json.load(open(sys.argv[1]))['matrices']))" "$om")
one() {
  k=$1; i=$2; o="$out/c${k}_m${i}.jsonl"
  grep -q '"done"' "$o" 2>/dev/null && return 0
  OMP_NUM_THREADS=1 python3 "$here/frame_search_z.py" "$cls/class_$k" "$om" $i $((i+1)) > "$o.tmp" 2> "$out/c${k}_m${i}.err" && mv "$o.tmp" "$o"
  [ -s "$out/c${k}_m${i}.err" ] || rm -f "$out/c${k}_m${i}.err"
}
export -f one; export here cls out om
for i in $(seq 0 $((n-1))); do for k in 1 2 3 4 5 6 7; do echo "$k $i"; done; done | xargs -P "$jobs" -L 1 bash -c 'one "$0" "$1"'
