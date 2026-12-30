#!/bin/bash
# Build the kernel computations of the census (lean/SRG88Kernel/Census) in batches (see build_kernel.sh, also for
# batches which fail).
# About 70 core-minutes.  Generate the files first:  cd lean && lake env lean --run GenCensus.lean SRG88Kernel/Census
set -u
cd "$(dirname "$0")/../lean" || exit 1
LOG=${1:-../runs/kernel/census.log}
PB=${PB:-7}
mkdir -p "$(dirname "$LOG")"; TMPOUT=$(mktemp) || exit 1; FAILED=0
echo "start $(date -Is)" >> "$LOG"
batch() {  # batch SIZE TARGET...
  local n=$1 chunk t t0 st; shift
  while [ $# -gt 0 ]; do
    chunk=("${@:1:$n}"); shift $(( $# < n ? $# : n )); t0=$SECONDS; st=FAIL
    for t in 1 2 3; do lake build "${chunk[@]}" > "$TMPOUT" 2>&1 && { st=ok; break; }; done
    [ $st = ok ] || { FAILED=1; grep -vE '^trace|^✔' "$TMPOUT" | head -30 >> "$LOG"; }
    echo "$st $((SECONDS - t0))s ${chunk[0]} .. ${chunk[-1]}" >> "$LOG"
  done
}
parts=$(ls SRG88Kernel/Census/C_*_p*.lean | sed 's|/|.|g; s|\.lean$||')
batch "$PB" $parts
nodes=$(ls SRG88Kernel/Census/C_*.lean | grep -v "_p[0-9]*\.lean" | grep -v "_R\.lean" | sed 's|/|.|g; s|\.lean$||')
batch "$PB" $nodes
batch 1 SRG88Kernel.Census.All
rm -f "$TMPOUT"
echo "end $(date -Is)" >> "$LOG"
exit $FAILED
