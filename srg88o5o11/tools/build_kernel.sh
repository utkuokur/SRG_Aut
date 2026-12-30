#!/bin/bash
# Build the kernel computations of the order-11 search (lean/SRG88Kernel) in batches, so that the number of
# simultaneous Lean processes, and with it the memory, stays bounded.
#
#   tools/build_kernel.sh [LOG]
#
# Table files (up to 3.2 GB each) in batches of TB (default 5), leaf files (up to 2 GB) in batches of LB (default 9).
# About 3 core-hours in all.  A batch which fails is built again, at most three times in all; the exit code is 1 if one
# has failed three times.  Run it under a memory cap, e.g.
#   systemd-run --user --scope -p MemoryMax=24G tools/build_kernel.sh
set -u
cd "$(dirname "$0")/../lean" || exit 1
LOG=${1:-../runs/kernel/build.log}
TB=${TB:-5}; LB=${LB:-9}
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
for m in M3 M1; do
  tabs=$(ls SRG88Kernel/$m/Ok_*.lean | sed 's|/|.|g; s|\.lean$||')
  batch "$TB" $tabs
  batch 1 SRG88Kernel.$m.Tabs
  leaves=$(ls SRG88Kernel/$m/Leaf_*.lean | sed 's|/|.|g; s|\.lean$||')
  batch "$LB" $leaves
  batch 1 SRG88Kernel.$m.Leaves
done
rm -f "$TMPOUT"
echo "end $(date -Is)" >> "$LOG"
exit $FAILED
