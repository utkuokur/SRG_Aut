#!/bin/bash
# Build the order-5 assembly and its generated dependencies one after another (capped user service):
#   tools/build_order5.sh [LOG]
#   systemd-run --user --unit=srg88-order5 -p MemoryMax=10G -p MemorySwapMax=0 tools/build_order5.sh
cd "$(dirname "$0")/../lean" || exit 1
LOG=${1:-../runs/order5/build.log}
mkdir -p "$(dirname "$LOG")"; : > "$LOG"
for t in SRG88O5O11.ConfLink SRG88O5O11.CensusComplete SRG88O5O11.LagrData.Rep_N_L SRG88O5O11.LagrData.Rep_N_A \
         SRG88O5O11.LagrData.Rep_N_E SRG88O5O11.Order5; do
  echo "== $t $(date +%T)" >> "$LOG"
  t0=$SECONDS; lake build $t >> "$LOG" 2>&1 || { echo "FAILED $t" >> "$LOG"; exit 1; }
  echo "$t: $((SECONDS - t0)) s" >> "$LOG"
done
echo "== done $(date +%T)" >> "$LOG"
