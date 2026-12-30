#!/bin/bash
# The configuration search, checking the kept proofs again: one task = class C, representative number V of v_0, census matrices
# A .. B-1 (the same tasks as solve_task.sh).
#   replay_task.sh C V A B
# The emitter (compiled from Lean, lean/EmitConfSearch.lean) writes the formulas of the task again.  For each one the
# kept proof RUN/proofs/cC/NAME.elab.pbp.zst is unpacked and checked by CakePB (Common/tools/pb_replay.py); the
# SHA-256 of the formula and of the proof must be the ones in the receipt of the original run
# (RUN/receipts/cC/TAG.receipts.jsonl).  No solver runs.
# Written: OUT/cC/TAG.recheck.jsonl (one line per formula) and, only if every formula of the task was verified
# and the formulas written are exactly those with a receipt, OUT/cC/TAG.done.  A finished task is skipped.
# Environment: SEARCH_RUN (the run to check: receipts/ and proofs/, as in the archive), SEARCH_OUT (results), SEARCH_EMIT (the emitter), CAKEPB,
# TMPDIR (work files).  tools/referee.sh sets them.
set -u
C=$1; V=$2; A=$3; B=$4
HERE=$(cd "$(dirname "$0")" && pwd); PROJ=$(cd "$HERE/../../.." && pwd)
RUN=${SEARCH_RUN:-$PROJ/artifact/srg88o5_search/search}; OUTR=${SEARCH_OUT:-$PROJ/runs/search_replay}
EMIT=${SEARCH_EMIT:-$PROJ/lean/.lake/build/bin/emitconfsearch}; REPLAY=${REPLAY:-$PROJ/../Common/tools/pb_replay.py}
TAG=c${C}_v${V}_m${A}-${B}
OUT=$OUTR/c$C; mkdir -p "$OUT"
[ -e "$OUT/$TAG.done" ] && { echo "$TAG already done"; exit 0; }
REC=$RUN/receipts/c$C/$TAG.receipts.jsonl
[ -e "$REC" ] || { echo "$TAG: no receipts file in $RUN/receipts/c$C"; exit 1; }      # empty: the task needs no formula
W=$(mktemp -d "${TMPDIR:-/tmp}/search_replay_${TAG}_XXXXXX"); trap 'rm -rf "$W"' EXIT
RES=$OUT/$TAG.recheck.jsonl; LOG=$OUT/$TAG.emit.jsonl; : > "$RES"; : > "$LOG"
# name, formula hash, proof hash of every receipt of the task
python3 -c '
import sys, json
for l in open(sys.argv[1]):
    d = json.loads(l)
    if d.get("status") == "verified": print(d["name"], d["opb_sha256"], d["elab_sha256"])' "$REC" > "$W/expected.txt" 2>/dev/null || : > "$W/expected.txt"
echo "$TAG host $(hostname) start $(date) scratch $W"
"$EMIT" search "$C" "$A-$B" "$V" "$W" > "$LOG" 2> "$OUT/$TAG.emit.err" &
EPID=$!
# back-pressure: the emitter is paused while more than 20 formulas wait
( while kill -0 $EPID 2>/dev/null; do
    n=$(ls "$W" 2>/dev/null | grep -c '\.opb$')
    if [ "$n" -gt 20 ]; then kill -STOP $EPID 2>/dev/null; elif [ "$n" -lt 8 ]; then kill -CONT $EPID 2>/dev/null; fi
    sleep 5
  done ) &
recheck() {
  local name=$1 want
  want=$(grep "^$name " "$W/expected.txt")
  if [ -z "$want" ]; then echo "{\"name\": \"$name\", \"status\": \"NO_RECEIPT\"}" >> "$RES"
  else
    set -- $want
    TMPDIR=$W python3 "$REPLAY" "$W/$name.opb" "$RUN/proofs/c$C/$name.elab.pbp.zst" --elaborated --name "$name" \
      --expect-opb-sha256 "$2" --expect-elab-sha256 "$3" --out "$RES" > /dev/null
  fi
  rm -f "$W/$name.opb"
}
# the emitter prints the line of an instance after its file is complete
tail -n +1 -f --pid=$EPID "$LOG" | while IFS= read -r line; do
  case "$line" in
    *'"inst"'*'"vars"'*) name=$(printf '%s' "$line" | sed 's/.*"inst": "\([^"]*\)".*/\1/'); recheck "$name" ;;
  esac
done
wait $EPID; erc=$?
nw=$(grep -c '"vars"' "$LOG"); nt=$(grep -c '"trivial": true' "$LOG"); ns=$(grep -c '"search"' "$LOG")
nv=$(grep -c '"status": "verified"' "$RES"); nr=$(wc -l < "$RES"); ne=$(wc -l < "$W/expected.txt")
echo "$TAG end $(date): emitter exit $erc, searches $ns, formulas written $nw (trivial $nt), receipts $ne, checked $nr, verified $nv"
if [ "$erc" = 0 ] && [ "$nv" = "$nw" ] && [ "$nr" = "$nw" ] && [ "$ne" = "$nw" ] && [ "$ns" = "$((B - A))" ]; then
  echo "{\"task\": \"$TAG\", \"searches\": $ns, \"instances\": $nw, \"trivial\": $nt, \"verified\": $nv}" > "$OUT/$TAG.done"
else
  echo "$TAG INCOMPLETE"; exit 1
fi
