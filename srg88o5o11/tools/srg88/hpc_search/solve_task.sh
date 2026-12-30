#!/bin/bash
# The configuration search with new proofs (option B): one task = class C, representative number V of v_0, census matrices A .. B-1.
#   solve_task.sh C V A B
# The emitter (compiled from Lean, lean/EmitConfSearch.lean) writes the instances `inst C Q (pre C) m m1` one by one to
# node-local scratch; each is refuted by RoundingSat, the proof is elaborated by VeriPB and checked by CakePB.
# Kept, in the layout of the proof archive: one JSON line per instance (hashes, sizes, verdicts) in
# receipts/cC/TAG.receipts.jsonl and, unless KEEP_PROOFS=0, the elaborated proofs as proofs/cC/NAME.elab.pbp.zst; the
# emitter's lines go to out/cC/TAG.emit.jsonl.  The formulas are deleted (the emitter regenerates them).  A finished
# task leaves out/cC/TAG.done and is skipped on a rerun.  A formula that fails is tried again, at most three times in
# all and a minute apart; the evidence of the failed tries is in failed/NAME (Common/tools/failed_check.py).
# (The authors' run of 2026-11-17 kept xz files and its receipts in out/.)
# Environment: SEARCH_ROOT (where receipts/, proofs/, out/, failed/ go), SEARCH_EMIT (the emitter), RS, VP, CAKEPB (the three
# programs), ZSTD (default zstd), KEEP_PROOFS (default 1), FAILED_DIR (default SEARCH_ROOT/failed), FAILED_CHECK
# (failed_check.py).  The defaults are the places in the repository; a run in a copy of these scripts sets all of them.
set -u
C=$1; V=$2; A=$3; B=$4
HERE=$(cd "$(dirname "$0")" && pwd); PROJ=$HERE/../../..; COMMON=$PROJ/../Common
ROOT=${SEARCH_ROOT:-$PROJ/runs/search}; EMIT=${SEARCH_EMIT:-$PROJ/lean/.lake/build/bin/emitconfsearch}; TMO=${TMO:-7200}
RS=${RS:-$COMMON/ext/bin/roundingsat}; VP=${VP:-$COMMON/ext/bin/veripb}; CAKEPB=${CAKEPB:-$COMMON/ext/bin/cake_pb}
FC=${FAILED_CHECK:-$COMMON/tools/failed_check.py}
export FAILED_DIR=${FAILED_DIR:-$ROOT/failed}
TAG=c${C}_v${V}_m${A}-${B}
OUT=$ROOT/out/c$C; RCP=$ROOT/receipts/c$C; PRF=$ROOT/proofs/c$C; mkdir -p "$OUT" "$RCP" "$PRF" "$FAILED_DIR"; ZSTD=${ZSTD:-zstd}
[ -e "$OUT/$TAG.done" ] && { echo "$TAG already done"; exit 0; }
W=$(mktemp -d "${TMPDIR:-/tmp}/search_${TAG}_XXXXXX"); trap 'rm -rf "$W"' EXIT
REC=$RCP/$TAG.receipts.jsonl; LOG=$OUT/$TAG.emit.jsonl; : > "$REC"; : > "$LOG"
echo "$TAG host $(hostname) start $(date) scratch $W"
"$EMIT" search "$C" "$A-$B" "$V" "$W" > "$LOG" 2> "$OUT/$TAG.emit.err" &
EPID=$!
# back-pressure: the emitter is paused while more than 20 formulas wait
( while kill -0 $EPID 2>/dev/null; do
    n=$(ls "$W" 2>/dev/null | grep -c '\.opb$')
    if [ "$n" -gt 20 ]; then kill -STOP $EPID 2>/dev/null; elif [ "$n" -lt 8 ]; then kill -CONT $EPID 2>/dev/null; fi
    sleep 5
  done ) &
try_once() {   # one try of the formula $b.opb: sets status, and for a failure step, code and log
  rs=0 conf=0 vp=0 ck=0 pb=0 eb=0 esha="" ezst=0; rm -f "$b.proof" "$b.elab.pbp" "$b".*.log
  t0=$(date +%s.%N); step=RoundingSat log=$b.rs.log
  timeout "$TMO" "$RS" "$b.opb" --proof-log="$b.proof" > "$b.rs.log" 2>&1; code=$?
  t1=$(date +%s.%N); t2=$t1; t3=$t1
  rs=$(grep -c "^s UNSATISFIABLE" "$b.rs.log"); conf=$(grep "^c conflicts" "$b.rs.log" | awk '{print $NF}')
  if grep -q "^s SATISFIABLE" "$b.rs.log"; then status=SAT
  elif [ "$rs" = 1 ]; then
    pb=$(stat -c %s "$b.proof")
    step=VeriPB log=$b.veripb.log
    timeout "$TMO" "$VP" --elaborate "$b.elab.pbp" "$b.opb" "$b.proof" > "$b.veripb.log" 2>&1; code=$?; t2=$(date +%s.%N); t3=$t2
    vp=$(grep -c "VERIFIED UNSATISFIABLE" "$b.veripb.log")
    if [ "$vp" -ge 1 ]; then
      eb=$(stat -c %s "$b.elab.pbp"); esha=$(sha256sum "$b.elab.pbp" | cut -d' ' -f1)
      step=CakePB log=$b.cake.log
      timeout "$TMO" "$CAKEPB" --CML_HEAP_SIZE=4096 --CML_STACK_SIZE=2048 "$b.opb" "$b.elab.pbp" > "$b.cake.log" 2>&1; code=$?; t3=$(date +%s.%N)
      ck=$(grep -c "^s VERIFIED UNSATISFIABLE" "$b.cake.log")
    fi
    if [ "$ck" = 1 ]; then
      status=verified
      [ "${KEEP_PROOFS:-1}" = 0 ] || { "$ZSTD" -q -19 --long=27 -T1 -c "$b.elab.pbp" > "$PRF/$name.elab.pbp.zst"; ezst=$(stat -c %s "$PRF/$name.elab.pbp.zst"); }
    else status=NOT_VERIFIED; fi
  else status=NO_RESULT; fi
}
certify() {
  local name=$1 b=$W/$1 t tries=1 failed=0
  local sha ob rs conf vp ck pb eb esha ezst t0 t1 t2 t3 status step code log
  sha=$(sha256sum "$b.opb" | cut -d' ' -f1); ob=$(stat -c %s "$b.opb")
  python3 "$FC" may-repeat "$name" && tries=${CHECK_TRIES:-3}
  for t in $(seq "$tries"); do
    try_once
    case "$status" in verified|SAT) break ;; esac
    failed=1; python3 "$FC" save "$name" "$step" "$code" "$log" "$b.opb" "$b.proof" "$b.elab.pbp"
    [ "$code" = 124 ] && break        # the time limit TMO: no passing trouble
    [ "$t" = "$tries" ] || sleep "${CHECK_WAIT:-60}"
  done
  [ "$failed" = 0 ] && [ ! -d "$FAILED_DIR/$name" ] || python3 "$FC" done "$name" "$([ "$status" = verified ] && echo passed || echo failed)" "$b.opb" "$b.proof" "$b.elab.pbp"
  python3 -c "import json,sys; a=sys.argv[1:]; print(json.dumps(dict(name=a[0], status=a[1], opb_sha256=a[2], opb_bytes=int(a[3]), rs_conflicts=int(a[4] or 0), rs_seconds=round(float(a[6])-float(a[5]),1), proof_bytes=int(a[9]), veripb_seconds=round(float(a[7])-float(a[6]),1), elab_bytes=int(a[10]), elab_sha256=a[11], elab_zst=int(a[12]), cake_seconds=round(float(a[8])-float(a[7]),1))))" \
    "$name" "$status" "$sha" "$ob" "$conf" "$t0" "$t1" "$t2" "$t3" "$pb" "$eb" "$esha" "$ezst" >> "$REC"
  rm -f "$b".*
}
# the emitter prints the line of an instance after its file is complete
tail -n +1 -f --pid=$EPID "$LOG" | while IFS= read -r line; do
  case "$line" in
    *'"inst"'*'"vars"'*) name=$(printf '%s' "$line" | sed 's/.*"inst": "\([^"]*\)".*/\1/'); certify "$name" ;;
  esac
done
wait $EPID; erc=$?
nw=$(grep -c '"vars"' "$LOG"); nt=$(grep -c '"trivial": true' "$LOG"); ns=$(grep -c '"search"' "$LOG")
nv=$(grep -c '"status": "verified"' "$REC"); nr=$(wc -l < "$REC")
echo "$TAG end $(date): emitter exit $erc, searches $ns, instances written $nw (trivial $nt), receipts $nr, verified $nv"
if [ "$erc" = 0 ] && [ "$nr" = "$nw" ] && [ "$nv" = "$nw" ] && [ "$ns" = "$((B - A))" ]; then
  echo "{\"task\": \"$TAG\", \"searches\": $ns, \"instances\": $nw, \"trivial\": $nt, \"verified\": $nv}" > "$OUT/$TAG.done"
else
  echo "$TAG INCOMPLETE"; exit 1
fi
