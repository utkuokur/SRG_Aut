#!/bin/bash
# The referee's two options for srg(88,27,6,9), orders 5 and 11.  See ../../REFEREE.md, section
# "srg(88,27,6,9), orders 5 and 11".
#
#   tools/referee.sh download   [options]    option A: take the archived proofs and check every one of them
#   tools/referee.sh regenerate [options]    option B: produce every proof again; no proof is downloaded
#
# Both build the Lean proofs, let Lean print every formula, and accept a formula only on CakePB's verdict.
# Option A checks the proofs of the archive (and that they are proofs of the formulas Lean prints);
# option B runs the solver again and checks the new proofs.
#
# Options:
#   --jobs N       tasks at a time (default 2; a task needs up to 8 GB; lowered when N tasks do not fit in memory)
#   --sample K     trial run: only the first K formulas of the census and the first K tasks of the search
#   --only PART    one part only: lean | census | search
#   --archive DIR  option A: the archives unpacked in DIR/<archive> instead of artifact/<archive> (fetched there when missing)
#   --work DIR     results and work files (default runs/referee_download or runs/referee_regenerate)
#   --keep         option B: keep the new proofs (WORK/census, WORK/search/proofs; without it they are deleted once
#                  they are checked)
# A run can be stopped and started again: finished pieces are skipped.
set -u
HERE=$(cd "$(dirname "$0")" && pwd); PROJ=$(cd "$HERE/.." && pwd)
. "$PROJ/../Common/tools/referee_lib.sh"

MODE=${1:-}; shift || true
case "$MODE" in download|regenerate) ;; *) usage; exit 2 ;; esac
JOBS=2; SAMPLE=0; ONLY=all; ARCHIVE=; WORK=; KEEP=0
while [ $# -gt 0 ]; do
  case "$1" in
    --jobs) JOBS=$2; shift 2 ;; --sample) SAMPLE=$2; shift 2 ;; --only) ONLY=$2; shift 2 ;;
    --archive) mkdir -p "$2"; ARCHIVE=$(cd "$2" && pwd); shift 2 ;; --work) mkdir -p "$2"; WORK=$(cd "$2" && pwd); shift 2 ;;
    --keep) KEEP=1; shift ;; *) die "unknown option $1" ;;
  esac
done
case "$ONLY" in all|lean|census|search) ;; *) die "unknown part $ONLY" ;; esac
WORK=${WORK:-$PROJ/runs/referee_$MODE}; mkdir -p "$WORK/tmp"
LEAN=$PROJ/lean; EMIT=$LEAN/.lake/build/bin/emitconfsearch; S5=$PROJ/tools/srg88/hpc_search
ART=${ARCHIVE:-$PROJ/artifact}      # option A: the two archives, unpacked in ART/srg88o5_census and ART/srg88o5_search
export TMPDIR=$WORK/tmp FAILED_DIR=$WORK/failed      # FAILED_DIR: evidence about checks that fail (failed_check.py)

say "srg(88,27,6,9): option $MODE$([ "$SAMPLE" != 0 ] && echo " (trial run, sample $SAMPLE)")"
note "work folder $WORK"
need_python; need zstd "to unpack proofs"
fit_jobs 8192 16384
lean_ready
NOPROOF=$([ "$KEEP" = 1 ] || echo --no-proof)      # option B: pb_solve.py does not write the proofs which are not kept

# ---------------------------------------------------------------------------------------------- the archives
# Option A fetches, for each part below, only the tar parts that hold the files it checks (all of them in a full run),
# unpacks them into ART/<archive> and compares every file with the manifest of its archive (fetch_ok, referee_lib.sh).

# ---------------------------------------------------------------------------------------------- Lean
if want lean; then
  say "Lean: both primes"
  lean_step "" "$WORK/lean_build.log" in_lean lake build && ok "the library" || bad "lake build (see $WORK/lean_build.log)"
  "$PROJ/tools/build_kernel.sh" "$WORK/build_kernel.log" > /dev/null 2>&1 && "$PROJ/tools/build_kernel_census.sh" "$WORK/build_kernel_census.log" > /dev/null 2>&1 \
    && ok "the kernel computations of order 11" || bad "kernel computations (see $WORK/build_kernel.log, build_kernel_census.log)"
  main_theorems() {
    local m
    for m in ElevenK ConfLink CensusComplete LagrData.Rep_N_L LagrData.Rep_N_A LagrData.Rep_N_E Order5 Main; do
      in_lean lake build SRG88O5O11.$m || return 1
    done
  }
  lean_step "" "$WORK/lean_build.log" main_theorems && ok "the main theorems compile" || bad "the main theorems (see $WORK/lean_build.log)"
  axioms_ok "$LEAN" SRG88O5O11.Main SRG88O5O11.eleven_not_dvd_card_aut
  axioms_ok "$LEAN" SRG88O5O11.Main SRG88O5O11.five_not_dvd_card_aut
fi

# ---------------------------------------------------------------------------------------------- programs
if want census || want search; then say "Programs"; programs RS VP CAKEPB; fi

# ---------------------------------------------------------------------------------------------- the census
# hypothesis hpb, the part censusFormulas of its list: 12 formulas for E8 and 180 for A2 + E7
if want census; then
  say "Census (hypothesis hpb, first part): 192 formulas"
  F=$WORK/census_formulas; mkdir -p "$F/E8_6" "$F/A2E7" "$WORK/census"
  lean_step "$F/E8_6/.done" "$WORK/census_emit.log" lean_run EmitCensusE8.lean "$F/E8_6" \
    && lean_step "$F/A2E7/.done" "$WORK/census_emit.log" lean_run EmitCensusA2E7.lean "$F/A2E7" \
    || bad "Lean could not print the census formulas (see $WORK/census_emit.log)"
  ls "$F"/E8_6/*.full.opb "$F"/A2E7/*.full.opb 2>/dev/null > "$WORK/census_list.txt"
  n=$(wc -l < "$WORK/census_list.txt")
  [ "$n" = 192 ] && ok "Lean printed 192 formulas" || bad "Lean printed $n formulas, not 192"
  [ "$SAMPLE" != 0 ] && { head -n "$SAMPLE" "$WORK/census_list.txt" > "$WORK/census_list.tmp"; mv "$WORK/census_list.tmp" "$WORK/census_list.txt"; }
  if [ "$MODE" = download ]; then
    SEL=(); [ "$SAMPLE" != 0 ] && while read -r f; do SEL+=(--regex "^census/(proofs|receipts)/$(basename "$f" .full.opb)\\."); done < "$WORK/census_list.txt"
    fetch_ok srg88o5_census "$WORK" "${SEL[@]}"
  fi
  one_census() {   # one formula: its verdict goes to WORK/census/NAME.result.json
    f=$1; name=$(basename "$f" .full.opb); out=$WORK/census/$name.result.json
    [ -s "$out" ] && grep -q '"status": "verified"' "$out" && return 0
    if [ "$MODE" = download ]; then
      r=$ART/srg88o5_census/census/receipts/$name.receipt.json
      [ -s "$r" ] || { echo "{\"name\": \"$name\", \"status\": \"NO_RECEIPT\"}" > "$out"; return 0; }
      o=$(python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); print(d["opb_sha256"], d["proof_raw_sha256"])' "$r")
      set -- $o
      python3 "$REPO/Common/tools/pb_replay.py" "$f" "$ART/srg88o5_census/census/proofs/$name.pbp.zst" --name "$name" --expect-opb-sha256 "$1" --expect-raw-sha256 "$2" > "$out"
    else
      python3 "$REPO/Common/tools/pb_solve.py" "$f" "$WORK/census" "$name" $NOPROOF > /dev/null 2>&1
      python3 -c 'import json,sys; d=json.load(open(sys.argv[1])); d["name"]=sys.argv[2]; d["status"]="verified" if d.get("cakepb")=="CAKEPB_VERIFIED" else "NOT_VERIFIED"; print(json.dumps(d))' \
        "$WORK/census/$name.receipt.json" "$name" > "$out"
    fi
  }
  export -f one_census; export MODE ART WORK REPO NOPROOF
  xargs -P "$JOBS" -I{} bash -c 'one_census "$1"' _ {} < "$WORK/census_list.txt"
  want_n=$(wc -l < "$WORK/census_list.txt"); got=0
  while read -r f; do grep -q '"status": "verified"' "$WORK/census/$(basename "$f" .full.opb).result.json" 2>/dev/null && got=$((got + 1)); done < "$WORK/census_list.txt"
  [ "$got" = "$want_n" ] && ok "CakePB verified $got of $want_n census formulas" || bad "CakePB verified only $got of $want_n census formulas (see $WORK/census/*.result.json)"
fi

# ---------------------------------------------------------------------------------------------- the search
# hypothesis hpb, the part searchFormulas of its list: every formula that the emitter writes for the 7 classes
if want search; then
  say "Search (hypothesis hpb, second part): 75,331 formulas"
  lean_step "" "$WORK/emit_build.log" in_lean lake build emitconfsearch && [ -x "$EMIT" ] && ok "the emitter is built" || bad "the emitter (see $WORK/emit_build.log)"
  SW=$WORK/search; mkdir -p "$SW/out"
  # the task list comes from the emitter, not from the archive: 7 classes, their representatives, 138 matrices
  class_info() { "$EMIT" info "$1" > "$SW/out/info_$1.json"; }
  for C in 1 2 3 4 5 6 7; do lean_step "$SW/out/.done_info_$C" "$SW/out/info_$C.err" class_info $C || bad "emitter info $C (see $SW/out/info_$C.err)"; done
  ( cd "$SW" && python3 "$S5/make_tasks.py" > tasks.txt ) || bad "the task list"
  nt=$(wc -l < "$SW/tasks.txt"); note "$nt tasks"
  cp "$SW/tasks.txt" "$SW/tasks_run.txt"; [ "$SAMPLE" != 0 ] && head -n "$SAMPLE" "$SW/tasks.txt" > "$SW/tasks_run.txt"
  if [ "$MODE" = download ]; then
    SEL=()
    if [ "$SAMPLE" != 0 ]; then
      while read -r C V A B; do
        SEL+=(--regex "^search/receipts/c$C/c${C}_v${V}_m$A-$B\\.receipts\\.jsonl\$")
        for M in $(seq "$A" "$((B - 1))"); do SEL+=(--regex "^search/proofs/c$C/c${C}_m${M}_v${V}_s[0-9]+\\.elab\\.pbp\\.zst\$"); done
      done < "$SW/tasks_run.txt"
    fi
    fetch_ok srg88o5_search "$WORK" "${SEL[@]}"
    export SEARCH_RUN=$ART/srg88o5_search/search SEARCH_OUT=$SW/out SEARCH_EMIT=$EMIT
    xargs -P "$JOBS" -L 1 "$S5/replay_task.sh" < "$SW/tasks_run.txt" > "$SW/run.log" 2>&1
  else
    export SEARCH_ROOT=$SW SEARCH_EMIT=$EMIT KEEP_PROOFS=$KEEP
    xargs -P "$JOBS" -L 1 "$S5/solve_task.sh" < "$SW/tasks_run.txt" > "$SW/run.log" 2>&1
  fi
  # every task of the list must have finished with all its formulas verified
  python3 - "$SW" <<'PY' > "$SW/summary.txt"
import sys, json, os
sw = sys.argv[1]; done = inst = triv = searches = 0; missing = []
tasks = [l.split() for l in open(sw + "/tasks_run.txt")]
for C, V, A, B in tasks:
    tag = f"c{C}_v{V}_m{A}-{B}"; p = f"{sw}/out/c{C}/{tag}.done"
    if os.path.exists(p):
        d = json.load(open(p)); ok = d["verified"] == d["instances"] and d["searches"] == int(B) - int(A)
        if ok: done += 1; inst += d["instances"]; triv += d["trivial"]; searches += d["searches"]; continue
    missing.append(tag)
print(len(tasks), done, searches, inst, triv, " ".join(missing[:8]))
PY
  read -r tn dn sn inn trn miss < "$SW/summary.txt"
  [ "$tn" = "$dn" ] && ok "$dn of $tn tasks: $sn searches, $inn formulas verified by CakePB, $trn refuted by their bounds in Lean" \
    || bad "only $dn of $tn tasks finished with every formula verified (first missing: $miss; see $SW/run.log)"
  if [ "$SAMPLE" = 0 ]; then
    [ "$sn" = 3312 ] && ok "all 3,312 searches (138 matrices, 24 representatives)" || bad "$sn searches, not 3,312"
    [ "$inn" = 75331 ] && ok "all 75,331 formulas" || bad "$inn formulas, not 75,331"
  fi
fi

finish "srg(88,27,6,9), option $MODE$([ "$SAMPLE" != 0 ] && echo ", trial run on a sample")$([ "$ONLY" != all ] && echo ", part $ONLY")"
