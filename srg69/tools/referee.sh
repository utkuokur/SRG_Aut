#!/bin/bash
# The referee's two options for srg(69,20,7,5) (Kovaľ's theorem: no such graph exists).  See ../../REFEREE.md, section
# "srg(69,20,7,5)".
#
#   tools/referee.sh download   [options]    option A: take the archived Lean files and proofs and check every one of them
#   tools/referee.sh regenerate [options]    option B: compute every certificate and every proof again; nothing is
#                                            downloaded but Borcherds' table of the 665 lattices (Kovaľ's Zenodo record)
#
# Both compile the Lean proof, let Lean print every formula of the two hypotheses of the main theorem and accept a
# formula only on the verdict of a verified checker (CakePB for the 186 formulas of hpb, cake_lpr for the 6 of hcnf).
#
# Options:
#   --only PART    one part only: data | lean | octads | pools.  data: the generated Lean files (option A: from the
#                  archive; option B: computed from Borcherds' table); lean: the Lean proof (after data); octads: the
#                  186 formulas of hpb; pools: the 6 formulas of hcnf (these two compile their printer if needed)
#   --jobs N       proofs (or certificate searches) at a time (default 2; lowered when they do not fit in memory)
#   --sample K     trial run: the catalogue rows 1 to K (data and lean; the main theorem needs all 665 rows and is
#                  then not compiled), the first K formulas of each kind of hpb (compS, compO_r, case_i), the first K
#                  formulas of hcnf
#   --archive DIR  option A: the archive unpacked in DIR/srg69 instead of artifact/srg69 (files that are missing
#                  are fetched there; 1.4 GB)
#   --work DIR     results and work files (default runs/referee_download or runs/referee_regenerate)
#   --keep         option B: keep the generated Lean files and the new proofs, and stage the archive of option A from
#                  them in WORK/archive when every check passed (tools/stage_archive.py; nothing is uploaded)
# A run can be stopped and started again: finished pieces are skipped.
set -u
HERE=$(cd "$(dirname "$0")" && pwd); PROJ=$(cd "$HERE/.." && pwd)

. "$HERE/../../Common/tools/referee_lib.sh"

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
case "$ONLY" in all|data|lean|octads|pools) ;; *) die "unknown part $ONLY" ;; esac
case "$JOBS$SAMPLE" in *[!0-9]*) die "--jobs and --sample take numbers" ;; esac
WORK=${WORK:-$PROJ/runs/referee_$MODE}; mkdir -p "$WORK/tmp" "$WORK/formulas"
LEAN=$PROJ/lean; F=$WORK/formulas; CT=$REPO/Common/tools; KEPT=$WORK/keep; NAME=srg69
export TMPDIR=$WORK/tmp FAILED_DIR=$WORK/failed      # FAILED_DIR: evidence about checks that fail (failed_check.py)
# The archive (the Zenodo record srg69, layout in Common/tools/README.md), unpacked into ART/srg69, with the labels
# lean (the generated Lean files, zstd), octads (the 186 RoundingSat proofs of hpb and their receipts) and pools (the
# 6 LRAT proofs of hcnf and their receipts)
ART=${ARCHIVE:-$PROJ/artifact}; A=$ART/$NAME

# ARCHIVE_SOURCE=DIR (environment): a folder with the files of the record, as option B stages them with --keep, stands
# in for Zenodo; so the authors' option B can be checked by option A before the archive is uploaded
zenodo_files=$(declare -f zenodo_record)
eval "from_zenodo${zenodo_files#zenodo_record}"
zenodo_record() {  # zenodo_record ID DIR [NAME...]
  [ -n "${ARCHIVE_SOURCE:-}" ] || { from_zenodo "$@"; return; }
  local dir=$2 f; shift 2; mkdir -p "$dir"
  [ $# -gt 0 ] || set -- $(cd "$ARCHIVE_SOURCE" && ls)
  for f in "$@"; do [ -s "$ARCHIVE_SOURCE/$f" ] && ln -sf "$ARCHIVE_SOURCE/$f" "$dir/$f" || return 1; done
}
fetch_part() {   # fetch_part LABEL [SELECTION...]
  fetch_ok "$NAME" "$WORK/fetch_$NAME" --label "$@"
}

# the formulas, in the order in which Lean's printers write them (OctadsOPB.lean, PoolsDimacs.lean)
OCTADS=(compS); for r in 0 1 2 3 4; do OCTADS+=("compO_$r"); done; for i in $(seq 0 179); do OCTADS+=("case_$i"); done
POOLS=(p004 p010 p063 p072 p187 p434)
cadical_options() { case "$1" in p434) echo --inprobing=false ;; esac; }   # p434: CaDiCaL does not finish with inprobing
ROWS=$(seq 0 664)
if [ "$SAMPLE" != 0 ]; then                    # a trial run: rows 1..K, the first K of each kind of formula
  ROWS=$(seq 1 "$SAMPLE")
  sel=(compS); for r in $(seq 0 $((SAMPLE < 5 ? SAMPLE - 1 : 4))); do sel+=("compO_$r"); done
  for i in $(seq 0 $((SAMPLE < 180 ? SAMPLE - 1 : 179))); do sel+=("case_$i"); done; OCTADS=("${sel[@]}")
  POOLS=("${POOLS[@]:0:$SAMPLE}")
fi
# the generated Lean files of the rows ROWS, relative to LEAN (with every row: all generated files)
generated() {
  local k
  if [ "$SAMPLE" = 0 ]; then (cd "$LEAN" && find KovalSRG69/Catalogue/Rows KovalSRG69/Catalogue/Facts -name '*.lean' 2> /dev/null | LC_ALL=C sort)
  else for k in $ROWS; do (cd "$LEAN" && ls KovalSRG69/Catalogue/Rows/{Row,Hosts}$(printf %03d "$k").lean 2> /dev/null); done; fi
}
# all_verified "what" FILE NAME...: every one of the formulas NAME has a line {"name": NAME, ...} with the verdict in FILE
all_verified() {
  local what=$1 f=$2 r; shift 2
  r=$(python3 - "$f" "$@" 2>&1 <<'PY'
import json, sys
ok = set()
try:
    for l in open(sys.argv[1]):
        try: d = json.loads(l)
        except ValueError: continue                          # a line which was cut off when the run was stopped
        if d.get("status") == "verified" or d.get("cakepb") == "CAKEPB_VERIFIED" and d.get("status") == "UNSATISFIABLE":
            ok.add(d.get("name"))
except OSError: pass
missing = [x for x in sys.argv[2:] if x not in ok]
print(f"{len(set(sys.argv[2:]))} formulas, {len(missing)} not verified" + (", first " + " ".join(missing[:5]) if missing else ""))
PY
)
  [ "$r" = "$# formulas, 0 not verified" ] && ok "$what: every one of the $# formulas which Lean printed is verified" || bad "$what: $r"
}
summary_ok() {  # summary_ok "what" JSON-LINE: the last line of pb_replay_receipts.py
  local v c; v=$(printf '%s' "$2" | sed -n 's/.*"verified": \([0-9]*\).*/\1/p'); c=$(printf '%s' "$2" | sed -n 's/.*"checked": \([0-9]*\).*/\1/p')
  [ -n "$v" ] && [ "$v" = "$c" ] && [ "$v" != 0 ] && ok "$1: CakePB verified $v of $c" || bad "$1: ${2:-no result}"
}
part_jobs() {   # part_jobs MIB: JOBS, lowered so that this many jobs of MIB each fit in the memory of the run
  local mem n; mem=$(memory_mib); n=$JOBS
  [ -z "$mem" ] || [ "$n" -le $(( (mem - 2048) / $1 )) ] || n=$(( (mem - 2048) / $1 ))
  echo $((n > 0 ? n : 1))
}
lake_build() { "$CT/lake_build.sh" "$PROJ" "$@"; }       # lake_build TARGET...
printer() { local exe=$1; shift; lake_build "$exe" >&2 && "$LEAN/.lake/build/bin/$exe" "$@"; }   # Lean's compiled printers

say "srg(69,20,7,5): option $MODE$([ "$SAMPLE" != 0 ] && echo " (trial run, sample $SAMPLE)")"
note "work folder $WORK"
need_python; need zstd "to unpack and pack files"
# Lake compiles LEAN_NUM_THREADS files at a time; most generated files need 5 to 11 GB, the largest more
if [ -z "${LEAN_NUM_THREADS:-}" ]; then
  n=$(nproc); mem=$(memory_mib); [ -z "$mem" ] || [ "$n" -le $((mem / 16000)) ] || n=$((mem / 16000))
  export LEAN_NUM_THREADS=$((n > 0 ? n : 1))
fi
lean_ready
note "Lean: $LEAN_NUM_THREADS files at a time (LEAN_NUM_THREADS)"
if [ "$MODE" = regenerate ]; then programs RS VP CAKEPB CAKELPR CADICAL; else programs VP CAKEPB CAKELPR; fi
# cake_lpr gets a heap of 12 GB: the proofs of the pools need more than its default of 4 GB
export CAKELPR_PROGRAM=$CAKELPR CAKELPR=$HERE/cake_lpr_heap.sh
NOPROOF=$([ "$KEEP" = 1 ] || echo --no-proof)      # option B: pb_solve.py does not write the proofs which are not kept

part_done() { [ "${#FAILS[@]}" = "$F0" ] && touch "$WORK/.part_$1_$SAMPLE"; }   # the part added no failure
# ---------------------------------------------------------------------------------------------- data
F0=${#FAILS[@]}
if want data; then
  if [ "$MODE" = download ]; then
    say "The generated Lean files (catalogue rows, hosts, pools, lower bounds, facts), from the archive"
    SEL=(); if [ "$SAMPLE" != 0 ]; then
      SEL=(--regex '^lean/receipts/'); for k in $ROWS; do SEL+=(--regex "^lean/KovalSRG69/Catalogue/Rows/(Row|Hosts)$(printf %03d "$k")\\.lean\\.zst\$"); done
    fi
    if fetch_part lean "${SEL[@]}"; then
      # each file is unpacked to its place in the Lean project, and compared with the list of the authors' run
      sums=$WORK/tmp/generated.sha256; : > "$sums"; n=0
      while read -r p; do
        q=${p#lean/}; q=${q%.zst}; mkdir -p "$LEAN/$(dirname "$q")"
        zstd -q -d -f "$A/$p" -o "$LEAN/$q" && grep -F "  $q" "$A/lean/receipts/generated.sha256" | grep -x "[0-9a-f]*  $q" >> "$sums" && n=$((n + 1))
      done < <(python3 "$CT/archive_parts.py" "$A/${NAME}_manifest.jsonl" "$A" sums --label lean "${SEL[@]}" | awk '{print $2}' | grep '\.lean\.zst$')
      [ "$n" -gt 0 ] && (cd "$LEAN" && sha256sum -c --quiet "$sums") && ok "$n generated Lean files in place, each as in the archive's list" \
        || bad "the generated Lean files: $n unpacked, or one differs from lean/receipts/generated.sha256"
      [ "$SAMPLE" != 0 ] || [ "$n" = "$(grep -c . "$A/lean/receipts/generated.sha256")" ] || bad "the archive lists $(grep -c . "$A/lean/receipts/generated.sha256") generated files, $n were unpacked"
    fi
  else
    say "The generated Lean files, computed from Borcherds' table (Kovaľ's Zenodo record 23017034)"
    # DATA: the certificate data of this run (WORK/data); a search needs up to 8 GB
    lean_step "$WORK/.done_data_$SAMPLE" "$WORK/data.log" env JOBS="$(part_jobs 8192)" "$HERE/regen_data.sh" "$WORK" $([ "$SAMPLE" != 0 ] && echo $ROWS) \
      && ok "certificate data and generated Lean files of $(echo $ROWS | wc -w) rows (see $WORK/data.log)" \
      || bad "the certificate data or the generated Lean files (see $WORK/data.log)"
    # the regenerated files compared with the authors' (tools/generated_sha256.txt): not a check, a note
    if [ -s "$HERE/generated_sha256.txt" ]; then
      same=0; all=0
      while read -r h p; do all=$((all + 1)); grep -qx "$h  $p" "$HERE/generated_sha256.txt" && same=$((same + 1)); done < <(cd "$LEAN" && generated | xargs -r sha256sum)
      note "$same of $all generated Lean files are byte for byte those of the authors' run (tools/generated_sha256.txt)"
    fi
  fi
  part_done data
fi

# ---------------------------------------------------------------------------------------------- Lean
F0=${#FAILS[@]}
if want lean; then
  say "Lean"
  if [ -z "$(generated | head -n 1)" ]; then
    bad "the generated Lean files are missing: the part data comes first"
  elif [ "$SAMPLE" != 0 ]; then
    MODS=$(generated | sed 's/\.lean$//; s|/|.|g')
    lean_step "" "$WORK/lean_build.log" lake_build $MODS octadsopb poolscnf \
      && ok "the generated files of the rows $(echo $ROWS | awk '{print $1 (NF > 1 ? " to " $NF : "")}'), their library and the two printers" || bad "lake build (see $WORK/lean_build.log)"
    note "trial run: the main theorem imports every row and is not compiled"
  else
    lean_step "" "$WORK/lean_build.log" lake_build && ok "the library, with every generated file" || bad "lake build (see $WORK/lean_build.log)"
    lean_step "" "$WORK/lean_build.log" lake_build octadsopb poolscnf && ok "the two printers" || bad "lake build of the printers (see $WORK/lean_build.log)"
    axioms_ok "$LEAN" KovalSRG69.Main KovalSRG69.not_isSRGWith_69_20_7_5
  fi
  part_done lean
fi

# ---------------------------------------------------------------------------------------------- hpb: octads
F0=${#FAILS[@]}
if want octads; then
  say "The octads (hypothesis hpb: $([ "$SAMPLE" = 0 ] && echo 186 || echo "${#OCTADS[@]} of 186") pseudo-Boolean formulas, pbFormulas; CakePB)"
  mkdir -p "$F/octads" "$WORK/octads"
  lean_step "$F/octads/.done_${#OCTADS[@]}" "$WORK/emit_octads.log" printer octadsopb "$F/octads" "${OCTADS[@]}" \
    || bad "Lean could not print the formulas (see $WORK/emit_octads.log)"
  nf=0; for x in "${OCTADS[@]}"; do [ -s "$F/octads/$x.opb" ] && nf=$((nf + 1)); done
  [ "$nf" = "${#OCTADS[@]}" ] && ok "Lean printed $nf formulas" || bad "Lean printed $nf formulas, not ${#OCTADS[@]}"
  pinned "$F" $(printf 'octads/%s.opb ' "${OCTADS[@]}") && ok "they are the formulas of the authors' run (tools/formula_sha256.txt)" \
    || bad "a formula which Lean prints has another SHA-256 than in tools/formula_sha256.txt"
  J=$(part_jobs 6144)
  if [ "$MODE" = download ]; then
    SEL=(--regex '^octads/receipts/'); [ "$SAMPLE" = 0 ] || for x in "${OCTADS[@]}"; do SEL+=(--regex "^octads/proofs/$x\\.pbp\\.zst\$"); done
    fetch_part octads "${SEL[@]}"
    r=$(python3 "$CT/pb_replay_receipts.py" "$A/octads/proofs" "$A/octads/receipts/octads.receipts.jsonl" "$F/octads" "$WORK/octads" \
          --jobs "$J" --only "$(IFS=';'; echo "${OCTADS[*]}")" | tail -1)
    summary_ok "the archived proofs" "$r"
    all_verified "hpb" "$WORK/octads/results.jsonl" "${OCTADS[@]}"
  else
    printf '%s\n' "${OCTADS[@]}" | xargs -P "$J" -I{} sh -c 'grep -qs CAKEPB_VERIFIED "$2/{}.receipt.json" || python3 "$0/pb_solve.py" "$1/{}.opb" "$2" "{}" $3 > /dev/null 2>&1' \
      "$CT" "$F/octads" "$WORK/octads" "$NOPROOF"
    for x in "${OCTADS[@]}"; do [ -s "$WORK/octads/$x.receipt.json" ] && python3 -c 'import json, sys; print(json.dumps(json.load(open(sys.argv[1]))))' "$WORK/octads/$x.receipt.json"; done > "$WORK/octads/receipts.jsonl"
    all_verified "hpb: new proofs" "$WORK/octads/receipts.jsonl" "${OCTADS[@]}"
    # determinism, a note: the elaborated proofs (the input of CakePB) compared with the authors' (tools/octads_certified.log)
    same=$(python3 - "$WORK/octads/receipts.jsonl" "$HERE/octads_certified.log" <<'PY'
import json, sys
mine = {}
for l in open(sys.argv[2]):
    w = l.split()
    if "cake_pb=VERIFIED" in l: mine[w[0]] = dict(x.split("=", 1) for x in w[1:] if "=" in x).get("proof")
n = s = 0
for l in open(sys.argv[1]):
    d = json.loads(l); n += 1; s += d.get("proof_sha256") == mine.get(d["name"])
print(f"{s} of {n}")
PY
)
    note "elaborated proofs equal to those of the authors' run (tools/octads_certified.log): $same"
  fi
  part_done octads
fi

# ---------------------------------------------------------------------------------------------- hcnf: pools
F0=${#FAILS[@]}
if want pools; then
  say "The pools (hypothesis hcnf: $([ "$SAMPLE" = 0 ] && echo 6 || echo "${#POOLS[@]} of 6") formulas in conjunctive normal form, cnfFormulas; cake_lpr)"
  mkdir -p "$F/pools" "$WORK/pools"
  [ "$MODE" = download ] && { SEL=(--regex '^pools/receipts/'); for p in "${POOLS[@]}"; do SEL+=(--regex "^pools/proofs/$p\\.lrat\\.zst\$"); done; fetch_part pools "${SEL[@]}"; }
  for p in "${POOLS[@]}"; do
    if [ -e "$WORK/pools/$p.verified" ]; then ok "$p: cake_lpr verified (in an earlier start of this run)"; continue; fi
    lean_step "" "$WORK/emit_pools.log" printer poolscnf "$F/pools" "$p" || { bad "Lean could not print the formula $p (see $WORK/emit_pools.log)"; continue; }
    pinned "$F" "pools/$p.cnf" && ok "$p: the formula Lean prints is the one of the authors' run" || bad "$p: the formula Lean prints has another SHA-256 (tools/formula_sha256.txt)"
    L=$WORK/tmp/$p.lrat
    if [ "$MODE" = download ]; then PROVE=(zstd -q -d -f "$A/pools/proofs/$p.lrat.zst" -o "$L")
    else PROVE=("$CADICAL" -q --lrat --no-binary $(cadical_options "$p") "$F/pools/$p.cnf" "$L"); fi
    if lpr_ok "$p" "$F/pools/$p.cnf" "$L" "$p" "${PROVE[@]}"; then
      if [ "$MODE" = regenerate ]; then
        python3 - "$p" "$F/pools/$p.cnf" "$L" "$(cadical_options "$p")" > "$WORK/pools/$p.receipt.json" <<'PY'
import hashlib, json, os, sys
def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 24), b""): h.update(b)
    return h.hexdigest()
n, cnf, lrat, opts = sys.argv[1:5]
print(json.dumps({"name": n, "cnf_sha256": sha(cnf), "solver": "cadical --lrat --no-binary" + (" " + opts if opts else ""),
                  "lrat_sha256": sha(lrat), "lrat_bytes": os.path.getsize(lrat), "archive_file": n + ".lrat.zst",
                  "checker": "cake_lpr", "verdict": "s VERIFIED UNSAT"}))
PY
        keep_proof "$L" "$KEPT/pools/proofs/$p.lrat.zst"
      fi
      touch "$WORK/pools/$p.verified"; rm -f "$F/pools/$p.cnf"         # a formula takes up to 1 GB; Lean prints it again
    fi
    rm -f "$L"
  done
  if [ "$MODE" = regenerate ]; then
    same=0; for p in "${POOLS[@]}"; do
      h=$(sed -n 's/.*"lrat_sha256": "\([0-9a-f]*\)".*/\1/p' "$WORK/pools/$p.receipt.json" 2> /dev/null)
      [ -n "$h" ] && grep -q "^$p .*cake_lpr=VERIFIED.*proof=$h" "$HERE/pools_certified.log" && same=$((same + 1))
    done
    note "LRAT proofs equal to those of the authors' run (tools/pools_certified.log): $same of ${#POOLS[@]}"
  fi
  part_done pools
fi

# ---------------------------------------------------------------------------------------------- the archive of option A
# when the four parts have passed (in this start of the run or in earlier ones, e.g. one part at a time)
if [ "$MODE" = regenerate ] && [ "$KEEP" = 1 ]; then
  say "The archive of option A, from this run (staged, not uploaded)"
  if [ ${#FAILS[@]} -eq 0 ] && (for p in data lean octads pools; do [ -e "$WORK/.part_${p}_$SAMPLE" ] || exit 1; done); then
    mkdir -p "$KEPT/lean/receipts" "$KEPT/octads/proofs" "$KEPT/octads/receipts" "$KEPT/pools/receipts"
    (cd "$LEAN" && generated | xargs -r sha256sum) > "$KEPT/lean/receipts/generated.sha256"
    generated | while read -r q; do mkdir -p "$KEPT/lean/$(dirname "$q")"; zstd -q -f -19 "$LEAN/$q" -o "$KEPT/lean/$q.zst"; done
    for x in "${OCTADS[@]}"; do ln -f "$WORK/octads/$x.pbp.zst" "$KEPT/octads/proofs/$x.pbp.zst" 2> /dev/null || cp "$WORK/octads/$x.pbp.zst" "$KEPT/octads/proofs/"; done
    cp "$WORK/octads/receipts.jsonl" "$KEPT/octads/receipts/octads.receipts.jsonl"
    for p in "${POOLS[@]}"; do cat "$WORK/pools/$p.receipt.json"; done > "$KEPT/pools/receipts/pools.receipts.jsonl"
    rm -rf "$WORK/archive"
    python3 "$HERE/stage_archive.py" "$WORK/archive" "$NAME" lean="$KEPT/lean" octads="$KEPT/octads" pools="$KEPT/pools" \
        $([ "$SAMPLE" != 0 ] && echo --sample "$SAMPLE") > "$WORK/stage.log" 2>&1 \
      && ok "the archive: $(tail -n 1 "$WORK/stage.log")" || bad "the archive could not be staged (see $WORK/stage.log)"
  else
    note "not staged: a check failed, or a part has not passed yet"
  fi
fi

finish "srg(69,20,7,5), option $MODE$([ "$SAMPLE" != 0 ] && echo ", trial run on a sample")$([ "$ONLY" != all ] && echo ", part $ONLY")"
