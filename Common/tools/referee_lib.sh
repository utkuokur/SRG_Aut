# Common functions of the referee scripts (<project>/tools/referee.sh).  Sourced, not run.

REPO=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
# elan installs Lean in ~/.elan/bin; a non-interactive shell may not have this folder in its PATH
command -v lake > /dev/null 2>&1 || export PATH="$HOME/.elan/bin:$PATH"
EXT=${EXT:-$REPO/Common/ext}
FAILS=()

say()  { printf '\n== %s\n' "$*"; }
note() { printf '   %s\n' "$*"; }
ok()   { printf '   OK    %s\n' "$*"; }
bad()  { printf '   FAIL  %s\n' "$*"; FAILS+=("$*"); }
die()  { printf 'referee: %s\n' "$*" >&2; exit 2; }
need() { command -v "$1" > /dev/null 2>&1 || die "the program '$1' is needed ($2)"; }
need_python() {
  need python3 "Python 3.9 or newer"
  python3 -c 'import sys; sys.exit(sys.version_info < (3, 9))' || die "Python 3.9 or newer is needed, and python3 is $(python3 -V 2>&1)"
}

# usage: the comment at the top of the referee script, without the signs #
usage() { awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; }

# lpr_ok NAME CNF LRAT WHAT COMMAND...: a proof that the formula CNF is unsatisfiable.  COMMAND writes the proof to the
# file LRAT (it unpacks the archived proof or runs the solver), and cake_lpr verifies it (with its default memory, a
# heap of at most 4 GB).  If one of the two steps fails, both are made again, at most three times in all and a minute
# apart; the evidence of a failed try is kept (failed_check.py).  Returns 1 if the proof was not verified.
lpr_ok() {
  local name=$1 cnf=$2 lrat=$3 what=$4 t rc step out failed=0 fc=$REPO/Common/tools/failed_check.py; shift 4
  for t in 1 2 3; do
    rm -f "$lrat"; step="writing the proof"; out=$WORK/prove_$name.log
    "$@" > "$out" 2>&1; rc=$?
    case $rc in 0|20)                                          # 20: the solver's answer "unsatisfiable"
      step=cake_lpr; out=$WORK/check_$name.log
      "$CAKELPR" "$cnf" "$lrat" > "$out" 2>&1; rc=$?
      if grep -qx "s VERIFIED UNSAT" "$out"; then
        [ "$failed" = 0 ] && [ ! -d "${FAILED_DIR:-/nonexistent}/$name" ] || python3 "$fc" done "$name" passed "$cnf" "$lrat" > /dev/null
        ok "$what: cake_lpr verified"; return 0
      fi ;;
    esac
    failed=1; python3 "$fc" save "$name" "$step" "$rc" "$out" "$cnf" "$lrat"
    [ "$t" = 3 ] || sleep "${CHECK_WAIT:-60}"
  done
  python3 "$fc" done "$name" failed > /dev/null
  bad "$what was not verified (see $out)"; return 1
}

# keep_proof FILE DEST: in option B with --keep, the new proof FILE is kept as DEST, compressed with zstd
keep_proof() {
  [ "$MODE" = regenerate ] && [ "$KEEP" = 1 ] || return 0
  mkdir -p "$(dirname "$2")" && zstd -q -f -10 "$1" -o "$2" || bad "the proof $2 could not be kept"
}

# finish NAME: the last lines of a run, and its exit code
finish() {
  local f n; n=$(ls -d "${FAILED_DIR:-/nonexistent}"/*/ 2> /dev/null | wc -l)
  if [ "$n" != 0 ]; then
    printf '\n== Checks that did not pass at the first try: %s (the evidence is in %s)\n' "$n" "$FAILED_DIR"
    for f in "$FAILED_DIR"/*/summary.txt; do [ -e "$f" ] && sed 's/^/   /' "$f"; done | head -40 | cut -c1-600
  fi
  if [ ${#FAILS[@]} -eq 0 ]; then printf '\nALL CHECKS PASSED: %s\n' "$1"; exit 0; fi
  printf '\n%d CHECK(S) FAILED: %s\n' "${#FAILS[@]}" "$1"; printf '   %s\n' "${FAILS[@]}"; exit 1
}

# memory_mib: the memory (MiB) this run may use: REFEREE_MEM_MIB when it is set, else the smallest limit of the
# control groups of this process (on a cluster: the job's --mem) and of the machine's memory
memory_mib() {
  if [ -n "${REFEREE_MEM_MIB:-}" ]; then echo "$REFEREE_MEM_MIB"; return; fi
  python3 - <<'PY'
import os
best = []
def take(v):
    try: v = int(v)
    except ValueError: return                          # "max": no limit
    if 0 < v < 1 << 60: best.append(v)
for l in open("/proc/meminfo"):
    if l.startswith("MemTotal:"): take(int(l.split()[1]) * 1024)
try: lines = open("/proc/self/cgroup").read().splitlines()
except OSError: lines = []
for l in lines:
    _, ctrl, path = l.split(":", 2)
    if ctrl == "": base, f = "/sys/fs/cgroup", "memory.max"                                   # cgroup v2
    elif "memory" in ctrl.split(","): base, f = "/sys/fs/cgroup/memory", "memory.limit_in_bytes"  # cgroup v1
    else: continue
    while True:
        try: take(open(base + path.rstrip("/") + "/" + f).read().strip())
        except OSError: pass
        if path in ("/", ""): break
        path = os.path.dirname(path)
print(min(best) >> 20)
PY
}

# fit_jobs MIB_PER_JOB RESERVE_MIB: lowers JOBS (the --jobs of the referee script) so that JOBS jobs of MIB_PER_JOB
# each and RESERVE_MIB besides fit in memory_mib.  More jobs than fit can make the system kill the run when they
# all need their memory at once (the official run of 2026-12-03: 120 jobs of 12 GB on 1450 GB).
fit_jobs() {
  local mem max
  mem=$(memory_mib) && [ -n "$mem" ] || return 0
  max=$(( (mem - $2) / $1 )); [ "$max" -ge 1 ] || max=1
  if [ "$JOBS" -gt "$max" ]; then
    note "--jobs $JOBS lowered to $max: this run may use $((mem / 1024)) GB (REFEREE_MEM_MIB sets it), a job needs up to $(($1 / 1024)) GB$([ "$2" -gt 0 ] && echo ", and $(($2 / 1024)) GB are kept free")"
    JOBS=$max
  fi
}

# programs NAME...: finds the programs named (RS = RoundingSat, VP = VeriPB, CAKEPB, CAKELPR, CADICAL), sets the
# variables of these names to their paths and exports them.  There is one way to get the programs: the launchers
# which Common/tools/setup_programs.sh writes into Common/ext/bin (it builds one container image with all five from
# their published sources at fixed versions, 10 to 30 minutes, once); it is run when a launcher is missing.  A
# caller who sets the variable of a program in the environment uses that program instead.
programs() {
  local v missing
  _prog_name() {  # the launcher of a variable
    case "$1" in
      RS) echo roundingsat ;; VP) echo veripb ;; CAKEPB) echo cake_pb ;; CAKELPR) echo cake_lpr ;; CADICAL) echo cadical ;;
      *) die "unknown program $1" ;;
    esac
  }
  _pick_all() {
    missing=0
    for v in "$@"; do
      [ -n "${!v:-}" ] && continue
      local l; l=$(_prog_name "$v")
      if [ -x "$EXT/bin/$l" ]; then printf -v "$v" '%s' "$EXT/bin/$l"; else missing=1; fi
    done
  }
  _pick_all "$@"
  if [ $missing = 1 ]; then
    note "some programs are missing: running Common/tools/setup_programs.sh"
    "$REPO/Common/tools/setup_programs.sh" || die "the programs could not be installed"
    _pick_all "$@"; [ $missing = 0 ] || die "programs are still missing after setup_programs.sh"
  fi
  for v in "$@"; do export "$v"; note "$(printf '%-8s' "$v") ${!v}"; done
}

# lean_step MARK LOG COMMAND...: a step of Lean (a build, or printing formulas), with its output in LOG.  A step that
# fails is made again, at most three times in all and a minute apart.  When a step with a MARK has succeeded, this file
# is written, and the step is skipped in a run that is started again: a formula file which is there does not show that
# Lean had finished it when the run was stopped.  Builds have the MARK "": Lake knows which of them are done.
lean_step() {
  local mark=$1 log=$2 t; shift 2
  [ -n "$mark" ] && [ -e "$mark" ] && return 0
  for t in 1 2 3; do
    printf '== %s, try %s of 3: %s\n' "$(date -Is)" "$t" "$*" >> "$log"
    "$@" >> "$log" 2>&1 && { [ -z "$mark" ] || touch "$mark"; return 0; }
    [ "$t" = 3 ] || sleep "${CHECK_WAIT:-60}"
  done
  return 1
}

# in_lean COMMAND...: the command, in the Lean folder of the project (LEAN, set by the referee script)
in_lean() { ( cd "$LEAN" && "$@" ); }

# lean_run FILE ARG...: Lean runs the program FILE of the Lean folder, which prints formulas.  Before that, Lake compiles
# what FILE imports: nothing after the part lean, but a part which is checked alone (--only PART) may find it missing.
lean_run() { in_lean lake build $(sed -n 's/^import //p' "$LEAN/$1") >&2 && in_lean lake env lean --run "$@"; }

# lean_ready: the Lean toolchain is installed, and Mathlib's compiled files are there (else Lake would compile Mathlib
# itself, for hours).  Lake compiles one file per core at a time, which can need more memory than there is: when the
# caller has not set LEAN_NUM_THREADS, the number of files at a time, it is lowered so that each file can have 8 GB.
lean_ready() {
  local n mem mark=$LEAN/.lake/cache_get              # this file is there while Mathlib's compiled files are fetched
  need lake "install elan: https://lean-lang.org/install"
  if [ -z "${LEAN_NUM_THREADS:-}" ]; then
    n=$(nproc); mem=$(memory_mib); [ -z "$mem" ] || [ "$n" -le $((mem / 8000)) ] || n=$((mem / 8000))
    export LEAN_NUM_THREADS=$((n > 0 ? n : 1))
  fi
  [ -d "$LEAN/.lake/packages/mathlib/.lake/build/lib" ] && [ ! -e "$mark" ] && return 0
  note "fetching the compiled Mathlib (lake exe cache get)"
  mkdir -p "$LEAN/.lake" && touch "$mark" && lean_step "" "$WORK/mathlib.log" in_lean lake exe cache get && rm -f "$mark" \
    || die "the compiled Mathlib could not be fetched (see $WORK/mathlib.log)"
}

# axioms_ok DIR MODULE THEOREM: the theorem depends on the three standard axioms and on nothing else
axioms_ok() {
  local out got t
  for t in 1 2 3; do                                 # again if Lean gave no answer
    out=$(cd "$1" && printf 'import %s\n#print axioms %s\n' "$2" "$3" | lake env lean --stdin 2>&1) || true
    got=$(printf '%s' "$out" | tr '\n' ' ' | sed -n 's/.*depends on axioms: \[\([^]]*\)\].*/\1/p' | tr -d ' ' | tr ',' '\n' | LC_ALL=C sort | paste -sd,)
    [ -z "$got" ] && [ "$t" != 3 ] || break
    sleep "${CHECK_WAIT:-60}"
  done
  if [ "$got" = "Classical.choice,Quot.sound,propext" ]; then ok "$3 depends on propext, Classical.choice, Quot.sound only"
  else bad "axioms of $3: $(printf '%s' "$out" | tr '\n' ' ' | cut -c1-300)"; fi
}

# zenodo_record ID DIR [NAME...]: the files of a Zenodo record (or only the named ones) in DIR, compared with
# Zenodo's checksums.  A record that is not public yet needs the authors' token in ~/.zenodo_token.
zenodo_record() {
  local id=$1 dir=$2; shift 2
  [ $# -eq 0 ] && [ -e "$dir/verified.json" ] && return 0
  if [ $# -eq 0 ]; then python3 "$REPO/Common/tools/zenodo_fetch.py" "$id" "$dir"; else python3 "$REPO/Common/tools/zenodo_fetch.py" "$id" "$dir" --only "$@"; fi
}

# record_id NAME: the number of the Zenodo record whose files start with NAME (Common/tools/zenodo_records.tsv)
record_id() {
  awk -F '\t' -v n="$1" '!/^#/ && $3 == n {print $1; f = 1} END {exit !f}' "$REPO/Common/tools/zenodo_records.tsv" \
    || die "no record named $1 in Common/tools/zenodo_records.tsv"
}

# archive_fetch NAME DEST WORK [SELECTION...]: the files of the proof archive NAME (layout v2, see
# Common/tools/README.md) which SELECTION chooses (archive_parts.py: --label L, --first K, --regex RE) are in DEST:
# the manifest DEST/NAME_manifest.jsonl is fetched once, then only the tar parts that hold a missing file, which are
# unpacked into DEST.  At the end every chosen file is compared with the manifest (the list: WORK/NAME.sha256).
# If a step fails, it is made again, at most three times in all and a minute apart; a file which differs from the
# manifest (the list: WORK/NAME.damaged) is renamed to FILE.damaged and fetched again.  Prints the number of files
# compared; returns 1 if one is missing or differs.
archive_fetch() {
  local name=$1 dest=$2 work=$3 rec man p t tool=$REPO/Common/tools/archive_parts.py; shift 3
  rec=$(record_id "$name") || return 1
  man=$dest/${name}_manifest.jsonl; mkdir -p "$dest" "$work/download/$name"
  for t in 1 2 3; do
    [ "$t" = 1 ] || sleep "${CHECK_WAIT:-60}"
    if [ ! -s "$man" ]; then
      zenodo_record "$rec" "$work/download/$name" "${name}_manifest.jsonl" > /dev/null \
        && cp "$work/download/$name/${name}_manifest.jsonl" "$man.part" && mv "$man.part" "$man" || continue
    fi
    for p in $(python3 "$tool" "$man" "$dest" missing "$@"); do
      zenodo_record "$rec" "$work/download/$name" "$p" > /dev/null && tar -xf "$work/download/$name/$p" -C "$dest" || continue 2
      rm -f "$work/download/$name/$p"
    done
    python3 "$tool" "$man" "$dest" sums "$@" > "$work/$name.sha256" && [ -s "$work/$name.sha256" ] || continue
    if ( cd "$dest" && LC_ALL=C sha256sum -c --quiet "$work/$name.sha256" 2> /dev/null ) > "$work/$name.damaged"; then
      rm -f "$work/$name.damaged"; wc -l < "$work/$name.sha256"; return 0
    fi
    sed -n 's/: FAILED.*//p' "$work/$name.damaged" | while IFS= read -r p; do [ ! -e "$dest/$p" ] || mv -f "$dest/$p" "$dest/$p.damaged"; done
  done
  return 1
}

# fetch_ok NAME WORK [SELECTION...]: archive_fetch of the archive NAME into its own folder ART/NAME (ART set by the
# caller: one folder per Zenodo record, with the record's manifest in it), with the result in the report; returns 1
# if a file could not be fetched or differs from the manifest
fetch_ok() {
  local name=$1 work=$2 what n a prev=; shift 2
  what=$name; for a in "$@"; do [ "$prev" = --label ] && what="$name, $a"; prev=$a; done
  n=$(archive_fetch "$name" "$ART/$name" "$work" "$@") && ok "the archive $what: $n files there and intact" \
    || { bad "the archive $what: a file could not be fetched or differs from the manifest (see $work/$name.damaged)"; return 1; }
}

# want PART: the part is checked in this run (the option --only PART; ONLY=all checks every part)
want() { [ "${ONLY:-all}" = all ] || [ "$ONLY" = "$1" ]; }

# pinned DIR FILE...: the files in DIR which Lean printed have the SHA-256 that tools/formula_sha256.txt of the
# project (HERE) gives them, i.e. they are the formulas for which the archived proofs were made; every FILE must be
# listed there
pinned() {
  local dir=$1 sums; shift
  sums=$(awk -v names="$*" 'BEGIN { n = split(names, w, " "); for (i = 1; i <= n; i++) want[w[i]] = 1 }
                            ($2 in want) { print; c++ } END { exit c != n }' "$HERE/formula_sha256.txt") \
    && ( cd "$dir" && printf '%s\n' "$sums" | sha256sum -c --quiet - )
}
