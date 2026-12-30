#!/bin/bash
# regen_data.sh WORK [ROW...]   option B, part data (tools/referee.sh regenerate): the certificate data of the
# catalogue of Borcherds' 665 lattices are computed again from Borcherds' table, and from them the generated Lean files.
# With ROW...: only these rows (a trial run): their certificates, hosts and Lean files (no pools, no facts).
#   1. Borcherds' table from Kovaľ's Zenodo record 23017034 (the file of the archive with the pinned SHA-256);
#      the total mass of the 665 rows (mass_check.py) and the orders of Catalogue/Orders.lean (emit_orders.py)
#   2. the certificate of every row: its stabilizer chain (chains.py), for 56 rows the search of data_recipe.tsv
#   3. the hosts of every row (hosts/hosts.py); the pools that survive: their orbits (pools/orbits.py), Gram classes
#      (pools/classes.py, nauty) and dual test vectors (pools/duals.py), and from them Det8/PoolData.lean, which
#      must be the tracked file byte for byte (it defines the formulas of hcnf)
#   4. the generated Lean files: g8/generate_all.sh (all rows), or the row and hosts files of a trial run
# Environment: DATA, the folder of the certificate data (default WORK/data: a new run computes everything itself);
# JOBS, the searches at a time (default 2; one needs up to 8 GB); SAGEPY or SAGE_ENV, the Sage environment
# (sage_env.sh builds it when it is missing).  Resumable: what is there already is not computed again.
set -u
HERE=$(cd "$(dirname "$0")" && pwd); PROJ=$(cd "$HERE/.." && pwd)
WORK=$1; shift
export DATA=${DATA:-$WORK/data}
NP=${JOBS:-2}; G8=$HERE/g8; LEAN=$PROJ/lean; LOG=$WORK/data_log; CERTS=$DATA/certs
T=$DATA/untrusted_koval_archive; TABLE=$T/borcherds_norm4.txt
TABLE_SHA=bc370b23fbf95db5a55013b772c842e55a4aebcfd34054b45ae68e938e454fe3
KOVAL_RECORD=23017034; KOVAL_ZIP=srg-lattice-nonexistence-v1.1.0.zip; KOVAL_MEMBER=srg-lattice-nonexistence-v1.1.0/out/leech99/borcherds_norm4.txt
ALL=; [ $# -gt 0 ] || { ALL=1; set -- $(seq 0 664); }
ROWS="$*"
mkdir -p "$T" "$CERTS" "$DATA/hosts" "$LOG/certs" "$LOG/hosts"
step() { printf '\n== %s: %s\n' "$(date -Is)" "$*"; }
fail() { echo "regen_data: $*"; exit 1; }
row() { printf 'row%03d' "$1"; }
echo "regen_data: $# rows, $NP searches at a time, data in $DATA"

# ------------------------------------------------------------------ 1. the table
step "Borcherds' table"
if [ ! -s "$TABLE" ]; then
  python3 "$PROJ/../Common/tools/zenodo_fetch.py" "$KOVAL_RECORD" "$LOG/koval" --only "$KOVAL_ZIP" || fail "Kovaľ's record $KOVAL_RECORD could not be fetched"
  # the archive is data from outside: one member is read, nothing in it is run
  python3 -I -c 'import sys, zipfile
z = zipfile.ZipFile(sys.argv[1]); open(sys.argv[3], "wb").write(z.read(sys.argv[2]))' "$LOG/koval/$KOVAL_ZIP" "$KOVAL_MEMBER" "$TABLE.part" \
    && mv "$TABLE.part" "$TABLE" || fail "the table is not in $KOVAL_ZIP"
fi
echo "$TABLE_SHA  $TABLE" | sha256sum -c - || fail "the table has another SHA-256 than $TABLE_SHA"
python3 -I "$G8/mass_check.py" "$TABLE" | tail -n 2
python3 -I "$G8/emit_orders.py" "$TABLE" "$LOG/Orders.lean" > /dev/null && cmp "$LOG/Orders.lean" "$LEAN/KovalSRG69/Catalogue/Orders.lean" \
  && echo "the orders of the table give Catalogue/Orders.lean byte for byte" || fail "the orders of the table do not give the tracked Catalogue/Orders.lean"
PY=$(SAGE_ENV=${SAGE_ENV:-} "$HERE/sage_env.sh" | tail -n 1) && [ -x "$PY" ] || fail "no Sage environment (tools/sage_env.sh)"
mkdir -p "$LOG/bin" && ln -sf "$(dirname "$PY")/dreadnaut" "$LOG/bin/dreadnaut"
export PATH=$LOG/bin:$PATH                               # nauty's dreadnaut (of the Sage environment) for classes.py

# ------------------------------------------------------------------ 2. the certificates
# a certificate is good when its bound is the order of the automorphism group in Borcherds' table
missing() {
  python3 -I - "$CERTS" "$@" <<'PY'
import json, sys
def exact(k):
    try: d = json.load(open("%s/row%03d.json" % (sys.argv[1], int(k))))
    except (OSError, ValueError): return False
    return d.get("prod") == d.get("aut") and "levels" in d
print(" ".join(k for k in sys.argv[2:] if not exact(k)))
PY
}
command_of() {   # the command which computes the certificate of a row
  local c; c=$(awk -F '\t' -v k="$1" '!/^#/ && $1 == k {print $2}' "$HERE/data_recipe.tsv")
  [ -n "$c" ] || c="{PY} {G8}/chains.py {TABLE} {CERTS} $1"
  echo "$c" | sed "s|{PY}|$PY -I|g; s|{G8}|$G8|g; s|{TABLE}|$TABLE|g; s|{CERTS}|$CERTS|g"
}
# first the rows of the recipe, which take longest, those with the vectors of norm 4 before the others
HARD=$(awk -F '\t' '!/^#/ && NF == 2 {print ($2 ~ /--c4/ ? 0 : 1) "\t" $1}' "$HERE/data_recipe.tsv" | sort -s -n -k1,1 | cut -f 2)
ORDER=$({ for k in $HARD; do case " $ROWS " in *" $k "*) echo "$k" ;; esac; done; printf '%s\n' $ROWS | grep -vxF "$HARD"; })
for f in 1 5; do     # a second time with five times the time limits: they are for the authors' computer
  todo=$(missing $ORDER); [ -n "$todo" ] || break
  step "the certificates of $(echo $todo | wc -w) rows$([ "$f" = 1 ] || echo ", with $f times the time limits")"
  for k in $todo; do printf '%s\0' "{ $(command_of "$k"); } > $LOG/certs/$(row "$k")_$f.log 2>&1"; done \
    | TIME_FACTOR=$f xargs -0 -P "$NP" -n 1 sh -c
done
todo=$(missing $ORDER); [ -z "$todo" ] || fail "no exact certificate for the rows $todo (see $LOG/certs)"
echo "an exact certificate for each of the $(echo $ROWS | wc -w) rows"

# ------------------------------------------------------------------ 3. hosts and pools
step "the hosts (hosts/hosts.py)"
todo=$(for k in $ROWS; do [ "$k" = 0 ] || [ -s "$DATA/hosts/$(row "$k").json" ] || echo "$k"; done)     # row 0 has no roots
[ -z "$todo" ] || echo "$todo" | xargs -P "$NP" -I{} sh -c '"$0" -I "$1/hosts/hosts.py" "$2" "$3/hosts" {} > "$4/hosts/row{}.log" 2>&1' "$PY" "$G8" "$CERTS" "$DATA" "$LOG"
for k in $todo; do [ -s "$DATA/hosts/$(row "$k").json" ] || fail "row $k has no hosts file (see $LOG/hosts)"; done
if [ -n "$ALL" ]; then
  step "the surviving pools: orbits, Gram classes, dual test vectors"
  PR=$(ls "$DATA/hosts/pools" 2> /dev/null | sed -n 's/^row0*\([0-9][0-9]*\)_c.*\.txt$/\1/p' | sort -un | tr '\n' ' ')
  echo "rows with surviving pools: $PR"
  mkdir -p "$LOG/rows" "$DATA/pools/orbits" "$DATA/pools/duals"
  # orbits.py reads the order of the survivors from the row files
  for k in $PR; do "$PY" -I "$G8/emit_row.py" "$TABLE" "$CERTS" "$k" "$LOG/rows" > /dev/null || fail "emit_row.py, row $k"; done
  "$PY" -I "$G8/pools/orbits.py" "$DATA/hosts" "$LOG/rows" "$DATA/pools/orbits" $PR > "$LOG/orbits.log" 2>&1 || fail "orbits.py (see $LOG/orbits.log)"
  "$PY" -I "$G8/pools/classes.py" "$DATA/hosts" "$DATA/pools/orbits" "$DATA/pools/classes.json" > "$LOG/classes.log" 2>&1 || fail "classes.py (see $LOG/classes.log)"
  for k in $PR; do
    f=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["pools"][0])' "$DATA/pools/orbits/$(row "$k").json")
    c=$(echo "$f" | sed -n 's/^row[0-9]*_c\([0-9]*\)_z.*/\1/p')
    t=$(python3 -c 'import json, sys; print(",".join(map(str, json.load(open(sys.argv[1]))["comps"][int(sys.argv[2])]["rep"])))' "$DATA/hosts/$(row "$k").json" "$c")
    "$PY" -I "$G8/pools/duals.py" "$DATA/hosts/pools/$f" "$t" 2 "$DATA/pools/duals/${f%.txt}.json" >> "$LOG/duals.log" 2>&1 || fail "duals.py, $f (see $LOG/duals.log)"
  done
  python3 -I "$G8/pools/emit_pooldata.py" "$DATA/pools/classes.json" "$DATA/hosts" "$DATA/pools/duals" "$LOG/PoolData.lean" > /dev/null \
    && cmp "$LOG/PoolData.lean" "$LEAN/KovalSRG69/Det8/PoolData.lean" \
    && echo "the pool data computed anew give Det8/PoolData.lean byte for byte" \
    || fail "the pool data computed anew do not give the tracked Det8/PoolData.lean (the formulas of hcnf)"
fi

# ------------------------------------------------------------------ 4. the generated Lean files
step "the generated Lean files"
if [ -n "$ALL" ]; then
  NP=$NP SAGE_PYTHON=$PY "$G8/generate_all.sh" || fail "generate_all.sh"
else
  R=$LEAN/KovalSRG69/Catalogue/Rows; mkdir -p "$R"
  for k in $ROWS; do
    "$PY" -I "$G8/emit_row.py" "$TABLE" "$CERTS" "$k" "$R" > "$LOG/emit_$(row "$k").log" 2>&1 || fail "emit_row.py, row $k"
    [ "$k" -lt 2 ] || python3 -I "$G8/hosts/emit_hosts.py" "$DATA/hosts" "$R" "$k" >> "$LOG/emit_$(row "$k").log" 2>&1 || fail "emit_hosts.py, row $k"
  done                                                   # rows 0 and 1 have no roots, hence no hosts
  echo "the row and hosts files of the rows $ROWS"
fi
step "done"
