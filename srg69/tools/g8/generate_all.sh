#!/bin/bash
# Writes every generated Lean file which the main theorem needs (lean/KovalSRG69/Main.lean imports the generated
# Catalogue/Facts/All.lean), from the certificate data in DATA.  Generation only: no Lean build.
#
# usage: tools/g8/generate_all.sh          (from any directory; about 10 min with NP=4)
#   DATA=DIR       the folder of the certificate data (default runs/data)
#   NP=N           parallel processes for the row files (default 4; each below 0.4 GB)
#   SAGE_PYTHON=P  a Python with Sage, for the row files (numpy, sympy) and for the lower bounds AutLowerNNN.lean
#                  (PARI's qfauto, GAP); default: python3 or the interpreter of the `sage` launcher, if it has Sage.
#                  Without one, python3 writes the row files if it has numpy and sympy, and existing
#                  AutLowerNNN.lean files are kept (the kernel checks them like every other certificate).
#
# Generated, with their inputs in DATA (git-ignored; option B of tools/referee.sh computes them, tools/regen_data.sh):
#   Catalogue/Rows/RowNNN.lean       665 rows: emit_row.py with the certificate certs/rowNNN.json
#   Catalogue/Rows/HostsNNN.lean     the 663 rows with roots (all but rows 0 and 1): hosts/emit_hosts.py, hosts/
#   Catalogue/Rows/PoolsNNN.lean     the 7 rows with surviving pools: pools/emit_poolrows.py, pools/
#   Catalogue/Rows/AutLowerNNN.lean  the larger rows of the 13 look-alike pairs: emit_autlower.py
#   Catalogue/Facts/{Table,BlockBB,All}.lean   emit_facts.py (the facts of all rows; CatalogueFacts)
# The files are written into the staging folder DATA/gen and copied to lean/KovalSRG69/Catalogue/{Rows,Facts} only
# where they differ (cmp): a second run changes nothing, and Lake rebuilds only what changed.  The SHA-256 of every
# generated file: DATA/gen/SHA256SUMS.  The tracked generated files are not written here (Det8/PoolData.lean,
# Catalogue/Orders.lean, Octads/Data, Octads/Check).
set -euo pipefail
shopt -s nullglob
cd "$(dirname "$0")/../.."
OUT=${DATA:-runs/data}
STAGE=$OUT/gen
CAT=lean/KovalSRG69/Catalogue
SRC=$OUT/untrusted_koval_archive/borcherds_norm4.txt   # Borcherds' table (data; read by emit_row.py and emit_autlower.py)
NP=${NP:-4}
t0=$(date +%s)

sage_python() {
  local p s
  for p in "${SAGE_PYTHON:-}" python3; do
    if [ -n "$p" ] && "$p" -I -c 'import sage.all' > /dev/null 2>&1; then echo "$p"; return 0; fi
  done
  s=$(command -v sage) || return 1
  # the interpreter of the launcher: `#!PYTHON` or the `'''exec' PYTHON "$0" "$@"` line of a long path
  p=$(sed -n -e "1s|^#!\(/[^ ]*python[0-9.]*\)\$|\1|p" -e "2s|^'''exec' \([^ ]*\) .*|\1|p" "$s" | head -n 1)
  if [ -n "$p" ] && "$p" -I -c 'import sage.all' > /dev/null 2>&1; then echo "$p"; return 0; fi
  return 1
}
SP=$(sage_python) || SP=
export ROWPY=${SP:-python3}
"$ROWPY" -I -c 'import numpy, sympy' || { echo "generate_all: no Python with Sage (SAGE_PYTHON), and python3 has no numpy and sympy" >&2; exit 1; }

rm -rf "$STAGE"
mkdir -p "$STAGE/Rows" "$STAGE/Facts" "$STAGE/logs"

# 1. The row files, the 13 rows with vectors of norm 4 first (about 1-2 min each, the others 1-3 s)
C4=$(cd "$OUT/certs" && grep -lE '"c": ?4[,}]' row*.json | sed 's/^row0*\([0-9][0-9]*\)\.json$/\1/')
order=$({ echo "$C4"; seq 0 664 | grep -vxF "$C4"; })
[ "$(echo "$order" | wc -l)" = 665 ] || { echo "generate_all: the list of rows is wrong" >&2; exit 1; }
emit_row() {
  local f; f=$(printf 'Row%03d' "$1")
  if ! "$ROWPY" -I tools/g8/emit_row.py "$SRC" "$OUT/certs" "$1" "$STAGE/Rows" > "$STAGE/logs/$f.emit" 2>&1; then
    echo "row $1: emit_row.py failed ($STAGE/logs/$f.emit)" >&2
    return 1
  fi
}
export -f emit_row
export SRC OUT STAGE
echo "rows: 665 row files ($NP processes), $(echo "$C4" | wc -l) of them with the vectors of norm 4"
if ! echo "$order" | xargs -P "$NP" -n 1 bash -c 'emit_row "$@"' _; then
  echo "generate_all: some row files failed" >&2
  exit 1
fi

# 2. The hosts files of the rows with roots (rows 0 and 1 have none and get noHalfHost_of_no_root in the facts)
rooted=$(python3 -I -c '
import json, os, sys
d = sys.argv[1]
print(" ".join(str(k) for k in range(665) if os.path.exists(os.path.join(d, "row%03d.json" % k))
               and json.load(open(os.path.join(d, "row%03d.json" % k)))["nroots"] > 0))' "$OUT/hosts")
echo "hosts: $(echo $rooted | wc -w) hosts files"
echo $rooted | tr ' ' '\n' | xargs -P "$NP" -n 40 python3 -I tools/g8/hosts/emit_hosts.py "$OUT/hosts" "$STAGE/Rows" \
  > "$STAGE/logs/hosts.log"
[ "$(ls "$STAGE/Rows"/Hosts*.lean | wc -l)" = "$(echo $rooted | wc -w)" ] || { echo "generate_all: hosts files are missing ($STAGE/logs/hosts.log)" >&2; exit 1; }

# 3. The surviving pools (rows 4, 10, 63, 72, 77, 187, 434: the orbit files of tools/g8/pools/orbits.py)
poolrows=$(ls "$OUT/pools/orbits" | sed -n 's/^row0*\([0-9][0-9]*\)\.json$/\1/p' | sort -n | tr '\n' ' ')
read -r -a POOLROWS <<< "$poolrows"
echo "pools: rows ${POOLROWS[*]}"
python3 -I tools/g8/pools/emit_poolrows.py "$OUT/pools/orbits" "$OUT/pools/classes.json" "$OUT/hosts" \
  "$STAGE/Rows" "${POOLROWS[@]}" > "$STAGE/logs/pools.log"

# 4. The lower bounds of the 13 larger rows of the look-alike pairs (PAIRS of emit_autlower.py)
lowrows=$(python3 -I -c '
import ast, sys
t = ast.parse(open(sys.argv[1]).read())
v = [n.value for n in t.body if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", "") == "PAIRS"][0]
print(" ".join(str(a) for a, b in ast.literal_eval(v)))' tools/g8/emit_autlower.py)
read -r -a LOWROWS <<< "$lowrows"
if [ -n "$SP" ]; then
  echo "autlower: rows ${LOWROWS[*]} ($SP)"
  for k in "${LOWROWS[@]}"; do
    "$SP" -I tools/g8/emit_autlower.py "$SRC" "$OUT/certs" "$k" "$STAGE/Rows" >> "$STAGE/logs/autlower.log" 2>&1
  done
else
  echo "autlower: no Python with Sage (SAGE_PYTHON); the existing AutLowerNNN.lean are kept" >&2
  for k in "${LOWROWS[@]}"; do
    f=$(printf 'AutLower%03d.lean' "$k")
    cp "$CAT/Rows/$f" "$STAGE/Rows/$f"
  done
fi

# 5. The facts of all rows: Table.lean (fingerprints, sep_ok), BlockBB.lean, All.lean
echo "facts"
python3 -I tools/g8/emit_facts.py "$STAGE/Rows" "$STAGE/Facts" > "$STAGE/logs/facts.log"

# 6. Copy what changed
mkdir -p "$CAT/Rows" "$CAT/Facts"
changed=0; same=0
for sub in Rows Facts; do
  dst=$CAT/$sub
  for f in "$STAGE/$sub"/*.lean; do
    b=$(basename "$f")
    if cmp -s "$f" "$dst/$b"; then
      same=$((same + 1))
    else
      cp "$f" "$dst/$b.tmp" && mv "$dst/$b.tmp" "$dst/$b"
      changed=$((changed + 1)); echo "$dst/$b" >> "$STAGE/changed.txt"
    fi
  done
  for f in "$dst"/*.lean; do
    [ -e "$STAGE/$sub/$(basename "$f")" ] || echo "not written by this run (left in place): $f"
  done
done
(cd "$STAGE" && sha256sum Rows/*.lean Facts/*.lean | sed 's|  |  KovalSRG69/Catalogue/|') > "$STAGE/SHA256SUMS"
n=$(wc -l < "$STAGE/SHA256SUMS")
echo "generate_all: $n files ($same unchanged, $changed written) in $(( $(date +%s) - t0 )) s"
