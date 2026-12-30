#!/bin/bash
# Census certificates (measurement): all cases of both parent lattices, P at a time (default 2).
#   run_cert.sh            (from the project root; output in runs/census_cert/; a rerun resumes)
# Memory: one pipeline needs up to about 6 GB (CakePB heap 4 GB + stack 2 GB).  Run it as a user service
# with a memory cap (the machine has 30 GB; four at a time together with Lean froze it on 2026-11-14):
#   systemd-run --user --collect --unit=srg88-cert -p MemoryMax=13G -p MemorySwapMax=0 \
#     --working-directory=$PWD bash -c 'P=2 tools/srg88/census_parent/run_cert.sh >> runs/census_cert/run.log 2>&1'
"$(dirname "$0")/../../python_env.sh" || exit 1   # builds .venv if it is missing
set -u
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd); cd "$ROOT"
P=${P:-2}
{ for k in 0 1 2; do echo "E8_6 $k"; done; for k in $(seq 0 27); do echo "A2E7 $k"; done; } |
  xargs -P "$P" -L 1 bash -c '.venv/bin/python tools/srg88/census_parent/census_cert.py runs/census_parent/$0.json runs/census_cert/short_$0.json runs/census_cert/$0 $1 >> runs/census_cert/$0_$1.log 2>&1'
echo done
