#!/bin/sh
# lake build for a project of this repository, with a bound on the number of Lean processes.
#   Common/tools/lake_build.sh PROJECT [arguments of lake build]
# PROJECT is a project folder (srg69, srg88o5o11, ...), by its name or by a path; its Lean files are in
# PROJECT/lean.
# Lake schedules its jobs on the Lean runtime thread pool, whose size LEAN_NUM_THREADS sets (default here: 2,
# since a Lean process can need several GB).
REPO=$(cd "$(dirname "$0")/../.." && pwd)
P=${1:?project folder}; shift
if [ -d "$P/lean" ]; then LEAN=$(cd "$P/lean" && pwd); else LEAN=$REPO/$P/lean; fi
[ -d "$LEAN" ] || { echo "no Lean folder for project $P" >&2; exit 2; }
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
cd "$LEAN" && exec lake build "$@"
