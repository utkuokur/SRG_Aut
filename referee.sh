#!/bin/bash
# One entry point for the referee's two options, for each of the two projects.
#
#   ./referee.sh PROJECT download   [options]     option A: take the archived proofs and check every one of them
#   ./referee.sh PROJECT regenerate [options]     option B: produce every proof again and check the new ones
#
# PROJECT is srg69 (srg(69,20,7,5) does not exist) or srg88o5o11 (srg(88,27,6,9), orders 5 and 11).  The options are
# those of PROJECT/tools/referee.sh; the guide is REFEREE.md (one section per project).  A first trial run:
#   ./referee.sh srg69 regenerate --sample 2
HERE=$(cd "$(dirname "$0")" && pwd)
P=${1:-}; P=${P%/}
case "$P" in 69|srg69) P=srg69 ;; 88|srg88o5o11) P=srg88o5o11 ;; *) awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; exit 2 ;; esac
shift
exec "$HERE/$P/tools/referee.sh" "$@"
