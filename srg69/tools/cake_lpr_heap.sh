#!/bin/sh
# cake_lpr with a heap of CAKE_LPR_HEAP_MIB MiB (default 12000): the LRAT proofs of the pools need more than its
# default of 4 GB.  cake_lpr reads the flag, not an environment variable.  The heap only limits what the checker can
# hold: a larger one cannot make a wrong proof pass.  CAKELPR_PROGRAM: the launcher of Common/ext/bin (tools/referee.sh sets it).
exec "${CAKELPR_PROGRAM:?the program cake_lpr}" "$@" "--CML_HEAP_SIZE=${CAKE_LPR_HEAP_MIB:-12000}"
