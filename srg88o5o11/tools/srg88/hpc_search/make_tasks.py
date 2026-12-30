#!/usr/bin/env python3
"""The task list of the configuration search: one line "C V A B" per task (class, number of the representative of
v_0, census matrices A .. B-1), from out/info_C.json (written by info.slurm).

  make_tasks.py [CHUNK] > tasks.txt        (CHUNK matrices per task, default 12)
"""
import sys, json
chunk = int(sys.argv[1]) if len(sys.argv) > 1 else 12
for C in range(1, 8):
    r0 = json.load(open(f"out/info_{C}.json"))["r0"]
    for V in range(r0):
        for A in range(0, 138, chunk):
            print(C, V, A, min(A + chunk, 138))
