# The configuration search: the scripts of a run

The hypothesis of the prime 5 says that the pseudo-Boolean formulas of the list `pbFormulas` are unsatisfiable; 75,331
of them, the part `searchFormulas`, belong to this search.  Lean prints them: the emitter `lean/EmitConfSearch.lean`, compiled to native code
(`cd lean && lake build emitconfsearch`).  A task is one class lattice `C` (1..7), one representative `V`
of the first vector and a range `A .. B-1` of the 138 census matrices.

| script | what it does |
|---|---|
| `info.slurm` | the number of representatives of the first vector of each class (`out/info_C.json`) |
| `make_tasks.py` | the task list `tasks.txt` from those numbers: one line `C V A B` per task |
| `solve_task.sh` | option B for one task: the emitter writes the formulas; RoundingSat refutes each, VeriPB elaborates the proof, CakePB checks it; a receipt per formula (`receipts/cC/TAG.receipts.jsonl`) and the elaborated proof (`proofs/cC/NAME.elab.pbp.zst`) |
| `solve.slurm` | `solve_task.sh` for every line of `tasks.txt`, as a Slurm array job |
| `replay_task.sh` | option A for one task: the emitter writes the formulas again, and CakePB checks each kept proof; formula and proof must have the SHA-256 of the receipt |

`../../referee.sh` runs `replay_task.sh` or `solve_task.sh` for every task on one machine; on a cluster,
`solve.slurm` runs option B as an array job.  The authors' run of 2026-11-17 is described in
`../../../../provenance/srg88o5o11/search_run_2026-11-17.md`; its proofs and receipts are the Zenodo record
`srg88o5_search`.
