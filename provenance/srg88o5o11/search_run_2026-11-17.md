# The run which wrote the archived proofs of the search (2026-11-17)

Statement: the formulas of the list `searchFormulas` (`srg88o5o11/lean/SRG88O5O11/Certificates.lean`) are
unsatisfiable: for each of the seven class lattices `C`, each of the 138 orbit matrices `M` and each choice `m`, `m1`
of the first two vectors, the instance `inst C (Qof M) (pre C) m m1`.  Instances with a constraint that fails by its
bounds ("trivial" below) are not on the list; Lean refutes them (`no_conf`).

Lean printed the formulas (`lean/EmitConfSearch.lean`, compiled); RoundingSat refuted them, VeriPB elaborated the
proofs, and CakePB, the only program that has to be trusted, checked them.  A task is one class, one representative
of the first vector and 12 orbit matrices: 288 tasks with 2 CPUs and 14 GB each, at most 80 at a time, on the cluster
of TU Bergakademie Freiberg.  The scripts are in `srg88o5o11/tools/srg88/hpc_search`.

## Totals

All 288 tasks finished: 3,312 searches (138 matrices times 24 representatives of the first vector), **75,331
instances, all verified by CakePB**, and 1,433 trivial ones.

| Class | Searches | Instances | Trivial | Conflicts | Proofs (xz) | Solver hours |
|---|---|---|---|---|---|---|
| 1 | 276 | 456 | 603 | 0 | 0.00 GB | 0.4 |
| 2 | 414 | 2,980 | 293 | 7,567 | 0.19 GB | 1.0 |
| 3 | 552 | 8,896 | 352 | 398,414 | 1.84 GB | 4.0 |
| 4 | 414 | 5,618 | 152 | 1,215,502 | 3.72 GB | 6.4 |
| 5 | 552 | 17,803 | 13 | 4,078,399 | 11.83 GB | 20.5 |
| 6 | 552 | 19,789 | 10 | 4,539,568 | 13.60 GB | 24.1 |
| 7 | 552 | 19,789 | 10 | 4,538,985 | 13.69 GB | 23.4 |
| all | 3,312 | 75,331 | 1,433 | 14,778,435 | 44.87 GB | 79.8 |

Solver hours: RoundingSat 19.0, VeriPB 7.7, CakePB 53.1.  The formulas (1,068 GB) were deleted, since Lean prints them
again; the elaborated proofs took 748 GB, compressed 45 GB.  The run took 2 h 20 min, with at most 7.0 GB of memory for
a task.  The hardest instance needed 925 conflicts, and CakePB at most 16 s for an instance.
