# The census by lattice (order 5, three fixed vertices)

For the form `3I - A + J` the orbit sums span an even lattice `Phi` of rank 9 that
depends only on the orbit matrix; an orbit matrix is then a configuration of 3 + 11 + 6 short vectors of `Phi` and
of its dual.  Discovery level.

| file | what it does |
|---|---|
| `fixed_lattice.py`, `fixed_lattice2.py` | the lattice `Phi` of every orbit matrix: determinant, discriminant group, genus, isometry classes (Sage) |
| `genus9.jl` | genus of `Phi`, its maximal even overlattice (determinant 6) and the two classes of that genus, `A_2 + E_7` and `E_8 + <6>` (OSCAR) |
| `dump_candidates.py` | the candidate vectors in a lattice `Phi` as integers, one case per vector `w` (Python with cypari2) |
| `genus_phi.jl`, `run_genus.sh` | every class of the genus of `Phi` (OSCAR, mass check), and the solver search in each of them |
| `census_cpsat.py` | all configurations by CP-SAT; prints the orbit matrices (project venv, ortools) |
| `census_lattice.py` | the same by backtracking (slow; kept as a second implementation) |
| `check_true.py` | checks every constraint on the true configuration of a known orbit matrix (run this before trusting an empty search) |
| `compare.py` | canonical forms (nauty) of the matrices found, compared with the 138 of the old census |
| `data/phi_K.txt`, `data/cand_K.json` | the two lattices that occur (Gram matrices) and their candidate sets |

```
sage-python dump_candidates.py data/phi_0.txt cand_0.json
python census_cpsat.py cand_0.json found_0.txt          # 1,792 configurations, 24,363 conflicts, about 100 s
python census_cpsat.py data/cand_1.json found_1.txt     # 624 configurations, 11,802 conflicts, about 20 s
python compare.py found_0.txt found_1.txt               # 138 classes, all in the old census, none missing
```

To cover every lattice that can occur, not only the two that do: `julia genus_phi.jl OUT/genus`, then
`./run_genus.sh OUT/genus OUT/all`, `python summarize_genus.py OUT/all` and `python compare.py OUT/all/gen_*.txt`
(2026-11-13: 289 classes, configurations in two of them, 36,617 conflicts, exactly the 138 classes).
