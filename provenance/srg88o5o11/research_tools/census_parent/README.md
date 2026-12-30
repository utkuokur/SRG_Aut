# The census inside the parent lattices (order 5, three fixed vertices)

Tools for the census of orbit matrices without assuming the genus of the census
lattice.  A maximal even overlattice `M` of the census lattice is even of rank 9 with discriminant group
`Z/2 + (anisotropic 3-part) + (anisotropic 5-part)`: determinant 6, 30 (two genera) or 150.  In `M` the vector
`m = s/16` has norm 22 with half in the dual, the fixed vertices are vectors of norm 4 with `<m, a> = 4`, the
moving orbits vectors of norm 40 or 30 with `<m, u> = 20`.  Discovery level: the census in use is verified in Lean.  The scripts that write its Lean data are in
`srg88o5o11/tools/srg88/census_parent`, with `dump_parent.py` and `census_parent_cpsat.py`, which both steps use.

| file | what it does |
|---|---|
| `genus150.jl`, `genus30.jl` | the classes of the genera of determinant 150 and 30 (OSCAR, mass check); Gram matrices to `data/` |
| `data/A2E7.txt`, `data/E8_6.txt` | the two lattices of determinant 6 |
| `dump_parent.py` | candidates in a lattice `M`: the vectors `m` up to automorphisms, the triples of fixed-vertex vectors up to the stabiliser of `m`, the vectors `u` |
| `census_parent_cpsat.py` | all configurations by CP-SAT; prints the orbit matrices (`PARENT_COUNT=1`: only the numbers of candidates) |
| `run_parent.sh` | both steps for a list of lattices, in parallel, restartable |
| `det150_place.sage` | determinant 150 without the genus: the complements `C = (A4 + A2)^perp` in `E8 + E8` (two placements) and `D16+` |
| `det150_dump.py`, `det150_search.py` | candidates in `C` (vectors `m` up to `Aut C`, triples, vectors `v` of norm 10 with `M = C ∩ v^perp`) and the search in each `M`; `VNORM=2 DETM=6` with `ctrl_place.sage` (`C = A2 + E8`) and `CONTROL=1` is the positive control |

Compare the matrices found with the old census by `../census_lattice/compare.py`.  The data files `data/*.txt` are the Gram matrices written by `genus150.jl` and `genus30.jl`, and the two lattices of determinant 6.

