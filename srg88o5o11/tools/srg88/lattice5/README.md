# Order 5, three fixed vertices: the lattice route

For a non-trivial character of an automorphism of order 5 with three fixed vertices,
the 17 moving orbits give 17 vectors in a Hermitian space of dimension 6 over `Q(ζ_5)`; they lie in a unimodular
Hermitian lattice of rank 6 over `Z[ζ_5]`, and there are exactly 7 such lattices.  Each lattice is searched for the
17 vectors of each of the 138 orbit matrices.

| file | what it does |
|---|---|
| `niemeier_models.py` | the three models of Lean step 4 (`N_A`, `N_E`, `N_L`) in the coordinates of the Lean files, in the format of `export_classes.jl` (Gram, `ζ`, automorphisms commuting with `ζ`, typed vectors under `T = 2B(x, x) − 2B(x, ζx)`) |
| `lagrangians.py` | the orbits of `Aut(N, ζ)` on the 19,656 Lagrangians of `N/(1 − ζ)N` (the unimodular Hermitian lattices inside a model) |
| `export_classes.jl` | enumerates the genus (OSCAR), checks the mass, writes each lattice: `class_K.json` (Gram matrix of the trace form, multiplication by `ζ`, generators of the automorphism group) and `class_K.vec` (its vectors of the norms of a moving orbit) |
| `export_common.jl` | the export routine shared with the positive control (`control_lattice.jl` in the provenance folder) |
| `frame_search_z.py` | the search of one lattice for the orbit vectors of an orbit matrix, in integers |
| `search_data.py` | writes the Lean data of the 7 lattices, `lean/SRG88O5O11/ConfSearchData/ClassK.lean`, from `data/class_K.json` |
| `isometries17.py` | identifies the 17 Hermitian lattices inside the three models with the 7 classes, by isometries commuting with `ζ` (PARI `qfisom`); its output `iso17.json` is what `rep_coords.py` and `rep_lean.py` turn into `lean/SRG88O5O11/LagrData/Rep_N_*.lean` |
| `data/class_K.json` | the 7 lattices as exported on 2026-11-13 |
| `data/om_p5_f3.json` | the 138 orbit matrices (from `orbit_matrices.py`) |

Julia is OSCAR 1.8.2 on Julia 1.10; Python needs numpy.  Run heavy steps with a memory cap, for example
`systemd-run --user --scope -p MemoryMax=12G …`.

```
julia export_classes.jl OUT/cls                          # 7 classes, mass check; about 10 minutes
```

The order of the classes returned by OSCAR is not guaranteed to be the same in another run; the lattices in `data/`
are the ones the recorded results refer to.

The discovery-level tools of this folder (the invariant modulo 5, the masses, the search of every lattice, the
cross-check through the Niemeier lattices, the positive control srg(81, 30, 9, 12)) are in
`provenance/srg88o5o11/research_tools/lattice5`.
