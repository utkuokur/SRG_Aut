# Order 5, three fixed vertices: discovery-level tools of the lattice route

The proof uses the seven class lattices through
Lean (Niemeier models, the Lagrangians, the structure theorem); the scripts that write the Lean data are
in `srg88o5o11/tools/srg88/lattice5` (`export_classes.jl`, `search_data.py`, `isometries17.py`, ...).  These ones found and cross-checked
the route: which lattices can occur, their masses, the search of every lattice for the orbit vectors, a check
through the even unimodular lattices of rank 24, and a positive control.

| file | what it does |
|---|---|
| `disc5.py` | the invariant modulo the prime above 5 of every orbit matrix (decides which lattices can occur) |
| `mass5.jl` | mass of the genus of the standard lattice, ranks 1 to 6 (OSCAR) |
| `mass8.jl` | the same for ranks 7 and 8, to compare with the published value for rank 8 (Nebe, arXiv:1312.3780); did not finish in 30 minutes, not used |
| `run_all.sh` | all orbit matrices on all lattices, restartable |
| `summarize.py` | totals of a run |
| `niemeier_check.py` | cross-check of the list of 7 lattices through the even unimodular lattices of rank 24 above them (needs PARI: the Python of SageMath) |
| `control81.py`, `control_lattice.jl` | positive control: srg(81, 30, 9, 12) with an automorphism of order 5; its orbit vectors, the lattice they generate, exported like a class |
| `data/control81.*` | orbit matrix and blocks of the control |

```
python3 disc5.py data/om_p5_f3.json                      # 138 x "rank 6, discriminant square"
./run_all.sh OUT/cls OUT/z 12                            # 23 core-hours: about 2 hours on 12 cores
python3 summarize.py OUT/z
# positive control
python3 control81.py OUT/control81.json                  # "discriminant non-square": outside the genus, as predicted
julia control_lattice.jl OUT/control81.blocks.txt OUT/ctrl
python3 frame_search_z.py OUT/ctrl/class_1 OUT/control81.json 0 1     # finds complete sets; each is srg(81, 30, 9, 12)
FS_COUNT=1 python3 frame_search_z.py OUT/ctrl/class_1 OUT/control81.json 0 1          # 160 complete sets
FS_COUNT=1 FS_NOSYM=1 python3 frame_search_z.py OUT/ctrl/class_1 OUT/control81.json 0 1   # 160 again, without the stabiliser reduction
```
