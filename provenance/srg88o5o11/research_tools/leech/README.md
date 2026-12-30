# The Leech lattice and its automorphisms of order 5 without fixed vectors

Tools for the lattices without roots.  Discovery level.  The scripts that write Lean data for the Leech
case are in `srg88o5o11/tools/srg88/leech/blocks`.

| file | what it does |
|---|---|
| `aut_leech.jl` | OSCAR: the Leech lattice, generators of its automorphism group in lattice coordinates (35 s), the order; writes `leech_gens.txt` |
| `chain.py` | orbits of the group on tuples of minimal vectors with all inner products −1 |
| `chain2.py` | for the tuples `(x, sx, s²x, s³x)` of type A (`<x, sx> = −1`) or B (`<x, sx> = 0`, `<x, s²x> = −2`): transitivity, the pointwise stabiliser, all automorphisms with `x_i -> x_{i+1}`, those of order 5 without fixed vectors and their classes |
| `chain3.py` | the order of the pointwise stabiliser of the tuple without the order of the group: extension to a spanning set with transitive steps |
| `types.py` | the numbers of minimal vectors of each type under such an automorphism |

```
julia aut_leech.jl                      # writes leech_gens.txt
sage-python chain2.py leech_gens.txt A  # 500 automorphisms, 10 of order 5 without fixed vectors, 1 class
sage-python chain2.py leech_gens.txt B  # 30720 automorphisms, 192 of them, 1 class
sage-python types.py leech_gens.txt sigma_A.npy   # 120960 / 37800 / 37800 vectors of type A / B / C
```
