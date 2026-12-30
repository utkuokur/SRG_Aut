# The Leech lattice: data of the Lean files

The scripts that wrote tables and data of the Leech case of order 5 into the Lean files; Lean checks every entry.

| file | what it does |
|---|---|
| `blocks/alpha_table.py` | the table of `lean/SRG88O5O11/LeechModel.lean`: for each full-weight word of the code, a code-preserving signed permutation |
| `blocks/frame_q.py` | the frame of `lean/SRG88O5O11/LeechTypeA.lean`: integer vectors `q_i` with `q_i M = 8 e_i` for the generator matrix `M`, and the check |
| `blocks/struct_data.py` | the data of the structural step in `lean/SRG88O5O11/LeechModel.lean`, in the coordinates of the canonical model |
| `std/leech_M.json` | the generator matrix `M` of the Leech lattice which `frame_q.py` reads |

The discovery-level tools of the Leech case (the automorphism group in OSCAR, the orbits on tuples of minimal
vectors, the stabilisers) are in `provenance/srg88o5o11/research_tools/leech`.
