# The census inside the parent lattices: Lean data and certificates (order 5, three fixed vertices)

The scripts below write the generated Lean files of the census in the two lattices of determinant 6 and run the
certified refutations.  `dump_parent.py` and `census_parent_cpsat.py` find the candidates and the solutions which
`cert_lean.py` turns into certificates.  The discovery-level tools of this folder (the genera of determinant 30
and 150, the search without the genus) are in `provenance/srg88o5o11/research_tools/census_parent`.

The scripts below write the generated Lean files of the census in the two lattices of determinant 6 and run the
certified refutations.  None of them is trusted: Lean checks every piece of data they write (kernel evaluation),
and CakePB checks the refutations.  They need the Python environment of the project
(`tools/python_env.sh`).

| file | what it does |
|---|---|
| `hyp_data.py`, `tests_data.py` | `<6> + E_8`: the hyperbolic pairs modulo 5 for the pieces (`SRG88K/Data/HypI.lean`) and the test vectors of the frame identity (`SRG88K/Data/TestsE8.lean`) |
| `a2e7_table.py` | `A_2 + E_7`: the representatives of the triples of fixed-vertex vectors and the paths to them (`SRG88K/Data/TriplesA2E7.lean`), from two lists printed by Lean |
| `a2e7_piece_data.py`, `a2e7_pieces.py` | hyperbolic pairs and test vectors for the 15 representatives (`SRG88K/Data/PieceA2E7.lean`); the Lean files of their pieces (`SRG88O5O11/CensusA2E7/PieceK_I.lean`, `CensusA2E7/Table.lean`) |
| `joint_cert.py`, `a2e7_cands.py` | the data of the joint bound, and the candidates of the orbit vectors of each representative with their kernel checks (`SRG88O5O11/CensusA2E7/RepK_I*.lean`) |
| `cert_lean.py` | one instance printed by Lean (`lean/EmitCensusPieces.lean`): all solutions by CP-SAT (`NAME.sols.json`), the instance with one excluding clause per solution (`NAME.full.opb`), refuted by RoundingSat, elaborated by VeriPB, checked by CakePB; sizes and hashes in `receipts.jsonl` |
| `sols_data.py` | the listed solutions as Lean data (`SRG88K/Data/SolsE8.lean`, `Data/A2E7/SolsRepK_I.lean`) |
| `classes_data.py` | `om`: the 138 orbit matrices (`SRG88K/Data/OrbitMatrices.lean`); `cls`: the orbit matrix of every listed solution (`Data/ClassesE8.lean`, `Data/A2E7/ClassesRepK_I.lean`); `proof`: the files with the kernel checks (`SRG88O5O11/ClassE8.lean`, `CensusA2E7/ClassK_I_k.lean`) |
| `a2e7_census.py` | `data`: runs `sols_data.py` and `classes_data.py` for the 15 representatives of `A_2 + E_7`; `glue`: writes `SRG88O5O11/CensusA2E7/Census.lean` |
| `census_cert.py`, `short_vectors.py`, `run_cert.sh` | an earlier measurement of the certificate sizes (cases split by isotropic subspaces modulo 5); not part of the proof |

The files of `<6> + E_8` are written by hand-typed commands, the ones of `A_2 + E_7` by `a2e7_census.py`.  Let
`D` be the folder that holds, for k = 0..11, `III_k.cands` (written by `lean/EmitCensusPieces.lean`) and
`III_k.sols.json` (written by `cert_lean.py`), and `III.fixed` (written by `lean/EmitCensusE8.lean`), and `L` the
folder `srg88o5o11/lean`.  Then these three commands give the tracked files byte for byte (checked 2026-11-27):

```
sols_data.py D III 12 solsE8 L/SRG88K/Data/SolsE8.lean
classes_data.py cls D III 12 clsE8 L/SRG88K/Data/ClassesE8.lean
classes_data.py proof 12 clsE8 solsE8 pieceIII SRG88O5O11.Census.ClassE8 \
  SRG88K.Data.ClassesE8,SRG88O5O11.OrbitMatrices,SRG88O5O11.CensusClass,SRG88O5O11.CensusE8 L/SRG88O5O11/ClassE8.lean
```
