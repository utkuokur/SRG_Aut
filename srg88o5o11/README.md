# srg(88,27,6,9): no automorphism of order 5 or 11

**Theorem** (`SRG88O5O11.eleven_not_dvd_card_aut` and `SRG88O5O11.five_not_dvd_card_aut`, [lean/SRG88O5O11/Main.lean](lean/SRG88O5O11/Main.lean)).
Neither 5 nor 11 divides the order of the automorphism group of a strongly regular graph with parameters
(88, 27, 6, 9).

Since October 2026, (88, 27, 6, 9) is the smallest parameter set of a strongly regular graph whose existence is
open (Brouwer's table; (69, 20, 7, 5) was settled negatively by Kovaľ's preprint).  Behbahani and Lam (2011;
Behbahani's thesis, Table 16) showed that only the primes 2, 3, 5, 11 can divide the order of its automorphism
group, and left two computations unfinished:

| prime | fixed vertices | orbit matrices found | expanded to graphs? |
|---|---|---|---|
| 5 | 3 | 138 | no ("?") |
| 11 | 0 | 5 | no ("?") |

With the theorem, the automorphism group of an srg(88,27,6,9) is a {2,3}-group.  The theorem is checked by the
Lean kernel and depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only; every finite check
inside Lean is evaluated by the kernel (no `native_decide`).  The prime 11 needs nothing else.  The prime 5 has
one hypothesis: 75,523 pseudo-Boolean formulas which Lean prints are unsatisfiable.  Every one of them was
verified by **CakePB**, the proof checker for such formulas that is itself verified in HOL4.

**Referees**: start at the section of this project in the referee guide,
[REFEREE.md](../REFEREE.md#srg882769-orders-5-and-11).  It lists the formulas, the two ways to check them, and
what each costs.

## The proof

**The prime 11** (`SRG88O5O11.eleven_not_dvd_card_aut`, with the computations of [lean/SRG88O5O11/ElevenK.lean](lean/SRG88O5O11/ElevenK.lean),
no hypothesis).  The argument: an automorphism of order 11 has no fixed vertex, so the graph
lives on `Fin 8 × ZMod 11` with the shift as automorphism; for every non-trivial character `k` of
`Z_11` the matrix `M = 3 − B(k)` satisfies `M² = 9M` and has rank 3.  Two consequences drive a
finite search: `M` and `9 − M` are positive semidefinite (inequalities between integers), and all
4 × 4 minors of `M` vanish over a field of characteristic 67.  A census leaves two orbit matrices,
and the search over their blocks leaves nothing.

The finite computations are programs written in Lean (`lean/SRG88K`) whose soundness is proved in Lean
and which the **Lean kernel itself evaluates** (`decide +kernel`, about 4 core-hours, `lean/SRG88Kernel`): no
external solver and no proof checker outside Lean.  An independent proof by hand that 11 does not divide the order of
the automorphism group is in a preprint of A. Kovaľ (2026, Theorem 1.2,
[doi:10.5281/zenodo.24653415](https://doi.org/10.5281/zenodo.24653415)).
Also proved (no computation): a prime `p ≥ 11` dividing `|Aut Γ|` is 11 or 17
(`prime_dvd_card_aut_cases`), and the graph has no clique of size 5 (`not_isNClique_five`).

**The prime 5** (`SRG88O5O11.five_not_dvd_card_aut`,
through `no_order_five` in [lean/SRG88O5O11/Order5.lean](lean/SRG88O5O11/Order5.lean): there is no automorphism of order 5), given one hypothesis: every formula of the list `pbFormulas` of
[lean/SRG88O5O11/Certificates.lean](lean/SRG88O5O11/Certificates.lean) is unsatisfiable.  The list has two parts:

| part | formulas | what they establish | receipts |
|---|---|---|---|
| `censusFormulas` | 12 + 180 | the census of orbit matrices, cases `⟨6⟩ ⊕ E_8` and `A_2 ⊕ E_7` | `artifact/srg88o5_census/census` (Zenodo record 24512025) |
| `searchFormulas` | 75,331 | no configuration of 17 vectors in any of the seven class lattices | `artifact/srg88o5_search/search` (Zenodo record 24512004; [report of the run](../provenance/srg88o5o11/search_run_2026-11-17.md)) |

The argument: an automorphism of order 5 has exactly three fixed vertices
(`phi_eq_three_of_orderOf_eq_five`, [lean/SRG88O5O11/FiveRow.lean](lean/SRG88O5O11/FiveRow.lean), by hand:
a Hoffman-type bound and a Cauchy–Schwarz inequality), and its orbit matrix is one of 138
(`orbit_matrix_census_complete`, from the census formulas).  For a non-trivial character the 17
moving orbits are 17 vectors in a Hermitian space of dimension 6 over `Q(ζ_5)`; the structure theorem
puts them into an even unimodular `ζ`-stable lattice of rank 24 (`exists_unimodular`), which is one of
three explicit models (`roots_model_canon`, `leech_model`); the lattice `Λ = L₀ + (1 − ζ)N` is moved to
one of 17 representatives (`transport`), where the vertex vectors would form a configuration
(`ConfLink.isConf_of`) that the search formulas exclude (`no_conf_all`).

## Layout

| Path | Content |
|---|---|
| `lean/SRG88O5O11/` | the Lean library.  Theory: `FixedPoints`, `OrbitForm`, `StandardForm`, `BlockForm`, `Idempotent`, `RankThree`, `Blocks`, `Positivity`, `Witness`, `Clique`.  Order 5: `Hoffman`, `FiveFixed`, `FiveRow`, `CensusForm`, `CensusOrbit`, `CensusRealization` (the form `3 − A + J` of the census lattice, its frame identity, `T = S²`), `FiveCycles` (15 vertices adjacent to their image under `σ` and under `σ²`).  Soundness of the search for order 11, which the kernel evaluates: `SearchSound`, `FirstRow`, `ElevenOrdering`, `Masks`, `Packed`, `KSound`, `ElevenAssembly`, `CensusSound`, `CensusK`; its computations: `ElevenK`.  The two main theorems: `Main` |
| `../Common/lean/IntegralLattices/` | the library of integral lattices, shared with srg(69) (118 files: uniqueness of `E_8`, even unimodular lattices of rank 16, discriminant forms, gluing, Gauss sums, theta series) |
| `lean/SRG88K/` | the search and the census as Lean programs for the kernel (no Mathlib): `Tables`, `Core`, `CensusK` |
| `lean/SRG88Kernel/` | the kernel computations: generated statements, each proved by `decide +kernel` (`M1`, `M3`: tables and leaves of the two orbit matrices; `Census`) |
| `lean/Gen.lean`, `lean/GenCensus.lean` | the generators of `lean/SRG88Kernel` |
| `lean/SRG88Check/` | the building blocks of the search and the census, without Mathlib (`Search.lean`, `Census.lean`), on which the kernel version `lean/SRG88K` and the proofs build |
| `lean/SpherePacking/` | 309 modules taken over from the formalisation of the sphere packing problem in dimension 24 (math-inc/Sphere-Packing-Lean, Apache 2.0), for the uniqueness of the Leech lattice; see the README there |
| `tools/` | `referee.sh` (both ways of checking), `build_kernel.sh` and `build_kernel_census.sh` (the kernel computations in batches), `build_order5.sh` (the generated data of the prime 5, then `Order5`); the shared archive, Zenodo and checker tools and the list of the Zenodo records are in `../Common/tools` |
| `tools/srg88/` | the scripts which wrote the generated Lean files and their inputs (each generated file names its script): `orbit_matrices.py` (the orbit matrices of order 5), `gen_ktables.py`; in the subfolders `census_parent` (the census of orbit matrices for the prime 5), `lattice5` (the seven class lattices, the three models and their Lagrangians), `leech` (the Leech lattice model), each with a README, and `hpc_search` (the search, one task at a time, as the referee command runs it). |
| `../provenance/srg88o5o11/` | the research tools of the discovery phase, and the reports of the runs which wrote the archived proofs |
| `artifact/` | the proof archives after download, one folder per Zenodo record (`srg88o5_census/`, `srg88o5_search/`), each with its manifest (not in git) |
| `runs/` | run outputs (not in git) |

## Build and check

```bash
tools/referee.sh regenerate --only lean                # everything below up to the main theorems, in one command
cd lean && lake build                                  # the library without computations
tools/build_kernel.sh && tools/build_kernel_census.sh  # the kernel computations, in batches: about 4 core-hours
cd lean && lake build SRG88O5O11.ElevenK               # the prime 11: the computations put together
tools/build_order5.sh                                  # the prime 5: generated data, then Order5 (under a memory cap, see the script)
cd lean && lake build SRG88O5O11.Main                  # both primes: the main theorems, with their axioms printed
tools/python_env.sh                                    # for the scripts of tools/srg88 only: builds .venv (once)
.venv/bin/python tools/srg88/orbit_matrices.py 11 0    # 5 orbit matrices, about 6 minutes
```

A build from nothing takes about 2.5 hours on 48 cores.  The proofs behind the hypothesis are not in this
repository: they are the Zenodo records `srg88o5_census` (24512025, 7.5 GB) and `srg88o5_search` (24512004,
46.5 GB); [REFEREE.md](../REFEREE.md#srg882769-orders-5-and-11) describes them.

To regenerate `lean/SRG88Kernel`: `cd lean && lake build srg88gen && .lake/build/bin/srg88gen SRG88Kernel`
and `lake env lean --run GenCensus.lean SRG88Kernel/Census` (the tables in `lean/SRG88K/Tables.lean`:
`python3 tools/srg88/gen_ktables.py`).

The scripts of `tools/srg88` (orbit matrices, census solutions, lattices) need a Python environment, `.venv`,
built by `tools/python_env.sh` (numpy, ortools, python-sat, pynauty, sympy; the versions are in the script).  It is not in git and can be deleted at any time: the shell scripts that need it
build it again.  The proof check does not need it.  Mathlib's compiled files
are fetched by Lake (`lake exe cache get`; the referee command does it), the shared library `../Common/lean` is used
in place.  RoundingSat, VeriPB and CakePB are built into `../Common/ext` by `../Common/tools/setup_programs.sh`
(not in git).
