# srg(69,20,7,5): there is no such graph

**Theorem** (`KovalSRG69.not_isSRGWith_69_20_7_5`, [lean/KovalSRG69/Main.lean](lean/KovalSRG69/Main.lean)).  There is
no strongly regular graph with parameters (69, 20, 7, 5).

This is a theorem of A. Kovaľ: *There is no strongly regular graph with parameters (69, 20, 7, 5)*, preprint, version
1.1, 7 October 2026, [doi:10.5281/zenodo.23222946](https://doi.org/10.5281/zenodo.23222946); code and data
[doi:10.5281/zenodo.23017034](https://doi.org/10.5281/zenodo.23017034).  This folder has a formalization of the proof
in Lean 4 with Mathlib:

```lean
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem not_isSRGWith_69_20_7_5
    (hpb : ∀ L ∈ pbFormulas, PBUnsat L)
    (hcnf : ∀ F ∈ cnfFormulas, CNF.Unsat F) :
    ¬G.IsSRGWith 69 20 7 5
```

The theorem is checked by the Lean kernel and depends on the axioms `propext`, `Classical.choice` and `Quot.sound`
only; every finite check inside Lean is evaluated by the kernel (no `native_decide`).  It has two hypotheses: 186
pseudo-Boolean formulas and 6 formulas in conjunctive normal form, all printed by Lean, are unsatisfiable.  Every one
of them was verified, by **CakePB** and by **cake_lpr**, the proof checkers which are themselves verified in HOL4.

**Referees**: start at the section of this project in the referee guide,
[REFEREE.md](../REFEREE.md#srg692075).  It lists the formulas, the two ways to check them, and what each costs.

## The proof

The graph gives 69 vectors of norm 4 in a rational space of dimension 24, with the inner products 2 (adjacent
vertices) and 1, and a vector `u` of norm 12 which has inner product 4 with each of them.  They generate a lattice, which lies in
a maximal even one, `N`.  Its discriminant form leaves two cases (`exists_maximal_host`): `N` is unimodular, or it has
determinant 8 and lies in the genus `G8`.

**`N` unimodular with roots.**  By Venkov's theorem and the moments of the 69 vectors every root has inner product ±1
with `u`.  So the roots are an orthogonal frame, and the vertices are 69 words of weight 8 of a binary Golay code which
form a 2-(24, 8, 7) design (`RootHost.lean`).  No such design exists (Brouwer and Calderbank): a reduction by hand
and a case split into 186 formulas, the hypothesis `hpb` ([tools/octads](tools/octads)).

**`N` unimodular without roots.**  Its theta series is `(7E₄³ + 5E₆²)/12` by the Sturm bound, so the numbers of vectors
of norm 4, 6 and 8 are known, and every class modulo `2N` has a vector of norm at most 8.  For `u` this leads to a
contradiction, or to a neighbour of `N` with roots, where the first case applies (`Leech/`).

**`N` of determinant 8.**  Such lattices correspond to pairs `(U, t)` of an odd unimodular lattice `U` of rank 25 and a
root `t` of it; the vertices give vectors of `U` orthogonal to `t`, and one can assume `u = 2z` with `z ∈ U` of norm 3
(`Det8/`).  The lattices `U` are the 665 of Borcherds' table: the Lean kernel computes for each Gram matrix that the
order of the automorphism group is at most the number in the table, and invariants which separate the 665
lattices; the Smith–Minkowski–Siegel mass formula then shows that there are no others (`Catalogue/`).  For each lattice
the kernel checks all pairs `(t, z)` up to automorphisms.  All but 1,821 of them are impossible for simple reasons: a
vector of norm 1 in the wrong place, or too few vectors which could be vertices, or vectors which cannot have the
required sums of squares.  The 1,821 pairs form six classes, and each class gives a
formula: the hypothesis `hcnf`.

**Differences from Kovaľ's paper.**  It uses the classification of the Niemeier lattices and a computation with 4,211
candidates for `u` where we use Venkov's theorem; the order of the Conway group `Co₀` and a computation with nauty for the
lattice without roots; the paper of Brouwer and Calderbank for the design; and, for the completeness of the catalogue,
the mass of the genus `G8`, where we use the mass of the odd unimodular lattices of rank 25.  The 1,821 cases and
their six classes are the same.

## Layout

| Path | Content |
|---|---|
| `lean/KovalSRG69/Main.lean`, `Conditional.lean` | the main theorem; the same theorem from the facts of the catalogue as a hypothesis (`not_isSRGWith_of_facts`), which needs no generated file and is compiled in minutes |
| `lean/KovalSRG69/` `Space`, `Rank`, `HostRoots`, `SignatureZero`, `MaximalHost`, `Reduction` | the vectors of the graph, the lattice `N` and its two cases (Kovaľ, Sections 3 and 4) |
| `lean/KovalSRG69/Venkov/`, `RootHost.lean` | Venkov's theorem (from the transformation law of theta series with harmonic coefficients), and `N` unimodular with roots |
| `lean/KovalSRG69/Octads/` | no 69 octads of the Golay code form a 2-(24, 8, 7) design: the reduction by hand (`Design`, `Sextets`, `Fourier`), the formulas (`Formulas`, without Mathlib), the case split (`Data/`, `Check/`, generated) and the conclusion (`Bridge`) |
| `lean/KovalSRG69/Leech/` | `N` unimodular without roots: `Theta`, `Classes`, `Rootless` |
| `lean/KovalSRG69/Det8/` | `N` of determinant 8.  `Bijection`, `Gram`, `Moments`, `Neighbour`, `ZLemmas`, `Transport`: the reduction to pairs `(t, z)`; `HostLemmas`, `HostCheck`, `HostBlocks`: the checks of one lattice; `PoolCNF` (without Mathlib), `PoolSound`, `Pool`, `PoolData`, `PoolCover`: the six formulas; `Assembly`: the conclusion from the facts of the 665 lattices |
| `lean/KovalSRG69/Catalogue/` | the checks behind the catalogue: enumeration of the short vectors of a lattice (`EnumDefs`, `Enum`, `Front`, `Level`, `Scan`), the bound on the automorphism group by a stabilizer chain (`Chain`, `Aut`, `Keys`, `Integral`, `Colour`, `Block`, `Final`, `ChunkBlocks`), invariants and lower bounds (`Invariants`, `InvRow`, `AutLower`), completeness (`Completeness`, `Orders`) |
| `lean/KovalSRG69/Catalogue/Rows/`, `Facts/` | the 1,384 generated files (not in git): the tables and kernel checks of the 665 lattices, and the facts which `Main.lean` uses |
| `lean/OctadsOPB.lean`, `lean/PoolsDimacs.lean` | the programs which print the formulas of the two hypotheses |
| `lean/SpherePacking/` | 64 modules taken over from math-inc/Sphere-Packing-Lean (Apache 2.0), for the uniqueness of the Golay code; see the README there |
| `../Common/lean/` | the shared libraries: integral lattices (discriminant forms, Milgram's formula, theta series), formulas and their text |
| `tools/` | `referee.sh` (both ways of checking); `regen_data.sh`, `data_recipe.tsv`, `sage_env.sh` (the generated files, computed again from Borcherds' table); `stage_archive.py` (the archive); the checksums and logs of our runs; `Axioms.lean` (the axioms of the intermediate theorems) |
| `tools/g8/`, `tools/octads/` | the scripts which wrote the generated Lean files and their inputs |
| `../provenance/srg69/` | experiments of the discovery phase for the octads |
| `artifact/` | the archive after download, `artifact/srg69` with its manifest (not in git) |
| `runs/` | run outputs (not in git) |

The mass formula is a dependency: C. Lee's Lean library, ported to the present version of Lean
([our fork](https://github.com/utkuokur/formalization-of-smith-minkowski-siegel-mass-formula)).

## Build

```bash
cd lean
lake exe cache get                                  # Mathlib's compiled files (once)
lake build KovalSRG69.Conditional                   # everything but the catalogue; the mass formula library takes hours
```

The generated files come from the Zenodo archive or from `tools/regen_data.sh`; `../referee.sh srg69 download --only data`
puts them in place.  With them, `lake build` checks the whole theorem: very roughly 60 hours of one core, and 14 GB or
more for the largest files.

## How the vectors are modelled

Kovaľ takes 69 vectors of `ℝ²⁴` with Gram matrix `G = 3I + A + J`.  We need no choice of vectors: the vector `v_k` of the
vertex `k` is the column `k` of `G`, in the space of the `x ∈ ℚ^V` with `A x = 5x + (5/23)(Σx)·1` (the eigenspace of `A`
for the eigenvalue 5 together with the all-ones vector), with the form `⟨x, y⟩ = x·y/8 − 7(Σx)(Σy)/4232`.  Then
`⟨v_k, v_l⟩ = G_kl` and `⟨v_k, x⟩ = x_k`, so the dual of the lattice of the vertices is the set of the vectors of this
space with integer coordinates.
