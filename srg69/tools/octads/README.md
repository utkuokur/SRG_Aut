# No 2-(24, 8, 7) design of octads (the input `NoOctadFamily`)

`NoOctadFamily` in `KovalSRG69/RootHost.lean` asks: no 69 octads of the Golay code form a 2-(24, 8, 7)
design (this is how the 69 vertices sit in a Niemeier lattice with roots, by Venkov's theorem).
Kovaľ cites Brouwer and Calderbank, *An Erdős–Ko–Rado theorem for regular intersecting families of
octads*, Graphs Combin. 2 (1986) 309–316, whose text we could not obtain.  This folder contains an
independent proof: a hand reduction (below) and a computer search whose 180 cases are refuted by
RoundingSat with proof logging; VeriPB elaborates the proofs, and the verified checker CakePB checks them.

**In Lean the argument is complete:** `KovalSRG69.not_isSRGWith_69_20_7_5` has the hypothesis `hpb` that 186
formulas are unsatisfiable (`compS`, `compO r` for `r < 5`, `caseFormula c` for the 180 cases), defined in
`lean/KovalSRG69/Octads/Formulas.lean`; the case split behind them (the words of permutations, the representatives,
the translations) is checked by the kernel (`lean/KovalSRG69/Octads/Data/`, `Check/`, `decide +kernel`).  The
compiled Lean program `octadsopb` prints the formulas, and `tools/referee.sh` (part `octads`) refutes them with
RoundingSat, elaborates the proofs with VeriPB and checks them with CakePB; `tools/octads_certified.log` is the log of
our first run (2026-12-26, all 186 verified, about 1.7 h).  Levels 1 and 2 have the 35 bisections and the 70 tetrads
of `B₀` as variables (`compS`: 35 variables, 0.5 s; `compO r`: 70, 0.3 s); with the octads as variables RoundingSat did
not finish `compS` in 13 minutes.

The scripts of this folder write the Lean data; their steps are listed at the top of `octads.py`.  An independent run
on formulas written by Python, in the coordinates of the quadratic-residue code, also refuted all 180 cases with
CakePB; it and the experiments are in `../../../provenance/srg69/research_tools/octads`.

## Notation

`C` is the Golay code (the extended quadratic-residue code, coordinates `0..22, ∞ = 23`), `F` a set
of 69 octads forming a 2-(24, 8, 7) design: every point lies in 23 blocks and every pair in 7.  For
a set `y`, `f̂(y) = Σ_{B ∈ F} (−1)^{|B ∩ y|}`; it depends only on the coset `y + C`, since blocks are
codewords and `C` is self-dual.  For a triple `T`, `t(T)` is the number of blocks containing it.
For a sextet `σ` (six tetrads, any two forming an octad) `e(σ)` is the number of blocks that are
unions of two of its tetrads; for a tetrad `x`, `s(x)` is the number of blocks containing `x` and
`m₃(x)` the number meeting `x` in exactly 3 points.

## Hand reduction

1. **Intersections.**  For any octad `O`, `Σ_B |O ∩ B| = 8·23 = 184` and
   `Σ_B |O ∩ B|² = 8·23 + 56·7 = 576`, and distinct octads meet in 0, 2 or 4 points.  Solving:
   a block meets the others in 4 (20 times) or 2 (48 times), never 0; an octad outside `F` is
   disjoint from exactly 3 blocks and meets 26 in four points.  (So `F` is intersecting and its
   block graph is an srg(69, 20, 7, 5).)

2. **Sextets.**  An octad meets the tetrads of a sextet as `(4,4,0,0,0,0)`, `(2,2,2,2,0,0)` or
   `(3,1,1,1,1,1)`.  Counting pairs inside a tetrad and summing over the sextet gives
   `Σ_{x ∈ σ} m₃(x) = 8 e(σ) + 24`.  Inclusion–exclusion gives `f̂(x) = 53 − 8 Σ_{T ⊂ x} t(T) + 16 s(x)`,
   and `f̂` is constant on the six tetrads of `σ` (they differ by codewords).  Together:
   `m₃(x) = 2 e(σ) + 4 − 2 s(x)` and `f̂(σ) = 21 − 16 e(σ)`; likewise `f̂(T) = 15 − 8 t(T)`,
   `f̂` of a pair is 5, of a point 23.

3. **Cubic identities.**  Summing characters over the 4096 cosets,
   `#{(B, B′, B″) ∈ F³ : B + B′ + B″ = c} = 4096⁻¹ Σ_y f̂(y)³ (−1)^{y·c}` for `c ∈ C`.  For `c = 0`
   the left side is `6 n_T`, where `n_T` counts sextets containing three blocks `a∪b, a∪c, b∪c`;
   for `c` the all-ones word it is 0 (three disjoint blocks).  With `Σ t = 3864`, `Σ t² = 9384`,
   `Σ e = 2415`, `Σ e² = 3795` the two identities give `Σ_σ e(σ)³ = 6555 − 3 n_T`, while
   `Σ e³ = 6555 + 6 Q₄ + 6 n_T` with `Q₄` the number of triples of blocks through a common tetrad.
   Hence `Q₄ = n_T = 0`: **every sextet contains at most two blocks, and two such share a tetrad**;
   every tetrad lies in at most two blocks.  (Checked with exact arithmetic.)

4. **Neighbourhood of a block `B`.**  Its 20 neighbours meet `B` in 20 distinct tetrads, the set
   `𝒜`, at most one from each complementary pair.  By 2, for every tetrad `x ⊂ B`,
   `#{a ∈ 𝒜 : |a ∩ x| = 3} = 4 + 2·[B ∖ x ∈ 𝒜]`.  The complement `K` of `B` is an affine 4-space
   over GF(2) whose hyperplanes are the 30 octads in `K`; the neighbour through `a` is `a ∪ π_a`
   with `π_a` one of the four parallel planes of `sextet(a)` in `K`.  An octad `H ⊂ K` is disjoint
   from `B`, so it is outside `F` and disjoint from exactly 3 blocks.  These are hyperplanes of the
   16-point complement of `H` which pairwise meet, hence pairwise meet in 4 points: the two besides
   `B` are neighbours of `B`, and a neighbour `a ∪ π_a` is disjoint from `H` exactly when
   `π_a ⊂ K ∖ H`.  So every hyperplane of `K` contains exactly two of the planes `π_a`, and each of
   the 15 parallel classes of hyperplanes contains exactly 4 of the 20 directions of `𝒜`.

## The search

Fix `B₀` (M24 is transitive on octads).  The direction sets satisfying 4 are 5320, in 5 orbits of
the stabilizer `2⁴:A₈` of `B₀` (sizes 28, 420, 672, 840, 3360).  The families `𝒜` satisfying the
condition of 4 number 1044, 620, 624, 574, 572 for the five representatives, in 7, 19, 30, 102, 22
orbits of the stabilizer of the direction set: 180 cases.  In each case the model has the design
equations, the facts 1–3 as linear constraints, `B₀ ∈ F`, exactly one block `a ∪ π` for `a ∈ 𝒜`
and none for the other tetrads of `B₀`, and one plane fixed (the translations of `K` fix `B₀`
pointwise and permute the four parallel planes of a direction transitively).  M24 is generated by
`x ↦ x + 1`, `x ↦ 2x`, `x ↦ −1/x` and Conway's `δ`; the script checks that they preserve the code
and that the group has order 244823040.

Without the derived constraints of 1–3 the solver does not finish a case in 10 minutes; with them,
a case takes seconds to a minute.
