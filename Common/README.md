# Common: what the two projects share

| Folder | Content |
|---|---|
| `lean/` | the Lean libraries `GraphCert` and `IntegralLattices` (described below), and one file of the project PB-Catcher (`PBCatcher/`); the projects require them by the path `../../Common/lean` |
| `tools/` | scripts that do not depend on the graph: see [tools/README.md](tools/README.md) |
| `ext/` | the five outside programs (CaDiCaL, RoundingSat, VeriPB, cake_lpr, CakePB), built by `tools/setup_programs.sh`; not in git |

## The Lean library GraphCert

Shared Lean infrastructure for the projects `KovalSRG69` and `SRG88O5O11`.  The library contains only what does not
depend on the parameters of a graph:

- transport of `SimpleGraph.IsSRGWith` across graph isomorphisms, and the bound `max λ μ` on common
  neighbours and on the fixed neighbours of a moved vertex (`StronglyRegular.lean`);
- the automorphisms of a graph as permutations of its vertices, and Cauchy's theorem for them (`Automorphism.lean`);
- the strata of an automorphism of prime order by its number of fixed vertices (`Strata.lean`: `phi`,
  the fixed-point congruence `card_filter_fixed_modEq`, `ExcludesStratum`), and the number `adjCount`
  of vertices adjacent to their image;
- the trace of an idempotent matrix over a field is its rank (`LinearAlgebra.lean`);
- formulas in conjunctive normal form (`GraphCert/SAT`): the definitions, taken over from Lean 4.30 (`CNF.lean`),
  the proof that "unsatisfiable" agrees with the definition in the standard library of the present version
  (`StdCNF.lean`), and the DIMACS text with a parser that reads it back (`Dimacs.lean`, `DimacsParse.lean`);
- pseudo-Boolean formulas (`GraphCert/PB`): the constraints and their OPB
  text (`Syntax.lean`, without Mathlib, so that the compiled printing programs
  can use it), the one definition of "unsatisfiable" behind every CakePB
  certificate of the repository (`Semantics.lean`: `GraphCert.PB.PBUnsat`),
  a parser that reads the text back (`OpbParse.lean`), and the
  proof that "unsatisfiable" agrees with the definition of the project PB-Catcher
  applied to the printed text (`OpbSpec.lean`; that definition is the one file in
  `lean/PBCatcher`, copied unchanged, see the README there).  `KovalSRG69` writes its formulas in this form,
  `SRG88O5O11` converts its instances into it (`SRG88K.toPB`).

Project-specific graph parameters, encoders, certificate hashes and replay
scripts are in the projects.

## The Lean library IntegralLattices

The theory of integral lattices which the projects `KovalSRG69` and `SRG88O5O11` share (118 files; it
imports Mathlib only).  A lattice is a `ℤ`-submodule of a rational vector space with a bilinear form.

- the dual, the discriminant group `L#/L` and its quadratic form with values in `ℚ/ℤ`; even
  overlattices and gluing; maximal even lattices;
- the classification of the anisotropic quadratic forms on groups killed by 4, Gauss sums and the
  Milgram identity (`IntegralLattices.milgram`);
- the roots (vectors of norm 2) of a positive integral lattice: root system, simple roots, the diagrams
  `A_n`, `D_n`, `E_6`, `E_7`, `E_8` with their numbers of roots;
- the lattices `A_2`, `D_n`, `E_8`, `D_16⁺` in coordinates (`E_8` also in doubled coordinates); the signed
  permutations of the coordinates (`SignedPerm.lean`) and the automorphisms of `E_8`, `E_8 ⊕ E_8` and `D_16⁺`
  which they and the reflections give;
- theta series as modular forms, and with them: an even unimodular lattice of rank 16 has 480 roots and
  is `E_8 ⊕ E_8` or `D_16⁺`.

The statements are in namespaces below `IntegralLattices`, as a rule one per file.  Statements about
one of the graphs are not here but in the project of that graph.

