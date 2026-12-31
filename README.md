# SRG_Aut: three machine-checked results on putative strongly regular graphs

The proofs behind the paper "Computational Progress on Unknown SRGs" by Joshua Cooper and Utku Okur
([doi:10.5281/zenodo.25832068](https://doi.org/10.5281/zenodo.25832068)): the Lean sources, the programs which check
the results, and research tools of the discovery phase.  One result is A. Kovaľ's theorem that there is no strongly
regular graph with parameters (69, 20, 7, 5).  The other two say, for a strongly regular graph with parameters
(88, 27, 6, 9), whose existence is open, that neither 5 nor 11 divides the order of its automorphism group.

| Result | Folder | Lean theorem | Verified checker for the external proofs |
|---|---|---|---|
| srg(69,20,7,5) does not exist | `srg69/` | `KovalSRG69.not_isSRGWith_69_20_7_5` | cake_lpr, CakePB |
| srg(88,27,6,9): 5 does not divide \|Aut\| | `srg88o5o11/` | `SRG88O5O11.five_not_dvd_card_aut` | CakePB |
| srg(88,27,6,9): 11 does not divide \|Aut\| | `srg88o5o11/` | `SRG88O5O11.eleven_not_dvd_card_aut` | none needed |

`Common/` holds what the two project folders share:
the Lean libraries `GraphCert` and `IntegralLattices` (`Common/lean`), the shared scripts (`Common/tools`) and, not in git, the
third-party programs (`Common/ext`).

## How the results are established

Each main theorem is checked by the Lean 4 kernel and depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.  Computations outside Lean enter only as hypotheses of the form
"this formula is unsatisfiable", for formulas that Lean itself prints; every such formula has a solver
proof accepted by a formally verified proof checker (cake_lpr for CNF formulas, CakePB for
pseudo-Boolean formulas).  The proof files are archived on Zenodo, not in this repository.

Each folder has its own README.  The guide for referees is [REFEREE.md](REFEREE.md): what is the same for the
two projects, then one section per project.

## Checking the results

A referee has two options for each project, and each is one command:

```bash
./referee.sh srg88o5o11 download      # option A: take the archived proofs and check every one of them
./referee.sh srg88o5o11 regenerate    # option B: produce every proof again and check the new ones
```

(likewise `srg69`).  Both options build the Lean proof, let Lean print every formula, and accept a
formula only on the verdict of a verified checker.  With `--sample K` a trial run checks only the first K proofs of
each part.  The guide says what each option costs.

The archived proofs take about 55 GB and are spread over three Zenodo records.  One small record lists them all, with
their content and sizes: the index record [doi:10.5281/zenodo.24568861](https://doi.org/10.5281/zenodo.24568861)
(written by `Common/tools/zenodo_index.py`).

## Layout

```
srg69/, srg88o5o11/
                the two projects: Lean sources, tools and a README each
REFEREE.md      the guide for referees: the two options, what is trusted, and one section per project
blueprint/      the blueprint: the proofs in words, every important statement linked to its Lean version;
                blueprint/build.sh makes the PDF and the web version with the dependency graph
provenance/     not needed to check the results: research tools of the discovery phase and reports of runs
Common/lean/    the shared Lean libraries GraphCert and IntegralLattices, and one file of the project PB-Catcher
Common/tools/   scripts that do not depend on the graph (see Common/tools/README.md)
Common/ext/     the outside programs, built from their sources by Common/tools/setup_programs.sh (not in git)
```

* Each of `srg69/lean`, `srg88o5o11/lean` and `Common/lean` is a Lake project.  The first two find the shared
  libraries by the relative path `../../Common/lean`, and all three use the same Lean toolchain and the same
  Mathlib revision.
* The scripts locate the repository from their own position, so the repository can be cloned or moved anywhere.
  On a cluster, where a run uses a flat copy of the tools, the programs are named by environment variables.
* The outside programs (the solvers CaDiCaL and RoundingSat, the proof elaborator VeriPB, the verified checkers
  cake_lpr and CakePB) are built from their published sources at fixed versions into `Common/ext/` by
  `Common/tools/setup_programs.sh` (versions: [Common/tools/README.md](Common/tools/README.md)); the referee
  commands run it when a program is missing.  They are needed to produce or re-check proofs, not to build the
  Lean proofs.
* **Artifacts are not in git.**  The `artifact` folders hold what is archived on Zenodo, one folder per record
  with the record's manifest: proofs, checksum lists and the receipts of the authors' runs.  Nothing inside them
  is in git; the scripts that work on them are in the `tools` folders.
* **Generated Lean files of `srg69` are not in git** (`lean/KovalSRG69/Catalogue/{Rows,Facts}`, 1,384 files, 1.1 GB):
  tables of the 665 lattices of a catalogue, every entry of which the Lean kernel checks.  They are in the record
  `srg69`, and `srg69/tools/regen_data.sh` computes them again.

## History

The projects and the shared library began as repositories of their own and were merged in November and December 2026.
Two former projects are not a part of this repository any more:

* a strongly regular graph with parameters (69, 20, 7, 5) has no automorphism of order 3: replaced by the
  non-existence of the graph;
* a strongly regular graph with parameters (99, 14, 1, 2) has no automorphism of order 7: public as
  https://github.com/utkuokur/ConwayO7.  A. Machuca has formalized the same theorem in Lean
  ([doi:10.5281/zenodo.23307118](https://doi.org/10.5281/zenodo.23307118)).

## Licence

Apache License, Version 2.0: see [LICENSE](LICENSE).  The licence covers the Lean sources, tools, scripts and
texts of this repository.  Three parts of the Lean sources were taken over from other projects, all under the same
licence and with the notices of their authors:

* `srg88o5o11/lean/SpherePacking` and `srg69/lean/SpherePacking`: from the formalisation of the sphere packing problem
  in dimension 24 (https://github.com/math-inc/Sphere-Packing-Lean), for the uniqueness of the Leech lattice and of
  the binary Golay code;
* `Common/lean/PBCatcher`: one file of PB-Catcher (https://github.com/leansolving/pb-catcher, by Stefan Szeider), an
  independent definition of an unsatisfiable pseudo-Boolean formula, with which ours is compared;
* `Common/lean/GraphCert/SAT/CNF.lean`: the definitions of formulas in conjunctive normal form of Lean 4.30.

Lake fetches two libraries which are not part of the repository: Mathlib and, for `srg69`, the formalisation of the
Smith–Minkowski–Siegel mass formula by Chul-hee Lee (Apache License 2.0), in our port to the present version of Lean
(https://github.com/utkuokur/formalization-of-smith-minkowski-siegel-mass-formula).

The third-party programs which the checks use are not part of it: they are built
from their published sources (`Common/tools/setup_programs.sh`) and remain under the licences of their authors.
