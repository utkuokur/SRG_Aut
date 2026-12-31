# Referee guide

The repository proves three theorems on strongly regular graphs: one says that a graph does not exist, two are on
automorphism groups.

| Graph | Statement | Lean theorem | Folder |
|---|---|---|---|
| srg(69,20,7,5) | there is no such graph | `KovalSRG69.not_isSRGWith_69_20_7_5` | `srg69` |
| srg(88,27,6,9) | 5 does not divide \|Aut Γ\| | `SRG88O5O11.five_not_dvd_card_aut` | `srg88o5o11` |
| srg(88,27,6,9) | 11 does not divide \|Aut Γ\| | `SRG88O5O11.eleven_not_dvd_card_aut` | `srg88o5o11` |

Each theorem is in the file `lean/<library>/Main.lean` of its folder, and is stated for graphs on an arbitrary finite
type of vertices.  This guide first describes what is the same for both projects, then each project in its own section.

## How a proof is checked

Each main theorem is proved in Lean 4 from hypotheses of one kind only: "these formulas, which Lean prints, are
unsatisfiable" (the prime 11 for srg(88,27,6,9) needs none).  Checking a theorem has three steps:

1. **Lean.**  The proof is built, and `#print axioms` of the main theorem lists `propext`, `Classical.choice`,
   `Quot.sound` and nothing else (no `native_decide`).
2. **The formulas.**  Lean prints every formula of the hypotheses itself (the programs `lean/OctadsOPB.lean` and
   `lean/PoolsDimacs.lean` for srg(69,20,7,5), `lean/Emit*.lean` for srg(88,27,6,9)); no formula is read from a file.
3. **The verdicts.**  For every formula, a verified proof checker accepts a proof of unsatisfiability:
   **cake_lpr** for formulas in conjunctive normal form (LRAT proofs), **CakePB** for pseudo-Boolean formulas
   (the solver's proof is first rewritten by VeriPB).  Both checkers are verified in HOL4 down to the machine
   code which is executed.

A referee has two options for step 3:

- **Option A, `download`:** the proofs of our runs are taken from the Zenodo archives, and the SHA-256 of every
  formula and of every proof is compared with the receipts of our runs (or with the pinned checksums of the
  formulas, `tools/formula_sha256.txt`).
- **Option B, `regenerate`:** the solvers (CaDiCaL for CNF, RoundingSat for pseudo-Boolean formulas) write new
  proofs.  Nothing is downloaded but, for srg(69,20,7,5), a published table of lattices.

## The command

Each option is one command, run from the top folder of the repository:

```bash
./referee.sh srg69 download           # option A for srg(69,20,7,5)
./referee.sh srg69 regenerate         # option B
for p in srg69 srg88o5o11; do ./referee.sh $p download; done     # option A for both projects
```

`./referee.sh PROJECT ...` runs `PROJECT/tools/referee.sh ...`.  It ends with `ALL CHECKS PASSED` or with the list
of the checks that failed.  A run can be stopped and started again: the parts that are done are skipped.
Options:

| Option | Meaning |
|---|---|
| `--sample K` | trial run: the first K proofs of each part (for the search of srg(88,27,6,9): the first K tasks); option A then downloads only the archive parts that hold them.  The Lean proof is still compiled in full (for srg(69,20,7,5) only the files of the sample); `--only PART` with another part leaves it out |
| `--only PART` | one part only; the parts of each project are listed in its section.  Lean compiles what this part needs, if it is not compiled yet; only `lean` of srg(69,20,7,5) must come after `data` |
| `--jobs N` | N proofs (or tasks) at a time; fewer when N of them do not fit in the memory the run may use (see "What is needed") |
| `--work DIR` | results and work files (default `PROJECT/runs/referee_download` or `..._regenerate`) |
| `--archive DIR` | option A: the archives unpacked in `DIR/RECORD` instead of `PROJECT/artifact/RECORD` |
| `--keep` | option B: keep the new proofs, in the folder of the results (without this option each proof is deleted once it is checked) |

The command is a convenience, not a part of what has to be trusted: every step it performs is listed in the
section of the project ("By hand") and can be run by hand, and its decisive outputs (the axioms which Lean reports,
the verdicts of the checkers) can be inspected directly.

**What is needed.**  Any x86-64 Linux with [elan](https://lean-lang.org/install) (Lean), Apptainer or Singularity,
Python 3.9 or newer (no package) and `zstd`; 24 GB of memory for srg(88,27,6,9), and at least 32 GB for
srg(69,20,7,5), where cake_lpr has a heap of 12 GB and some Lean files need up to 20 GB.  Mathlib's compiled files
and the outside programs are fetched by the command itself: cake_lpr, CaDiCaL, CakePB, RoundingSat and VeriPB are
built from their published sources at fixed versions inside a container (`Common/tools/programs.def`, 10 to 30
minutes, once).

**On a cluster.**  One run is one job on one node; the command starts no jobs of its own.  `--jobs` sets the number of
proofs at a time, and `LEAN_NUM_THREADS` the number of files which Lean compiles at a time (we took about 50 for
srg(88,27,6,9) and 60 for srg(69,20,7,5); without it, one per core, but fewer if they could not have 8 GB each, for
srg(69,20,7,5) 16 GB).  The cores, the memory and the times of our runs are in the last section.  The node needs
internet access (Lean's toolchain, Mathlib, the sources of the programs, the archives), and `git` for Mathlib; if it
has no `git`, run `lake exe cache get` in `PROJECT/lean` on the login node first.

**When a check fails.**  A check can fail although formula and proof are good, for example because the disk is full or
the container of a program does not start on a busy machine.  So a check that fails is made again, at most three times
in all and a minute apart, and its evidence is kept in the folder `failed/NAME` of the run: the step that failed, its
exit code and output, the state of the machine, the files, and a comparison of these files with those of the try that
passed.  The run lists such checks at its end with their probable causes (`Common/tools/failed_check.py`).  Another try
cannot make a wrong proof pass: a formula counts only if the verified checker accepts a proof of it.  The Lean steps
and the downloads are repeated in the same way; their outputs are in the logs of the run.

**Memory.**  Each project's section says how much memory one proof (or task) needs; the command runs at most as
many at a time as fit in the memory it may use, the limit of a cluster job (its `--mem`) or else the machine's
memory, and lowers `--jobs` with a note if needed (`REFEREE_MEM_MIB=N` sets the memory to N MiB).  CakePB reserves
a fixed heap when it starts; a proof for which this heap is too small ("CakeML heap space exhausted") is checked
again with twice the heap, up to 64 GB (`CAKE_HEAP_MAX_MIB`), and of the jobs of one machine only one runs with
an enlarged heap at a time (`Common/tools/cakepb_check.py`).  cake_lpr gets a heap of 12 GB for the six formulas of
srg(69,20,7,5), which is enough for each of them.  The size of the heap only limits what a checker can hold: a larger
heap cannot make a wrong proof pass.

## What you must trust, and what you can check

| Element | Grade | Check |
|---|---|---|
| The Lean statements say what the paper claims | referee reads | the two files `Main.lean` and the definitions they use |
| Lean kernel and Mathlib | standard | the Lean build succeeds |
| The bytes Lean prints are the bytes the checkers read | small | the checkers are given the files Lean printed; option A also compares their SHA-256 with the receipts or the pins |
| The printed text is the formula of the hypothesis | small | proved in Lean: reading the text back gives the formula (`GraphCert.Dimacs.parseDimacs_serializeDimacs` for CNF, `GraphCert.PB.parseOpb_serialize` for pseudo-Boolean formulas); left to compare by reading: the checkers read the two formats as `parseDimacs` and `parseOpb` do, and Lean runs its printers as defined |
| `CNF.Unsat` and `PBUnsat` mean "unsatisfiable" | referee reads | two short definitions (`Common/lean/GraphCert/SAT/CNF.lean`, `Common/lean/GraphCert/PB/Semantics.lean`); proved in Lean: they agree with definitions that are not ours, that of Lean's standard library (`GraphCert.Sat.CNF.unsat_iff_std`) and that of the project PB-Catcher for the printed text (`GraphCert.PB.pbUnsat_of_opbUnsat`, `GraphCert.PB.opbUnsat_of_pbUnsat`) |
| No formula is left out | small | the lists of formulas are part of the statements, and the Lean kernel shows that they leave no case out; what has to be verified is counted from what Lean printed, never from the archive (for srg(69,20,7,5) formula by formula, for srg(88,27,6,9) task by task) |
| The verdicts of cake_lpr and CakePB | **must re-run** | either option |
| HOL4/CakeML soundness of the two checkers | tiny | built from their published sources (cake_lpr from upstream `cake_lpr.S`, compared with the SHA-256 its authors publish) |
| CaDiCaL, RoundingSat, VeriPB | none | they only write the proofs that the checkers check |

## The archives

The proofs are in three Zenodo records; the index record
[doi:10.5281/zenodo.24568861](https://doi.org/10.5281/zenodo.24568861) lists them (the list for programs:
`Common/tools/zenodo_records.tsv`).  Each record has a readme, a manifest with the SHA-256 of every file, and plain
tar parts of at most 2 GB.  Each record unpacks into its own folder `PROJECT/artifact/RECORD/`, which also holds its
manifest (the layout: `Common/tools/README.md`).  Option A fetches the tar parts it needs (all of them in a full
run; for a trial run only those with the files of the sample), compares each part with Zenodo's checksum and every
unpacked file with the manifest.

## srg(69,20,7,5)

Folder `srg69`; the paths in this section are relative to it.

**Claim** (`KovalSRG69.not_isSRGWith_69_20_7_5`, `srg69/lean/KovalSRG69/Main.lean`).  There is no strongly regular
graph with parameters (69, 20, 7, 5).  This is a theorem of A. Kovaľ (preprint,
[doi:10.5281/zenodo.23222946](https://doi.org/10.5281/zenodo.23222946), version 1.1 of 7 October 2026).  The
formalization follows this proof; where the preprint uses results from the literature or computations outside a proof
assistant, it has proofs in Lean, or formulas for the verified checkers (`README.md` lists the differences).

The 69 vertices give 69 vectors of norm 4 in a lattice of rank 24, and a maximal even overlattice `N` of it is
unimodular or lies in the genus `G8` of determinant 8.  Lean excludes each case:

- `N` unimodular without roots (the Leech lattice): by its theta series, in Lean alone;
- `N` unimodular with roots: by Venkov's theorem the vertices become 69 octads of the Golay code which form a
  2-(24, 8, 7) design; Lean splits this case into 186 formulas, which the hypothesis `hpb` excludes;
- `N` in `G8`: by Borcherds' catalogue of the 665 odd unimodular lattices of rank 25.  The Smith–Minkowski–Siegel mass
  formula shows that the catalogue is complete.  For each lattice the Lean kernel checks a bound on the order of its
  automorphism group, and that no graph can come from it, except for 1,821 cases, which form six classes.  They give
  six formulas, which the hypothesis `hcnf` excludes.

The theorem has two hypotheses, one for each checker: every formula of the list `pbFormulas` is unsatisfiable (`hpb`),
and every formula of the list `cnfFormulas` is unsatisfiable (`hcnf`).

| Hypothesis | List in Lean | Formulas | Checker | Lean prints them with |
|---|---|---|---|---|
| `hpb` | `pbFormulas` (`Conditional.lean`; the formulas are defined in `Octads/Formulas.lean`) | 186: `compS`, `compO_r` (r < 5), `case_i` (i < 180) | CakePB | `octadsopb`, the Lean program `OctadsOPB.lean` compiled |
| `hcnf` | `cnfFormulas` (`Conditional.lean`; the formulas are defined in `Det8/PoolData.lean` and `Det8/PoolCNF.lean`) | 6: `p004`, `p010`, `p063`, `p072`, `p187`, `p434` | cake_lpr | `poolscnf`, the Lean program `PoolsDimacs.lean` compiled |

Lean proves that nothing is left out: the 180 cases by words of generators of the group M24, the six formulas by a
kernel check of every lattice of the catalogue.  The files to read with `Main.lean` are these two definitions.

**The generated Lean files.**  The checks of the 665 lattices are 1,384 generated Lean files (1.1 GB,
`lean/KovalSRG69/Catalogue/{Rows,Facts}`), which `Main.lean` imports: tables of integers and theorems proved by
`decide +kernel`.  They are too large for git.  Nothing in them has to be trusted: Lean checks every entry, and the
statement of the theorem does not refer to them, so a wrong file can make the build fail but cannot make it pass.
Option A takes them from the archive, option B computes them again.

| Part (`--only`) | What | Option A | Option B |
|---|---|---|---|
| `data` | the generated Lean files | unpacks the archived files: minutes | computes them from Borcherds' table: a minute to a few hours for one lattice, up to 8 GB per search |
| `lean` | the Lean proof with every generated file | very roughly 60 CPU-hours: most files take a few minutes and 5 to 11 GB, the largest 20 GB (`Hosts664`), the slowest 1.5 hours (`Row664`); the files of 13 lattices (0, 24, 82, 160, 272, 349, 431, 482, 519, 522, 554, 590, 592), whose vectors are enumerated up to norm 4, take about 20 minutes to an hour | the same |
| `octads` | the 186 formulas of `hpb` | VeriPB and CakePB: half an hour on one core | RoundingSat too: 1.7 hours on one core |
| `pools` | the 6 formulas of `hcnf` | cake_lpr, up to a minute each, with a heap of 12 GB | CaDiCaL too, up to 26 minutes for a formula (`p434`) |

The part `lean` comes after `data`; `octads` and `pools` need neither.  A trial run (`--sample K`) takes the lattices 1
to K of the catalogue, the first K formulas of each kind of `hpb` and the first K of `hcnf`; it does not compile the
main theorem, which imports the files of all lattices.

**Option B, the part `data`** (`tools/regen_data.sh`).  Borcherds' table comes from Kovaľ's code archive (Zenodo
record 23017034, SHA-256 pinned); its 665 orders must give the tracked file `Catalogue/Orders.lean` byte for byte.
Then follow a certificate for the order of the automorphism group of each lattice (`tools/g8/chains.py`; for 56
lattices the searches of `tools/data_recipe.tsv`), the vectors which could come from a graph (`tools/g8/hosts`), and
the classes of the 1,821 remaining cases (`tools/g8/pools`), from which `Det8/PoolData.lean` must come out byte for
byte, since it defines the formulas of `hcnf`.  Last, `tools/g8/generate_all.sh` writes the Lean files.  These scripts
need Sage (PARI, GAP) and nauty; `tools/sage_env.sh` builds this environment from the exact package list of the
authors' run (5 GB).  A search with a time limit can find another certificate on another machine.  This is no failure,
since Lean checks whatever is found; the command reports how many files equal those of the authors' run
(`tools/generated_sha256.txt`).

**The archive.**  One record:

| Record | Content | Size |
|---|---|---|
| `srg69` (25776838) | `lean/KovalSRG69/Catalogue/{Rows,Facts}/NAME.lean.zst`: the generated Lean files, and `lean/receipts/generated.sha256`; `octads/proofs/NAME.pbp.zst`: the 186 solver proofs of `hpb`, and `octads/receipts/octads.receipts.jsonl`; `pools/proofs/NAME.lrat.zst`: the 6 solver proofs of `hcnf`, and `pools/receipts/pools.receipts.jsonl` (SHA-256 of formulas and proofs, the verdicts of the authors' run) | 1.4 GB |

`tools/stage_archive.py` packed it from the files of our runs; option B with `--keep` packs an archive of the same
form in the folder of its results.  A full run of either option needs about 60 GB of disk.

**By hand**, from the folder `srg69`:

```bash
../Common/tools/setup_programs.sh                  # the programs (once), in ../Common/ext/bin

# Lean (needs the generated files, from the archive or from option B)
(cd lean && lake exe cache get)
../Common/tools/lake_build.sh .                    # the library with every generated file: very roughly 60 CPU-hours
printf 'import KovalSRG69.Main\n#print axioms KovalSRG69.not_isSRGWith_69_20_7_5\n' | (cd lean && lake env lean --stdin)
# expect: [propext, Classical.choice, Quot.sound]

# the formulas, printed by Lean
(cd lean && lake exe octadsopb /tmp/f/octads)      # 186 files NAME.opb
(cd lean && lake exe poolscnf /tmp/f/pools p010)   # one of the six, p010.cnf (each up to 1 GB)
P=$PWD/tools/formula_sha256.txt; (cd /tmp/f && sha256sum -c --ignore-missing "$P")     # the pinned checksums

# hpb, one formula
python3 ../Common/tools/pb_replay.py /tmp/f/octads/case_0.opb artifact/srg69/octads/proofs/case_0.pbp.zst     # option A
python3 ../Common/tools/pb_solve.py /tmp/f/octads/case_0.opb /tmp/out case_0                                  # option B

# hcnf, one formula
zstd -d artifact/srg69/pools/proofs/p010.lrat.zst -o /tmp/p010.lrat                                           # option A
../Common/ext/bin/cadical -q --lrat --no-binary /tmp/f/pools/p010.cnf /tmp/p010.lrat                          # option B
../Common/ext/bin/cake_lpr /tmp/f/pools/p010.cnf /tmp/p010.lrat --CML_HEAP_SIZE=12000   # expect: s VERIFIED UNSAT
```

**What wrote the generated Lean files.**  None of these scripts has to be trusted.

| Lean files (in `lean/KovalSRG69/`) | written by (in `tools/g8/`) | from |
|---|---|---|
| `Catalogue/Rows/RowNNN.lean` (665) | `emit_row.py` | the certificate of the lattice (`chains.py`, `search/`) |
| `Catalogue/Rows/HostsNNN.lean` (663) | `hosts/emit_hosts.py` | `hosts/hosts.py` |
| `Catalogue/Rows/PoolsNNN.lean` (7) | `pools/emit_poolrows.py` | `pools/orbits.py`, `pools/classes.py` |
| `Catalogue/Rows/AutLowerNNN.lean` (13) | `emit_autlower.py` | Borcherds' table |
| `Catalogue/Facts/*.lean` (36) | `emit_facts.py` | the files above |
| `Det8/PoolData.lean` (tracked) | `pools/emit_pooldata.py` | `pools/classes.py`, `pools/duals.py` |
| `Catalogue/Orders.lean` (tracked) | `emit_orders.py` | Borcherds' table |
| `Octads/Data/`, `Octads/Check/` (tracked) | `../octads/emit_lean.py` | `../octads/gen_data.py` |

**What else the proof uses.**  The mass formula comes from the Lean library of Chul-hee Lee, in our port to the
present version of Lean; Lake fetches it from GitHub at a fixed commit and compiles it from its sources.  The
uniqueness of the binary Golay code comes from the Sphere-Packing project (`lean/SpherePacking`).

## srg(88,27,6,9), orders 5 and 11

Folder `srg88o5o11`; the paths in this section are relative to it.

**Claim** (two theorems of `srg88o5o11/lean/SRG88O5O11/Main.lean`).  For every
strongly regular graph Γ with parameters (88, 27, 6, 9), neither 5 nor 11 divides \|Aut Γ\|.  The two primes are
established in different ways:

- **Order 11: Lean alone.**  `SRG88O5O11.eleven_not_dvd_card_aut` has no hypothesis.  Every finite computation is a
  Lean program whose soundness is proved in Lean and which the Lean kernel itself evaluates (`decide +kernel`).  No
  solver, no checker outside Lean, no data to download: building the project is the whole verification, and both
  options do the same thing.
- **Order 5: Lean and CakePB.**  `SRG88O5O11.five_not_dvd_card_aut` is proved in Lean from one
  hypothesis on formulas, checked by CakePB: every formula of the list `pbFormulas` is unsatisfiable (`hpb`, 75,523
  formulas).  The list has two parts:

| Part | Formulas | What they establish | Lean prints them with |
|---|---|---|---|
| `censusFormulas` | 12 + 180 | the census of orbit matrices, cases `⟨6⟩ ⊕ E_8` and `A_2 ⊕ E_7` | `lean/EmitCensusE8.lean`, `lean/EmitCensusA2E7.lean` |
| `searchFormulas` | 75,331 | no configuration of 17 vectors in any of the seven class lattices | `emitconfsearch`, the Lean program `lean/EmitConfSearch.lean` compiled |

The file to read with `Main.lean` is `Certificates.lean`, which defines the list and its two parts.

| | Option A | Option B |
|---|---|---|
| Proofs of the 192 census formulas | the archived solver proofs; VeriPB rewrites them, CakePB checks | RoundingSat solves again; VeriPB, CakePB |
| Proofs of the 75,331 search formulas | the archived proofs (the files CakePB read); CakePB checks | RoundingSat solves again; VeriPB, CakePB |
| Downloaded | the two archives, 54 GB | nothing |
| Time, census | a few hours on one core | about 6 hours on one core (measured) |
| Time, search | about as long as option B | about 190 core-hours (measured on a cluster: 2 h 20 min with 80 tasks at a time) |
| Time, everything (Lean, census, search) | 8.9 h on 64 cores | 6.8 h on 64 cores |

Parts (`--only`): `lean`, `census`, `search`.  A search task needs up to 8 GB of memory, and the Lean build 20 GB
of disk.  The search costs almost the same in both options: its 75,331 formulas are 1,068 GB of text, so they are
not stored; the emitter writes them again, a few at a time, and that is most of the work in either option.

**The archives.**  Two records:

| Record | Content | Size |
|---|---|---|
| `srg88o5_census` (24512025) | `census/proofs/NAME.pbp.zst` and `census/receipts/NAME.receipt.json`: for each of the 192 census formulas the solver's proof and its receipt (SHA-256 of the formula and of the proof, the verdicts of the authors' run) | 7.5 GB |
| `srg88o5_search` (24512004) | `search/proofs/cC/NAME.elab.pbp.zst`: for each of the 75,331 search formulas the proof after VeriPB's rewriting, the file CakePB read; `search/receipts/cC/TAG.receipts.jsonl`: one receipt per formula of a task (SHA-256 of the formula and of the proof, sizes, times, verdicts) | 46.5 GB |

A full run of option A needs about 60 GB of disk.

**By hand**, from the folder `srg88o5o11`:

```bash
../Common/tools/setup_programs.sh                 # the programs (once), in ../Common/ext/bin

# Lean, both primes.  For order 11 this is the complete verification.
(cd lean && lake exe cache get && lake build)   # the library without the computations
tools/build_kernel.sh && tools/build_kernel_census.sh         # order 11: the kernel computations, about 4 core-hours
tools/build_order5.sh            # order 5: the generated data, then Order5
(cd lean && lake build SRG88O5O11.Main)
# expect, for 'SRG88O5O11.eleven_not_dvd_card_aut' and for 'SRG88O5O11.five_not_dvd_card_aut': depends on axioms:
#         [propext, Classical.choice, Quot.sound]

# the census formulas, printed by Lean
(cd lean && lake env lean --run EmitCensusE8.lean  /tmp/census/E8_6)   # 12 formulas
(cd lean && lake env lean --run EmitCensusA2E7.lean /tmp/census/A2E7)   # 180 formulas
# option A, one formula: the archived proof against the formula Lean printed
python3 ../Common/tools/pb_replay.py /tmp/census/A2E7/Rep1_0_0.full.opb artifact/srg88o5_census/census/proofs/Rep1_0_0.pbp.zst
# option B, one formula: solve, rewrite the proof, check it
python3 ../Common/tools/pb_solve.py /tmp/census/A2E7/Rep1_0_0.full.opb /tmp/census/out Rep1_0_0

# the search: one task = class C, representative V, census matrices A .. B-1 (288 tasks)
(cd lean && lake build emitconfsearch)
SEARCH_RUN=artifact/srg88o5_search/search tools/srg88/hpc_search/replay_task.sh 1 0 96 108      # option A
SEARCH_ROOT=/tmp/search SEARCH_EMIT=lean/.lake/build/bin/emitconfsearch \
  RS=../Common/ext/bin/roundingsat VP=../Common/ext/bin/veripb CAKEPB=../Common/ext/bin/cake_pb \
  tools/srg88/hpc_search/solve_task.sh 1 0 96 108                                 # option B
```

On a cluster the tasks of option B run as an array job (`tools/srg88/hpc_search/solve.slurm`); the report of the
authors' run is `../provenance/srg88o5o11/search_run_2026-11-17.md`.

## The authors' runs

**The full runs.**  Before the paper was submitted, both options were run in full for both projects on the tag of this
repository which the paper names, each run in its own fresh copy on a cluster, with the commands of this guide.  The
paper has a table of these four runs.

**What a full run costs.**  Earlier full runs for srg(88,27,6,9), which also ended with `ALL CHECKS PASSED`, took the
following times on the cluster of TU Bergakademie Freiberg, everything included (the build of the programs, the Lean
proof and, in option A, the downloads).  For srg(69,20,7,5), the first full runs are those of the paper.

| Project | Option | Job (cores, memory) | `--jobs` | Time |
|---|---|---|---|---|
| srg(88,27,6,9) | A | 64, 700 GB | 64 | 8.9 h |
| srg(88,27,6,9) | B | 64, 700 GB | 64 | 6.8 h |

**The runs that wrote the archived proofs.**  srg(69,20,7,5) on 29 and 30 December 2026 on a PC (186 of 186 formulas of
`hpb` and 6 of 6 of `hcnf` verified); srg(88,27,6,9) in November 2026 (75,331 of 75,331 formulas of the search and 192 of
192 of the census; reports in `provenance/srg88o5o11`).
