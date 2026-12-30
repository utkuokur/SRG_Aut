# Common tools

Scripts that do not depend on the graph.  Each exists once, here.  They find their companions and the
programs in `Common/ext` from their own position; a cluster job which uses a copy of some of them names the
programs by environment variables (the header of each script lists them).

| File | Purpose |
|---|---|
| `lake_build.sh` | `lake build` for a project folder, with a bound on the number of Lean processes |
| `pb_solve.py` | one pseudo-Boolean formula: RoundingSat, VeriPB (elaboration), CakePB; writes a receipt and keeps the proof (not with `--no-proof`) |
| `cakepb_check.py` | runs CakePB on a formula and an elaborated proof and records the verdict (used by every step that checks a pseudo-Boolean formula) |
| `failed_check.py` | what happens when a step of a check fails: the evidence is kept, the check is made again (at most three times in all), and the probable cause is named; used by all scripts that run a solver or a checker (Python 3.9 or newer, as for all tools of the referee commands) |
| `archive_stream_upload.py` | a proof archive in the layout below, packed and uploaded to its Zenodo draft one part at a time (so an archive may be larger than the free disk); can be repeated after an interruption |
| `archive_repack.py` | an archive already in a Zenodo draft without some of its files: only the tar parts that change are packed again (every packed file compared with the old manifest) and replaced; manifest and summary written anew |
| `zenodo_upload.py` | upload to private Zenodo drafts with checksum comparison (`new`, `put`, `list`, `newversion`, `rm`) |
| `zenodo_records.tsv` | the list of all proof archives: record number, project, name, graph, content (the referee scripts and `zenodo_index.py` read it) |
| `python_env.sh` | the Python environment of a project's research tools; the project calls it through its own `tools/python_env.sh`, which holds the package list (srg88) |

## Layout of the proof archives

Every proof archive is one Zenodo record (`zenodo_records.tsv` lists them).  Its files start with the name of the
record: `NAME_README.txt`, `NAME_manifest.jsonl` (one line per file of the tar parts: label, tar, path, bytes,
sha256), `NAME_summary.json` (totals per label) and plain tar parts of at most 2 GB, `NAME_partNN.tar` when the
record holds one label and `NAME_LABEL_partNN.tar` when it holds several.  A label is one part of the proof (the
census, the search, the octads, ...).  Inside the parts every path is `LABEL/proofs/...` (the proofs,
zstd-compressed: `.lrat.zst`, `.pbp.zst`, `.elab.pbp.zst`), or `LABEL/receipts/...` (the receipts of the authors' runs,
as the runs wrote them: `.receipt.json` for one proof, `.receipts.jsonl` for several).  Each record unpacks into its own folder `artifact/NAME/` of the project,
which also holds its manifest: one folder per record, one manifest per folder.

| record | labels |
|---|---|
| `srg88o5_census`, `srg88o5_search` (srg88) | `census`; `search` |
| `srg69` (srg69) | `octads`, `pools` (the proofs of the two hypotheses); `lean` (the generated Lean files, which are no proofs: Lean checks them) |

## For the referee's two options

`<project>/tools/referee.sh download` and `<project>/tools/referee.sh regenerate` (see `../../REFEREE.md`, one section per
project, or `../../referee.sh` at the top) are built from these:

| File | Purpose |
|---|---|
| `referee_lib.sh` | the functions the two referee scripts share: finding the programs, the Lean checks, fetching and checking the archives, the checksums of the printed formulas, the report |
| `programs.def`, `setup_programs.sh` | the outside programs (cake_lpr, CakePB, CaDiCaL, RoundingSat, VeriPB) built from their sources at fixed versions inside a container; one launcher per program in `Common/ext/bin` |
| `zenodo_fetch.py` | download the files of a Zenodo record and compare them with Zenodo's checksums (standard Python only) |
| `archive_parts.py` | read the manifest of an archive: which tar parts hold files that are still missing, and the checksums in the format of `sha256sum` (standard Python only) |
| `zenodo_index.py` | the index record: writes the list of all proof archives (readme and JSON) from what Zenodo holds, links index and archives in both directions, and sets the title and description of every draft from the readme it holds |
| `pb_replay.py` | one pseudo-Boolean formula and one archived proof: VeriPB, CakePB, comparison with the receipt |
| `pb_replay_receipts.py` | the same for every proof that a receipts file names, in a folder of an unpacked archive |

## Third-party programs

No compiled program is kept in git.  The five outside programs (the solvers CaDiCaL and RoundingSat, the proof
elaborator VeriPB, the verified checkers cake_lpr and CakePB) are built from their published sources at fixed
versions by `setup_programs.sh` (recipe: `programs.def`) into `../ext`, which git ignores; the referee
commands run it when a program is missing.  The versions (cake_lpr 033aad5, CaDiCaL 3.0.1 and the three below)
are fixed in `programs.def`; the authors' own builds, used for the runs, are in the same folder:

| Program | Source | Commit |
|---|---|---|
| RoundingSat | https://gitlab.com/MIAOresearch/software/roundingsat | d4edbf7 |
| VeriPB (3.0.2) | https://gitlab.com/MIAOresearch/software/VeriPB | 202b3fd |
| CakePB | https://gitlab.com/MIAOresearch/software/cakepb | 438b8f8 |
