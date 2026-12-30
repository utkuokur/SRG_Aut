# Provenance of srg(88,27,6,9): research tools and reports of the runs

**Not needed to check the proof.**

## Research tools

| Path in `research_tools/` | Content |
|---|---|
| `strata.py`, `model.py`, `row_cubes.py` | the possible numbers of fixed vertices, and the first formulations of the search |
| `census_lattice/` | the first census of the orbit matrices of order 5, by lattice |
| `census_parent/` | the census in the parent lattices without assuming a genus (determinants 30 and 150), with a positive control |
| `lattice5/` | the lattice route of order 5: which lattices can occur, their masses, the search of every lattice, a cross-check with Niemeier lattices, a positive control |
| `leech/` | the Leech lattice: its automorphism group, orbits on tuples, stabilisers |

Each subfolder has its README.  The scripts which write Lean data are in `srg88o5o11/tools/srg88`; some of the tools
here import from there.  Their Python environment, `srg88o5o11/.venv`, is built by
`srg88o5o11/tools/python_env.sh`, where the packages are listed.

## Reports

* [search_run_2026-11-17.md](search_run_2026-11-17.md): the run which wrote the proofs of the 75,331 search formulas
  (Zenodo record 24512004).
* [census_run_2026-11-27.log](census_run_2026-11-27.log): the output of the referee command, option `regenerate`, part
  `census`, for the run which wrote the proofs of the 192 census formulas (Zenodo record 24512025).
