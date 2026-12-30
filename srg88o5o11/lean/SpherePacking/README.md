# Vendored from math-inc/Sphere-Packing-Lean

Source: https://github.com/math-inc/Sphere-Packing-Lean, commit in `UPSTREAM_COMMIT`, licensed under the
Apache License 2.0 (`LICENSE`).  Only the import closure of the modules listed below is copied (308 modules,
about 63,000 lines; list in topological order: `vendored_modules.txt`); module names are unchanged, except that
the five modules named `Aux` are named `Auxiliary` here (Lean 4.36 rejects the module name `Aux`).

Purpose: every rootless even unimodular lattice of rank 24 is isometric to the
Leech lattice, from
* `Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.MinShell`: 196,560 minimal vectors;
* `Dim24.Uniqueness.BS81.KissingUniqueness`: uniqueness of the kissing configuration (Bannai–Sloane 1981);
* `lattice_isometric_leech_of_contactSet_is_leech` (upstream in `CE/GlobalRigidity.lean`, whose other
  imports pull in the magic function; restated in our own file
  `Dim24/Uniqueness/Rigidity/Classify/CE/LatticeIdentification.lean` with the imports it needs).

Upstream builds with Lean v4.28.0 and Mathlib v4.28.0; here the files are compiled with our toolchain
(Lean v4.36.0, Mathlib v4.36.0).  The changes made for that, in two steps, are listed in `PORT_CHANGES.md`.
