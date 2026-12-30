# One file taken over from PB-Catcher

Source: https://github.com/leansolving/pb-catcher (formerly PBLean, by Stefan Szeider), version 0.8.1, commit in
`UPSTREAM_COMMIT`, licensed under the Apache License 2.0 (`LICENSE`).  `OPBSpecCore.lean` is copied without a change.

Purpose: `OPBSpecCore.lean` defines when a text in the OPB format is unsatisfiable (`PBCatcher.OPBSpec.OPBUnsat`).
It was written independently of this repository, and `GraphCert/PB/OpbSpec.lean` proves that our definition
`GraphCert.PB.PBUnsat` agrees with it on the texts which Lean prints and CakePB reads.  No main theorem uses this
file, and nothing else of PB-Catcher (its proof checker) is used.
