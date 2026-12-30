import KovalSRG69.Det8.PoolData

/-!
# The printer of the formulas of the six Gram classes

Compiled, without Mathlib: `lake build poolscnf && .lake/build/bin/poolscnf OUTDIR [NAME …]`.

Writes `OUTDIR/NAME.cnf` for each formula `(NAME, S)` of `Pools.specs` (`KovalSRG69/Det8/PoolData.lean`: the
representatives of the six classes of surviving pools, Kovaľ, Section 8, Table "six"): the DIMACS text
`Dimacs.serializeDimacs V C S.cnf` (`Spec.writeDimacs`: the header `p cnf V C`, then one line per clause in the
order of `Spec.clauses`), and prints one line per file: the name, the number of pool vectors, of variables and of
clauses.  With names, only those files.  The main theorem assumes exactly these formulas unsatisfiable.
-/

open KovalSRG69.Det8.PoolCNF

def main (args : List String) : IO UInt32 := do
  let some out := args.head? | do IO.eprintln "usage: poolscnf OUTDIR [NAME …]"; return 1
  IO.FS.createDirAll out
  let names := args.tail
  for (name, S) in Pools.specs do
    if names.isEmpty || names.contains name then
      let (V, C) ← S.writeDimacs (System.FilePath.mk out / (name ++ ".cnf"))
      IO.println s!"{name} {S.n} {V} {C}"
      (← IO.getStdout).flush
  return 0
