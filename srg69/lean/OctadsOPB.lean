import KovalSRG69.Octads.Formulas

/-!
# The printer of the formulas of the case split

Compiled, without Mathlib: `lake build octadsopb && .lake/build/bin/octadsopb OUTDIR [NAME …]`.

Writes `OUTDIR/compS.opb`, `OUTDIR/compO_r.opb` (`r < 5`) and `OUTDIR/case_i.opb` (`i < 180`: the formula
`caseFormula c` of the entry `c` number `i` of `Data.cases`), each the text `GraphCert.PB.serialize L` of the formula
`L` (written line by line), and prints one line per file: the name, the number of constraints and of terms.  With
names, only those files.  The main theorem assumes exactly these formulas unsatisfiable (`noConcrete_of_unsat`).
-/

open KovalSRG69.Octads KovalSRG69.Octads.Data GraphCert.PB

/-- The formulas, by file name. -/
def formulas : List (String × (Unit → List PBConstraint)) :=
  [("compS", fun _ => compS)] ++ (List.range 5).map (fun r => (s!"compO_{r}", fun _ => compO r)) ++
    cases.zipIdx.map fun (c, i) => (s!"case_{i}", fun _ => caseFormula c)

/-- Writes `serialize L` (the header line, then one line per constraint) to a file. -/
def writeOpb (path : System.FilePath) (L : List PBConstraint) : IO Unit :=
  IO.FS.withFile path .write fun h => do
    h.putStrLn (header L)
    for c in L do
      h.putStrLn (constraintText c)

def main (args : List String) : IO Unit := do
  let some out := args.head? | IO.println "usage: octadsopb OUTDIR [NAME …]"
  IO.FS.createDirAll out
  let names := args.tail
  for (name, F) in formulas do
    if names.isEmpty || names.contains name then
      let L := F ()
      writeOpb (System.FilePath.mk out / (name ++ ".opb")) L
      IO.println s!"{name} {L.length} {(L.map (·.terms.length)).foldl (· + ·) 0}"
      (← IO.getStdout).flush
