import SRG88O5O11.CensusA2E7.Census

/-!
Writes the full pseudo-Boolean instances of the 180 pieces of `A₂ ⊕ E₇` (the constraints and one
clause per listed solution that excludes it), the files whose unsatisfiability is the hypothesis
`SRG88O5O11.Census.CertA2E7`:

  lake env lean --run EmitCensusA2E7.lean OUTDIR

`OUTDIR/RepK_I_k.full.opb` for the representative and the line number `k` (0..11).
-/

open SRG88K SRG88O5O11.Census

def main (args : List String) : IO Unit := do
  let out := args.headD "."
  IO.FS.createDirAll out
  for ((R, name), sols) in (repsA.zip repNames).zip solsA do
    for k in List.range 12 do
      let full := fullInst (R.inst k) (sols.getD k [])
      IO.FS.writeFile (out ++ "/" ++ name ++ "_" ++ toString k ++ ".full.opb")
        (opb (R.piece k).length full)
      IO.println s!"{name} line {k}: {(R.piece k).length} variables, {full.length} constraints"
