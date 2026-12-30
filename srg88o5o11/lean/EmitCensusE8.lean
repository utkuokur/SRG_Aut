import SRG88O5O11.CensusE8

/-!
Writes the full pseudo-Boolean instances of the twelve pieces of `⟨6⟩ ⊕ E₈` (the constraints and
one clause per listed solution that excludes it), the files whose unsatisfiability is the
hypothesis `SRG88O5O11.Census.CertE8`:

  lake env lean --run EmitCensusE8.lean OUTDIR

`OUTDIR/III_k.full.opb` for the line number `k` (0..11), and `OUTDIR/III.fixed` with the three
fixed-vertex vectors (for `tools/srg88/census_parent/classes_data.py`).
-/

open SRG88K SRG88O5O11.Census

def main (args : List String) : IO Unit := do
  let out := args.headD "."
  IO.FS.createDirAll out
  IO.FS.writeFile (out ++ "/III.fixed")
    (toString [aL16 (tripleIII 0), aL16 (tripleIII 1), aL16 (tripleIII 2)] ++ "\n")
  for k in List.range 12 do
    let full := fullInst (instIII k) (solsE8.getD k [])
    IO.FS.writeFile (out ++ "/III_" ++ toString k ++ ".full.opb") (opb (pieceIII k).length full)
    IO.println s!"III line {k}: {(pieceIII k).length} variables, {full.length} constraints"
