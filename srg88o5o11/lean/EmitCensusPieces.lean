import SRG88O5O11.CensusPieceI

/-!
Writes the pseudo-Boolean instances of the pieces of the three cases of `⟨6⟩ ⊕ E₈` (without the
clauses that exclude the known solutions):

  lake env lean --run EmitCensusPieces.lean OUTDIR

`OUTDIR/T_k.opb` for the triple `T` (`I`, `II`, `III`) and the line number `k` (0..11), and
`OUTDIR/T_k.cands` with the candidates `(norm, vector)` in the order of the variables.
-/

open SRG88K SRG88O5O11.Census

def cases : List (String × List (Nat × List Int) × (Fin 3 → List Int) ×
    (List Int × List Int × List Int × List Int)) :=
  [("I", csI, tripleI, hypI), ("II", csII, tripleII, hypII), ("III", csIII, tripleIII, hypIII)]

def main (args : List String) : IO Unit := do
  let out := args.headD "."
  IO.FS.createDirAll out
  for (name, cs, T, hyp) in cases do
    for (ln, k) in lines.zipIdx do
      let pc := pieceOf cs hyp.1 hyp.2.1 hyp.2.2.1 hyp.2.2.2 ln
      let inst := instOf cs T hyp.1 hyp.2.1 hyp.2.2.1 hyp.2.2.2 ln
      IO.FS.writeFile (out ++ "/" ++ name ++ "_" ++ toString k ++ ".opb") (opb pc.length inst)
      IO.FS.writeFile (out ++ "/" ++ name ++ "_" ++ toString k ++ ".cands") (toString pc ++ "\n")
      IO.println s!"{name} line {k}: {pc.length} candidates, {inst.length} constraints"
