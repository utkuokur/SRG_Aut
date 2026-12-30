#!/usr/bin/env python3
"""Lean files for the pieces of the 15 representatives of A_2 + E_7 (generated glue).

`CensusA2E7/PieceK_I.lean`: kernel checks of the hyperbolic pairs and of the test vectors, the theorem `piece`
(an instance of `Census.piece_sat2`), the data `data : RepData` and `sat : data.Sat`.  `CensusA2E7/Table.lean`: the
list `repsA` of the data of all representatives.

  a2e7_pieces.py OUTDIR
"""
import sys, os
N = {1: 5, 2: 10}
out = sys.argv[1]
for K in (1, 2):
    for I in range(N[K]):
        name = f"Rep{K}_{I}"; m = f"m{K}L"
        o = [f"import SRG88K.Data.PieceA2E7", f"import SRG88O5O11.CensusA2E7.{name}", "import SRG88O5O11.CensusRep", "", "/-!",
             f"# The twelve pieces of the representative {I} for the vector `m` number {K} (generated)", "",
             "Written by `tools/srg88/census_parent/a2e7_pieces.py`.", "-/", "",
             f"namespace SRG88O5O11.Census.{name}", "", "open SRG88K SRG88O5O11.Census", "",
             f"/-- The hyperbolic pairs `[e1, e2, f1, f2]`. -/", f"def hyp : List (List ℤ) := hypA{K}.getD {I} []", "",
             "/-- The test vectors. -/", "def tests : List (List ℤ) := testsA2E7 ++ [a0, a1, a2]", "",
             f"theorem hyp_ok : hypOK true {m} a0 a1 a2 (hyp.getD 0 []) (hyp.getD 1 []) (hyp.getD 2 []) (hyp.getD 3 []) = true := by",
             "  decide +kernel", "",
             "theorem tests_ok : tests.all (testOK true) = true := by decide +kernel", "",
             "open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.AmbientShortVectors in",
             "/-- **Every configuration with these fixed-vertex vectors satisfies the instance of one of the twelve",
             "pieces.** -/",
             "theorem piece {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}",
             f"    (h : IsConfig true (vec16 (fn16 {m})) a u) (ha : ∀ i, a i = vec16 (fn16 (![a0, a1, a2] i))) :",
             "    ∃ ln ∈ lines, ∃ idx : Fin 17 → ℕ,",
             "      (∀ t, idx t < (pieceG (candsOf c40 c30) (hyp.getD 0 []) (hyp.getD 1 []) (hyp.getD 2 [])",
             "        (hyp.getD 3 []) ln).length) ∧",
             f"      (∀ cn ∈ mkInst {m} [a0, a1, a2] tests (pieceG (candsOf c40 c30) (hyp.getD 0 []) (hyp.getD 1 [])",
             "          (hyp.getD 2 []) (hyp.getD 3 []) ln),",
             "        cn.holds (assign (pieceG (candsOf c40 c30) (hyp.getD 0 []) (hyp.getD 1 []) (hyp.getD 2 [])",
             "          (hyp.getD 3 []) ln).length idx) = true) ∧",
             "      ∀ t, u t = vec16 (fn16 ((pieceG (candsOf c40 c30) (hyp.getD 0 []) (hyp.getD 1 []) (hyp.getD 2 [])",
             "        (hyp.getD 3 []) ln).getD (idx t) (0, [])).2) :=",
             f"  piece_sat2 {m} ![a0, a1, a2] rfl (fun i => by fin_cases i <;> rfl) c40 c30 h ha (fun t => cand h ha t)",
             "    _ _ _ _ hyp_ok tests tests_ok", "",
             "/-- The data of this representative. -/",
             f"def data : RepData := ⟨{m}, [a0, a1, a2], candsOf c40 c30, hyp, tests⟩", "",
             "theorem sat : data.Sat := fun a u h ha =>",
             "  RepData.sat_of_lines data u (piece h fun i => by rw [ha i]; fin_cases i <;> rfl)", "",
             f"end SRG88O5O11.Census.{name}"]
        open(os.path.join(out, f"Piece{K}_{I}.lean"), "w").write("\n".join(o) + "\n")
imports = [f"import SRG88O5O11.CensusA2E7.Piece{K}_{I}" for K in (1, 2) for I in range(N[K])]
t = imports + ["", "/-!", "# The 15 representatives of `A₂ ⊕ E₇` (generated)", "",
     "`repsA`: their data, for printing the instances and for the statement of the census.", "-/", "",
     "namespace SRG88O5O11.Census", "", "open SRG88K", "",
     "/-- The data of the 15 representatives. -/",
     "def repsA : List RepData := ["]
t.append(",\n".join(f"  Rep{K}_{I}.data" for K in (1, 2) for I in range(N[K])) + "]")
t += ["", "/-- Their names (for file names). -/", "def repNames : List String := ["
      + ", ".join(f'"Rep{K}_{I}"' for K in (1, 2) for I in range(N[K])) + "]"]
t += ["", "end SRG88O5O11.Census"]
open(os.path.join(out, "Table.lean"), "w").write("\n".join(t) + "\n")
print("written", 15, "piece files, Table.lean")
