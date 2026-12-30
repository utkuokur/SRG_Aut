#!/usr/bin/env python3
"""The Lean files that combine the 15 representatives of A_2 + E_7 (generated glue).

  a2e7_census.py data DIR LEANDIR   for each representative with complete certificates in DIR (cert_lean.py): the
                                    solutions (`SRG88K/Data/A2E7/SolsRepK_I.lean`), the class data
                                    (`SRG88K/Data/A2E7/ClassesRepK_I.lean`) and the kernel checks
                                    (`SRG88O5O11/CensusA2E7/ClassK_I.lean`); runs sols_data.py and classes_data.py
  a2e7_census.py glue LEANDIR       `SRG88O5O11/CensusA2E7/Census.lean`: `solsA`, `CertA2E7`, `repsA_sat`, `solsA_ok`,
                                    `classA_all`, and the index lemmas for the normal forms

Project venv (pynauty).
"""
import sys, os, json, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
REPS = [(K, I) for K, n in ((1, 5), (2, 10)) for I in range(n)]

if sys.argv[1] == "data":
    d, lean = sys.argv[2], sys.argv[3]
    rec = {}
    for l in open(os.path.join(d, "receipts.jsonl")):
        r = json.loads(l); rec[r["name"]] = r
    os.makedirs(os.path.join(lean, "SRG88K", "Data", "A2E7"), exist_ok=True)
    for K, I in REPS:
        rep = f"Rep{K}_{I}"
        if not all(rec.get(f"{rep}_{k}", {}).get("status") == "verified" for k in range(12)):
            print(rep, "certificates not complete, skipped"); continue
        run = lambda *a: subprocess.run([sys.executable, *a], check=True)
        run(os.path.join(HERE, "sols_data.py"), d, rep, "12", f"sols{rep}", os.path.join(lean, "SRG88K", "Data", "A2E7", f"Sols{rep}.lean"))
        run(os.path.join(HERE, "classes_data.py"), "cls", d, rep, "12", f"cls{rep}", os.path.join(lean, "SRG88K", "Data", "A2E7", f"Classes{rep}.lean"), "--no-as")
        run(os.path.join(HERE, "classes_data.py"), "proof", "12", f"cls{rep}", f"sols{rep}", f"{rep}.data.piece",
            f"SRG88O5O11.Census.Class{rep}",
            f"SRG88K.Data.A2E7.Sols{rep},SRG88K.Data.A2E7.Classes{rep},SRG88O5O11.OrbitMatrices,SRG88O5O11.CensusClass,SRG88O5O11.CensusA2E7.Piece{K}_{I}",
            os.path.join(lean, "SRG88O5O11", "CensusA2E7", f"Class{K}_{I}.lean"), f"{rep}.data.aL",
            ",".join(str(rec[f"{rep}_{k}"]["solutions"]) for k in range(12)))
    sys.exit()

lean = sys.argv[2]; names = [f"Rep{K}_{I}" for K, I in REPS]
o = [f"import SRG88O5O11.CensusA2E7.Class{K}_{I}" for K, I in REPS] + ["import SRG88O5O11.CensusA2E7.Table", "import SRG88O5O11.CensusNormalA2", "", "/-!",
     "# The census in `A₂ ⊕ E₇`: the 15 representatives together (generated)", "",
     "Written by `tools/srg88/census_parent/a2e7_census.py glue`.  `CertA2E7` is the statement verified by CakePB:",
     "for each of the 15 representatives and each of its twelve pieces, the instance with the listed solutions",
     "excluded (printed by `EmitCensusA2E7.lean`) is unsatisfiable.", "-/", "",
     "namespace SRG88O5O11.Census", "", "open SRG88K", "",
     "/-- The listed solutions of all representatives. -/",
     "def solsA : List (List (List (List ℕ))) := [" + ", ".join(f"sols{n}" for n in names) + "]", "",
     "/-- The empty data (default value). -/", "def RepData.nil : RepData := ⟨[], [], [], [], []⟩", "",
     "/-- **The statement verified by CakePB.** -/",
     "def CertA2E7 : Prop := ∀ j < 15, ∀ k < 12,",
     "  GraphCert.PB.PBUnsat (toPB (fullInst ((repsA.getD j RepData.nil).inst k) ((solsA.getD j []).getD k [])))", "",
     "theorem repsA_sat : ∀ j < 15, (repsA.getD j RepData.nil).Sat := by", "  intro j hj", "  interval_cases j"]
o += [f"  · exact {n}.sat" for n in names]
o += ["", "theorem solsA_ok : ∀ j < 15, ∀ k < 12, ((solsA.getD j []).getD k []).all solOK = true := by", "  intro j hj k hk",
      "  interval_cases j <;> interval_cases k"]
o += [f"  · exact Class{n}.sol_{k}" for n in names for k in range(12)]
o += ["", "theorem classA_all : ∀ j < 15, ∀ k < 12, ∀ s ∈ (solsA.getD j []).getD k [],",
      "    HasClass ((repsA.getD j RepData.nil).piece k) (repsA.getD j RepData.nil).aL omP5 s := by", "  intro j hj k hk",
      "  interval_cases j <;> interval_cases k"]
o += [f"  · exact Class{n}.piece_{k}" for n in names for k in range(12)]
o += ["", "/-- The representatives of the triples for the first `m` are in the list `repsA`. -/",
      "theorem reps1_index : ∀ t ∈ reps1, ∃ j < 15, (repsA.getD j RepData.nil).mL = m1L ∧",
      "    (repsA.getD j RepData.nil).aL = t := by decide +kernel", "",
      "/-- The representatives of the triples for the second `m` are in the list `repsA`. -/",
      "theorem reps2_index : ∀ t ∈ reps2, ∃ j < 15, (repsA.getD j RepData.nil).mL = m2L ∧",
      "    (repsA.getD j RepData.nil).aL = t := by decide +kernel", "", "end SRG88O5O11.Census"]
open(os.path.join(lean, "SRG88O5O11", "CensusA2E7", "Census.lean"), "w").write("\n".join(o) + "\n")
print("written CensusA2E7/Census.lean")
