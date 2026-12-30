import KovalSRG69.RootHost
import KovalSRG69.Venkov.Lattice
import KovalSRG69.Octads.Bridge
import KovalSRG69.Leech.Rootless
import KovalSRG69.Det8.Assembly

/-!
# Theorem 1.1 from the facts of the catalogue

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 9, in the forms which need
none of the generated files of the catalogue (`Catalogue/Rows/`, `Catalogue/Facts/`), so this file builds in minutes:

* `not_isSRGWith_of_octads`: Theorem 1.1 from Brouwer–Calderbank (`NoOctadFamily`) and Kovaľ's Sections 7 and 8
  (`NoG8Configuration`);
* the hypotheses of the main theorem: the 186 pseudo-Boolean formulas `pbFormulas` (Brouwer–Calderbank, checked by
  CakePB) and the six formulas `cnfFormulas` of the pool classes (`Det8/PoolData.lean`, Section 8, checked by
  cake_lpr);
* `not_isSRGWith_of_facts`: Theorem 1.1 from the verdicts on `pbFormulas` and the facts of the 665 rows of Borcherds'
  table (`Det8.Assembly.CatalogueFacts`, Sections 7 and 8).

`Main.lean` proves the main theorem `not_isSRGWith_69_20_7_5` from `not_isSRGWith_of_facts` and the generated file
`Catalogue/Facts/All.lean`, which proves `CatalogueFacts` from the verdicts on the six formulas.
-/

universe u

namespace KovalSRG69

open LinearMap (BilinForm)
open IntegralLattices EvenExtension DiscriminantGroup DiscriminantQuadratic MaximalEvenEnlargement

/-- **Kovaľ, Theorem 1.1** from Brouwer–Calderbank (`NoOctadFamily`) and Kovaľ's Sections 7 and 8
(`NoG8Configuration`): a maximal even overlattice of the vertex lattice is a Niemeier lattice or lies in `G8`
(`exists_maximal_host`); the Niemeier lattices with roots are excluded by Venkov's theorem (`RootHost.lean`), the
Leech lattice by its shell counts (`Leech/`, no `Co₀`). -/
theorem not_isSRGWith_of_octads (hO : NoOctadFamily.{u}) (h78 : NoG8Configuration.{u})
    {V : Type u} [Fintype V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    ¬Γ.IsSRGWith 69 20 7 5 := by
  have hV := Venkov.venkovRoots.{u}
  intro h
  classical
  obtain ⟨N, hN, -, hfg, hspan, -, hcase⟩ := exists_maximal_host h
  have hL : EvenLattice24 (spaceForm Γ) N :=
    ⟨spaceForm_symm, spaceForm_pos h, finrank_space h, hfg, hspan, hN.2.1, hN.2.2⟩
  have hconf := vertexIn_configuration h hN.1
  rcases hcase with hu | hg
  · have huni : (spaceForm Γ).dualSubmodule N ≤ N := fun x hx =>
      (classOf_zero_iff (spaceForm Γ) N ⟨x, hx⟩).1 (hu _)
    by_cases hroot : ∃ r ∈ N, spaceForm Γ r r = 2
    · obtain ⟨r0, hr0, h20⟩ := hroot
      let R := (roots_finite h hN.1 hN.2.1).toFinset
      have hmem : ∀ r, r ∈ R ↔ r ∈ N ∧ spaceForm Γ r r = 2 := fun r => by simp [R]
      exact RootHost.false_of_octads hO ⟨hN.1, hN.2.1, hN.2.2, huni, hmem,
        hV (space Γ) (spaceForm Γ) N hL huni R hmem, ⟨r0, (hmem r0).2 ⟨hr0, h20⟩⟩⟩
    · push Not at hroot
      exact Rootless.Host.false hV hO ⟨hN.1, hN.2.1, hN.2.2, huni, hroot, hfg, hspan⟩
  · exact h78 (space Γ) (spaceForm Γ) N hL hg V Γ (vertexIn h) hconf

/-- The 186 pseudo-Boolean formulas of the octad step, in the order in which the compiled program `octadsopb` prints
them: `compS`, `compO r` for `r < 5`, and `caseFormula c` for the 180 entries `c` of `Octads.Data.cases`. -/
def pbFormulas : List (List GraphCert.PB.PBConstraint) :=
  [Octads.compS] ++ (List.range 5).map Octads.compO ++ Octads.Data.cases.map Octads.caseFormula

theorem pbFormulas_length : pbFormulas.length = 186 := by
  simp only [pbFormulas, List.length_append, List.length_map, List.length_singleton, List.length_range]
  decide +kernel

/-- The six formulas in conjunctive normal form of the pool classes (Kovaľ, Section 8; `Det8/PoolData.lean`), in the
order in which the compiled program `poolscnf` prints them: `p004`, `p010`, `p063`, `p072`, `p187`, `p434`. -/
noncomputable def cnfFormulas : List (GraphCert.Sat.CNF ℕ) := Det8.PoolCNF.Pools.formulas

theorem cnfFormulas_length : cnfFormulas.length = 6 := by
  simp only [cnfFormulas, Det8.PoolCNF.Pools.formulas, List.length_map]
  decide +kernel

/-- **Brouwer–Calderbank from the verdicts of CakePB** on the 186 formulas `pbFormulas`
(`Octads.noConcrete_of_unsat`, `Octads.noOctadFamily_of_concrete`). -/
theorem noOctadFamily_of_pb (hpb : ∀ L ∈ pbFormulas, GraphCert.PB.PBUnsat L) : NoOctadFamily.{u} :=
  Octads.noOctadFamily_of_concrete (Octads.noConcrete_of_unsat
    (hpb _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))))
    (fun r hr => hpb _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩))))
    (fun c hc => hpb _ (List.mem_append_right _ (List.mem_map.2 ⟨c, hc, rfl⟩))))

/-- **Kovaľ, Theorem 1.1, from the facts of the catalogue**: given the verdicts of CakePB on the 186 formulas
`pbFormulas` and the facts of the 665 rows of Borcherds' table (`CatalogueFacts T` for a table `T` of fingerprints and
lower bounds: positive definite, odd unimodular, `lo ≤ |Aut| ≤ N`, the fingerprint, no host with `u = 2z`, and the
separation check of `T`), no graph on a finite vertex type is strongly regular with parameters `(69, 20, 7, 5)`
(`Det8.Assembly.noG8Configuration_of_facts`).  The generated file `Catalogue/Facts/All.lean` proves
`CatalogueFacts` from the verdicts of cake_lpr on the six formulas `cnfFormulas`. -/
theorem not_isSRGWith_of_facts {T : List (ℕ × ℕ)} (hpb : ∀ L ∈ pbFormulas, GraphCert.PB.PBUnsat L)
    (hfacts : Det8.Assembly.CatalogueFacts.{u} T)
    {V : Type u} [Fintype V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    ¬Γ.IsSRGWith 69 20 7 5 :=
  not_isSRGWith_of_octads (noOctadFamily_of_pb hpb) (Det8.Assembly.noG8Configuration_of_facts hfacts) Γ

end KovalSRG69
