import SRG88O5O11.CensusLines
import SRG88O5O11.CensusNormalI

/-!
# Symmetries of the product lattice from two automorphisms, and one stage of a normal form

* `Sym.ofPair`: a pair of automorphisms of `E₈` that fixes the seven standard roots is a symmetry
  (`Sym second`).
* `stage16`: let `R1`, `R2` be lists of roots of the two factors (doubled coordinates) that are
  orthogonal to the standard roots (`rootsStdOK`) and positive for lattice vectors `W1`, `W2`.  For
  every lattice vector `y` and every list `Fx` of vectors (lists of 16) there is a symmetry that
  fixes the vectors of `Fx` and moves `y` to a vector `vec16 (fn16 L)` in the chamber of the roots
  orthogonal to `Fx`: `nonnegAll` for both halves of `L`.

This is the tool for the normal forms in `A₂ ⊕ E₇` (`W(A₂)` on the first factor, `W(E₇)` on the
second), as `chamberL` was for `⟨6⟩ ⊕ E₈`.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-- A pair of automorphisms of `E₈` that fixes the standard roots is a symmetry. -/
def Sym.ofPair (second : Bool) (φ₁ φ₂ : Aut8)
    (hfix : ∀ j, ((φ₁.1 (stdRoot second j).1, φ₂.1 (stdRoot second j).2) : E 8 × E 8) =
      stdRoot second j) : Sym second :=
  Sym.ofAut (AutProd.ofPair φ₁ φ₂) fun b => by
    have key : ∀ j, e8e8Form ((AutProd.ofPair φ₁ φ₂).1 b) (stdRoot second j) =
        e8e8Form b (stdRoot second j) := by
      intro j
      conv_lhs => rw [← hfix j]
      exact (AutProd.ofPair φ₁ φ₂).isometry b (stdRoot second j)
    simp only [key]

theorem Sym.ofPair_apply (second : Bool) (φ₁ φ₂ : Aut8) (hfix) (x : E 8 × E 8) :
    (Sym.ofPair second φ₁ φ₂ hfix).map x = (φ₁.1 x.1, φ₂.1 x.2) := rfl

/-- The roots of both lists are orthogonal to the two halves of the standard roots. -/
def rootsStdOK (second : Bool) (R1 R2 : List (List ℤ)) : Bool :=
  (R1.all fun r => (prL second).all fun s => decide (dotI (s.take 8) r = 0)) &&
    (R2.all fun r => (prL second).all fun s => decide (dotI (s.drop 8) r = 0))

theorem isRootL_length {l : List ℤ} (h : isRootL l = true) : l.length = 8 := by
  simp only [isRootL, Bool.and_eq_true] at h
  exact isLatL_length h.1

/-- **One stage of a normal form in the product lattice.** -/
theorem stage16 (second : Bool) (R1 R2 : List (List ℤ)) (W1 W2 : List ℤ)
    (hR1 : R1.all isRootL = true) (hR2 : R2.all isRootL = true) (hW1 : isLatL W1 = true)
    (hW2 : isLatL W2 = true) (hp1 : (R1.all fun r => decide (0 < dotI W1 r)) = true)
    (hp2 : (R2.all fun r => decide (0 < dotI W2 r)) = true)
    (hstd : rootsStdOK second R1 R2 = true) (Fx : List (List ℤ)) (hFx : ∀ f ∈ Fx, f.length = 16)
    (y : E 8 × E 8) (hy : y ∈ e8e8) :
    ∃ T : Sym second, (∀ f ∈ Fx, T.map (vec16 (fn16 f)) = vec16 (fn16 f)) ∧
      ∃ F G : Fin 8 → ℤ, T.map y = vec16 (F, G) ∧ isLatL (toL F) = true ∧ isLatL (toL G) = true ∧
        nonnegAll (R1.filter (orthAll (Fx.map (List.take 8)))) (toL F) = true ∧
        nonnegAll (R2.filter (orthAll (Fx.map (List.drop 8)))) (toL G) = true := by
  have hy' := (mem_e8e8 y).mp hy
  simp only [rootsStdOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hstd
  obtain ⟨hs1, hs2⟩ := hstd
  have hall1 := List.all_eq_true.mp hR1
  have hall2 := List.all_eq_true.mp hR2
  have hsub1 : ∀ r ∈ R1.filter (orthAll (Fx.map (List.take 8))),
      r ∈ R1 ∧ orthAll (Fx.map (List.take 8)) r = true := fun r hr => List.mem_filter.mp hr
  have hsub2 : ∀ r ∈ R2.filter (orthAll (Fx.map (List.drop 8))),
      r ∈ R2 ∧ orthAll (Fx.map (List.drop 8)) r = true := fun r hr => List.mem_filter.mp hr
  obtain ⟨φ₁, hφ1, F, hF, hlatF, hnnF⟩ := chamberL (R1.filter (orthAll (Fx.map (List.take 8)))) W1
    (List.all_eq_true.mpr fun r hr => hall1 r (hsub1 r hr).1) hW1
    (List.all_eq_true.mpr fun r hr => List.all_eq_true.mp hp1 r (hsub1 r hr).1) y.1 hy'.1
  obtain ⟨φ₂, hφ2, G, hG, hlatG, hnnG⟩ := chamberL (R2.filter (orthAll (Fx.map (List.drop 8)))) W2
    (List.all_eq_true.mpr fun r hr => hall2 r (hsub2 r hr).1) hW2
    (List.all_eq_true.mpr fun r hr => List.all_eq_true.mp hp2 r (hsub2 r hr).1) y.2 hy'.2
  -- the standard roots are fixed
  have hfix : ∀ j, ((φ₁.1 (stdRoot second j).1, φ₂.1 (stdRoot second j).2) : E 8 × E 8) =
      stdRoot second j := by
    intro j
    obtain ⟨hmem, hl, hfn⟩ := prL_spec second j
    obtain ⟨A, B, hAB⟩ := exists16 _ hl
    have hPR : PR second j = (A, B) := by rw [← hfn, hAB, fn16_append]
    have hstdj : stdRoot second j = (vec2 (toL A), vec2 (toL B)) := by
      rw [stdRoot_eq, hPR, vec16_apply]
    have htake : ((prL second).getD j []).take 8 = toL A := by rw [hAB]; rfl
    have hdrop : ((prL second).getD j []).drop 8 = toL B := by rw [hAB]; rfl
    rw [hstdj]
    refine Prod.ext ?_ ?_
    · apply hφ1
      intro r hr
      have h0 := hs1 r (hsub1 r hr).1 _ hmem
      rw [htake] at h0
      rw [dotForm_vec2L rfl (isRootL_length (hall1 r (hsub1 r hr).1)), h0]
      norm_num
    · apply hφ2
      intro r hr
      have h0 := hs2 r (hsub2 r hr).1 _ hmem
      rw [hdrop] at h0
      rw [dotForm_vec2L rfl (isRootL_length (hall2 r (hsub2 r hr).1)), h0]
      norm_num
  refine ⟨Sym.ofPair second φ₁ φ₂ hfix, ?_, F, G, ?_, hlatF, hlatG, hnnF, hnnG⟩
  · intro f hf
    obtain ⟨A, B, rfl⟩ := exists16 f (hFx f hf)
    rw [fn16_append, vec16_apply, Sym.ofPair_apply]
    refine Prod.ext ?_ ?_
    · apply hφ1
      intro r hr
      have h0 := (hsub1 r hr).2
      rw [orthAll, List.all_eq_true] at h0
      have h1 := h0 (toL A) (List.mem_map.mpr ⟨_, hf, rfl⟩)
      rw [decide_eq_true_eq] at h1
      rw [(dotForm_isSymm 8).eq (vec2 (toL A)) (vec2 r)]
      change dotForm 8 (vec2 r) (vec2 (toL A)) = 0
      rw [dotForm_vec2L (isRootL_length (hall1 r (hsub1 r hr).1)) rfl, h1]
      norm_num
    · apply hφ2
      intro r hr
      have h0 := (hsub2 r hr).2
      rw [orthAll, List.all_eq_true] at h0
      have h1 := h0 (toL B) (List.mem_map.mpr ⟨_, hf, rfl⟩)
      rw [decide_eq_true_eq] at h1
      rw [(dotForm_isSymm 8).eq (vec2 (toL B)) (vec2 r)]
      change dotForm 8 (vec2 r) (vec2 (toL B)) = 0
      rw [dotForm_vec2L (isRootL_length (hall2 r (hsub2 r hr).1)) rfl, h1]
      norm_num
  · rw [Sym.ofPair_apply, vec16_apply, hF, hG]

end SRG88O5O11.Census
