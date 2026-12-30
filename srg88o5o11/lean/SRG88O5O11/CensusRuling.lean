import SRG88O5O11.CensusMod5
import SRG88O5O11.Ruling

/-!
# The twelve pieces of the census: lines of a hyperbolic quadric modulo 5

Modulo 5 (doubled coordinates, `V5 = F₅¹⁶`) let `A` be the span of the fixed-vertex vectors and the
standard roots (dimension 10, nondegenerate) and `p = m − a₀ − a₁ − a₂`, an isotropic vector
orthogonal to `A`.  The orbit vectors `u t` are pairwise orthogonal isotropic vectors of
`Z = (A + ⟨p⟩)^⊥`, a space of dimension 5 with radical `⟨p⟩`.

Given two hyperbolic pairs `E k, F k` (`k = 0, 1`) in `Z` (`Hyp`: orthogonal to `A` and `p`,
`⟨E k, F l⟩ = δ`, all other products 0), every vector of `Z` is
`c p + Σ ⟨x, F k⟩ E k + Σ ⟨x, E k⟩ F k` (`decomp`; the 15 vectors spanning `A`, `p`, `E`, `F` are
linearly independent, so their orthogonal complement is the line `⟨p⟩`).  So the inner product on
`Z` is the polar form of the quadric `x₁ y₁ + x₂ y₂` in the coordinates `pt x`
(`polar`), and by `Ruling.exists_line`:

`ruling`: **the coordinates of the 17 orbit vectors lie on one of the 12 lines** `LeftP (dir k)`,
`RightP (dir k)` of the two rulings.  These are the pieces of the search;
no enumeration is needed to know them.
-/

namespace SRG88O5O11.Census

open Module
open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K
open Ruling

/-- The span of `T` is orthogonal to the span of `S` if the generators are. -/
theorem span_le_orthogonal_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : BilinForm K V) (S T : Set V) (h : ∀ s ∈ S, ∀ t ∈ T, B s t = 0) :
    Submodule.span K T ≤ B.orthogonal (Submodule.span K S) := by
  rw [Submodule.span_le]
  intro t ht n hn
  change B n t = 0
  induction hn using Submodule.span_induction with
  | mem s hs => exact h s hs t ht
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

variable {second : Bool} {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}

/-- Two hyperbolic pairs `E k, F k` in the orthogonal complement of the generators and of `p`. -/
structure Hyp (second : Bool) (PM : Z16) (PA : Fin 3 → Z16) (E F : Fin 2 → V5) : Prop where
  gE : ∀ x k, dot5 (gens second PA x) (E k) = 0
  gF : ∀ x k, dot5 (gens second PA x) (F k) = 0
  pE : ∀ k, dot5 (red (PM - ∑ i, PA i)) (E k) = 0
  pF : ∀ k, dot5 (red (PM - ∑ i, PA i)) (F k) = 0
  EE : ∀ k l, dot5 (E k) (E l) = 0
  FF : ∀ k l, dot5 (F k) (F l) = 0
  EF : ∀ k l, dot5 (E k) (F l) = if k = l then 1 else 0

/-- The coordinates `(⟨x, F 0⟩, ⟨x, F 1⟩, ⟨x, E 0⟩, ⟨x, E 1⟩)` of a vector. -/
def pt (E F : Fin 2 → V5) (x : V5) : Pt (ZMod 5) :=
  ⟨dot5 x (F 0), dot5 x (F 1), dot5 x (E 0), dot5 x (E 1)⟩

/-- The generators of `A`, the vector `p`, and the hyperbolic pairs. -/
def phi (second : Bool) (PM : Z16) (PA : Fin 3 → Z16) (E F : Fin 2 → V5) :
    (Fin 3 ⊕ Fin 7) ⊕ (Fin 1 ⊕ (Fin 2 ⊕ Fin 2)) → V5 :=
  Sum.elim (gens second PA) (Sum.elim (fun _ => red (PM - ∑ i, PA i)) (Sum.elim E F))

section

variable (h : IsConfig second m a u) (PM : Z16) (hPM : m = vec16 PM) (PA : Fin 3 → Z16)
  (hPA : ∀ i, a i = vec16 (PA i)) (E F : Fin 2 → V5) (hH : Hyp second PM PA E F)

include h hPM hPA hH

/-- The 15 vectors are orthogonal to `p`. -/
theorem phi_p (y : (Fin 3 ⊕ Fin 7) ⊕ (Fin 1 ⊕ (Fin 2 ⊕ Fin 2))) :
    dot5 (phi second PM PA E F y) (red (PM - ∑ i, PA i)) = 0 := by
  rcases y with x | (i | (k | k))
  · exact gens_p h PM hPM PA hPA x
  · exact p_p5 h PM hPM PA hPA
  · change dot5 (E k) (red (PM - ∑ i, PA i)) = 0
    rw [dot5_comm]
    exact hH.pE k
  · change dot5 (F k) (red (PM - ∑ i, PA i)) = 0
    rw [dot5_comm]
    exact hH.pF k

/-- The 15 vectors are linearly independent. -/
theorem phi_li : LinearIndependent (ZMod 5) (phi second PM PA E F) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hFg : ∀ l x, dot5 (F l) (gens second PA x) = 0 := fun l x => by
    rw [dot5_comm]
    exact hH.gF x l
  have hEg : ∀ l x, dot5 (E l) (gens second PA x) = 0 := fun l x => by
    rw [dot5_comm]
    exact hH.gE x l
  have hFp : ∀ l, dot5 (F l) (red (PM - ∑ i, PA i)) = 0 := fun l => by
    rw [dot5_comm]
    exact hH.pF l
  have hEp : ∀ l, dot5 (E l) (red (PM - ∑ i, PA i)) = 0 := fun l => by
    rw [dot5_comm]
    exact hH.pE l
  have hFE : ∀ l k, dot5 (F l) (E k) = if k = l then 1 else 0 := fun l k => by
    rw [dot5_comm]
    exact hH.EF k l
  have hsum : ∑ y, c y • phi second PM PA E F y =
      ∑ x, c (Sum.inl x) • gens second PA x +
        (c (Sum.inr (Sum.inl 0)) • red (PM - ∑ i, PA i) +
          ((c (Sum.inr (Sum.inr (Sum.inl 0))) • E 0 + c (Sum.inr (Sum.inr (Sum.inl 1))) • E 1) +
            (c (Sum.inr (Sum.inr (Sum.inr 0))) • F 0 +
              c (Sum.inr (Sum.inr (Sum.inr 1))) • F 1))) := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique, phi, Sum.elim_inl,
      Sum.elim_inr]
    rfl
  rw [hsum] at hc
  have hz : ∀ w : V5, dot5 w (∑ x, c (Sum.inl x) • gens second PA x +
      (c (Sum.inr (Sum.inl 0)) • red (PM - ∑ i, PA i) +
        ((c (Sum.inr (Sum.inr (Sum.inl 0))) • E 0 + c (Sum.inr (Sum.inr (Sum.inl 1))) • E 1) +
          (c (Sum.inr (Sum.inr (Sum.inr 0))) • F 0 +
            c (Sum.inr (Sum.inr (Sum.inr 1))) • F 1)))) = 0 := fun w => by
    rw [hc]
    simp
  have hE0 : c (Sum.inr (Sum.inr (Sum.inl 0))) = 0 := by
    have h1 := hz (F 0)
    simpa [map_add, map_sum, map_smul, hFg, hFp, hFE, hH.FF] using h1
  have hE1 : c (Sum.inr (Sum.inr (Sum.inl 1))) = 0 := by
    have h1 := hz (F 1)
    simpa [map_add, map_sum, map_smul, hFg, hFp, hFE, hH.FF] using h1
  have hF0 : c (Sum.inr (Sum.inr (Sum.inr 0))) = 0 := by
    have h1 := hz (E 0)
    simpa [map_add, map_sum, map_smul, hEg, hEp, hH.EF, hH.EE] using h1
  have hF1 : c (Sum.inr (Sum.inr (Sum.inr 1))) = 0 := by
    have h1 := hz (E 1)
    simpa [map_add, map_sum, map_smul, hEg, hEp, hH.EF, hH.EE] using h1
  have hg : (fun x => c (Sum.inl x)) = 0 := by
    apply coef_zero h PA hPA
    intro y
    have h1 := hz (gens second PA y)
    rw [map_add] at h1
    have hrest : dot5 (gens second PA y) (c (Sum.inr (Sum.inl 0)) • red (PM - ∑ i, PA i) +
        ((c (Sum.inr (Sum.inr (Sum.inl 0))) • E 0 + c (Sum.inr (Sum.inr (Sum.inl 1))) • E 1) +
          (c (Sum.inr (Sum.inr (Sum.inr 0))) • F 0 +
            c (Sum.inr (Sum.inr (Sum.inr 1))) • F 1))) = 0 := by
      simp [map_add, map_smul, hH.gE, hH.gF, gens_p h PM hPM PA hPA]
    rw [hrest, add_zero] at h1
    exact h1
  have hp : c (Sum.inr (Sum.inl 0)) = 0 := by
    have h1 : ∀ x, c (Sum.inl x) = 0 := fun x => congrFun hg x
    simp only [h1, hE0, hE1, hF0, hF1, zero_smul, Finset.sum_const_zero, add_zero, zero_add] at hc
    exact (smul_eq_zero.mp hc).resolve_right (p_ne5 h PM hPM PA hPA)
  intro y
  rcases y with x | (i | (k | k))
  · exact congrFun hg x
  · fin_cases i
    exact hp
  · fin_cases k
    · exact hE0
    · exact hE1
  · fin_cases k
    · exact hF0
    · exact hF1

/-- A vector orthogonal to the 15 vectors is a multiple of `p`. -/
theorem orth_phi (r : V5) (hr : ∀ y, dot5 (phi second PM PA E F y) r = 0) :
    ∃ c : ZMod 5, r = c • red (PM - ∑ i, PA i) := by
  set S := Submodule.span (ZMod 5) (Set.range (phi second PM PA E F)) with hS
  have hdim : finrank (ZMod 5) (dot5.orthogonal S) = 1 := by
    rw [BilinForm.finrank_orthogonal dot5_nondegenerate, finrank_V5, hS,
      finrank_span_eq_card (phi_li h PM hPM PA hPA E F hH)]
    rfl
  have hmem : ∀ v : V5, (∀ y, dot5 (phi second PM PA E F y) v = 0) → v ∈ dot5.orthogonal S := by
    intro v hv
    have hs := span_le_orthogonal_span dot5 (Set.range (phi second PM PA E F)) {v} (by
      rintro _ ⟨y, rfl⟩ _ rfl
      exact hv y)
    exact hs (Submodule.subset_span rfl)
  have hpm := hmem _ (phi_p h PM hPM PA hPA E F hH)
  have hne : (⟨red (PM - ∑ i, PA i), hpm⟩ : dot5.orthogonal S) ≠ 0 := fun h0 =>
    p_ne5 h PM hPM PA hPA (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp hdim ⟨r, hmem r hr⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **The decomposition** of a vector orthogonal to the generators and to `p`. -/
theorem decomp (x : V5) (hxg : ∀ y, dot5 (gens second PA y) x = 0)
    (hxp : dot5 (red (PM - ∑ i, PA i)) x = 0) :
    ∃ c : ZMod 5, x = c • red (PM - ∑ i, PA i) +
      (dot5 x (F 0) • E 0 + dot5 x (F 1) • E 1 + (dot5 x (E 0) • F 0 + dot5 x (E 1) • F 1)) := by
  have hFE : ∀ l k, dot5 (F l) (E k) = if k = l then 1 else 0 := fun l k => by
    rw [dot5_comm]
    exact hH.EF k l
  obtain ⟨c, hc⟩ := orth_phi h PM hPM PA hPA E F hH
    (x - (dot5 x (F 0) • E 0 + dot5 x (F 1) • E 1 + (dot5 x (E 0) • F 0 + dot5 x (E 1) • F 1)))
    (by
      intro y
      rcases y with g | (i | (k | k))
      · change dot5 (gens second PA g) _ = 0
        simp [map_sub, map_add, map_smul, hxg, hH.gE, hH.gF]
      · change dot5 (red (PM - ∑ i, PA i)) _ = 0
        simp [map_sub, map_add, map_smul, hxp, hH.pE, hH.pF]
      · change dot5 (E k) _ = 0
        fin_cases k
        · simp [map_sub, map_add, map_smul, hH.EE, hH.EF, dot5_comm (E 0) x]
        · simp [map_sub, map_add, map_smul, hH.EE, hH.EF, dot5_comm (E 1) x]
      · change dot5 (F k) _ = 0
        fin_cases k
        · simp [map_sub, map_add, map_smul, hH.FF, hFE, dot5_comm (F 0) x]
        · simp [map_sub, map_add, map_smul, hH.FF, hFE, dot5_comm (F 1) x])
  exact ⟨c, by rw [← hc]; abel⟩

/-- **The inner product is the polar form of the quadric** in the coordinates `pt`. -/
theorem polar (x x' : V5) (hxg : ∀ y, dot5 (gens second PA y) x = 0)
    (hxp : dot5 (red (PM - ∑ i, PA i)) x = 0) (hxp' : dot5 (red (PM - ∑ i, PA i)) x' = 0) :
    dot5 x x' = b (pt E F x) (pt E F x') := by
  obtain ⟨c, hc⟩ := decomp h PM hPM PA hPA E F hH x hxg hxp
  have h1 : dot5 x x' = dot5 (c • red (PM - ∑ i, PA i) +
      (dot5 x (F 0) • E 0 + dot5 x (F 1) • E 1 + (dot5 x (E 0) • F 0 + dot5 x (E 1) • F 1))) x' := by
    rw [← hc]
  rw [h1]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hxp',
    mul_zero, zero_add, b, pt]
  rw [dot5_comm (E 0) x', dot5_comm (E 1) x', dot5_comm (F 0) x', dot5_comm (F 1) x']
  ring

/-- **The twelve pieces**: the coordinates of the 17 orbit vectors lie on one line of the two
rulings of the quadric. -/
theorem ruling (PU : Fin 17 → Z16) (hPU : ∀ t, u t = vec16 (PU t)) :
    (∃ k : Fin 6, ∀ t, LeftP (dir k) (pt E F (red (PU t)))) ∨
      (∃ k : Fin 6, ∀ t, RightP (dir k) (pt E F (red (PU t)))) := by
  have hug : ∀ t y, dot5 (gens second PA y) (red (PU t)) = 0 := fun t y =>
    gens_u h PA hPA PU hPU y t
  have hup : ∀ t, dot5 (red (PM - ∑ i, PA i)) (red (PU t)) = 0 := fun t =>
    p_u5 h PM hPM PA hPA PU hPU t
  have hpol : ∀ s t, b (pt E F (red (PU s))) (pt E F (red (PU t))) = 0 := fun s t => by
    rw [← polar h PM hPM PA hPA E F hH _ _ (hug s) (hup s) (hup t)]
    exact u_u5 h PU hPU s t
  apply exists_line
  · intro t
    have h2 : (2 : ZMod 5) * q (pt E F (red (PU t))) =
        b (pt E F (red (PU t))) (pt E F (red (PU t))) := by
      simp only [q, b]
      ring
    rw [hpol t t] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  · exact hpol

end

end SRG88O5O11.Census
