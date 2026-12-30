import SRG88O5O11.ClassE8

/-!
# The census in `⟨6⟩ ⊕ E₈`: the orbit matrices

`census_E8_orbit`: **if the twelve full instances are unsatisfiable (`CertE8`, verified by
CakePB), every configuration in `⟨6⟩ ⊕ E₈` has the inner products of one of the 138 orbit matrices
`SRG88K.omP5`**, after reordering the fixed vertices and the orbits:
`⟨u_t, u_t'⟩ = 15 [t = t'] + 25 − 5 Q (3+t) (3+t')` for `t ≤ t'` and `⟨a_i, u_t⟩ = 5 − Q i (3+t)`.
(Of the 138 matrices, 26 occur here.)

The orbit matrix of each of the 3,744 listed solutions is checked by the kernel
(`ClassE8.piece_k`, generated; `class_sound`).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

theorem classE8_all : ∀ k < 12, ∀ s ∈ solsE8.getD k [], HasClass (pieceIII k) clsE8as omP5 s := by
  intro k hk
  interval_cases k
  · exact ClassE8.piece_0
  · exact ClassE8.piece_1
  · exact ClassE8.piece_2
  · exact ClassE8.piece_3
  · exact ClassE8.piece_4
  · exact ClassE8.piece_5
  · exact ClassE8.piece_6
  · exact ClassE8.piece_7
  · exact ClassE8.piece_8
  · exact ClassE8.piece_9
  · exact ClassE8.piece_10
  · exact ClassE8.piece_11

theorem clsE8as_eq (i : Fin 3) :
    vec16 (fn16 (clsE8as.getD i [])) = ((0 : E 8), vec2 (tripleIII i)) := by
  have h : clsE8as.getD i [] = aL16 (tripleIII i) := by fin_cases i <;> rfl
  rw [h]
  exact ((vec16_aL _ (tripleIII_length i)).1).symm

/-- **The census in `⟨6⟩ ⊕ E₈`: every configuration has one of the 138 orbit matrices.** -/
theorem census_E8_orbit (hcert : CertE8) {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8}
    {u : Fin 17 → E 8 × E 8} (h : IsConfig false m a u) :
    ∃ c < 138, ∃ (π : Equiv.Perm (Fin 3)) (τ : Fin 17 ≃ Fin 17),
      (∀ t t' : Fin 17, t ≤ t' → e8e8Form (u (τ t)) (u (τ t')) =
        (if t = t' then 40 else 25) -
          5 * ((((omP5.getD c []).getD (3 + t) []).getD (3 + t') 0 : ℕ) : ℚ)) ∧
      ∀ (i : Fin 3) (t : Fin 17), e8e8Form (a (π i)) (u (τ t)) =
        5 - ((((omP5.getD c []).getD i []).getD (3 + t) 0 : ℕ) : ℚ) := by
  obtain ⟨k, hk, s, hs, π0, τ0, hau, huu⟩ := census_E8 hcert h
  obtain ⟨c, ρ, π1, hc, hU, hB⟩ := classE8_all k hk s hs
  refine ⟨c, by rw [← omP5_length]; exact hc, π1.trans π0, ρ.trans τ0, fun t t' htt => ?_,
    fun i t => ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, huu]
    exact hU t t' htt
  · rw [Equiv.trans_apply, Equiv.trans_apply, hau, ← clsE8as_eq]
    exact hB i t

end SRG88O5O11.Census
