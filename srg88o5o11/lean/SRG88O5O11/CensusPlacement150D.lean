import SRG88O5O11.CensusPlacement
import SRG88O5O11.CensusGlue150
import SRG88O5O11.A4A2InD16

/-!
# Determinant 150: the glued lattice in `D₁₆⁺`

If the even unimodular lattice `Λ ⊇ M × (A₄ ⊕ A₂ ⊕ ⟨10⟩)` of `Census.exists_unimodular_150` is carried
by a rational isometry `φ` onto `D₁₆⁺` or `D₁₆⁻`, then a signed permutation (`A4A2InD16`), followed if
necessary by the sign change of coordinate 15, carries `Λ` onto `D₁₆⁺` and the six simple roots of
`A₄ ⊕ A₂` onto `stdD = (e₀ − e₁, …, e₃ − e₄, e₅ − e₆, e₆ − e₇)`.

`exists_d16_frame`: there is a rational isometry `Φ` which carries `Λ` onto `D₁₆⁺` and the six simple
roots of `A₄ ⊕ A₂` onto `stdD`.
-/

namespace SRG88O5O11

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.D16Overlattice
  IntegralLattices.LatticeProduct IntegralLattices.AmbientShortVectors IntegralLattices.E8Lattice
  IntegralLattices.EvenUnimodular
open IntegralLattices.SignedPerm A4A2InD16

namespace Census

open IntegralLattices.MaximalEvenEnlargement IntegralLattices.DiscriminantGroup

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

theorem signFlip_stdD (k : Fin 6) : signFlip 15 (stdD k) = stdD k := by
  fin_cases k
  · show signFlip 15 (e 0 - e 1) = e 0 - e 1
    rw [map_sub, signFlip_e 15 0 (by decide), signFlip_e 15 1 (by decide)]
  · show signFlip 15 (e 1 - e 2) = e 1 - e 2
    rw [map_sub, signFlip_e 15 1 (by decide), signFlip_e 15 2 (by decide)]
  · show signFlip 15 (e 2 - e 3) = e 2 - e 3
    rw [map_sub, signFlip_e 15 2 (by decide), signFlip_e 15 3 (by decide)]
  · show signFlip 15 (e 3 - e 4) = e 3 - e 4
    rw [map_sub, signFlip_e 15 3 (by decide), signFlip_e 15 4 (by decide)]
  · show signFlip 15 (e 5 - e 6) = e 5 - e 6
    rw [map_sub, signFlip_e 15 5 (by decide), signFlip_e 15 6 (by decide)]
  · show signFlip 15 (e 6 - e 7) = e 6 - e 7
    rw [map_sub, signFlip_e 15 6 (by decide), signFlip_e 15 7 (by decide)]

/-- A rational isometry onto `D₁₆⁺` with `A₄ ⊕ A₂` in standard position. -/
theorem exists_d16_frame {σ : G ≃g G} {Λ : Submodule ℤ (Space σ × (Fin 7 → ℚ))}
    (hK : ∀ y ∈ ComplementA4A2.lattice, ((0, y) : Space σ × (Fin 7 → ℚ)) ∈ Λ)
    (φ : (Space σ × (Fin 7 → ℚ)) ≃ₗ[ℚ] E 16)
    (hφ : ∀ x y, dotForm 16 (φ x) (φ y) = ambForm150 σ x y)
    (hmap : Λ.map (zmap φ) = d16plus ∨ Λ.map (zmap φ) = d16minus) :
    ∃ Φ : (Space σ × (Fin 7 → ℚ)) ≃ₗ[ℚ] E 16,
      (∀ x y, dotForm 16 (Φ x) (Φ y) = ambForm150 σ x y) ∧ Λ.map (zmap Φ) = d16plus ∧
      ∀ k : Fin 6, Φ ((0, Pi.single k.castSucc 1) : Space σ × (Fin 7 → ℚ)) = stdD k := by
  set r : Fin 6 → E 16 := fun k => φ ((0, Pi.single k.castSucc 1) : Space σ × (Fin 7 → ℚ))
    with hrdef
  have hgram : ∀ k l, dotForm 16 (r k) (r l) = gramA4A2 k l := by
    intro k l
    rw [hrdef, hφ]
    change form σ 0 0 + ComplementA4A2.form (Pi.single k.castSucc 1) (Pi.single l.castSucc 1) = _
    rw [ComplementA4A2.form_single]
    simp only [map_zero, zero_add]
    fin_cases k <;> fin_cases l <;> rfl
  have hroot : ∀ k, IsRootD (r k) := by
    intro k
    have hmem : r k ∈ Λ.map (zmap φ) :=
      Submodule.mem_map.mpr ⟨_, hK _ (ComplementA4A2.single_mem _), rfl⟩
    apply isRootD_of_int
    · exact int_coords_of_root16 (r k) (by rcases hmap with h | h
                                           · exact Or.inl (h ▸ hmem)
                                           · exact Or.inr (h ▸ hmem))
        (by rw [hgram]; fin_cases k <;> rfl)
    · rw [hgram]; fin_cases k <;> rfl
  obtain ⟨π, s, hπ⟩ := exists_sp_A4A2 r hroot hgram
  have hiso1 : ∀ x y, dotForm 16 ((φ.trans (signedPerm π s)) x) ((φ.trans (signedPerm π s)) y) =
      ambForm150 σ x y := by
    intro x y
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, signedPerm_isometry, hφ]
  have hL : Λ.map (zmap (φ.trans (signedPerm π s))) = d16plus ∨
      Λ.map (zmap (φ.trans (signedPerm π s))) = d16minus := by
    rw [zmap_trans]
    exact map_signedPerm_d16 π s hmap
  obtain ⟨Φ, hΦ, hΛΦ, hΦφ⟩ := exists_isometry_d16plus 15 _ hiso1 hL
  refine ⟨Φ, hΦ, hΛΦ, fun k => ?_⟩
  rcases hΦφ with rfl | rfl
  · exact hπ k
  · rw [LinearEquiv.trans_apply]
    change signFlip 15 (signedPerm π s (r k)) = stdD k
    rw [hπ k, signFlip_stdD]

end Census

end SRG88O5O11
