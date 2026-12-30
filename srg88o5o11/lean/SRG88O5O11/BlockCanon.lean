import SRG88O5O11.BlockGlue

/-!
# The model of `BlockGlue.roots_model` with the code exactly `graph AX` or `graph AE`

`roots_model_canon`: relabelling the blocks (`r'_b = ±r_{σ b}`, `σ = π⁻¹`, the sign of `ε (σ b)`) turns
`κ(g) = (εᵢ y_{π i})ᵢ` into `κ'(g) = y`: **`g ∈ L` iff `ψ'(g) ∈ ℤ²⁴` and `κ'(g)` lies in the graph of `AX` or of
`AE`.**
-/

namespace SRG88O5O11.BlockGlue

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.GlueCode

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

/-- `±1` in `ℚ` for a sign `±1` of `ZMod 5`. -/
def sgnQ (e : ZMod 5) : ℚ := if e = 1 then 1 else -1

theorem sgnQ_cast {e : ZMod 5} (he : e = 1 ∨ e = -1) (n : ℤ) :
    ((⌊sgnQ e * n⌋ : ℤ) : ZMod 5) = e * (n : ZMod 5) := by
  rcases he with rfl | rfl
  · simp [sgnQ]
  · simp only [sgnQ, show (-1 : ZMod 5) ≠ 1 by decide, ite_false]
    rw [show (-1 : ℚ) * n = ((-n : ℤ) : ℚ) by push_cast; ring, Int.floor_intCast]
    push_cast; ring

theorem sgnQ_sq {e : ZMod 5} (he : e = 1 ∨ e = -1) : sgnQ e * sgnQ e = 1 := by
  rcases he with rfl | rfl
  · simp [sgnQ]
  · simp [sgnQ, show (-1 : ZMod 5) ≠ 1 by decide]

/-- **The canonical model.** -/
theorem roots_model_canon (h : PositiveEvenUnimodular B L 24)
    (hne : Nonempty (Root B L)) (hz : IsZeta B L ζ) :
    ∃ r : Fin 6 → E, (∀ a, IsBlock B L ζ (r a)) ∧ Orth B ζ r ∧
      ((∀ g, g ∈ L ↔ IntPsi B ζ r g ∧ InGraph AX (kap B ζ r g)) ∨
       (∀ g, g ∈ L ↔ IntPsi B ζ r g ∧ InGraph AE (kap B ζ r g))) := by
  classical
  obtain ⟨r, hr, ho, π, ε, hπ, hε, hM⟩ := roots_model h hne hz
  have hsym := h.2.1
  set e := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπ) with he
  set σ : Fin 6 → Fin 6 := ⇑e.symm with hσ
  have hπσ : ∀ b, π (σ b) = b := fun b => e.apply_symm_apply b
  have hσπ : ∀ i, σ (π i) = i := fun i => e.symm_apply_apply i
  have hσinj : Function.Injective σ := e.symm.injective
  set c : Fin 6 → ℚ := fun b => sgnQ (ε (σ b)) with hc
  have hc2 : ∀ b, c b * c b = 1 := fun b => sgnQ_sq (hε _)
  set r' : Fin 6 → E := fun b => c b • r (σ b) with hr'
  -- blocks
  have hr'b : ∀ b, IsBlock B L ζ (r' b) := by
    intro b
    have hcb : c b = 1 ∨ c b = -1 := by
      simp only [hc, sgnQ]; split_ifs <;> simp
    obtain ⟨hm, hn, hx⟩ := hr (σ b)
    rcases hcb with h1 | h1 <;> simp only [hr', h1, one_smul, neg_smul] <;>
      first
        | exact ⟨hm, hn, hx⟩
        | exact ⟨L.neg_mem hm, by simp [hn], by simp [map_neg, hx]⟩
  have ho' : Orth B ζ r' := by
    intro a b hab j
    simp only [hr', it_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ho (σ a) (σ b) (fun e => hab (hσinj e)) j, mul_zero]
  -- `ψ'` and `κ'`
  have hpsi : ∀ g p, psi B ζ r' g p = c p.1 * psi B ζ r g (σ p.1, p.2) := by
    intro g p
    simp only [psi, vv, hr', it_smul, map_smul, smul_eq_mul]
  have hcp : ∀ b, c b = 1 ∨ c b = -1 := fun b => by
    simp only [hc, sgnQ]; split_ifs <;> simp
  have hint : ∀ g, IntPsi B ζ r' g ↔ IntPsi B ζ r g := by
    intro g
    constructor
    · intro hg p
      obtain ⟨n, hn⟩ := hg (π p.1, p.2)
      rw [hpsi, hσπ] at hn
      rcases hcp (π p.1) with h1 | h1
      · exact ⟨n, by rw [h1, one_mul] at hn; exact hn⟩
      · exact ⟨-n, by rw [h1] at hn; push_cast; linarith⟩
    · intro hg p
      obtain ⟨n, hn⟩ := hg (σ p.1, p.2)
      rcases hcp p.1 with h1 | h1
      · exact ⟨n, by rw [hpsi, hn, h1, one_mul]⟩
      · exact ⟨-n, by rw [hpsi, hn, h1]; push_cast; ring⟩
  have hkap : ∀ g, IntPsi B ζ r g → rl π ε (kap B ζ r' g) = kap B ζ r g := by
    intro g hg
    funext i
    rw [rl_apply]
    simp only [kap, kint]
    have hfl : ∀ j, ⌊psi B ζ r' g (π i, j)⌋ = ⌊sgnQ (ε i) * ((⌊psi B ζ r g (i, j)⌋ : ℤ) : ℚ)⌋ := by
      intro j
      rw [hpsi, hσπ]
      obtain ⟨n, hn⟩ := hg (i, j)
      simp only [hc, hσπ, hn, Int.floor_intCast]
    simp only [hfl]
    have := fun j => sgnQ_cast (hε i) (⌊psi B ζ r g (i, j)⌋)
    push_cast
    simp only [this]
    rcases hε i with h1 | h1 <;> rw [h1] <;> ring
  refine ⟨r', hr'b, ho', ?_⟩
  have key : ∀ M : Fin 3 → Fin 3 → ZMod 5,
      (∀ g, g ∈ L ↔ IntPsi B ζ r g ∧ ∃ y, rl π ε y = kap B ζ r g ∧ InGraph M y) →
      ∀ g, g ∈ L ↔ IntPsi B ζ r' g ∧ InGraph M (kap B ζ r' g) := by
    intro M hMg g
    rw [hMg, hint]
    constructor
    · rintro ⟨hg, y, hy, hyM⟩
      refine ⟨hg, ?_⟩
      have : y = kap B ζ r' g := rl_injective hπ hε (hy.trans (hkap g hg).symm)
      rw [← this]; exact hyM
    · rintro ⟨hg, hM'⟩
      exact ⟨hg, _, hkap g hg, hM'⟩
  rcases hM with hM | hM
  · exact Or.inl (key _ hM)
  · exact Or.inr (key _ hM)

end SRG88O5O11.BlockGlue
