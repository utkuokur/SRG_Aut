import SRG88O5O11.LeechStruct

/-!
# Relabelling the blocks (Leech step)

* `spRel r π ε`: `r'_b = ±r_{π b}` (sign of `ε b`).  `κ' = rl π ε κ`; the model is kept when `(π, ε)` preserves
  the code (`spRel_model`).
* `shRel r a`: `r'_a = ζ r_a`.  `κ' = κ` (`κ` is invariant under the shift modulo 5), the model is kept
  (`shRel_model`), and `ω'ᵢ = ωᵢ − gen(i)_a r_a` (`shRel_om`).
-/

namespace SRG88O5O11.LeechStruct

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.GlueCode SRG88O5O11.BlockGlue

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {N : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

/-- Signed permutation of the blocks. -/
def spRel (r : Fin 6 → E) (π : Fin 6 → Fin 6) (ε : Fin 6 → ZMod 5) : Fin 6 → E :=
  fun b => sgnQ (ε b) • r (π b)

/-- `ζ` on block `a`. -/
def shRel (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (a : Fin 6) : Fin 6 → E := Function.update r a (ζ (r a))

theorem sgnQ_pm {e : ZMod 5} (he : e = 1 ∨ e = -1) : sgnQ e = 1 ∨ sgnQ e = -1 := by
  rcases he with rfl | rfl
  · simp [sgnQ]
  · simp [sgnQ, show (-1 : ZMod 5) ≠ 1 by decide]

section SP

variable (hz : IsZeta B N ζ) {r : Fin 6 → E} (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)
  {π : Fin 6 → Fin 6} (hπ : Function.Injective π) {ε : Fin 6 → ZMod 5} (hε : Sign ε)

theorem spRel_psi (g : E) (b : Fin 6) (j : Fin 4) :
    psi B ζ (spRel r π ε) g (b, j) = sgnQ (ε b) * psi B ζ r g (π b, j) := by
  simp only [psi, vv, spRel, it_smul, map_smul, smul_eq_mul]

include hr hε in
theorem spRel_block (b : Fin 6) : IsBlock B N ζ (spRel r π ε b) := by
  obtain ⟨hm, hn, hx⟩ := hr (π b)
  rcases sgnQ_pm (hε b) with h1 | h1 <;> simp only [spRel, h1, one_smul, neg_smul]
  · exact ⟨hm, hn, hx⟩
  · exact ⟨N.neg_mem hm, by simp [hn], by simp [map_neg, hx]⟩

include ho hπ in
theorem spRel_orth : Orth B ζ (spRel r π ε) := by
  intro a b hab j
  simp only [spRel, it_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ho (π a) (π b) (fun e => hab (hπ e)) j, mul_zero]

include hπ hε in
theorem spRel_int (g : E) : IntPsi B ζ (spRel r π ε) g ↔ IntPsi B ζ r g := by
  have hs := Finite.injective_iff_surjective.1 hπ
  constructor
  · intro hg p
    obtain ⟨b, hb⟩ := hs p.1
    obtain ⟨n, hn⟩ := hg (b, p.2)
    rw [spRel_psi, hb] at hn
    rcases sgnQ_pm (hε b) with h1 | h1
    · exact ⟨n, by rw [h1, one_mul] at hn; exact hn⟩
    · exact ⟨-n, by rw [h1] at hn; push_cast; linarith⟩
  · intro hg p
    obtain ⟨n, hn⟩ := hg (π p.1, p.2)
    rcases sgnQ_pm (hε p.1) with h1 | h1
    · exact ⟨n, by rw [spRel_psi, hn, h1, one_mul]⟩
    · exact ⟨-n, by rw [spRel_psi, hn, h1]; push_cast; ring⟩

include hε in
theorem spRel_kap {g : E} (hg : IntPsi B ζ r g) :
    kap B ζ (spRel r π ε) g = rl π ε (kap B ζ r g) := by
  funext b
  rw [rl_apply]
  simp only [kap, kint]
  have hfl : ∀ j, ⌊psi B ζ (spRel r π ε) g (b, j)⌋ =
      ⌊sgnQ (ε b) * ((⌊psi B ζ r g (π b, j)⌋ : ℤ) : ℚ)⌋ := by
    intro j
    rw [spRel_psi]
    obtain ⟨n, hn⟩ := hg (π b, j)
    rw [hn, Int.floor_intCast]
  simp only [hfl]
  have := fun j => sgnQ_cast (hε b) (⌊psi B ζ r g (π b, j)⌋)
  push_cast
  simp only [this]
  rcases hε b with h1 | h1 <;> rw [h1] <;> ring

include hπ hε in
theorem spRel_model {M : Fin 3 → Fin 3 → ZMod 5}
    (hM : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph M (kap B ζ r g))
    (hcode : ∀ y, InGraph M y ↔ InGraph M (rl π ε y)) :
    ∀ g, g ∈ N ↔ IntPsi B ζ (spRel r π ε) g ∧ InGraph M (kap B ζ (spRel r π ε) g) := by
  intro g
  rw [hM, spRel_int hπ hε]
  constructor
  · rintro ⟨hg, hgM⟩; exact ⟨hg, by rw [spRel_kap hε hg]; exact (hcode _).1 hgM⟩
  · rintro ⟨hg, hgM⟩; exact ⟨hg, by rw [spRel_kap hε hg] at hgM; exact (hcode _).2 hgM⟩

end SP

section SH

variable (hN : PositiveEvenUnimodular B N 24) (hz : IsZeta B N ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r) (a : Fin 6)

theorem shRel_psi_ne (g : E) {b : Fin 6} (hb : b ≠ a) (j : Fin 4) :
    psi B ζ (shRel ζ r a) g (b, j) = psi B ζ r g (b, j) := by
  simp only [psi, vv, shRel, Function.update_of_ne hb]

include hz in
/-- The shifted block: `ψ'_a = (ψ_{a,1}, ψ_{a,2}, ψ_{a,3}, −Σ ψ_a)`. -/
theorem shRel_psi_a (g : E) :
    psi B ζ (shRel ζ r a) g (a, 0) = psi B ζ r g (a, 1) ∧
    psi B ζ (shRel ζ r a) g (a, 1) = psi B ζ r g (a, 2) ∧
    psi B ζ (shRel ζ r a) g (a, 2) = psi B ζ r g (a, 3) ∧
    psi B ζ (shRel ζ r a) g (a, 3) = -(psi B ζ r g (a, 0) + psi B ζ r g (a, 1) +
      psi B ζ r g (a, 2) + psi B ζ r g (a, 3)) := by
  simp only [psi, vv, shRel, Function.update_self]
  refine ⟨rfl, rfl, rfl, ?_⟩
  show B g ((⇑ζ)^[4] (r a)) = _
  rw [it_four hz]
  simp only [map_neg, map_add]; rfl

include hz hr in
theorem shRel_block (b : Fin 6) : IsBlock B N ζ (shRel ζ r a b) := by
  by_cases hb : b = a
  · subst hb
    simp only [shRel, Function.update_self]
    obtain ⟨hm, hn, hx⟩ := hr b
    exact ⟨hz.mem _ hm, by rw [hz.isom, hn], by rw [hz.isom, hx]⟩
  · simp only [shRel, Function.update_of_ne hb]; exact hr b

include hN hz ho in
theorem shRel_orth : Orth B ζ (shRel ζ r a) := by
  intro b c hbc j
  have key : ∀ i j : ℕ, ∀ b c, b ≠ c → B ((⇑ζ)^[i] (r b)) ((⇑ζ)^[j] (r c)) = 0 :=
    fun i j b c h => orth_pair hz hN.2.1 ho h i j
  simp only [shRel]
  by_cases hb : b = a <;> by_cases hc : c = a
  · exact absurd (hb.trans hc.symm) hbc
  · subst hb
    rw [Function.update_self, Function.update_of_ne hc]
    have := key 1 j b c hbc; simpa using this
  · subst hc
    rw [Function.update_of_ne hb, Function.update_self, ← Function.iterate_succ_apply]
    exact key 0 (j + 1) b c hbc
  · rw [Function.update_of_ne hb, Function.update_of_ne hc]; exact ho b c hbc j

include hz in
theorem shRel_int (g : E) : IntPsi B ζ (shRel ζ r a) g ↔ IntPsi B ζ r g := by
  obtain ⟨e0, e1, e2, e3⟩ := shRel_psi_a hz a (r := r) g
  constructor
  · intro hg p
    obtain ⟨b, j⟩ := p
    by_cases hb : b = a
    · subst hb
      obtain ⟨n0, h0⟩ := hg (b, 0); obtain ⟨n1, h1⟩ := hg (b, 1)
      obtain ⟨n2, h2⟩ := hg (b, 2); obtain ⟨n3, h3⟩ := hg (b, 3)
      rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
      fin_cases j
      · refine ⟨-(n3 + n0 + n1 + n2), ?_⟩
        show psi B ζ r g (b, 0) = _
        push_cast; linarith
      · exact ⟨n0, h0⟩
      · exact ⟨n1, h1⟩
      · exact ⟨n2, h2⟩
    · obtain ⟨n, hn⟩ := hg (b, j)
      rw [shRel_psi_ne a g hb] at hn
      exact ⟨n, hn⟩
  · intro hg p
    obtain ⟨b, j⟩ := p
    by_cases hb : b = a
    · subst hb
      obtain ⟨n0, h0⟩ := hg (b, 0); obtain ⟨n1, h1⟩ := hg (b, 1)
      obtain ⟨n2, h2⟩ := hg (b, 2); obtain ⟨n3, h3⟩ := hg (b, 3)
      fin_cases j
      · exact ⟨n1, by show psi B ζ (shRel ζ r b) g (b, 0) = _; rw [e0, h1]⟩
      · exact ⟨n2, by show psi B ζ (shRel ζ r b) g (b, 1) = _; rw [e1, h2]⟩
      · exact ⟨n3, by show psi B ζ (shRel ζ r b) g (b, 2) = _; rw [e2, h3]⟩
      · exact ⟨-(n0 + n1 + n2 + n3), by
          show psi B ζ (shRel ζ r b) g (b, 3) = _; rw [e3, h0, h1, h2, h3]; push_cast; ring⟩
    · rw [shRel_psi_ne a g hb]; exact hg _

include hz in
theorem shRel_kap {g : E} (hg : IntPsi B ζ r g) : kap B ζ (shRel ζ r a) g = kap B ζ r g := by
  funext b
  rw [kap_eq, kap_eq]
  by_cases hb : b = a
  · subst hb
    obtain ⟨e0, e1, e2, e3⟩ := shRel_psi_a hz b (r := r) g
    have hi := (shRel_int hz b g).2 hg
    have z0 := zof_eq hi b 0; have z1 := zof_eq hi b 1
    have z2 := zof_eq hi b 2; have z3 := zof_eq hi b 3
    have w0 := zof_eq hg b 0; have w1 := zof_eq hg b 1
    have w2 := zof_eq hg b 2; have w3 := zof_eq hg b 3
    rw [e0] at z0; rw [e1] at z1; rw [e2] at z2; rw [e3] at z3
    have : (kint (zof B ζ (shRel ζ r b) g b) : ℚ) =
        kint (zof B ζ r g b) - 5 * (zof B ζ r g b 0 + zof B ζ r g b 1 + zof B ζ r g b 2 +
          zof B ζ r g b 3) := by
      simp only [kint]; push_cast
      rw [z0, z1, z2, z3, ← w0, ← w1, ← w2, ← w3]; ring
    have h' : kint (zof B ζ (shRel ζ r b) g b) = kint (zof B ζ r g b) - 5 * (zof B ζ r g b 0 +
        zof B ζ r g b 1 + zof B ζ r g b 2 + zof B ζ r g b 3) := by exact_mod_cast this
    rw [h']; push_cast
    rw [show (5 : ZMod 5) = 0 by rfl]; ring
  · have : zof B ζ (shRel ζ r a) g b = zof B ζ r g b := by
      funext j; simp only [zof]; rw [shRel_psi_ne a g hb]
    rw [this]

include hz in
theorem shRel_model {M : Fin 3 → Fin 3 → ZMod 5}
    (hM : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph M (kap B ζ r g)) :
    ∀ g, g ∈ N ↔ IntPsi B ζ (shRel ζ r a) g ∧ InGraph M (kap B ζ (shRel ζ r a) g) := by
  intro g
  rw [hM, shRel_int hz]
  constructor
  · rintro ⟨hg, hgM⟩; exact ⟨hg, by rw [shRel_kap hz a hg]; exact hgM⟩
  · rintro ⟨hg, hgM⟩; exact ⟨hg, by rwa [shRel_kap hz a hg] at hgM⟩

include hN hz hr ho in
/-- **`ω'ᵢ = ωᵢ − gen(i)_a r_a`.** -/
theorem shRel_om (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) :
    om ζ (shRel ζ r a) M i = om ζ r M i - ((gen M i a).val : ℤ) • r a := by
  have hr' := shRel_block hz hr a
  have ho' := shRel_orth hN hz ho a
  apply eq_of_psi hN hz hr' ho'
  rw [om_psi hN hz hr' ho']
  funext p
  obtain ⟨b, j⟩ := p
  have e : psi B ζ (shRel ζ r a) (om ζ r M i - ((gen M i a).val : ℤ) • r a) (b, j) =
      psi B ζ (shRel ζ r a) (om ζ r M i) (b, j) -
        ((gen M i a).val : ℚ) * psi B ζ (shRel ζ r a) (r a) (b, j) := by
    simp only [psi, map_sub, LinearMap.sub_apply, ← Int.cast_smul_eq_zsmul ℚ, map_smul,
      LinearMap.smul_apply, smul_eq_mul]; push_cast; rfl
  rw [e]
  by_cases hb : b = a
  · subst hb
    obtain ⟨a0, a1, a2, a3⟩ := shRel_psi_a hz b (r := r) (om ζ r M i)
    obtain ⟨c0, c1, c2, c3⟩ := shRel_psi_a hz b (r := r) (r b)
    simp only [om_psi hN hz hr ho, psi_block hN hz hr ho, omPsi] at a0 a1 a2 a3 c0 c1 c2 c3
    fin_cases j
    · show omPsi M i (b, 0) = psi B ζ (shRel ζ r b) (om ζ r M i) (b, 0) - _ *
        psi B ζ (shRel ζ r b) (r b) (b, 0)
      rw [a0, c0]; simp [omPsi, cart]
    · show omPsi M i (b, 1) = psi B ζ (shRel ζ r b) (om ζ r M i) (b, 1) - _ *
        psi B ζ (shRel ζ r b) (r b) (b, 1)
      rw [a1, c1]; simp [omPsi, cart]
    · show omPsi M i (b, 2) = psi B ζ (shRel ζ r b) (om ζ r M i) (b, 2) - _ *
        psi B ζ (shRel ζ r b) (r b) (b, 2)
      rw [a2, c2]; simp [omPsi, cart]
    · show omPsi M i (b, 3) = psi B ζ (shRel ζ r b) (om ζ r M i) (b, 3) - _ *
        psi B ζ (shRel ζ r b) (r b) (b, 3)
      rw [a3, c3]; simp [omPsi, cart]; ring
  · rw [shRel_psi_ne a _ hb, shRel_psi_ne a _ hb]
    simp only [om_psi hN hz hr ho, psi_block hN hz hr ho, ite_eq_right hb, mul_zero, sub_zero]

end SH

end SRG88O5O11.LeechStruct
