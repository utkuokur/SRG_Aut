import SRG88O5O11.ModelLink
import SRG88O5O11.LeechModel

/-!
# The basis vectors lie in the model lattice

* `bv_mem_graph`: in a model `g ∈ N ↔ IntPsi g ∧ InGraph A (κ g)` (`BlockCanon.roots_model_canon`, `A = AX`
  or `AE`), the basis vectors with integer rows (`s = 1`) lie in `N` if their rows' `κ` are in the graph of `A`.
* `bv_mem_leech`: in the Leech model (`LeechModel.leech_model`: `g ∈ L ↔ ∃ k, g − kρ ∈ N₀ ∧ B(ρ, g − kρ) ∈ ℤ`),
  the basis vectors with `5ψ(bᵢ) = Bψᵢ = 5 Qᵢ + kᵢ · 5ψ(ρ)` lie in `L` if the rows `Qᵢ` are in the graph of `AX`
  and `25 ∣ (5ψ(ρ) ADJ) · Qᵢ`.
-/

namespace SRG88O5O11.ModelMem

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.GlueCode SRG88O5O11.BlockGlue SRG88O5O11.LeechStruct SRG88O5O11.ModelCoords
  SRG88O5O11.ModelLink
open scoped Matrix

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {N : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

/-- The glue class of an integer ψ-row. -/
def kapRow (u : Fin 24 → ℤ) : V6 := fun a => ((kint fun j => u (fl (a, j)) : ℤ) : ZMod 5)

section
variable (hN : PositiveEvenUnimodular B N 24) (hz : IsZeta B N ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)
include hN hz hr ho

theorem psi_bv (D : Data) (i : Fin 24) (p : Fin 6 × Fin 4) :
    psi B ζ r (bv ζ r D i) p = (D.Bpsi i (fl p) : ℚ) / D.s := by
  rw [bv, bvec, psi_vecOf hN hz hr ho]

/-- Membership in a graph model. -/
theorem bv_mem_graph (A : Fin 3 → Fin 3 → ZMod 5)
    (hdef : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph A (kap B ζ r g)) (D : Data) (hs : D.s = 1)
    (hrows : ∀ i, InGraph A (kapRow (D.Bpsi i))) (i : Fin 24) : bv ζ r D i ∈ N := by
  have hp : ∀ p, psi B ζ r (bv ζ r D i) p = (D.Bpsi i (fl p) : ℚ) := fun p => by
    rw [psi_bv hN hz hr ho, hs]; simp
  rw [hdef]
  refine ⟨fun p => ⟨D.Bpsi i (fl p), hp p⟩, ?_⟩
  have : kap B ζ r (bv ζ r D i) = kapRow (D.Bpsi i) := by
    funext a; simp only [kap, kapRow, hp, Int.floor_intCast]
  rw [this]; exact hrows i

/-- Membership in the Leech model. -/
theorem bv_mem_leech {L : Submodule ℤ E}
    (hdef : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph AX (kap B ζ r g))
    (hL : ∀ g, g ∈ L ↔ ∃ k : ℤ, g - k • vecOf ζ r psiRep ∈ N ∧
      ∃ m : ℤ, B (vecOf ζ r psiRep) (g - k • vecOf ζ r psiRep) = m)
    (D : Data) (hs : D.s = 5) (kk : Fin 24 → ℤ) (Q : Matrix (Fin 24) (Fin 24) ℤ)
    (hQ : ∀ i m, D.Bpsi i m = 5 * Q i m + kk i * psi5 (fl.symm m))
    (hrows : ∀ i, InGraph AX (kapRow (Q i)))
    (hB : ∀ i, (25 : ℤ) ∣ ((fun m => psi5 (fl.symm m)) ᵥ* ADJ) ⬝ᵥ Q i) (i : Fin 24) : bv ζ r D i ∈ L := by
  set ρ := vecOf ζ r psiRep
  have hρ : ∀ p, psi B ζ r ρ p = (psi5 p : ℚ) / 5 := fun p => by rw [psi_vecOf hN hz hr ho]; rfl
  have hp : ∀ p, psi B ζ r (bv ζ r D i - kk i • ρ) p = (Q i (fl p) : ℚ) := fun p => by
    have e := hQ i (fl p)
    simp only [Equiv.symm_apply_apply] at e
    have h1 : psi B ζ r (bv ζ r D i - kk i • ρ) p = psi B ζ r (bv ζ r D i) p - kk i * psi B ζ r ρ p := by
      simp only [psi, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul]
    rw [h1, psi_bv hN hz hr ho, hs, hρ, e]; push_cast; ring
  rw [hL]
  refine ⟨kk i, ?_, ?_⟩
  · rw [hdef]
    refine ⟨fun p => ⟨Q i (fl p), hp p⟩, ?_⟩
    have : kap B ζ r (bv ζ r D i - kk i • ρ) = kapRow (Q i) := by
      funext a; simp only [kap, kapRow, hp, Int.floor_intCast]
    rw [this]; exact hrows i
  · obtain ⟨m, hm⟩ := hB i
    refine ⟨m, ?_⟩
    rw [form_flat hN hz hr ho]
    have e1 : psiF B ζ r ρ = fun n => ((psi5 (fl.symm n) : ℤ) : ℚ) / 5 := funext fun n => hρ _
    have e2 : psiF B ζ r (bv ζ r D i - kk i • ρ) = fun n => ((Q i n : ℤ) : ℚ) := funext fun n => by
      rw [psiF, hp, Equiv.apply_symm_apply]
    rw [e1, e2]
    have := congrArg (Int.cast : ℤ → ℚ) hm
    simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul, Matrix.map_apply] at this ⊢
    push_cast at this
    rw [show (m : ℚ) = (25 * m : ℚ) / 25 by ring, ← this]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring

end

end SRG88O5O11.ModelMem
