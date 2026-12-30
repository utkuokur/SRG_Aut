import SRG88O5O11.ModelLagr
import SRG88O5O11.LagrSem

/-!
# Words of automorphisms and the transport of `Λ`

`intWord letter fuel w`: the product of the integer letter matrices of a word, in the order of
`LagrSem.wordMat`.  If every letter preserves `G`, commutes with `Z` and reduces mod 5 to the certificate's
letter (`(letter k) PT = PT (mat k)`), so does every word (`intWord_G`, `intWord_Z`, `intWord_PT`).

**`transport`**: given the Lagrangian classification of a model (`hlagr`, the theorem `LagrData.N_*.lagr`),
there is a word `w` such that for every `x ∈ Λ` the transported coordinates `ic x · intWord w` satisfy the three
congruences `J(c' PT, R_j) = 0` of the representative `rep (w % 32)`.
-/

namespace SRG88O5O11.ModelWord

open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.BlockGlue SRG88O5O11.ModelCoords SRG88O5O11.ModelLink SRG88O5O11.ModelLagr
  SRG88O5O11.Struct SRG88O5O11.LagrSem
open scoped Matrix

/-- The integer matrix of a word (as `wordMat`). -/
def intWord (letter : ℕ → Matrix (Fin 24) (Fin 24) ℤ) : ℕ → ℕ → Matrix (Fin 24) (Fin 24) ℤ
  | 0, _ => 1
  | fuel + 1, w => if w = 0 then 1 else letter (w % 16 - 1) * intWord letter fuel (w / 16)

variable (letter : ℕ → Matrix (Fin 24) (Fin 24) ℤ)

theorem intWord_G (G : Matrix (Fin 24) (Fin 24) ℤ) (hG : ∀ k, letter k * G * (letter k)ᵀ = G) :
    ∀ fuel w, intWord letter fuel w * G * (intWord letter fuel w)ᵀ = G := by
  intro fuel
  induction fuel with
  | zero => intro w; simp [intWord]
  | succ fuel ih =>
    intro w
    by_cases hw : w = 0
    · simp [intWord, hw]
    · simp only [intWord, hw, ite_false, Matrix.transpose_mul]
      rw [show letter (w % 16 - 1) * intWord letter fuel (w / 16) * G *
          ((intWord letter fuel (w / 16))ᵀ * (letter (w % 16 - 1))ᵀ) =
          letter (w % 16 - 1) * (intWord letter fuel (w / 16) * G * (intWord letter fuel (w / 16))ᵀ) *
            (letter (w % 16 - 1))ᵀ by simp only [Matrix.mul_assoc], ih, hG]

theorem intWord_Z (Z : Matrix (Fin 24) (Fin 24) ℤ) (hZ : ∀ k, letter k * Z = Z * letter k) :
    ∀ fuel w, intWord letter fuel w * Z = Z * intWord letter fuel w := by
  intro fuel
  induction fuel with
  | zero => intro w; simp [intWord]
  | succ fuel ih =>
    intro w
    by_cases hw : w = 0
    · simp [intWord, hw]
    · simp only [intWord, hw, ite_false]
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc]

theorem intWord_PT (mat : ℕ → ℕ) (PT : Matrix (Fin 24) (Fin 6) (ZMod 5))
    (hPT : ∀ k, (letter k).map (Int.cast : ℤ → ZMod 5) * PT = PT * matOf (mat k)) :
    ∀ fuel w, (intWord letter fuel w).map (Int.cast : ℤ → ZMod 5) * PT = PT * wordMat mat fuel w := by
  have key : ∀ A C : Matrix (Fin 24) (Fin 24) ℤ,
      (A * C).map (Int.cast : ℤ → ZMod 5) = A.map Int.cast * C.map Int.cast :=
    fun A C => Matrix.map_mul (f := Int.castRingHom (ZMod 5))
  intro fuel
  induction fuel with
  | zero => intro w; simp [intWord, wordMat, Matrix.map_one]
  | succ fuel ih =>
    intro w
    by_cases hw : w = 0
    · simp [intWord, wordMat, hw, Matrix.map_one]
    · simp only [intWord, wordMat, hw, ite_false]
      rw [key, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hPT, Matrix.mul_assoc]

/-! ### Transport -/

section
variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]
  (hG : IsSRG88 G) {σ : G ≃g G} (hord : orderOf σ = 5) (hσ5 : σ ^ 5 = 1)
  {N N₀ : Submodule ℤ (Esp σ)} {D : Data} (hD : D.OK)
  (hN₀ : PositiveEvenUnimodular (bE σ hσ5) N₀ 24) (hz₀ : IsZeta (bE σ hσ5) N₀ (zetaE σ hσ5))
  {r : Fin 6 → Esp σ} (hr : ∀ a, IsBlock (bE σ hσ5) N₀ (zetaE σ hσ5) (r a)) (ho : Orth (bE σ hσ5) (zetaE σ hσ5) r)
  (hNint : N ≤ (bE σ hσ5).dualSubmodule N) (hb : ∀ i, bv (zetaE σ hσ5) r D i ∈ N)
  (hNζ : ∀ x ∈ N, zetaE σ hσ5 x ∈ N) (hL0N : L0 σ hσ5 ≤ N)

include hG hord hD hN₀ hz₀ hr ho hNint hb hNζ hL0N in
/-- **Transport of `Λ` to a representative.** -/
theorem transport (mat : ℕ → ℕ) (rep : ℕ → ℕ × ℕ × ℕ)
    (hPT : ∀ k, (letter k).map (Int.cast : ℤ → ZMod 5) * D.PT = D.PT * matOf (mat k))
    (hlagr : ∀ W : Submodule (ZMod 5) LagrChart.V, LagrChart.Isotropic W → LagrChart.CoIsotropic W →
      ∃ w : ℕ, ∀ x ∈ W, LagrChart.J (x ᵥ* wordMat mat 16 (w / 32)) (dec (rep (w % 32)).1) = 0 ∧
        LagrChart.J (x ᵥ* wordMat mat 16 (w / 32)) (dec (rep (w % 32)).2.1) = 0 ∧
        LagrChart.J (x ᵥ* wordMat mat 16 (w / 32)) (dec (rep (w % 32)).2.2) = 0) :
    ∃ w : ℕ, ∀ x ∈ Lag σ hσ5 N,
      let c' := fun i => (((ic (bE σ hσ5) (zetaE σ hσ5) r D x ᵥ* intWord letter 16 (w / 32)) i : ℤ) : ZMod 5)
      LagrChart.J (c' ᵥ* D.PT) (dec (rep (w % 32)).1) = 0 ∧
        LagrChart.J (c' ᵥ* D.PT) (dec (rep (w % 32)).2.1) = 0 ∧
        LagrChart.J (c' ᵥ* D.PT) (dec (rep (w % 32)).2.2) = 0 := by
  obtain ⟨w, hw⟩ := hlagr _ (Wl_iso hG hσ5 hD hN₀ hz₀ hr ho hNint hb hNζ hL0N)
    (Wl_coiso hG hord hσ5 hD hN₀ hz₀ hr ho hNint hb hNζ hL0N)
  refine ⟨w, fun x hx => ?_⟩
  have hF := hw _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  have e : (fun i => (((ic (bE σ hσ5) (zetaE σ hσ5) r D x ᵥ* intWord letter 16 (w / 32)) i : ℤ) : ZMod 5)) ᵥ*
      D.PT = Fv (bE σ hσ5) (zetaE σ hσ5) r D x ᵥ* wordMat mat 16 (w / 32) := by
    have hc : (fun i => (((ic (bE σ hσ5) (zetaE σ hσ5) r D x ᵥ* intWord letter 16 (w / 32)) i : ℤ) : ZMod 5)) =
        (fun i => ((ic (bE σ hσ5) (zetaE σ hσ5) r D x i : ℤ) : ZMod 5)) ᵥ*
          (intWord letter 16 (w / 32)).map (Int.cast : ℤ → ZMod 5) := by
      funext i; simp [Matrix.vecMul, dotProduct]
    rw [hc, Fv, Matrix.vecMul_vecMul, intWord_PT letter mat D.PT hPT, Matrix.vecMul_vecMul]
  simp only
  rw [e]
  exact hF

end

end SRG88O5O11.ModelWord
