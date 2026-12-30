import SRG88O5O11.ModelLink
import SRG88O5O11.ConfSearchLin

/-!
# From the three congruences to class coordinates

`Λ_rep = {c ∈ ℤ²⁴ : c Mt ≡ 0 (mod 5)}` (N-coordinates).  A basis `H` of it is certified by `Y5 = 5 H⁻¹`
(`Y5 H = 5 I`) and `Y5 = Mt X + 5 W`: then **`lam_exists`**: every `c` with `c Mt ≡ 0` is `λ H` with `λ`
integral (`5 λ = c Y5`).  With `U` (`Uinv U = I`) mapping the class basis to `H`, `K = U H`: `c = d K` for
`d = λ Uinv` (`class_coords`), and **`form_class`**: `K G Kᵀ = G_C` and `Z_C K = K Z` turn `b(x, ζᵉ y)` in
class coordinates into N-coordinates.
-/

namespace SRG88O5O11.RepCoords

open scoped Matrix

theorem lam_exists (H Y5 W : Matrix (Fin 24) (Fin 24) ℤ) (Mt : Matrix (Fin 24) (Fin 3) ℤ)
    (X : Matrix (Fin 3) (Fin 24) ℤ) (hY : Y5 * H = (5 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ))
    (hW : Y5 = Mt * X + (5 : ℤ) • W) (c : Fin 24 → ℤ) (hc : ∀ j, (5 : ℤ) ∣ (c ᵥ* Mt) j) :
    ∃ l : Fin 24 → ℤ, c = l ᵥ* H := by
  choose m hm using hc
  refine ⟨m ᵥ* X + c ᵥ* W, ?_⟩
  have hcM : c ᵥ* Mt = (5 : ℤ) • m := funext fun j => by rw [hm j]; simp
  have e1 : (5 : ℤ) • (m ᵥ* X + c ᵥ* W) = c ᵥ* Y5 := by
    rw [hW, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hcM, Matrix.vecMul_smul, smul_add, Matrix.smul_vecMul]
  have h5 : (5 : ℤ) • ((m ᵥ* X + c ᵥ* W) ᵥ* H) = (5 : ℤ) • c := by
    rw [← Matrix.smul_vecMul, e1, Matrix.vecMul_vecMul, hY, Matrix.vecMul_smul, Matrix.vecMul_one]
  exact (smul_right_injective _ (by norm_num : (5 : ℤ) ≠ 0) h5).symm

theorem class_coords (H U Uinv : Matrix (Fin 24) (Fin 24) ℤ) (hU : Uinv * U = 1) (l : Fin 24 → ℤ) :
    l ᵥ* H = (l ᵥ* Uinv) ᵥ* (U * H) := by
  rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem zpow_K (K Z Zc : Matrix (Fin 24) (Fin 24) ℤ) (hZ : Zc * K = K * Z) (e : ℕ) : Zc ^ e * K = K * Z ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

/-- **The form in class coordinates is the form in N-coordinates.** -/
theorem form_class (K G Gc Z Zc : Matrix (Fin 24) (Fin 24) ℤ) (hK : K * G * Kᵀ = Gc) (hZ : Zc * K = K * Z)
    (d d' : Fin 24 → ℤ) (e : ℕ) :
    (d ᵥ* Gc) ⬝ᵥ (d' ᵥ* Zc ^ e) = ((d ᵥ* K) ᵥ* G) ⬝ᵥ ((d' ᵥ* K) ᵥ* Z ^ e) := by
  calc (d ᵥ* Gc) ⬝ᵥ (d' ᵥ* Zc ^ e) = ((d ᵥ* K ᵥ* G) ᵥ* Kᵀ) ⬝ᵥ (d' ᵥ* Zc ^ e) := by
        rw [← hK]; simp only [Matrix.vecMul_vecMul]
    _ = (d ᵥ* K ᵥ* G) ⬝ᵥ (Kᵀ *ᵥ (d' ᵥ* Zc ^ e)) := by rw [Matrix.dotProduct_mulVec]
    _ = (d ᵥ* K ᵥ* G) ⬝ᵥ ((d' ᵥ* Zc ^ e) ᵥ* K) := by rw [Matrix.mulVec_transpose]
    _ = _ := by simp only [Matrix.vecMul_vecMul, zpow_K K Z Zc hZ e]

/-! ### Certificates of the representatives -/

/-- The certificate of one representative. -/
structure RepCert where
  Mt : Matrix (Fin 24) (Fin 3) ℤ
  H : Matrix (Fin 24) (Fin 24) ℤ
  Y5 : Matrix (Fin 24) (Fin 24) ℤ
  X : Matrix (Fin 3) (Fin 24) ℤ
  W : Matrix (Fin 24) (Fin 24) ℤ
  U : Matrix (Fin 24) (Fin 24) ℤ
  Uinv : Matrix (Fin 24) (Fin 24) ℤ

/-- Its identities: `Mt = PT J6 Rᵀ`, the basis certificate, `U` invertible, and the class's Gram matrix and
`ζ` (the class data of `ConfSearch`, `toM`). -/
structure RepCert.OK (rc : RepCert) (PT : Matrix (Fin 24) (Fin 6) (ZMod 5)) (R : Fin 3 → Fin 6 → ZMod 5)
    (G Z : Matrix (Fin 24) (Fin 24) ℤ) (C : SRG88O5O11.ConfSearch.Cls) : Prop where
  mt : ∀ j, (fun i => (rc.Mt i j : ZMod 5)) = (PT * ModelLink.J6) *ᵥ R j
  y5 : rc.Y5 * rc.H = (5 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ)
  w : rc.Y5 = rc.Mt * rc.X + (5 : ℤ) • rc.W
  u : rc.Uinv * rc.U = 1
  gram : rc.U * rc.H * G * (rc.U * rc.H)ᵀ = SRG88O5O11.ConfSearch.toM C.G
  zeta : SRG88O5O11.ConfSearch.toM C.Z * (rc.U * rc.H) = rc.U * rc.H * Z

/-- **Class coordinates** of a vector satisfying the three congruences of the representative. -/
theorem RepCert.coords {rc : RepCert} {PT : Matrix (Fin 24) (Fin 6) (ZMod 5)} {R : Fin 3 → Fin 6 → ZMod 5}
    {G Z : Matrix (Fin 24) (Fin 24) ℤ} {C : SRG88O5O11.ConfSearch.Cls} (h : rc.OK PT R G Z C) (c : Fin 24 → ℤ)
    (hJ : ∀ j, LagrChart.J ((fun i => (c i : ZMod 5)) ᵥ* PT) (R j) = 0) :
    ∃ d : Fin 24 → ℤ, c = d ᵥ* (rc.U * rc.H) := by
  have hc : ∀ j, (5 : ℤ) ∣ (c ᵥ* rc.Mt) j := by
    intro j
    have e := hJ j
    rw [ModelLink.J_eq, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← h.mt j] at e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    rw [← e]
    simp [Matrix.vecMul, dotProduct]
  obtain ⟨l, hl⟩ := lam_exists rc.H rc.Y5 rc.W rc.Mt rc.X h.y5 h.w c hc
  exact ⟨l ᵥ* rc.Uinv, by rw [hl, class_coords rc.H rc.U rc.Uinv h.u]⟩

end SRG88O5O11.RepCoords
