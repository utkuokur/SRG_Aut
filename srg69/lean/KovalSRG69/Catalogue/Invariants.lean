import KovalSRG69.Catalogue.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Units.Basic

/-!
# Isometry invariants

Two Gram matrices `G` and `G'` are isometric when `Uᵀ G' U = G` for an invertible integer matrix `U` (the notion of
`SMSFormula.Statements.Isometric`).  Then `x ↦ U x` is a bijection of `ℤⁿ` which carries norms and inner products for
`G` to those for `G'` (`Q_mulVec`, `Bf_mulVec`).  So every count of vectors defined by norms and inner products is
the same for `G` and `G'`.  We use:

* `keyCount G q t x`: the number of `w` with `Q w = q` and `Bf w x = t`;
* `profile G K x`: the key counts of `x` for a list `K` of keys `(q, t)`;
* `profCount G q K p`: the number of `x` with `Q x = q` and profile `p` (with `K = []` and `p = []` it is the number
  of vectors of norm `q`).

`profCount_iso`: isometric Gram matrices have the same `profCount`.
-/

namespace KovalSRG69.Catalogue

open Matrix

variable {n : ℕ}

/-- Integral isometry of Gram matrices: `Uᵀ G' U = G` for an invertible integer matrix `U`. -/
def Isometric (G G' : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U ∧ Uᵀ * G' * U = G

theorem Bf_mulVec {G G' U : Matrix (Fin n) (Fin n) ℤ} (h : Uᵀ * G' * U = G) (w x : Fin n → ℤ) :
    Bf G' (U *ᵥ w) (U *ᵥ x) = Bf G w x := by
  unfold Bf
  calc (U *ᵥ w) ⬝ᵥ G' *ᵥ (U *ᵥ x) = (w ᵥ* Uᵀ) ⬝ᵥ (G' *ᵥ (U *ᵥ x)) := by rw [vecMul_transpose]
    _ = w ⬝ᵥ (Uᵀ *ᵥ (G' *ᵥ (U *ᵥ x))) := (dotProduct_mulVec w Uᵀ _).symm
    _ = w ⬝ᵥ (Uᵀ * G' * U) *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec]
    _ = w ⬝ᵥ G *ᵥ x := by rw [h]

theorem Q_mulVec {G G' U : Matrix (Fin n) (Fin n) ℤ} (h : Uᵀ * G' * U = G) (x : Fin n → ℤ) :
    Q G' (U *ᵥ x) = Q G x :=
  Bf_mulVec h x x

/-- An invertible integer matrix acts bijectively on `ℤⁿ`. -/
theorem mulVec_bijective {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U) : Function.Bijective (U *ᵥ ·) := by
  obtain ⟨u, rfl⟩ := hU
  constructor
  · intro x y hxy
    have := congrArg (fun z => (↑u⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ z) hxy
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using this
  · intro y
    exact ⟨(↑u⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ y, by simp only [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩

/-- The number of vectors `w` with `Q w = q` and `Bf w x = t`. -/
noncomputable def keyCount (G : Matrix (Fin n) (Fin n) ℤ) (q t : ℤ) (x : Fin n → ℤ) : ℕ :=
  {w : Fin n → ℤ | Q G w = q ∧ Bf G w x = t}.ncard

/-- The key counts of `x` for the keys `K`. -/
noncomputable def profile (G : Matrix (Fin n) (Fin n) ℤ) (K : List (ℤ × ℤ)) (x : Fin n → ℤ) : List ℕ :=
  K.map fun κ => keyCount G κ.1 κ.2 x

/-- The number of vectors of norm `q` with profile `p`. -/
noncomputable def profCount (G : Matrix (Fin n) (Fin n) ℤ) (q : ℤ) (K : List (ℤ × ℤ)) (p : List ℕ) : ℕ :=
  {x : Fin n → ℤ | Q G x = q ∧ profile G K x = p}.ncard

theorem keyCount_iso {G G' U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U) (h : Uᵀ * G' * U = G) (q t : ℤ)
    (x : Fin n → ℤ) : keyCount G' q t (U *ᵥ x) = keyCount G q t x := by
  unfold keyCount
  have hb := mulVec_bijective hU
  have : {w : Fin n → ℤ | Q G' w = q ∧ Bf G' w (U *ᵥ x) = t} =
      (U *ᵥ ·) '' {w : Fin n → ℤ | Q G w = q ∧ Bf G w x = t} := by
    ext w
    obtain ⟨w0, rfl⟩ := hb.2 w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Q_mulVec h, Bf_mulVec h]
    constructor
    · intro hw; exact ⟨w0, hw, rfl⟩
    · rintro ⟨w1, hw1, he⟩
      rw [← hb.1 he]; exact hw1
  rw [this, Set.ncard_image_of_injective _ hb.1]

theorem profile_iso {G G' U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U) (h : Uᵀ * G' * U = G)
    (K : List (ℤ × ℤ)) (x : Fin n → ℤ) : profile G' K (U *ᵥ x) = profile G K x := by
  unfold profile
  exact List.map_congr_left fun κ _ => keyCount_iso hU h κ.1 κ.2 x

/-- Isometric Gram matrices have the same counts of vectors by norm and profile. -/
theorem profCount_iso {G G' : Matrix (Fin n) (Fin n) ℤ} (hiso : Isometric G G') (q : ℤ) (K : List (ℤ × ℤ))
    (p : List ℕ) : profCount G' q K p = profCount G q K p := by
  obtain ⟨U, hU, h⟩ := hiso
  unfold profCount
  have hb := mulVec_bijective hU
  have : {x : Fin n → ℤ | Q G' x = q ∧ profile G' K x = p} =
      (U *ᵥ ·) '' {x : Fin n → ℤ | Q G x = q ∧ profile G K x = p} := by
    ext x
    obtain ⟨x0, rfl⟩ := hb.2 x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Q_mulVec h, profile_iso hU h]
    constructor
    · intro hx; exact ⟨x0, hx, rfl⟩
    · rintro ⟨x1, hx1, he⟩
      rw [← hb.1 he]; exact hx1
  rw [this, Set.ncard_image_of_injective _ hb.1]

end KovalSRG69.Catalogue
