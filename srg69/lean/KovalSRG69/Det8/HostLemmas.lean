import KovalSRG69.Det8.Transport
import KovalSRG69.Catalogue.Lattice
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The hosts of Section 7: the lemmas behind the certificates

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 7.  A catalogue row is an
integer Gram matrix `G` of an odd unimodular lattice of rank 25; in its coordinates the lattice is `ℤⁿ ⊆ ℚⁿ`
(`latZ`) with the form `xᵀ G y` (`formG`), and a host is a root `t ∈ ℤⁿ`.  Lemma 7.3 and the transport along
isometries (`Neighbour.lean`, `Transport.lean`) lead to a host with `u = 2z` in these coordinates:
`HalfHost (formG G) Γ v (latZ n) z` with the vertices orthogonal to `t`.  The vertices `v_k = w_k` and `z = z₀` are
integer vectors (`HalfHost.exists_int`), with `|z₀|² = 3`, `|w_k|² = 4`, `⟨w_k, z₀⟩ = 2`, and `z₀` is orthogonal to
every vector of norm 1 or 2 (`HalfHost.zperp_int`, Lemma 7.4).

The certificates of a host and the lemmas which turn them into a contradiction:

* a **unit** `e ⊥ t` (Lemma 7.5): `false_of_unit`;
* a **rank** vector `y ≠ 0`, `y ⊥ t`, orthogonal to all vertices, for instance to the whole pool
  `{p : |p|² = 4, ⟨p, z₀⟩ = 2, ⟨p, t⟩ = 0}` (Section 7.4, "rank < 24"; the vertices span `t^⊥`): `false_of_rank`;
  if `y` is orthogonal to every norm-3 vector of `K = t^⊥`, it excludes all candidates at once:
  `false_of_hostrank`;
* a **characteristic** vector `y` (`(G y)_i ≡ G_ii mod 2`) with `2|y|² − ⟨y,t⟩² + 7⟨y,z₀⟩² < 23 |⟨y,z₀⟩|`
  (Corollary 3.3 for the dual vector `x = π_t(y/2)` of the host `N`: `⟨x, v_k⟩ = ⟨y, w_k⟩/2` is an integer since
  `⟨y, w⟩ ≡ |w|² mod 2`, `|x|² = |y|²/4 − ⟨y,t⟩²/8`, `⟨x, u⟩ = ⟨y, z₀⟩`): `false_of_char`.

**Moving `t`** (Kovaľ: "the Weyl group then moves it onto the chosen root"): a reflection `s_g` in a root `g` of `ℤⁿ`
is an isometry of `ℚⁿ` which maps `ℤⁿ` onto itself (`reflQ`), so a host with `u = 2z` at `t` gives one at `s_g(t)`
(`HalfHost.refl`).  A **reflection certificate** (`orbit_rep`) moves every root to a chosen representative.  The
configuration `−v` has `z` replaced by `−z` (`HalfHost.neg`), so one of `±z` suffices.
-/

namespace KovalSRG69.Det8.Host

open Finset Module Matrix
open LinearMap (BilinForm)
open KovalSRG69.Catalogue (Q Bf)

variable {n : ℕ}

/-! ### Integer vectors in `ℚⁿ` -/

/-- An integer vector as a rational vector. -/
def ofInt (x : Fin n → ℤ) : Fin n → ℚ := fun i => (x i : ℚ)

/-- `ofInt` as a `ℤ`-linear map. -/
def ofIntL (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun := ofInt
  map_add' x y := by funext i; simp [ofInt]
  map_smul' c x := by funext i; simp [ofInt]

/-- The lattice `ℤⁿ ⊆ ℚⁿ`. -/
def latZ (n : ℕ) : Submodule ℤ (Fin n → ℚ) := LinearMap.range (ofIntL n)

@[simp] theorem ofInt_apply (x : Fin n → ℤ) (i : Fin n) : ofInt x i = (x i : ℚ) := rfl

theorem ofInt_neg (x : Fin n → ℤ) : ofInt (-x) = -ofInt x := by funext i; simp [ofInt]

theorem ofInt_sub (x y : Fin n → ℤ) : ofInt (x - y) = ofInt x - ofInt y := by funext i; simp [ofInt]

theorem ofInt_zsmul (c : ℤ) (x : Fin n → ℤ) : ofInt (c • x) = (c : ℚ) • ofInt x := by funext i; simp [ofInt]

theorem ofInt_zero : ofInt (0 : Fin n → ℤ) = 0 := by funext i; simp [ofInt]

theorem ofInt_injective : Function.Injective (ofInt (n := n)) := fun _ _ h =>
  funext fun i => Int.cast_injective (α := ℚ) (congrFun h i)

theorem ofInt_mem (x : Fin n → ℤ) : ofInt x ∈ latZ n := ⟨x, rfl⟩

theorem mem_latZ {x : Fin n → ℚ} : x ∈ latZ n ↔ ∃ y, ofInt y = x := Iff.rfl

/-- The form `xᵀ G y` of an integer Gram matrix on `ℚⁿ`. -/
def formG (G : Matrix (Fin n) (Fin n) ℤ) : BilinForm ℚ (Fin n → ℚ) := Matrix.toBilin' (G.map (Int.cast : ℤ → ℚ))

theorem formG_apply (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℚ) :
    formG G x y = x ⬝ᵥ (G.map (Int.cast : ℤ → ℚ)) *ᵥ y :=
  Matrix.toBilin'_apply' _ _ _

theorem formG_ofInt (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    formG G (ofInt x) (ofInt y) = ((Bf G x y : ℤ) : ℚ) := by
  rw [formG_apply]
  simp only [Bf, dotProduct, mulVec, ofInt, Matrix.map_apply]
  push_cast
  rfl

theorem Q_eq_Bf (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : Q G x = Bf G x x := rfl

theorem Bf_add_right (G : Matrix (Fin n) (Fin n) ℤ) (x y y' : Fin n → ℤ) : Bf G x (y + y') = Bf G x y + Bf G x y' := by
  simp [Bf, mulVec_add, dotProduct_add]

theorem Bf_sub_right (G : Matrix (Fin n) (Fin n) ℤ) (x y y' : Fin n → ℤ) : Bf G x (y - y') = Bf G x y - Bf G x y' := by
  simp [Bf, mulVec_sub, dotProduct_sub]

theorem Bf_sub_left (G : Matrix (Fin n) (Fin n) ℤ) (x x' y : Fin n → ℤ) : Bf G (x - x') y = Bf G x y - Bf G x' y := by
  simp [Bf, sub_dotProduct]

theorem Bf_neg_left (G : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) : Bf G (-x) y = -Bf G x y := by
  simp [Bf, neg_dotProduct]

/-! ### Parity -/

/-- For a symmetric integer matrix, `xᵀ G x ≡ Σ_i G_ii x_i (mod 2)`. -/
theorem Q_parity (G : Matrix (Fin n) (Fin n) ℤ) (hG : ∀ i j, G i j = G j i) (x : Fin n → ℤ) :
    2 ∣ Q G x - ∑ i, G i i * x i := by
  set f : Fin n → Fin n → ℤ := fun i j => x i * G i j * x j with hf
  have hQ : Q G x = ∑ i, ∑ j, f i j := by
    simp only [Q, dotProduct, mulVec, hf, Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hsplit : ∀ i j, f i j = (if j < i then f i j else 0) + (if j = i then f i j else 0) +
      (if i < j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.2 h.le]
  have hupper : ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ i, ∑ j, (if j < i then f i j else 0) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : j < i
    · simp only [h, ite_true, hf]; rw [hG j i]; ring
    · simp [h]
  have hdiag : ∑ i, ∑ j, (if j = i then f i j else 0) = ∑ i, f i i := by
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq']; simp
  have htot : Q G x = 2 * ∑ i, ∑ j, (if j < i then f i j else 0) + ∑ i, f i i := by
    rw [hQ, show ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if j < i then f i j else 0) + (if j = i then f i j else 0) +
        (if i < j then f i j else 0)) from sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsplit i j]
    rw [show (∑ i, ∑ j, ((if j < i then f i j else 0) + (if j = i then f i j else 0) +
        (if i < j then f i j else 0))) = ∑ i, ∑ j, (if j < i then f i j else 0) +
        ∑ i, ∑ j, (if j = i then f i j else 0) + ∑ i, ∑ j, (if i < j then f i j else 0) by
      simp only [Finset.sum_add_distrib], hupper, hdiag]
    ring
  have hev : ∀ i, 2 ∣ f i i - G i i * x i := by
    intro i
    have : f i i - G i i * x i = G i i * (x i * (x i - 1)) := by simp only [hf]; ring
    rw [this]
    exact Dvd.dvd.mul_left (Int.even_mul_pred_self (x i)).two_dvd _
  rw [htot, show 2 * ∑ i, ∑ j, (if j < i then f i j else 0) + ∑ i, f i i - ∑ i, G i i * x i =
      2 * ∑ i, ∑ j, (if j < i then f i j else 0) + ∑ i, (f i i - G i i * x i) by
    rw [Finset.sum_sub_distrib]; ring]
  exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun i _ => hev i)

/-! ### A host with `u = 2z` in coordinates -/

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Matrix (Fin n) (Fin n) ℤ} {v : V → Fin n → ℚ} {z : Fin n → ℚ}

namespace HalfHostZ

omit [Fintype V] [DecidableEq V] in
theorem Bf_w_t {w : V → Fin n → ℤ} (hw : ∀ k, ofInt (w k) = v k) {t : Fin n → ℤ}
    (htv : ∀ k, formG G (v k) (ofInt t) = 0) (k : V) : Bf G (w k) t = 0 := by
  have h := htv k
  rw [← hw k, formG_ofInt] at h
  exact_mod_cast h

variable (H : HalfHost (formG G) Γ v (latZ n) z)
include H

theorem exists_int : (∃ z₀ : Fin n → ℤ, ofInt z₀ = z) ∧ ∃ w : V → Fin n → ℤ, ∀ k, ofInt (w k) = v k :=
  ⟨H.z_mem, ⟨fun k => (H.mem k).choose, fun k => (H.mem k).choose_spec⟩⟩

theorem Bf_comm (x y : Fin n → ℤ) : Bf G x y = Bf G y x := by
  have h := H.config.comm (ofInt x) (ofInt y)
  rw [formG_ofInt, formG_ofInt] at h
  exact_mod_cast h

theorem G_symm (i j : Fin n) : G i j = G j i := by
  have h := Bf_comm H (Pi.single i 1) (Pi.single j 1)
  simpa [Bf, mulVec, dotProduct, Pi.single_apply] using h

theorem Q_z {z₀ : Fin n → ℤ} (hz : ofInt z₀ = z) : Q G z₀ = 3 := by
  have h := H.z_z
  rw [← hz, formG_ofInt] at h
  exact_mod_cast h

theorem Q_w {w : V → Fin n → ℤ} (hw : ∀ k, ofInt (w k) = v k) (k : V) : Q G (w k) = 4 := by
  have h := H.config.vertex_self k
  rw [← hw k, formG_ofInt] at h
  exact_mod_cast h

theorem Bf_w_z {z₀ : Fin n → ℤ} (hz : ofInt z₀ = z) {w : V → Fin n → ℤ} (hw : ∀ k, ofInt (w k) = v k) (k : V) :
    Bf G (w k) z₀ = 2 := by
  have h := H.vertex_z k
  rw [← hw k, ← hz, formG_ofInt] at h
  exact_mod_cast h

/-- **Lemma 7.4 in coordinates**: `z₀` is orthogonal to every integer vector of norm 1 or 2. -/
theorem zperp_int {z₀ : Fin n → ℤ} (hz : ofInt z₀ = z) (r : Fin n → ℤ) (hr : Q G r = 1 ∨ Q G r = 2) :
    Bf G r z₀ = 0 := by
  have hr' : formG G (ofInt r) (ofInt r) = 1 ∨ formG G (ofInt r) (ofInt r) = 2 := by
    rw [formG_ofInt]
    rcases hr with h | h
    · left; rw [← Q_eq_Bf, h]; simp
    · right; rw [← Q_eq_Bf, h]; simp
  have h := H.zperp (ofInt_mem r) hr'
  rw [← hz, formG_ofInt] at h
  exact_mod_cast h

end HalfHostZ

theorem ofInt_ne_zero_of_Q {x : Fin n → ℤ} {q : ℤ} (hq : Q G x = q) (hq0 : q ≠ 0) : ofInt x ≠ 0 := by
  intro h
  have : x = 0 := ofInt_injective (by rw [h, ofInt_zero])
  rw [this] at hq
  exact hq0 (by rw [← hq]; simp [Q])

/-! ### The certificates -/

section Certificates

variable (H : HalfHost (formG G) Γ v (latZ n) z)
include H

/-- **A unit of `K`** (Lemma 7.5): a vector `e ⊥ t` of norm 1 excludes the host. -/
theorem false_of_unit (hn : n = 25) {t : Fin n → ℤ} (ht : Q G t = 2) (htv : ∀ k, formG G (v k) (ofInt t) = 0)
    {e : Fin n → ℤ} (he : Q G e = 1) (het : Bf G e t = 0) : False := by
  have hE : finrank ℚ (Fin n → ℚ) = 25 := by rw [Module.finrank_fin_fun, hn]
  refine H.no_unit_of_orth hE (ofInt_ne_zero_of_Q ht (by norm_num)) htv (ofInt_mem e) ?_ ?_
  · rw [formG_ofInt, het]; simp
  · rw [formG_ofInt, ← Q_eq_Bf, he]; simp

/-- **Rank** (Section 7.4): a vector `y ≠ 0` orthogonal to `t` and to all vertices does not exist, since the
vertices span `t^⊥`. -/
theorem false_of_rank (hn : n = 25) {t : Fin n → ℤ} (ht : Q G t = 2) (htv : ∀ k, formG G (v k) (ofInt t) = 0)
    {w : V → Fin n → ℤ} (hw : ∀ k, ofInt (w k) = v k) {y : Fin n → ℤ} (hy : y ≠ 0) (hyt : Bf G y t = 0)
    (hyw : ∀ k, Bf G y (w k) = 0) : False := by
  have hE : finrank ℚ (Fin n → ℚ) = 25 := by rw [Module.finrank_fin_fun, hn]
  have hspan := H.config.mem_span_of_orth hE (ofInt_ne_zero_of_Q ht (by norm_num)) htv
    (x := ofInt y) (by rw [formG_ofInt, hyt]; simp)
  have h0 := H.config.eq_zero_of_coord hspan fun k => by rw [← hw k, formG_ofInt, hyw k]; simp
  exact hy (ofInt_injective (by rw [h0, ofInt_zero]))

/-- **Rank for a pool**: `y ≠ 0`, `y ⊥ t`, orthogonal to every `p` with `|p|² = 4`, `⟨p, z₀⟩ = 2`, `⟨p, t⟩ = 0`. -/
theorem false_of_pool_rank (hn : n = 25) {t : Fin n → ℤ} (ht : Q G t = 2)
    (htv : ∀ k, formG G (v k) (ofInt t) = 0) {z₀ : Fin n → ℤ} (hz : ofInt z₀ = z) {y : Fin n → ℤ} (hy : y ≠ 0)
    (hyt : Bf G y t = 0) (hpool : ∀ p, Q G p = 4 → Bf G p z₀ = 2 → Bf G p t = 0 → Bf G y p = 0) : False := by
  obtain ⟨-, w, hw⟩ := HalfHostZ.exists_int H
  exact false_of_rank H hn ht htv hw hy hyt fun k =>
    hpool _ (HalfHostZ.Q_w H hw k) (HalfHostZ.Bf_w_z H hz hw k) (HalfHostZ.Bf_w_t hw htv k)

/-- **Rank for all candidates at once**: `y ≠ 0`, `y ⊥ t`, orthogonal to every vector of norm 3 orthogonal to `t`
(the pool vectors are `w + z₀` with `w` and `z₀` of this kind). -/
theorem false_of_hostrank (hn : n = 25) {t : Fin n → ℤ} (ht : Q G t = 2)
    (htv : ∀ k, formG G (v k) (ofInt t) = 0) {y : Fin n → ℤ} (hy : y ≠ 0) (hyt : Bf G y t = 0)
    (hy3 : ∀ x, Q G x = 3 → Bf G x t = 0 → Bf G y x = 0) : False := by
  obtain ⟨⟨z₀, hz⟩, w, hw⟩ := HalfHostZ.exists_int H
  have hzt : Bf G z₀ t = 0 := by
    rw [HalfHostZ.Bf_comm H]; exact HalfHostZ.zperp_int H hz t (Or.inr ht)
  have hyz : Bf G y z₀ = 0 := hy3 z₀ (HalfHostZ.Q_z H hz) hzt
  refine false_of_rank H hn ht htv hw hy hyt fun k => ?_
  have hQ : Q G (w k - z₀) = 3 := by
    have e1 := HalfHostZ.Q_w H hw k
    have e2 := HalfHostZ.Bf_w_z H hz hw k
    have e3 := HalfHostZ.Q_z H hz
    have e4 := HalfHostZ.Bf_comm H z₀ (w k)
    rw [Q_eq_Bf] at e1 e3 ⊢
    rw [Bf_sub_left, Bf_sub_right, Bf_sub_right]
    omega
  have ht' : Bf G (w k - z₀) t = 0 := by
    rw [Bf_sub_left, HalfHostZ.Bf_w_t hw htv k, hzt]; simp
  have := hy3 _ hQ ht'
  rw [Bf_sub_right, hyz] at this
  simpa using this

/-- **Corollary 3.3 with a characteristic vector**: `y` with `(G y)_i ≡ G_ii (mod 2)` and
`2|y|² − ⟨y, t⟩² + 7⟨y, z₀⟩² < 23 |⟨y, z₀⟩|` excludes the host with this `z₀`.  The dual vector is
`x = y/2 − (⟨y, t⟩/4) t`. -/
theorem false_of_char {t : Fin n → ℤ} (ht : Q G t = 2) (htv : ∀ k, formG G (v k) (ofInt t) = 0)
    {z₀ : Fin n → ℤ} (hz : ofInt z₀ = z) {y : Fin n → ℤ} (hchar : ∀ i, 2 ∣ (G *ᵥ y) i - G i i)
    (hlt : 2 * Q G y - Bf G y t ^ 2 + 7 * Bf G y z₀ ^ 2 < 23 * |Bf G y z₀|) : False := by
  obtain ⟨-, w, hw⟩ := HalfHostZ.exists_int H
  have HC := H.config
  -- `⟨y, w_k⟩` is even
  have hpar : ∀ x : Fin n → ℤ, 2 ∣ Bf G y x - Q G x := by
    intro x
    have h1 := Q_parity G (HalfHostZ.G_symm H) x
    have h2 : Bf G y x = ∑ i, (G *ᵥ y) i * x i := by
      rw [HalfHostZ.Bf_comm H]
      simp only [Bf, dotProduct]
      exact sum_congr rfl fun i _ => by ring
    have h3 : 2 ∣ ∑ i, (G *ᵥ y) i * x i - ∑ i, G i i * x i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i _ => by rw [← sub_mul]; exact Dvd.dvd.mul_right (hchar i) _
    rw [h2]
    have := dvd_sub h3 h1
    rwa [show ∑ i, (G *ᵥ y) i * x i - ∑ i, G i i * x i - (Q G x - ∑ i, G i i * x i) =
      ∑ i, (G *ᵥ y) i * x i - Q G x by ring] at this
  have hc : ∀ k, ∃ c : ℤ, Bf G y (w k) = 2 * c := by
    intro k
    obtain ⟨c, hc⟩ := hpar (w k)
    refine ⟨c + 2, ?_⟩
    have := HalfHostZ.Q_w H hw k
    omega
  choose c hc using hc
  set β : ℤ := Bf G y t with hβ
  set g : ℤ := Bf G y z₀ with hg
  have htz : Bf G t z₀ = 0 := HalfHostZ.zperp_int H hz t (Or.inr ht)
  have hwt : ∀ k, Bf G t (w k) = 0 := fun k => by
    rw [HalfHostZ.Bf_comm H]; exact HalfHostZ.Bf_w_t hw htv k
  set x : Fin n → ℚ := (1 / 2 : ℚ) • ofInt y - ((β : ℚ) / 4) • ofInt t with hx
  have hxv : ∀ k, formG G x (v k) = c k := by
    intro k
    rw [hx, ← hw k]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, formG_ofInt, hwt k,
      hc k]
    push_cast; ring
  have hxx : formG G x x = (Q G y : ℚ) / 4 - (β : ℚ) ^ 2 / 8 := by
    rw [hx]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, formG_ofInt]
    rw [← Q_eq_Bf, ← Q_eq_Bf, ht, HalfHostZ.Bf_comm H t y, ← hβ]
    push_cast; ring
  have hxu : formG G x (uOf v) = g := by
    rw [H.form_u, ← hz, hx]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, formG_ofInt, htz, ← hg]
    push_cast; ring
  -- moments
  have hsum : ∑ k, c k = 23 * g := by
    have e := sum_coord (formG G) v x
    simp only [hxv, hxu] at e
    exact_mod_cast e
  have hsq : ∑ k, c k ^ 2 ≤ 2 * Q G y - β ^ 2 + 7 * g ^ 2 := by
    have e := HC.moment_le x
    simp only [hxv, hxu, hxx] at e
    have : ((∑ k, c k ^ 2 : ℤ) : ℚ) ≤ ((2 * Q G y - β ^ 2 + 7 * g ^ 2 : ℤ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  have k0 := HalfHost.sum_sq_ge HC.srg.card c 0
  have k1 := HalfHost.sum_sq_ge HC.srg.card c (-1)
  rw [hsum] at k0 k1
  have habs : 23 * |g| ≤ ∑ k, c k ^ 2 := by
    rcases abs_cases g with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  have := hlt
  omega

end Certificates

/-! ### Symmetries: `−v`, and reflections in roots -/

/-- The configuration `−v` is a host with `u = 2(−z)`. -/
theorem HalfHost.neg {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {v : V → E}
    {U : Submodule ℤ E} {z : E} (H : HalfHost B Γ v U z) : HalfHost B Γ (fun k => -v k) U (-z) := by
  refine ⟨⟨H.config.srg, H.config.symm, H.config.pos, fun k l => ?_⟩, H.integral, fun k => U.neg_mem (H.mem k),
    U.neg_mem H.z_mem, ?_⟩
  · simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact H.config.gramMatrix k l
  · simp only [uOf, Finset.sum_neg_distrib, smul_neg, H.u_eq.symm]

/-- The reflection `x ↦ x − ⟨x, g⟩ g` of `ℚⁿ`. -/
def reflQ (G : Matrix (Fin n) (Fin n) ℤ) (g : Fin n → ℤ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  LinearMap.id - ((formG G).flip (ofInt g)).smulRight (ofInt g)

theorem reflQ_apply (g : Fin n → ℤ) (x : Fin n → ℚ) : reflQ G g x = x - formG G x (ofInt g) • ofInt g := rfl

/-- The reflection of an integer vector. -/
def reflZ (G : Matrix (Fin n) (Fin n) ℤ) (g r : Fin n → ℤ) : Fin n → ℤ := r - Bf G r g • g

theorem reflQ_ofInt (g r : Fin n → ℤ) : reflQ G g (ofInt r) = ofInt (reflZ G g r) := by
  rw [reflQ_apply, formG_ofInt, reflZ, ofInt_sub, ofInt_zsmul]

theorem reflQ_form (hs : (formG G).IsSymm) {g : Fin n → ℤ} (hg : Q G g = 2) (x y : Fin n → ℚ) :
    formG G (reflQ G g x) (reflQ G g y) = formG G x y := by
  have hgg : formG G (ofInt g) (ofInt g) = 2 := by rw [formG_ofInt, ← Q_eq_Bf, hg]; simp
  simp only [reflQ_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hgg]
  rw [hs.eq (ofInt g) y]
  ring

theorem reflQ_reflQ {g : Fin n → ℤ} (hg : Q G g = 2) (x : Fin n → ℚ) : reflQ G g (reflQ G g x) = x := by
  have hgg : formG G (ofInt g) (ofInt g) = 2 := by rw [formG_ofInt, ← Q_eq_Bf, hg]; simp
  simp only [reflQ_apply, map_sub, map_smul, hgg]
  module

theorem map_reflQ_latZ {g : Fin n → ℤ} (hg : Q G g = 2) :
    (latZ n).map ((reflQ G g).restrictScalars ℤ) = latZ n := by
  apply le_antisymm
  · rintro _ ⟨x, ⟨r, rfl⟩, rfl⟩
    exact ⟨reflZ G g r, (reflQ_ofInt g r).symm⟩
  · rintro x ⟨r, rfl⟩
    refine ⟨reflQ G g (ofInt r), ⟨reflZ G g r, (reflQ_ofInt g r).symm⟩, ?_⟩
    exact reflQ_reflQ hg _

/-- **A host with `u = 2z` along a reflection**: from the host at `t` to the host at `s_g(t)`. -/
theorem HalfHost.refl (H : HalfHost (formG G) Γ v (latZ n) z) {g : Fin n → ℤ} (hg : Q G g = 2) {t : Fin n → ℤ}
    (htv : ∀ k, formG G (v k) (ofInt t) = 0) :
    HalfHost (formG G) Γ (fun k => reflQ G g (v k)) (latZ n) (reflQ G g z) ∧
      ∀ k, formG G (reflQ G g (v k)) (ofInt (reflZ G g t)) = 0 := by
  have hs := H.config.symm
  have Hm := H.map (reflQ G g) (reflQ_form hs hg) hs H.config.pos
  rw [map_reflQ_latZ hg] at Hm
  refine ⟨Hm, fun k => ?_⟩
  rw [← reflQ_ofInt, reflQ_form hs hg, htv k]

/-! ### The reflection certificate -/

/-- **Every root to a representative**: if `P` is preserved by the reflections in the generators, the roots are
listed in `order` (the first `m` are the representatives), and every later entry is moved by a generator to an
earlier one, then `P` of any root gives `P` of a representative. -/
theorem orbit_rep (gens order : List (Fin n → ℤ)) (m : ℕ) (P : (Fin n → ℤ) → Prop)
    (hP : ∀ g ∈ gens, ∀ r, P r → P (reflZ G g r))
    (hstep : ∀ i (hi : i < order.length), m ≤ i → ∃ g ∈ gens, ∃ j, ∃ hj : j < i,
      order[j]'(hj.trans hi) = reflZ G g order[i])
    (hall : ∀ r, Q G r = 2 → r ∈ order) :
    ∀ r, Q G r = 2 → P r → ∃ c, ∃ hc : c < order.length, c < m ∧ P order[c] := by
  have key : ∀ i (hi : i < order.length), P order[i] → ∃ c, ∃ hc : c < order.length, c < m ∧ P order[c] := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi hPi
      by_cases him : i < m
      · exact ⟨i, hi, him, hPi⟩
      · obtain ⟨g, hg, j, hj, hjo⟩ := hstep i hi (not_lt.1 him)
        exact ih j hj (hj.trans hi) (hjo ▸ hP g hg _ hPi)
  intro r hr hPr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall r hr)
  exact key i hi hPr

end KovalSRG69.Det8.Host
