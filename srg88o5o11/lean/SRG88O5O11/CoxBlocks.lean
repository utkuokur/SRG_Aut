import SRG88O5O11.ZetaRoots
import SRG88O5O11.VenkovCoxeter

/-!
# Coxeter blocks: orthogonal copies of `A₄` on which `ζ` acts as a Coxeter element

A *block* is a lattice vector `r` with `B(r, r) = 2` and `B(r, ζ r) = −1`; then `r, ζr, ζ²r, ζ³r` have the Gram
matrix of `A₄` (`block_gram`).

`extend`: let `L` be even unimodular of rank 24 with roots and `ζ` of order 5 without fixed vectors.  If `k < 6`
pairwise orthogonal blocks are given, there is another block orthogonal to all of them.

Proof.  The blocks span a space `W` of dimension `≤ 4k < 24`, and the roots span everything (Venkov,
`VenkovCoxeter.rootSpan_eq_top`), so some root `s` is not in `W`.  Put `z_a = (B(s, ζʲ r_a))_{j<4} ∈ {−1, 0, 1}⁴`.
* `u = 5s − Σ_a Σ_j (adj z_a)_j ζʲ r_a` (`adj` the adjugate of the Cartan matrix) is orthogonal to `W`, non-zero,
  and `B(u, u) = 50 − 5 Σ_a N(z_a)` with `N(z) = zᵀ adj z`; so `Σ_a N(z_a) < 10`.
* For `m = 1, 2`, `t_m = s − ζᵐ s − Σ_a Σ_j (d_m z_a)_j ζʲ r_a` (`d_m = (1 − ζᵐ) C⁻¹`, an integer matrix) lies in
  `L`, is orthogonal to `W`, and `B(t_m, t_m) = 4 − 2 B(s, ζᵐ s) + Σ_a g_m(z_a)`.
* A table over `{−1, 0, 1}⁴` (`table`) and `B(s, ζs) + B(s, ζ²s) = −1` give an `m` with `B(t_m, t_m) = 2`, or
  `B(t_m, t_m) = 0`; then `t_m = 0`, so `s − ζᵐ s ∈ W` and `s ∈ W`, a contradiction.
* A root `t ⊥ W` gives the block `t` (if `B(t, ζt) = −1`) or `t + ζ²t`.
-/

namespace SRG88O5O11.CoxBlocks

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

/-! ### Iterates of `ζ` -/

section Iter

theorem it_eq (j : ℕ) (x : E) : (⇑ζ)^[j] x = (ζ ^ j) x := (pow_apply_eq_iterate ζ j x).symm

theorem it_add' (j : ℕ) (x y : E) : (⇑ζ)^[j] (x + y) = (⇑ζ)^[j] x + (⇑ζ)^[j] y := by
  simp only [it_eq, map_add]

theorem it_sub (j : ℕ) (x y : E) : (⇑ζ)^[j] (x - y) = (⇑ζ)^[j] x - (⇑ζ)^[j] y := by
  simp only [it_eq, map_sub]

theorem it_neg (j : ℕ) (x : E) : (⇑ζ)^[j] (-x) = -(⇑ζ)^[j] x := by
  simp only [it_eq, map_neg]

theorem it_smul (j : ℕ) (c : ℚ) (x : E) : (⇑ζ)^[j] (c • x) = c • (⇑ζ)^[j] x := by
  simp only [it_eq, map_smul]

theorem it_comp (i j : ℕ) (x : E) : (⇑ζ)^[i] ((⇑ζ)^[j] x) = (⇑ζ)^[i + j] x :=
  (Function.iterate_add_apply _ i j x).symm

variable (hz : IsZeta B L ζ)
include hz

theorem it_mod (j : ℕ) (x : E) : (⇑ζ)^[j] x = (⇑ζ)^[j % 5] x := by
  conv_lhs => rw [← Nat.mod_add_div j 5, Function.iterate_add_apply]
  congr 1
  induction j / 5 with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Function.iterate_add_apply, hz.pow5, ih]

theorem it_mem (j : ℕ) {x : E} (hx : x ∈ L) : (⇑ζ)^[j] x ∈ L := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact hz.mem _ ih

/-- `ζ⁴ x = −(x + ζx + ζ²x + ζ³x)`. -/
theorem it_four (x : E) :
    (⇑ζ)^[4] x = -(x + ζ x + (⇑ζ)^[2] x + (⇑ζ)^[3] x) := by
  have h := hz.phi x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_zero, id,
    Function.iterate_one] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

/-- `B(ζᵐ x, y) = B(x, ζ^{4m} y)`. -/
theorem B_it_left (m : ℕ) (x y : E) : B ((⇑ζ)^[m] x) y = B x ((⇑ζ)^[4 * m] y) := by
  conv_lhs => rw [show y = (⇑ζ)^[5 * m] y by rw [it_mod hz]; simp]
  rw [show 5 * m = m + 4 * m by ring, Function.iterate_add_apply, isom_iterate hz]

theorem B_it_both (i j : ℕ) (x y : E) : B ((⇑ζ)^[i] x) ((⇑ζ)^[i + j] y) = B x ((⇑ζ)^[j] y) := by
  rw [Function.iterate_add_apply, isom_iterate hz]

end Iter

/-! ### Blocks -/

/-- The Cartan matrix of `A₄`. -/
def cart : Matrix (Fin 4) (Fin 4) ℤ := !![2, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 2]

/-- A block: `B(r, r) = 2`, `B(r, ζ r) = −1`. -/
structure IsBlock (B : BilinForm ℚ E) (L : Submodule ℤ E) (ζ : E ≃ₗ[ℚ] E) (r : E) : Prop where
  mem : r ∈ L
  norm : B r r = 2
  cox : B r (ζ r) = -1

/-- `B(r, ζʲ r)` for `j = 0, …, 4`. -/
def cv : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | 4 => -1
  | _ => 0

section Pairs

variable (hz : IsZeta B L ζ) (hsym : B.IsSymm)
include hz hsym

theorem pair_four (x : E) : B x ((⇑ζ)^[4] x) = B x (ζ x) := by
  have h := B_it_left hz 1 x x
  rw [Function.iterate_one, hsym.eq] at h
  exact h.symm

theorem pair_three (x : E) : B x ((⇑ζ)^[3] x) = B x ((⇑ζ)^[2] x) := by
  have h := B_it_left hz 2 x x
  rw [hsym.eq, it_mod hz (4 * 2)] at h
  exact h.symm

theorem pair_sum (x : E) : B x x + 2 * B x (ζ x) + 2 * B x ((⇑ζ)^[2] x) = 0 := by
  have h := congrArg (B x) (it_four hz x)
  rw [pair_four hz hsym] at h
  simp only [map_neg, map_add, pair_three hz hsym] at h
  linarith

end Pairs

section BlockGram

variable (hz : IsZeta B L ζ) (hsym : B.IsSymm) {r : E} (hr : IsBlock B L ζ r)
include hz hsym hr

theorem block_four : B r ((⇑ζ)^[4] r) = -1 := by
  rw [pair_four hz hsym, hr.cox]

theorem block_two : B r ((⇑ζ)^[2] r) = 0 := by
  have h := pair_sum hz hsym r
  rw [hr.norm, hr.cox] at h
  linarith

theorem block_three : B r ((⇑ζ)^[3] r) = 0 := by
  rw [pair_three hz hsym, block_two hz hsym hr]

theorem block_val (j : ℕ) : B r ((⇑ζ)^[j] r) = cv (j % 5) := by
  rw [it_mod hz]
  have h5 : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases (j % 5)
  · simp [cv, hr.norm]
  · simp [cv, hr.cox]
  · rw [block_two hz hsym hr]; rfl
  · rw [block_three hz hsym hr]; rfl
  · rw [block_four hz hsym hr]; rfl

theorem block_gram_nat (i j : ℕ) :
    B ((⇑ζ)^[i] r) ((⇑ζ)^[j] r) = if i ≤ j then cv ((j - i) % 5) else cv ((i - j) % 5) := by
  split_ifs with hij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [B_it_both hz, block_val hz hsym hr, Nat.add_sub_cancel_left]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hij)
    rw [hsym.eq, B_it_both hz, block_val hz hsym hr, Nat.add_sub_cancel_left]

/-- **The Gram matrix of `r, ζr, ζ²r, ζ³r` is the Cartan matrix of `A₄`.** -/
theorem block_gram (i j : Fin 4) : B ((⇑ζ)^[i] r) ((⇑ζ)^[j] r) = cart i j := by
  rw [block_gram_nat hz hsym hr]
  fin_cases i <;> fin_cases j <;> rfl

end BlockGram

/-! ### Families of orthogonal blocks -/

section Family

variable {k : ℕ}

/-- The vectors `ζʲ r_a` (`j < 4`). -/
def vv (ζ : E ≃ₗ[ℚ] E) (r : Fin k → E) (p : Fin k × Fin 4) : E := (⇑ζ)^[p.2] (r p.1)

/-- `Σ_p c_p ζ^{p.2} r_{p.1}`. -/
def comb (ζ : E ≃ₗ[ℚ] E) (r : Fin k → E) (c : Fin k × Fin 4 → ℚ) : E := ∑ p, c p • vv ζ r p

/-- Pairwise orthogonal blocks. -/
def Orth (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin k → E) : Prop :=
  ∀ a b, a ≠ b → ∀ j : ℕ, B (r a) ((⇑ζ)^[j] (r b)) = 0

theorem B_x_comb (r : Fin k → E) (c : Fin k × Fin 4 → ℚ) (x : E) :
    B x (comb ζ r c) = ∑ p, c p * B x (vv ζ r p) := by
  simp only [comb, map_sum, map_smul, smul_eq_mul]

theorem B_comb_x (r : Fin k → E) (c : Fin k × Fin 4 → ℚ) (x : E) :
    B (comb ζ r c) x = ∑ p, c p * B (vv ζ r p) x := by
  simp only [comb, map_sum, map_smul, LinearMap.smul_apply, LinearMap.coe_sum,
    Finset.sum_apply, smul_eq_mul]

theorem comb_mem_span (r : Fin k → E) (c : Fin k × Fin 4 → ℚ) :
    comb ζ r c ∈ Submodule.span ℚ (Set.range (vv ζ r)) :=
  Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

variable (hz : IsZeta B L ζ) (hsym : B.IsSymm) {r : Fin k → E} (hr : ∀ a, IsBlock B L ζ (r a))
  (ho : Orth B ζ r)

include hz in
theorem vv_mem (hr : ∀ a, IsBlock B L ζ (r a)) (p : Fin k × Fin 4) : vv ζ r p ∈ L :=
  it_mem hz _ (hr p.1).mem

include hz in
theorem comb_mem (hr : ∀ a, IsBlock B L ζ (r a)) (c : Fin k × Fin 4 → ℤ) :
    comb ζ r (fun p => (c p : ℚ)) ∈ L := by
  refine L.sum_mem fun p _ => ?_
  rw [show ((c p : ℚ)) • vv ζ r p = c p • vv ζ r p by rw [Int.cast_smul_eq_zsmul]]
  exact L.smul_mem _ (vv_mem hz hr p)

include hz hsym ho in
theorem orth_pair {a b : Fin k} (hab : a ≠ b) (i j : ℕ) :
    B ((⇑ζ)^[i] (r a)) ((⇑ζ)^[j] (r b)) = 0 := by
  rcases le_total i j with hij | hij
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [B_it_both hz]; exact ho a b hab d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [hsym.eq, B_it_both hz]; exact ho b a (Ne.symm hab) d

include hz hsym hr ho in
theorem B_vv (p q : Fin k × Fin 4) :
    B (vv ζ r p) (vv ζ r q) = if p.1 = q.1 then (cart p.2 q.2 : ℚ) else 0 := by
  unfold vv
  split_ifs with h
  · rw [h]; exact block_gram hz hsym (hr q.1) p.2 q.2
  · exact orth_pair hz hsym ho h _ _

include hz hsym hr ho in
theorem B_comb_vv (c : Fin k × Fin 4 → ℚ) (q : Fin k × Fin 4) :
    B (comb ζ r c) (vv ζ r q) = ∑ j, c (q.1, j) * cart j q.2 := by
  rw [B_comb_x]
  simp only [B_vv hz hsym hr ho, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- The span of the blocks is `ζ`-stable. -/
theorem it_mem_span (hz : IsZeta B L ζ) (r : Fin k → E) (a : Fin k) (j : ℕ) :
    (⇑ζ)^[j] (r a) ∈ Submodule.span ℚ (Set.range (vv ζ r)) := by
  have hg : ∀ i : Fin 4, (⇑ζ)^[i] (r a) ∈ Submodule.span ℚ (Set.range (vv ζ r)) :=
    fun i => Submodule.subset_span ⟨(a, i), rfl⟩
  rw [it_mod hz]
  have h5 : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases (j % 5)
  · exact hg 0
  · exact hg 1
  · exact hg 2
  · exact hg 3
  · rw [it_four hz]
    refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_)
    · exact hg 0
    · exact hg 1
    · exact hg 2
    · exact hg 3

theorem span_stable (hz : IsZeta B L ζ) (r : Fin k → E) (j : ℕ) {x : E}
    (hx : x ∈ Submodule.span ℚ (Set.range (vv ζ r))) :
    (⇑ζ)^[j] x ∈ Submodule.span ℚ (Set.range (vv ζ r)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    unfold vv; rw [it_comp]; exact it_mem_span hz r _ _
  | zero => rw [it_eq, map_zero]; exact Submodule.zero_mem _
  | add y w _ _ hy hw => rw [it_add']; exact Submodule.add_mem _ hy hw
  | smul c y _ hy => rw [it_smul]; exact Submodule.smul_mem _ _ hy

end Family

/-! ### The table over `{−1, 0, 1}⁴` -/

section Table

open Matrix

/-- The adjugate of the Cartan matrix of `A₄` (`cart * adjM = 5`). -/
def adjM : Matrix (Fin 4) (Fin 4) ℤ := !![4, 3, 2, 1; 3, 6, 4, 2; 2, 4, 6, 3; 1, 2, 3, 4]

/-- `B(s, ζ⁴ r) = −(z₀ + z₁ + z₂ + z₃)`. -/
def z4 (z : Fin 4 → ℤ) : ℤ := -(z 0 + z 1 + z 2 + z 3)

/-- `B(s, ζᵉ r)` for `e < 5` from the first four values. -/
def zext (z : Fin 4 → ℤ) : ℕ → ℤ
  | 0 => z 0
  | 1 => z 1
  | 2 => z 2
  | 3 => z 3
  | _ => z4 z

/-- `N(z) = zᵀ adj z`. -/
def nf (z : Fin 4 → ℤ) : ℤ := ∑ i, (adjM *ᵥ z) i * z i

/-- `(1 − ζ) C⁻¹ z` and `(1 − ζ²) C⁻¹ z`. -/
def dd (m : ℕ) (z : Fin 4 → ℤ) : Fin 4 → ℤ :=
  if m = 1 then ![z 0 + z 1 + z 2 + z 3, z 1 + z 2 + z 3, z 2 + z 3, z 3]
  else ![z 0 + z 1 + z 2, z 0 + 2 * z 1 + 2 * z 2 + z 3, z 1 + 2 * z 2 + z 3, z 2 + z 3]

/-- `B(ζᵐ s, ζⁱ r) = B(s, ζ^{4m+i} r)`. -/
def sh (m : ℕ) (z : Fin 4 → ℤ) (i : Fin 4) : ℤ := zext z ((4 * m + i) % 5)

/-- The contribution of one block to `B(t_m, t_m)`. -/
def gf (m : ℕ) (z : Fin 4 → ℤ) : ℤ := -∑ j, dd m z j * (z j - sh m z j)

theorem cart_adj (z : Fin 4 → ℤ) (i : Fin 4) : ∑ j, (adjM *ᵥ z) j * cart j i = 5 * z i := by
  fin_cases i <;> simp [adjM, cart, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem cart_dd (m : ℕ) (hm : m = 1 ∨ m = 2) (z : Fin 4 → ℤ) (i : Fin 4) :
    ∑ j, dd m z j * cart j i = z i - sh m z i := by
  rcases hm with rfl | rfl <;> fin_cases i <;>
    simp [dd, sh, zext, z4, cart, Fin.sum_univ_four] <;> ring

theorem nf_eq (z : Fin 4 → ℤ) : nf z = 4 * z 0 ^ 2 + 6 * z 1 ^ 2 + 6 * z 2 ^ 2 + 4 * z 3 ^ 2 +
    6 * z 0 * z 1 + 4 * z 0 * z 2 + 2 * z 0 * z 3 + 8 * z 1 * z 2 + 4 * z 1 * z 3 + 6 * z 2 * z 3 := by
  simp [nf, adjM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

theorem gf_one (z : Fin 4 → ℤ) :
    gf 1 z = -(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - (z 0 + z 1 + z 2 + z 3) ^ 2 := by
  simp [gf, dd, sh, zext, z4, Fin.sum_univ_four]; ring

theorem gf_two (z : Fin 4 → ℤ) :
    gf 2 z = -2 * z 0 ^ 2 - 4 * z 1 ^ 2 - 4 * z 2 ^ 2 - 2 * z 3 ^ 2 - 4 * z 0 * z 1 - 2 * z 0 * z 2 -
      6 * z 1 * z 2 - 2 * z 1 * z 3 - 4 * z 2 * z 3 := by
  simp [gf, dd, sh, zext, z4, Fin.sum_univ_four]; ring

/-- **The table.** -/
theorem table (z : Fin 4 → ℤ) (hz : ∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) :
    0 ≤ nf z ∧ (nf z < 10 →
      (nf z = 0 ∧ gf 1 z = 0 ∧ gf 2 z = 0 ∧ z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0) ∨
      (nf z = 4 ∧ gf 1 z = -2 ∧ gf 2 z = -2) ∨ (nf z = 6 ∧ gf 1 z = -4 ∧ gf 2 z = -2) ∨
      (nf z = 6 ∧ gf 1 z = -2 ∧ gf 2 z = -4)) := by
  rw [nf_eq, gf_one, gf_two]
  rcases hz 0 with h0 | h0 | h0 <;> rcases hz 1 with h1 | h1 | h1 <;>
    rcases hz 2 with h2 | h2 | h2 <;> rcases hz 3 with h3 | h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> norm_num

end Table

/-! ### Roots and `ζ` -/

section RootCox

variable (hz : IsZeta B L ζ)
include hz

theorem neg_one_zero {x : E} (hx : ζ x = -x) : x = 0 := by
  have h2 : (⇑ζ)^[2] x = x := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hx, map_neg, hx, neg_neg]
  have h5 : (⇑ζ)^[5] x = -x := by
    rw [show 5 = 1 + 2 + 2 by rfl, Function.iterate_add_apply, Function.iterate_add_apply, h2, h2,
      Function.iterate_one, hx]
  rw [hz.pow5] at h5
  have : (2 : ℚ) • x = 0 := by rw [two_smul]; nth_rw 1 [h5]; exact neg_add_cancel x
  exact (smul_eq_zero.1 this).resolve_left (by norm_num)

theorem two_fix_zero {x : E} (hx : (⇑ζ)^[2] x = x) : x = 0 := by
  apply hz.nofix
  have h6 : (⇑ζ)^[6] x = x := by
    rw [show 6 = 2 + 2 + 2 by rfl, Function.iterate_add_apply, Function.iterate_add_apply, hx, hx, hx]
  rw [it_mod hz] at h6
  simpa using h6

theorem two_neg_zero {x : E} (hx : (⇑ζ)^[2] x = -x) : x = 0 := by
  have h4 : (⇑ζ)^[4] x = x := by
    rw [show 4 = 2 + 2 by rfl, Function.iterate_add_apply, hx, it_neg, hx, neg_neg]
  have h6 : (⇑ζ)^[6] x = -x := by
    rw [show 6 = 2 + 4 by rfl, Function.iterate_add_apply, h4, hx]
  rw [it_mod hz] at h6
  exact neg_one_zero hz (by simpa using h6)

/-- For a root `x`: `(B(x, ζx), B(x, ζ²x))` is `(−1, 0)` or `(0, −1)`. -/
theorem root_cox (h : PositiveEvenUnimodular B L 24) {x : E} (hxL : x ∈ L) (hx2 : B x x = 2) :
    (B x (ζ x) = -1 ∧ B x ((⇑ζ)^[2] x) = 0) ∨ (B x (ζ x) = 0 ∧ B x ((⇑ζ)^[2] x) = -1) := by
  have hsym := h.2.1
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx2
  have hval : ∀ j : ℕ, (j = 1 ∨ j = 2) →
      B x ((⇑ζ)^[j] x) = -1 ∨ B x ((⇑ζ)^[j] x) = 0 ∨ B x ((⇑ζ)^[j] x) = 1 := by
    intro j hj
    have hyL := it_mem hz j hxL
    have hy2 : B ((⇑ζ)^[j] x) ((⇑ζ)^[j] x) = 2 := by rw [isom_iterate hz, hx2]
    rcases root_pairing_values B L hsym h.2.2.1 h.integral ⟨x, hxL, hx2⟩ ⟨_, hyL, hy2⟩ with
      hv | hv | hv | hv | hv
    · exfalso
      have he := (root_pairing_neg_two_iff B L hsym h.2.2.1 ⟨x, hxL, hx2⟩ ⟨_, hyL, hy2⟩).1 hv
      simp only at he
      apply hx0
      rcases hj with rfl | rfl
      · rw [Function.iterate_one] at he
        exact neg_one_zero hz (by rw [eq_neg_iff_add_eq_zero] at he ⊢; rwa [add_comm])
      · exact two_neg_zero hz (by rw [eq_neg_iff_add_eq_zero] at he ⊢; rwa [add_comm])
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
    · exfalso
      have he := (root_pairing_two_iff B L hsym h.2.2.1 ⟨x, hxL, hx2⟩ ⟨_, hyL, hy2⟩).1 hv
      rw [Subtype.ext_iff] at he
      simp only at he
      apply hx0
      rcases hj with rfl | rfl
      · exact hz.nofix x (by rw [Function.iterate_one] at he; exact he.symm)
      · exact two_fix_zero hz he.symm
  have hs := pair_sum hz hsym x
  rw [hx2] at hs
  have h1 := hval 1 (Or.inl rfl)
  have h2 := hval 2 (Or.inr rfl)
  rw [Function.iterate_one] at h1
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at hs ⊢ <;>
    first | (exfalso; norm_num at hs; done) | norm_num

end RootCox

/-! ### A root orthogonal to fewer than six blocks -/

section Extend

open Matrix

variable {k : ℕ}

/-- If `s − ζᵐ s` lies in the span of the blocks (`m = 1, 2`), so does `s`. -/
theorem mem_span_of_sub (hz : IsZeta B L ζ) (r : Fin k → E) {m : ℕ} (hm : m = 1 ∨ m = 2) {s : E}
    (hw : s - (⇑ζ)^[m] s ∈ Submodule.span ℚ (Set.range (vv ζ r))) :
    s ∈ Submodule.span ℚ (Set.range (vv ζ r)) := by
  set W := Submodule.span ℚ (Set.range (vv ζ r))
  have hst : ∀ j, (⇑ζ)^[j] (s - (⇑ζ)^[m] s) ∈ W := fun j => span_stable hz r j hw
  have h4 := it_four hz s
  have h5 : (5 : ℚ) • s ∈ W := by
    have it2 : ∀ i j : ℕ, (⇑ζ)^[i] (s - (⇑ζ)^[j] s) = (⇑ζ)^[i] s - (⇑ζ)^[i + j] s := fun i j => by
      rw [it_sub, it_comp]
    rcases hm with rfl | rfl
    · have e : (5 : ℚ) • s = (4 : ℚ) • (⇑ζ)^[0] (s - (⇑ζ)^[1] s) +
          (3 : ℚ) • (⇑ζ)^[1] (s - (⇑ζ)^[1] s) +
          (2 : ℚ) • (⇑ζ)^[2] (s - (⇑ζ)^[1] s) + (⇑ζ)^[3] (s - (⇑ζ)^[1] s) := by
        rw [it2, it2, it2, it2]
        simp only [Nat.zero_add, show (1 + 1 : ℕ) = 2 by rfl, show (2 + 1 : ℕ) = 3 by rfl,
          show (3 + 1 : ℕ) = 4 by rfl, h4, Function.iterate_zero, id, Function.iterate_one]
        module
      rw [e]
      exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ (hst 0)) (W.smul_mem _ (hst 1)))
        (W.smul_mem _ (hst 2))) (hst 3)
    · have h6 : (⇑ζ)^[6] s = ζ s := by rw [it_mod hz]; rfl
      have e : (5 : ℚ) • s = (4 : ℚ) • (⇑ζ)^[0] (s - (⇑ζ)^[2] s) +
          (3 : ℚ) • (⇑ζ)^[2] (s - (⇑ζ)^[2] s) +
          (2 : ℚ) • (⇑ζ)^[4] (s - (⇑ζ)^[2] s) + (⇑ζ)^[1] (s - (⇑ζ)^[2] s) := by
        rw [it2, it2, it2, it2]
        simp only [Nat.zero_add, show (2 + 2 : ℕ) = 4 by rfl, show (4 + 2 : ℕ) = 6 by rfl,
          show (1 + 2 : ℕ) = 3 by rfl, h6, h4, Function.iterate_zero, id, Function.iterate_one]
        module
      rw [e]
      exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ (hst 0)) (W.smul_mem _ (hst 2)))
        (W.smul_mem _ (hst 4))) (hst 1)
  have := W.smul_mem (1 / 5 : ℚ) h5
  rwa [smul_smul, show (1 / 5 : ℚ) * 5 = 1 by norm_num, one_smul] at this

/-- **A root orthogonal to fewer than six orthogonal blocks.** -/
theorem exists_root_orth (h : PositiveEvenUnimodular B L 24)
    (hne : Nonempty (Root B L)) (hz : IsZeta B L ζ) (hk : k < 6) (r : Fin k → E)
    (hr : ∀ a, IsBlock B L ζ (r a)) (ho : Orth B ζ r) :
    ∃ t, t ∈ L ∧ B t t = 2 ∧ ∀ p, B t (vv ζ r p) = 0 := by
  classical
  have hsym := h.2.1
  set W := Submodule.span ℚ (Set.range (vv ζ r)) with hW
  have : FiniteDimensional ℚ E := Module.Finite.of_basis (IntegralLattices.LatticeGramBasis.qbasis h)
  have hdim : Module.finrank ℚ E = 24 := by rw [← integer_finrank L h.1, h.2.2.2.2.2]
  have hWne : W ≠ ⊤ := by
    intro hWt
    have h1 : Module.finrank ℚ W ≤ Fintype.card (Fin k × Fin 4) :=
      finrank_range_le_card (R := ℚ) (vv ζ r)
    rw [hWt, finrank_top, hdim] at h1
    simp at h1
    omega
  obtain ⟨s, ⟨hsL, hs2⟩, hsW⟩ : ∃ s, (s ∈ L ∧ B s s = 2) ∧ s ∉ W := by
    by_contra hcon
    push Not at hcon
    apply hWne
    rw [eq_top_iff, ← SRG88O5O11.VenkovCoxeter.rootSpan_eq_top B h hne]
    exact Submodule.span_le.2 fun x hx => hcon x hx
  have hfive : ∀ x : E, (5 : ℚ) • x ∈ W → x ∈ W := fun x hx => by
    have := W.smul_mem (1 / 5 : ℚ) hx
    rwa [smul_smul, show (1 / 5 : ℚ) * 5 = 1 by norm_num, one_smul] at this
  have hvv2 : ∀ p, B (vv ζ r p) (vv ζ r p) = 2 := fun p => by
    unfold vv; rw [isom_iterate hz, (hr _).norm]
  -- the values `B(s, ζʲ r_a) ∈ {−1, 0, 1}`
  have hz3 : ∀ p, ∃ n : ℤ, B s (vv ζ r p) = n ∧ (n = -1 ∨ n = 0 ∨ n = 1) := by
    intro p
    have hvL := vv_mem hz hr p
    rcases root_pairing_values B L hsym h.2.2.1 h.integral ⟨s, hsL, hs2⟩ ⟨_, hvL, hvv2 p⟩ with
      hv | hv | hv | hv | hv
    · exfalso; apply hsW
      have he := (root_pairing_neg_two_iff B L hsym h.2.2.1 ⟨s, hsL, hs2⟩ ⟨_, hvL, hvv2 p⟩).1 hv
      simp only at he
      rw [he]; exact W.neg_mem (Submodule.subset_span ⟨p, rfl⟩)
    · exact ⟨-1, by simpa using hv, Or.inl rfl⟩
    · exact ⟨0, by simpa using hv, Or.inr (Or.inl rfl)⟩
    · exact ⟨1, by simpa using hv, Or.inr (Or.inr rfl)⟩
    · exfalso; apply hsW
      have he := (root_pairing_two_iff B L hsym h.2.2.1 ⟨s, hsL, hs2⟩ ⟨_, hvL, hvv2 p⟩).1 hv
      rw [Subtype.ext_iff] at he
      simp only at he
      rw [he]; exact Submodule.subset_span ⟨p, rfl⟩
  choose zI hzI hzR using hz3
  set zb : Fin k → Fin 4 → ℤ := fun a j => zI (a, j) with hzb
  -- `B(s, ζᵉ r_a)` for all `e`
  have hze : ∀ a (e : ℕ), B s ((⇑ζ)^[e] (r a)) = zext (zb a) (e % 5) := by
    intro a e
    rw [it_mod hz e]
    have h5 : e % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases (e % 5)
    · exact hzI (a, 0)
    · exact hzI (a, 1)
    · exact hzI (a, 2)
    · exact hzI (a, 3)
    · rw [it_four hz]
      simp only [map_neg, map_add]
      have e0 : B s (r a) = zb a 0 := hzI (a, 0)
      have e1 : B s (ζ (r a)) = zb a 1 := hzI (a, 1)
      have e2 : B s ((⇑ζ)^[2] (r a)) = zb a 2 := hzI (a, 2)
      have e3 : B s ((⇑ζ)^[3] (r a)) = zb a 3 := hzI (a, 3)
      rw [e0, e1, e2, e3]
      simp [zext, z4, zb]
  -- the vector `u = 5s − Σ (adj z_a)_j ζʲ r_a`
  set cu : Fin k × Fin 4 → ℚ := fun p => (((adjM *ᵥ zb p.1) p.2 : ℤ) : ℚ) with hcu
  set u := (5 : ℚ) • s - comb ζ r cu with hu
  have huv : ∀ q, B u (vv ζ r q) = 0 := by
    intro q
    rw [hu, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, B_comb_vv hz hsym hr ho,
      hzI q, smul_eq_mul]
    have hc := cart_adj (zb q.1) q.2
    have hc' : (∑ j, cu (q.1, j) * (cart j q.2 : ℚ)) = 5 * (zI q : ℚ) := by
      simp only [hcu]
      exact_mod_cast hc
    rw [hc']; ring
  have hus : B u s = 10 - ∑ a, (nf (zb a) : ℚ) := by
    rw [hu, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hs2, B_comb_x]
    have : ∀ p, cu p * B (vv ζ r p) s = ((adjM *ᵥ zb p.1) p.2 * zb p.1 p.2 : ℤ) := fun p => by
      rw [hsym.eq, hzI p]; push_cast; rfl
    simp only [this, Fintype.sum_prod_type, nf]
    push_cast
    ring
  have huu : B u u = 50 - 5 * ∑ a, (nf (zb a) : ℚ) := by
    have h1 : B u (comb ζ r cu) = 0 := by rw [B_x_comb]; simp [huv]
    have h2 : B u u = B u ((5 : ℚ) • s) - B u (comb ζ r cu) := by
      conv_lhs => rw [hu]
      rw [map_sub]
    rw [h2, h1, map_smul, smul_eq_mul, hus]; ring
  have hu0 : u ≠ 0 := by
    intro h0
    apply hsW
    apply hfive
    have : (5 : ℚ) • s = comb ζ r cu := by rw [← sub_eq_zero]; exact h0
    rw [this]; exact comb_mem_span r cu
  have hSq : ∑ a, (nf (zb a) : ℚ) < 10 := by
    have := h.2.2.1 u hu0
    rw [LinearMap.BilinMap.toQuadraticMap_apply, huu] at this
    linarith
  have hS : ∑ a, nf (zb a) < 10 := by exact_mod_cast hSq
  -- the table on every block
  have hT := fun a => table (zb a) (fun j => hzR (a, j))
  have hnn : ∀ a, 0 ≤ nf (zb a) := fun a => (hT a).1
  have hlt : ∀ a, nf (zb a) < 10 := fun a =>
    lt_of_le_of_lt (Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)) hS
  have hper : ∀ a, (gf 1 (zb a) + gf 2 (zb a) = -nf (zb a)) ∧
      (gf 1 (zb a) ≤ 0 ∧ gf 2 (zb a) ≤ 0) ∧
      (-2 * nf (zb a) ≤ 3 * gf 1 (zb a) ∧ -2 * nf (zb a) ≤ 3 * gf 2 (zb a)) ∧
      (∃ e, gf 1 (zb a) = 2 * e) ∧ (∃ e, gf 2 (zb a) = 2 * e) ∧ (∃ e, nf (zb a) = 2 * e) ∧
      (zb a ≠ 0 → gf 1 (zb a) ≤ -2 ∧ gf 2 (zb a) ≤ -2) := by
    intro a
    rcases (hT a).2 (hlt a) with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩
    · have h0 : zb a = 0 := by ext j; fin_cases j <;> simp_all
      rw [h1, h2, h3]
      exact ⟨by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩,
        ⟨0, by norm_num⟩, fun h => absurd h0 h⟩
    · rw [h1, h2, h3]
      exact ⟨by norm_num, by norm_num, by norm_num, ⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩,
        ⟨2, by norm_num⟩, fun _ => by norm_num⟩
    · rw [h1, h2, h3]
      exact ⟨by norm_num, by norm_num, by norm_num, ⟨-2, by norm_num⟩, ⟨-1, by norm_num⟩,
        ⟨3, by norm_num⟩, fun _ => by norm_num⟩
    · rw [h1, h2, h3]
      exact ⟨by norm_num, by norm_num, by norm_num, ⟨-1, by norm_num⟩, ⟨-2, by norm_num⟩,
        ⟨3, by norm_num⟩, fun _ => by norm_num⟩
  -- the case `s ⊥ W`
  by_cases hall : ∀ a, zb a = 0
  · refine ⟨s, hsL, hs2, fun p => ?_⟩
    rw [hzI p]
    have := congrFun (hall p.1) p.2
    simp only [hzb, Pi.zero_apply] at this
    simp [this]
  push Not at hall
  obtain ⟨a0, ha0⟩ := hall
  -- the sums
  set S := ∑ a, nf (zb a) with hSdef
  set G : ℕ → ℤ := fun m => ∑ a, gf m (zb a) with hG
  have hGS : G 1 + G 2 = -S := by
    simp only [hG, hSdef, ← Finset.sum_add_distrib, (hper _).1, Finset.sum_neg_distrib]
  have hGle : ∀ m, (m = 1 ∨ m = 2) → G m ≤ -2 := by
    intro m hm
    simp only [hG]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
    have h1 : ∑ b ∈ Finset.univ.erase a0, gf m (zb b) ≤ 0 := Finset.sum_nonpos fun b _ => by
      rcases hm with rfl | rfl
      · exact (hper b).2.1.1
      · exact (hper b).2.1.2
    have h2 : gf m (zb a0) ≤ -2 := by
      rcases hm with rfl | rfl
      · exact ((hper a0).2.2.2.2.2.2 ha0).1
      · exact ((hper a0).2.2.2.2.2.2 ha0).2
    linarith
  have hG3 : ∀ m, (m = 1 ∨ m = 2) → -2 * S ≤ 3 * G m := by
    intro m hm
    simp only [hG, hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases hm with rfl | rfl
    · exact (hper a).2.2.1.1
    · exact (hper a).2.2.1.2
  have hGev : ∀ m, (m = 1 ∨ m = 2) → ∃ e, G m = 2 * e := by
    intro m hm
    have : ∀ a, ∃ e, gf m (zb a) = 2 * e := fun a => by
      rcases hm with rfl | rfl
      · exact (hper a).2.2.2.1
      · exact (hper a).2.2.2.2.1
    choose e he using this
    exact ⟨∑ a, e a, by simp only [hG, he, Finset.mul_sum]⟩
  have hSev : ∃ e, S = 2 * e := by
    choose e he using fun a => (hper a).2.2.2.2.2.1
    exact ⟨∑ a, e a, by simp only [hSdef, he, Finset.mul_sum]⟩
  -- `B(s, ζs)`, `B(s, ζ²s)`
  obtain ⟨b1, b2, hb1, hb2, hb⟩ : ∃ b1 b2 : ℤ, B s (ζ s) = b1 ∧ B s ((⇑ζ)^[2] s) = b2 ∧
      ((b1 = -1 ∧ b2 = 0) ∨ (b1 = 0 ∧ b2 = -1)) := by
    rcases root_cox hz h hsL hs2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨-1, 0, by rw [h1]; norm_num, by rw [h2]; norm_num, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, -1, by rw [h1]; norm_num, by rw [h2]; norm_num, Or.inr ⟨rfl, rfl⟩⟩
  have hbm : ∀ m, (m = 1 ∨ m = 2) → B s ((⇑ζ)^[m] s) = if m = 1 then (b1 : ℚ) else b2 := by
    rintro m (rfl | rfl)
    · simpa using hb1
    · simpa using hb2
  -- the vectors `t_m`
  set tf : ℕ → E := fun m => s - (⇑ζ)^[m] s - comb ζ r (fun p => ((dd m (zb p.1) p.2 : ℤ) : ℚ))
    with htf
  have hshift : ∀ m q, B ((⇑ζ)^[m] s) (vv ζ r q) = sh m (zb q.1) q.2 := by
    intro m q
    rw [B_it_left hz, vv, it_comp, hze]
    rfl
  have htv : ∀ m, (m = 1 ∨ m = 2) → ∀ q, B (tf m) (vv ζ r q) = 0 := by
    intro m hm q
    simp only [htf, map_sub, LinearMap.sub_apply]
    rw [B_comb_vv hz hsym hr ho, hzI q, hshift]
    have hc := cart_dd m hm (zb q.1) q.2
    have hc' : (∑ j, ((dd m (zb q.1) j : ℤ) : ℚ) * (cart j q.2 : ℚ)) =
        (zb q.1 q.2 : ℚ) - (sh m (zb q.1) q.2 : ℚ) := by exact_mod_cast hc
    rw [hc']
    simp [hzb]
  have htL : ∀ m, tf m ∈ L := fun m =>
    L.sub_mem (L.sub_mem hsL (it_mem hz m hsL)) (comb_mem hz hr _)
  have htt : ∀ m, (m = 1 ∨ m = 2) →
      B (tf m) (tf m) = 4 - 2 * B s ((⇑ζ)^[m] s) + (G m : ℚ) := by
    intro m hm
    have h0 : B (tf m) (comb ζ r (fun p => ((dd m (zb p.1) p.2 : ℤ) : ℚ))) = 0 := by
      rw [B_x_comb]; simp [htv m hm]
    have e1 : B (tf m) (tf m) = B (tf m) (s - (⇑ζ)^[m] s) := by
      conv_lhs => rw [show tf m = s - (⇑ζ)^[m] s -
        comb ζ r (fun p => ((dd m (zb p.1) p.2 : ℤ) : ℚ)) from rfl]
      rw [map_sub, h0, sub_zero]
    rw [e1]
    simp only [htf, map_sub, LinearMap.sub_apply, B_comb_x]
    have hss : B ((⇑ζ)^[m] s) ((⇑ζ)^[m] s) = 2 := by rw [isom_iterate hz, hs2]
    have hsym' : B ((⇑ζ)^[m] s) s = B s ((⇑ζ)^[m] s) := hsym.eq _ _
    have hsum : ∑ p, ((dd m (zb p.1) p.2 : ℤ) : ℚ) * B (vv ζ r p) s -
        ∑ p, ((dd m (zb p.1) p.2 : ℤ) : ℚ) * B (vv ζ r p) ((⇑ζ)^[m] s) = -(G m : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      have : ∀ p, ((dd m (zb p.1) p.2 : ℤ) : ℚ) * B (vv ζ r p) s -
          ((dd m (zb p.1) p.2 : ℤ) : ℚ) * B (vv ζ r p) ((⇑ζ)^[m] s) =
          ((dd m (zb p.1) p.2 * (zb p.1 p.2 - sh m (zb p.1) p.2) : ℤ) : ℚ) := fun p => by
        rw [hsym.eq (vv ζ r p) s, hsym.eq (vv ζ r p), hzI p, hshift]
        push_cast; ring
      simp only [this, Fintype.sum_prod_type, hG, gf]
      push_cast
      simp [Finset.sum_neg_distrib]
    linarith [hsum, hss, hsym', hs2]
  -- choose `m`
  have hcases : (4 - 2 * b1 + G 1 = 2) ∨ (4 - 2 * b2 + G 2 = 2) ∨ (4 - 2 * b1 + G 1 = 0) ∨
      (4 - 2 * b2 + G 2 = 0) := by
    obtain ⟨e1, he1⟩ := hGev 1 (Or.inl rfl)
    obtain ⟨e2, he2⟩ := hGev 2 (Or.inr rfl)
    obtain ⟨eS, heS⟩ := hSev
    have g1 := hGle 1 (Or.inl rfl)
    have g2 := hGle 2 (Or.inr rfl)
    have g31 := hG3 1 (Or.inl rfl)
    have g32 := hG3 2 (Or.inr rfl)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => hnn a
    omega
  have hzero : ∀ m, (m = 1 ∨ m = 2) → B (tf m) (tf m) ≠ 0 := by
    intro m hm h0
    have ht0 : tf m = 0 := h.2.2.1.anisotropic _ (by
      rw [LinearMap.BilinMap.toQuadraticMap_apply]; exact h0)
    apply hsW
    apply mem_span_of_sub hz r hm
    have : s - (⇑ζ)^[m] s = comb ζ r (fun p => ((dd m (zb p.1) p.2 : ℤ) : ℚ)) := by
      rw [← sub_eq_zero]; exact ht0
    rw [this]; exact comb_mem_span r _
  have hn1 := htt 1 (Or.inl rfl)
  have hn2 := htt 2 (Or.inr rfl)
  rw [hbm 1 (Or.inl rfl)] at hn1
  rw [hbm 2 (Or.inr rfl)] at hn2
  simp only [ite_true, show (2 : ℕ) ≠ 1 by norm_num, ite_false] at hn1 hn2
  rcases hcases with hc | hc | hc | hc
  · refine ⟨tf 1, htL 1, ?_, htv 1 (Or.inl rfl)⟩
    rw [hn1]; exact_mod_cast hc
  · refine ⟨tf 2, htL 2, ?_, htv 2 (Or.inr rfl)⟩
    rw [hn2]; exact_mod_cast hc
  · exact absurd (by rw [hn1]; exact_mod_cast hc) (hzero 1 (Or.inl rfl))
  · exact absurd (by rw [hn2]; exact_mod_cast hc) (hzero 2 (Or.inr rfl))

/-- Orthogonality to `ζⁱ x` for `i < 4` gives it for all `i`. -/
theorem orth_all (hz : IsZeta B L ζ) {t x : E} (h4 : ∀ i : Fin 4, B t ((⇑ζ)^[i] x) = 0) (j : ℕ) :
    B t ((⇑ζ)^[j] x) = 0 := by
  rw [it_mod hz]
  have h5 : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases (j % 5)
  · exact h4 0
  · exact h4 1
  · exact h4 2
  · exact h4 3
  · rw [it_four hz]
    have e0 : B t x = 0 := h4 0
    have e1 : B t (ζ x) = 0 := h4 1
    simp only [map_neg, map_add, e0, e1]
    have e2 : B t ((⇑ζ)^[2] x) = 0 := h4 2
    have e3 : B t ((⇑ζ)^[3] x) = 0 := h4 3
    rw [e2, e3]; norm_num

/-- **A root gives a block**: `t` or `t + ζ²t`, orthogonal to whatever `t` is orthogonal to (with all
powers of `ζ`). -/
theorem block_of_root (h : PositiveEvenUnimodular B L 24) (hz : IsZeta B L ζ) {t : E} (htL : t ∈ L)
    (ht2 : B t t = 2) :
    ∃ t', IsBlock B L ζ t' ∧
      ∀ x, (∀ j : ℕ, B t ((⇑ζ)^[j] x) = 0) → ∀ j : ℕ, B t' ((⇑ζ)^[j] x) = 0 := by
  have hsym := h.2.1
  rcases root_cox hz h htL ht2 with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact ⟨t, ⟨htL, ht2, h1⟩, fun x hx => hx⟩
  · refine ⟨t + (⇑ζ)^[2] t, ⟨L.add_mem htL (it_mem hz 2 htL), ?_, ?_⟩, fun x hx j => ?_⟩
    · have e1 : B ((⇑ζ)^[2] t) t = -1 := by rw [hsym.eq, h2]
      have e2 : B ((⇑ζ)^[2] t) ((⇑ζ)^[2] t) = 2 := by rw [isom_iterate hz, ht2]
      simp only [map_add, LinearMap.add_apply, ht2, h2, e1, e2]
      norm_num
    · have e3 : ζ ((⇑ζ)^[2] t) = (⇑ζ)^[3] t := (Function.iterate_succ_apply' _ _ _).symm
      have f1 : B t ((⇑ζ)^[3] t) = -1 := by rw [pair_three hz hsym, h2]
      have f2 : B ((⇑ζ)^[2] t) (ζ t) = 0 := by
        rw [hsym.eq]
        have := B_it_both hz 1 1 t t
        rw [Function.iterate_one] at this
        rw [show (1 + 1 : ℕ) = 2 by rfl] at this
        rw [this, h1]
      have f3 : B ((⇑ζ)^[2] t) ((⇑ζ)^[3] t) = 0 := by
        have := B_it_both hz 2 1 t t
        rw [show (2 + 1 : ℕ) = 3 by rfl, Function.iterate_one] at this
        rw [this, h1]
      rw [map_add (f := ζ), e3]
      simp only [map_add, LinearMap.add_apply, h1, f1, f2, f3]
      norm_num
    · rw [map_add, LinearMap.add_apply, hx j, B_it_left hz, it_comp, hx]
      norm_num

/-- **Extension**: fewer than six orthogonal blocks extend by one. -/
theorem extend (h : PositiveEvenUnimodular B L 24) (hne : Nonempty (Root B L))
    (hz : IsZeta B L ζ) {k : ℕ} (hk : k < 6) (r : Fin k → E) (hr : ∀ a, IsBlock B L ζ (r a))
    (ho : Orth B ζ r) :
    ∃ t, IsBlock B L ζ t ∧ ∀ a (j : ℕ), B t ((⇑ζ)^[j] (r a)) = 0 := by
  obtain ⟨t, htL, ht2, htv⟩ := exists_root_orth h hne hz hk r hr ho
  obtain ⟨t', ht', horth⟩ := block_of_root h hz htL ht2
  exact ⟨t', ht', fun a => horth (r a) (orth_all hz fun i => htv (a, i))⟩

/-- **Six orthogonal blocks.** -/
theorem exists_blocks (h : PositiveEvenUnimodular B L 24)
    (hne : Nonempty (Root B L)) (hz : IsZeta B L ζ) :
    ∀ k ≤ 6, ∃ r : Fin k → E, (∀ a, IsBlock B L ζ (r a)) ∧ Orth B ζ r := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨r, hr, ho⟩ := ih (by omega)
    obtain ⟨t, ht, hto⟩ := extend h hne hz (by omega) r hr ho
    refine ⟨Fin.snoc r t, fun a => ?_, fun a b hab j => ?_⟩
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; exact hr a
      · rw [Fin.snoc_last]; exact ht
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨b, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ho a b (fun e => hab (by rw [e])) j
      · rw [Fin.snoc_castSucc, Fin.snoc_last, h.2.1.eq, B_it_left hz]
        exact hto a _
      · rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hto b j
      · exact absurd rfl hab

end Extend

end SRG88O5O11.CoxBlocks
