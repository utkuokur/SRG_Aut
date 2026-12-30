import SRG88O5O11.Masks
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The tests of the search hold for a graph in standard form

A strongly regular graph `H` with parameters (88, 27, 6, 9) in standard form (`ShiftInvariant H`)
passes the tests of the search (`minor_test`): the
vanishing `4 × 4` minors of `M(k) = 3 − B(k)` (`minor_eq_zero`), in the bordered form
`N₃₃ det N' = (row) adj N' (column)` for the `3 × 3` corner `N'` (`det4_bordered`).

The search with these tests is run by the kernel; that it leaves no graph is `ElevenAssembly`.
-/

namespace SRG88O5O11

open SRG88Check Finset

/-- A `4 × 4` determinant by its last row and column, in terms of the adjugate of the corner. -/
theorem det4_bordered {R : Type*} [CommRing R] (N : Matrix (Fin 4) (Fin 4) R) :
    N.det = N 3 3 * (N 0 0 * (N 1 1 * N 2 2 - N 1 2 * N 2 1) +
        N 0 1 * (N 1 2 * N 2 0 - N 1 0 * N 2 2) + N 0 2 * (N 1 0 * N 2 1 - N 1 1 * N 2 0)) -
      (N 3 0 * ((N 1 1 * N 2 2 - N 1 2 * N 2 1) * N 0 3 + (N 0 2 * N 2 1 - N 0 1 * N 2 2) * N 1 3 +
          (N 0 1 * N 1 2 - N 0 2 * N 1 1) * N 2 3) +
        N 3 1 * ((N 1 2 * N 2 0 - N 1 0 * N 2 2) * N 0 3 + (N 0 0 * N 2 2 - N 0 2 * N 2 0) * N 1 3 +
          (N 0 2 * N 1 0 - N 0 0 * N 1 2) * N 2 3) +
        N 3 2 * ((N 1 0 * N 2 1 - N 1 1 * N 2 0) * N 0 3 + (N 0 1 * N 2 0 - N 0 0 * N 2 1) * N 1 3 +
          (N 0 0 * N 1 1 - N 0 1 * N 1 0) * N 2 3)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-! ### The arithmetic of the program in a field of characteristic 67 -/

section Field

variable (K : Type*) [Field K] [CharP K 67]

theorem cast_neg67 (x : ℕ) : ((SRG88Check.neg x : ℕ) : K) = -(x : K) := by
  unfold SRG88Check.neg
  have h : x % 67 ≤ 67 := (Nat.mod_lt x (by norm_num)).le
  have h67 : ((67 : ℕ) : K) = 0 := CharP.cast_eq_zero K 67
  rw [cast_mod67, Nat.cast_sub h, cast_mod67, h67, zero_sub]

theorem cast_sub67 (x y : ℕ) : ((sub67 x y : ℕ) : K) = (x : K) - (y : K) := by
  unfold sub67
  rw [cast_mod67, Nat.cast_add, cast_neg67, sub_eq_add_neg]

theorem cast_dg (S k : ℕ) : ((dg S k : ℕ) : K) = 3 - ((tr S k : ℕ) : K) := by
  unfold dg
  rw [cast_mod67, Nat.cast_add, cast_neg67]
  push_cast
  ring

/-- **The test of the program follows from a vanishing determinant.**  `N` is a `4 × 4` matrix
over `K` whose corner is given by `m00, …, m22`, last row by `r0, r1, r2`, last column by
`c0, c1, c2` and last entry by `t`. -/
theorem quad_eq_of_det {m00 m01 m02 m10 m11 m12 m20 m21 m22 r0 r1 r2 c0 c1 c2 t : ℕ}
    (N : Matrix (Fin 4) (Fin 4) K)
    (h00 : N 0 0 = (m00 : K)) (h01 : N 0 1 = (m01 : K)) (h02 : N 0 2 = (m02 : K))
    (h10 : N 1 0 = (m10 : K)) (h11 : N 1 1 = (m11 : K)) (h12 : N 1 2 = (m12 : K))
    (h20 : N 2 0 = (m20 : K)) (h21 : N 2 1 = (m21 : K)) (h22 : N 2 2 = (m22 : K))
    (h30 : N 3 0 = (r0 : K)) (h31 : N 3 1 = (r1 : K)) (h32 : N 3 2 = (r2 : K))
    (h03 : N 0 3 = (c0 : K)) (h13 : N 1 3 = (c1 : K)) (h23 : N 2 3 = (c2 : K))
    (h33 : N 3 3 = (t : K)) (hdet : N.det = 0) :
    quad (mkAdj3 m00 m01 m02 m10 m11 m12 m20 m21 m22) r0 r1 r2 c0 c1 c2 =
      t * (mkAdj3 m00 m01 m02 m10 m11 m12 m20 m21 m22).det % 67 := by
  rw [det4_bordered, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, h03, h13, h23,
    h33] at hdet
  unfold quad
  apply mod_eq_of_cast K
  simp only [mkAdj3]
  push_cast [cast_sub67 K, cast_mod67 K]
  linear_combination (-1 : K) * hdet

end Field

/-- The pre-filter computes the same value as the full test. -/
theorem quadVal_eq_quad (A : Adj3) (r0 ra rb c0 ca cb : ℕ) :
    quadVal (coefα A r0 ra c0 ca) (coefβ A r0 ra) (coefγ A c0 ca) A.a22 cb rb =
      quad A r0 ra rb c0 ca cb := by
  unfold quadVal coefα coefβ coefγ quad
  apply (ZMod.natCast_eq_natCast_iff' _ _ 67).1
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
  ring

/-! ### The entries of `M(k)` in terms of the masks -/

section Entries

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj]

/-- The mask of the block `D x y`. -/
def bm (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj] (x y : Fin 8) : ℕ :=
  maskOf (blk H x y)

theorem sum_blk_swap (hH : ShiftInvariant H) {M : Type*} [AddCommMonoid M] (f : ZMod 11 → M)
    (x y : Fin 8) : ∑ d ∈ blk H y x, f d = ∑ d ∈ blk H x y, f (-d) := by
  refine Finset.sum_nbij' (fun d => -d) (fun d => -d) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact (neg_mem_blk hH).2 hd
  · intro d hd
    exact (neg_mem_blk hH).2 hd
  · intro d _
    exact neg_neg d
  · intro d _
    exact neg_neg d
  · intro d _
    rw [neg_neg]

variable (K : Type*) [Field K] [CharP K 67]

omit [CharP K 67] in
theorem chi_comm (k a : ZMod 11) : chi K k a = chi K a k := by
  simp [chi, mul_comm]

theorem chi_neg_right (k a : ZMod 11) : chi K k (-a) = chi K (-k) a := by
  have h1 : chi K k (-a) * chi K k a = 1 := by rw [← chi_add, neg_add_cancel, chi_zero]
  have h2 : chi K (-k) a * chi K k a = 1 := by
    rw [chi_comm K (-k) a, chi_comm K k a, ← chi_add, neg_add_cancel, chi_zero]
  have hne : chi K k a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

omit [CharP K 67] in
theorem Mmat_apply (χ : ZMod 11 → K) (x y : Fin 8) :
    Mmat H χ x y = (if x = y then 3 else 0) - blockHat H χ x y := by
  unfold Mmat
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem Mmat_diag {k : ℕ} (hk : k < 11) (x : Fin 8) :
    Mmat H (chi K (k : ZMod 11)) x x = ((dg (bm H x x) k : ℕ) : K) := by
  rw [Mmat_apply, ite_eq_left rfl, blockHat_eq_sum, cast_dg, bm, cast_tr K _ hk]

theorem Mmat_off {k : ℕ} (hk : k < 11) {x y : Fin 8} (hxy : x ≠ y) :
    Mmat H (chi K (k : ZMod 11)) x y = ((SRG88Check.neg (tr (bm H x y) k) : ℕ) : K) := by
  rw [Mmat_apply, ite_eq_right hxy, zero_sub, blockHat_eq_sum, cast_neg67, bm, cast_tr K _ hk]

theorem Mmat_off' (hH : ShiftInvariant H) {k : ℕ} (hk0 : 0 < k) (hk : k < 11) {x y : Fin 8}
    (hxy : x ≠ y) :
    Mmat H (chi K (k : ZMod 11)) y x =
      ((SRG88Check.neg (tr (bm H x y) (11 - k)) : ℕ) : K) := by
  have h11 : ((11 : ℕ) : ZMod 11) = 0 := ZMod.natCast_self 11
  have hcast : ((11 - k : ℕ) : ZMod 11) = -(k : ZMod 11) := by
    rw [Nat.cast_sub hk.le, h11, zero_sub]
  have hsum : ∑ d ∈ blk H y x, chi K (k : ZMod 11) d =
      ∑ d ∈ blk H x y, chi K (-(k : ZMod 11)) d := by
    rw [sum_blk_swap hH]
    exact Finset.sum_congr rfl fun d _ => chi_neg_right K _ d
  rw [Mmat_apply, ite_eq_right hxy.symm, zero_sub, blockHat_eq_sum, hsum, cast_neg67, bm,
    cast_tr K _ (by omega : 11 - k < 11), hcast]

/-- **The test of the program on actual blocks.**  `z, U, V` are the orbits of the corner, `x`
the orbit of the last row, `y` of the last column, and `t` the entry `M(k)_xy`. -/
theorem minor_test (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9) {k : ℕ} (hk0 : 0 < k)
    (hk : k < 11) {z U V x y : Fin 8} (hzU : z ≠ U) (hzV : z ≠ V) (hUV : U ≠ V) (hzx : z ≠ x)
    (hUx : U ≠ x) (hVx : V ≠ x) (hzy : z ≠ y) (hUy : U ≠ y) (hVy : V ≠ y) {t : ℕ}
    (ht : Mmat H (chi K (k : ZMod 11)) x y = (t : K)) :
    quad (adjAt (bm H z z) (bm H z U) (bm H z V) (bm H U U) (bm H V V) (bm H U V) k)
        (SRG88Check.neg (tr (bm H z x) (11 - k))) (SRG88Check.neg (tr (bm H U x) (11 - k)))
        (SRG88Check.neg (tr (bm H V x) (11 - k))) (SRG88Check.neg (tr (bm H z y) k))
        (SRG88Check.neg (tr (bm H U y) k)) (SRG88Check.neg (tr (bm H V y) k)) =
      t * (adjAt (bm H z z) (bm H z U) (bm H z V) (bm H U U) (bm H V V) (bm H U V) k).det % 67 := by
  have hk' : (11 - k) % 11 = 11 - k := Nat.mod_eq_of_lt (by omega)
  have hkz : ((k : ℕ) : ZMod 11) ≠ 0 := by
    intro h0
    have := (ZMod.val_natCast_of_lt hk).symm
    rw [h0, ZMod.val_zero] at this
    omega
  simp only [adjAt, hk']
  exact quad_eq_of_det K
    ((Mmat H (chi K (k : ZMod 11))).submatrix ![z, U, V, x] ![z, U, V, y])
    (Mmat_diag K hk z) (Mmat_off K hk hzU) (Mmat_off K hk hzV)
    (Mmat_off' K hH hk0 hk hzU) (Mmat_diag K hk U) (Mmat_off K hk hUV)
    (Mmat_off' K hH hk0 hk hzV) (Mmat_off' K hH hk0 hk hUV) (Mmat_diag K hk V)
    (Mmat_off' K hH hk0 hk hzx) (Mmat_off' K hH hk0 hk hUx) (Mmat_off' K hH hk0 hk hVx)
    (Mmat_off K hk hzy) (Mmat_off K hk hUy) (Mmat_off K hk hVy) ht
    (minor_eq_zero K hH hsrg hkz _ _)

end Entries

/-! ### Tables and masks -/

theorem mem_setsOfSize {q m : ℕ} : m ∈ setsOfSize q ↔ m < 2048 ∧ popcount m = q := by
  simp [setsOfSize]

theorem mem_symSetsOfSize {q m : ℕ} :
    m ∈ symSetsOfSize q ↔ m < 2048 ∧ isSym m = true ∧ popcount m = q := by
  simp [symSetsOfSize]

theorem mem_ks {k : ℕ} (h : k ∈ ks) : 0 < k ∧ k < 11 := by
  simp only [ks, List.mem_cons, List.mem_nil_iff, or_false] at h
  omega

theorem cast_neg_mod :
    ∀ d : ℕ, d < 11 → (((11 - d) % 11 : ℕ) : ZMod 11) = -((d : ℕ) : ZMod 11) := by decide

section Sound

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj]

theorem bm_lt (x y : Fin 8) : bm H x y < 2048 := maskOf_lt _

theorem popcount_bm (x y : Fin 8) : popcount (bm H x y) = (blk H x y).card := popcount_maskOf _

theorem card_blk_lt (x y : Fin 8) : (blk H x y).card < 12 := by
  have h := Finset.card_le_univ (blk H x y)
  rw [ZMod.card] at h
  omega

theorem isSym_bm (hH : ShiftInvariant H) (x : Fin 8) : isSym (bm H x x) = true := by
  unfold isSym
  rw [Bool.and_eq_true]
  constructor
  · rw [bm, testBit_maskOf]
    simp
  · rw [List.all_eq_true]
    intro d hd
    have hd' : d < 11 := List.mem_range.1 hd
    have hneg : (-(d : ZMod 11) ∈ blk H x x) ↔ ((d : ZMod 11) ∈ blk H x x) := neg_mem_blk hH
    have hlt : (11 - d) % 11 < 11 := Nat.mod_lt _ (by norm_num)
    rw [bm, testBit_maskOf, testBit_maskOf, cast_neg_mod d hd']
    simp [hd', hlt, hneg]

/-- A natural number as an orbit. -/
def fin8 (n : ℕ) : Fin 8 := Fin.ofNat 8 n

theorem fin8_ne {a b : ℕ} (ha : a < 8) (hb : b < 8) (h : a ≠ b) : fin8 a ≠ fin8 b := by
  intro heq
  have h1 : (fin8 a).val = (fin8 b).val := congrArg Fin.val heq
  have ha' : (fin8 a).val = a := Nat.mod_eq_of_lt ha
  have hb' : (fin8 b).val = b := Nat.mod_eq_of_lt hb
  omega

/-- The base orbits of `sp` are two different orbits other than orbit 0. -/
structure Base (sp : Spec) : Prop where
  u_lt : sp.u < 8
  u_ne : sp.u ≠ 0
  v_lt : sp.v < 8
  v_ne : sp.v ≠ 0
  uv : sp.u ≠ sp.v

/-- `j` is an orbit other than orbit 0 and the base orbits. -/
structure Other (sp : Spec) (j : ℕ) : Prop where
  lt : j < 8
  ne0 : j ≠ 0
  neu : j ≠ sp.u
  nev : j ≠ sp.v

/-- The orbits of the list are distinct and other than orbit 0 and the base orbits. -/
def goodOthers (u v : ℕ) : List ℕ → Bool
  | [] => true
  | j :: rest =>
    decide (j < 8) && decide (j ≠ 0) && decide (j ≠ u) && decide (j ≠ v) && !rest.contains j &&
      goodOthers u v rest

/-- The actual triple `(D j j, D u j, D v j)` of `H`. -/
def actTriple (sp : Spec) (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj] (j : ℕ) :
    ℕ × ℕ × ℕ :=
  (bm H (fin8 j) (fin8 j), bm H (fin8 sp.u) (fin8 j), bm H (fin8 sp.v) (fin8 j))

end Sound

end SRG88O5O11
