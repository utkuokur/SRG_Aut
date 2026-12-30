import SRG88O5O11.BlockForm
import SRG88O5O11.Idempotent
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank three in characteristic 67

Standard form: vertices `Fin 8 × ZMod 11`, the graph `G` invariant under the shift of the second
coordinate and strongly regular with parameters `(88, 27, 6, 9)`.  Let `K` be a field of
characteristic 67 (in the end `ZMod 67`; the file is written for an abstract field, which keeps
the statements free of the two ring structures Lean sees on `ZMod 67`).  `64` is an 11th root of
unity in `K`; for `k : ZMod 11` the character is `chi K k a = 64 ^ (k a)`.

For `k ≠ 0` put `B = blockHat G (chi K k)` and `M = 3 − B`.  The block equation gives `M² = 9 M`,
so `E = 15 M` is idempotent (`15 · 9 = 1`) and its trace is its rank, a natural number at most 8.
The trace is `15 (24 − Σ_d c_d chi k d)`, where `c_d = cnt G d` is the number of orbits `i` with
`(i, 0) ~ (i, d)`; `c_0 = 0`, `c_{−d} = c_d ≤ 8`.  A check of the `9⁵` vectors `(c_1, …, c_5)`
(`allGood_eq`, by kernel computation on natural numbers) shows that only `(3, 3, 3, 3, 3)` makes
the five traces `k = 1, …, 5` land in `0..8`.  Hence

* `cnt_eq_three`: every non-zero difference lies in the connection set of exactly three orbits
  (a statement about the graph alone);
* `rank_Emat`: `E` has rank 3 for every `k ≠ 0`;
* `minor_eq_zero`: every `4 × 4` minor of `M` vanishes.

No eigenvalue multiplicity and no representation theory is used: only the equation of the graph.
-/

namespace SRG88O5O11

open Matrix Finset

/-! ### Arithmetic in characteristic 67 -/

section Field

variable (K : Type*) [Field K] [CharP K 67]

/-- Natural numbers congruent modulo 67 have the same image in `K`. -/
theorem cast_eq_of_mod {a b : ℕ} (h : a % 67 = b % 67) : (a : K) = (b : K) :=
  (CharP.natCast_eq_natCast K 67).2 h

/-- Natural numbers with the same image in `K` are congruent modulo 67. -/
theorem mod_eq_of_cast {a b : ℕ} (h : (a : K) = (b : K)) : a % 67 = b % 67 :=
  (CharP.natCast_eq_natCast K 67).1 h

theorem root_pow : (64 : K) ^ 11 = 1 := by
  have h : ((64 ^ 11 : ℕ) : K) = ((1 : ℕ) : K) := cast_eq_of_mod K (by norm_num)
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h

theorem root_ne_one : (64 : K) ≠ 1 := by
  intro h
  have h' : ((64 : ℕ) : K) = ((1 : ℕ) : K) := by simpa using h
  have := mod_eq_of_cast K h'
  omega

/-- The character `chi k a = 64 ^ (k a)` of `ZMod 11` with values in `K`. -/
def chi (k a : ZMod 11) : K := (64 : K) ^ (k.val * a.val)

omit [CharP K 67] in
theorem chi_zero (k : ZMod 11) : chi K k 0 = 1 := by simp [chi]

theorem chi_add (k a b : ZMod 11) : chi K k (a + b) = chi K k a * chi K k b := by
  have hk11 : ((64 : K) ^ k.val) ^ 11 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, root_pow K, one_pow]
  simp only [chi]
  rw [ZMod.val_add, pow_mul, pow_mul, pow_mul, ← pow_add, ← pow_eq_pow_mod _ hk11]

theorem root_pow_ne_one {k : ZMod 11} (hk : k ≠ 0) : (64 : K) ^ k.val ≠ 1 := by
  intro h
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hord : orderOf (64 : K) = 11 := orderOf_eq_prime (root_pow K) (root_ne_one K)
  have hdvd : orderOf (64 : K) ∣ k.val := orderOf_dvd_of_pow_eq_one h
  rw [hord] at hdvd
  have hpos : 0 < k.val := ZMod.val_pos.2 hk
  have hlt : k.val < 11 := ZMod.val_lt k
  have := Nat.le_of_dvd hpos hdvd
  omega

theorem sum_chi {k : ZMod 11} (hk : k ≠ 0) : ∑ a, chi K k a = 0 := by
  have hsum : ∑ a : ZMod 11, chi K k a = ∑ i ∈ Finset.range 11, ((64 : K) ^ k.val) ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((64 : K) ^ k.val) ^ i) 11]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [chi, pow_mul]
    rfl
  have hgeom := mul_geom_sum ((64 : K) ^ k.val) 11
  have hk11 : ((64 : K) ^ k.val) ^ 11 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, root_pow K, one_pow]
  rw [hk11, sub_self] at hgeom
  rw [hsum]
  exact (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 (root_pow_ne_one K hk))

theorem chi_nontrivial {k : ZMod 11} (hk : k ≠ 0) : NontrivialChar (chi K k) :=
  ⟨chi_add K k, chi_zero K k, sum_chi K hk⟩

omit [CharP K 67] in
/-- The character at natural numbers below 11. -/
theorem chi_natCast {k a : ℕ} (hk : k < 11) (ha : a < 11) :
    chi K (k : ZMod 11) (a : ZMod 11) = ((64 ^ (k * a) : ℕ) : K) := by
  simp only [chi, ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt ha]
  push_cast
  rfl

end Field

/-- A sum over `ZMod 11`, written out. -/
theorem sum_zmod11 {K : Type*} [AddCommMonoid K] (f : ZMod 11 → K) :
    ∑ d : ZMod 11, f d =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) := by
  have key : ∀ g : Fin 11 → K, ∑ d : Fin 11, g d =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + (g 9 + g 10))))))))) := by
    intro g
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  exact key f

/-! ### The count of orbits per difference -/

section Count

variable (G : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel G.Adj]

/-- The number of orbits `i` with `(i, 0) ~ (i, d)`. -/
def cnt (d : ZMod 11) : ℕ := (Finset.univ.filter fun i : Fin 8 => G.Adj (i, 0) (i, d)).card

theorem cnt_le (d : ZMod 11) : cnt G d ≤ 8 := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin 8)) fun i => G.Adj (i, 0) (i, d)
  simpa [cnt] using h

theorem cnt_zero : cnt G 0 = 0 := by simp [cnt]

variable {G}

theorem cnt_neg (hG : ShiftInvariant G) (d : ZMod 11) : cnt G (-d) = cnt G d := by
  unfold cnt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := hG i i 0 (-d) d
  rw [zero_add, neg_add_cancel] at h
  exact h.symm.trans (G.adj_comm _ _)

/-- `c_{11 − d} = c_d` for `d = 1, …, 5`. -/
theorem cnt_fold (hG : ShiftInvariant G) : cnt G 10 = cnt G 1 ∧ cnt G 9 = cnt G 2 ∧
    cnt G 8 = cnt G 3 ∧ cnt G 7 = cnt G 4 ∧ cnt G 6 = cnt G 5 := by
  have e1 : (-1 : ZMod 11) = 10 := by decide
  have e2 : (-2 : ZMod 11) = 9 := by decide
  have e3 : (-3 : ZMod 11) = 8 := by decide
  have e4 : (-4 : ZMod 11) = 7 := by decide
  have e5 : (-5 : ZMod 11) = 6 := by decide
  have h1 := cnt_neg hG 1
  have h2 := cnt_neg hG 2
  have h3 := cnt_neg hG 3
  have h4 := cnt_neg hG 4
  have h5 := cnt_neg hG 5
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

variable (G)

/-- The trace of the block matrix in terms of the counts. -/
theorem trace_blockHat {K : Type*} [CommRing K] (χ : ZMod 11 → K) :
    (blockHat G χ).trace = ∑ d, (cnt G d : K) * χ d := by
  simp only [Matrix.trace, Matrix.diag, blockHat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, cnt, nsmul_eq_mul]

variable {G}

/-- The sum over the differences, folded by `c_{−d} = c_d` and `c_0 = 0`. -/
theorem sum_cnt_mul {K : Type*} [CommRing K] (hG : ShiftInvariant G) (χ : ZMod 11 → K) :
    ∑ d, (cnt G d : K) * χ d =
      (cnt G 1 : K) * (χ 1 + χ 10) + (cnt G 2 : K) * (χ 2 + χ 9) +
      (cnt G 3 : K) * (χ 3 + χ 8) + (cnt G 4 : K) * (χ 4 + χ 7) +
      (cnt G 5 : K) * (χ 5 + χ 6) := by
  obtain ⟨h10, h9, h8, h7, h6⟩ := cnt_fold hG
  rw [sum_zmod11, cnt_zero, h10, h9, h8, h7, h6]
  push_cast
  ring

end Count

/-! ### The finite check -/

/-- `chi k d + chi k (−d)` as a natural number below 67 (`k`, `d` in `1..5`). -/
def tab (k d : ℕ) : ℕ := (64 ^ (k * d) + 64 ^ (k * (11 - d))) % 67

/-- The trace `15 (24 − Σ_d c_d (chi k d + chi k (−d)))` as a natural number below 67. -/
def traceVal (c1 c2 c3 c4 c5 k : ℕ) : ℕ :=
  (15 * (2704 - (c1 * tab k 1 + c2 * tab k 2 + c3 * tab k 3 + c4 * tab k 4 + c5 * tab k 5))) % 67

/-- All five traces are at most 8. -/
def good (c1 c2 c3 c4 c5 : ℕ) : Bool :=
  decide (traceVal c1 c2 c3 c4 c5 1 ≤ 8) && decide (traceVal c1 c2 c3 c4 c5 2 ≤ 8) &&
  decide (traceVal c1 c2 c3 c4 c5 3 ≤ 8) && decide (traceVal c1 c2 c3 c4 c5 4 ≤ 8) &&
  decide (traceVal c1 c2 c3 c4 c5 5 ≤ 8)

/-- Every vector `(c_1, …, c_5)` in `0..8` with all five traces at most 8 is `(3, 3, 3, 3, 3)`. -/
def allGood : Bool :=
  (List.range 9).all fun c1 => (List.range 9).all fun c2 => (List.range 9).all fun c3 =>
  (List.range 9).all fun c4 => (List.range 9).all fun c5 =>
    !good c1 c2 c3 c4 c5 || (c1 == 3 && c2 == 3 && c3 == 3 && c4 == 3 && c5 == 3)

/-- The `9⁵ = 59049` cases, by kernel computation. -/
theorem allGood_eq : allGood = true := by decide +kernel

theorem eq_three_of_good {c1 c2 c3 c4 c5 : ℕ} (h1 : c1 < 9) (h2 : c2 < 9) (h3 : c3 < 9)
    (h4 : c4 < 9) (h5 : c5 < 9) (h : good c1 c2 c3 c4 c5 = true) :
    c1 = 3 ∧ c2 = 3 ∧ c3 = 3 ∧ c4 = 3 ∧ c5 = 3 := by
  have H := allGood_eq
  simp only [allGood, List.all_eq_true, List.mem_range] at H
  have H' := H c1 h1 c2 h2 c3 h3 c4 h4 c5 h5
  simp [h] at H'
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := H'
  exact ⟨a, b, c, d, e⟩

section Main

variable (K : Type*) [Field K] [CharP K 67]

/-- `chi k d + chi k (11 − d)` is the table entry. -/
theorem chi_pair {k d : ℕ} (hk : k < 11) (hd0 : 0 < d) (hd : d < 11) :
    chi K (k : ZMod 11) (d : ZMod 11) + chi K (k : ZMod 11) ((11 - d : ℕ) : ZMod 11) =
      ((tab k d : ℕ) : K) := by
  rw [chi_natCast K hk hd, chi_natCast K hk (by omega : 11 - d < 11), ← Nat.cast_add]
  exact cast_eq_of_mod K (by unfold tab; rw [Nat.mod_mod])

/-- From the trace equation in `K` to the natural-number check. -/
theorem traceVal_le {c1 c2 c3 c4 c5 k ρ : ℕ} (h1 : c1 ≤ 8) (h2 : c2 ≤ 8) (h3 : c3 ≤ 8)
    (h4 : c4 ≤ 8) (h5 : c5 ≤ 8) (hρ : ρ ≤ 8)
    (h : (15 : K) * (24 - ((c1 : K) * (tab k 1 : ℕ) + (c2 : K) * (tab k 2 : ℕ) +
      (c3 : K) * (tab k 3 : ℕ) + (c4 : K) * (tab k 4 : ℕ) + (c5 : K) * (tab k 5 : ℕ))) =
        (ρ : K)) :
    traceVal c1 c2 c3 c4 c5 k ≤ 8 := by
  have ht : ∀ d, tab k d ≤ 66 := fun d => by
    unfold tab
    omega
  have p1 := Nat.mul_le_mul h1 (ht 1)
  have p2 := Nat.mul_le_mul h2 (ht 2)
  have p3 := Nat.mul_le_mul h3 (ht 3)
  have p4 := Nat.mul_le_mul h4 (ht 4)
  have p5 := Nat.mul_le_mul h5 (ht 5)
  have hSle : c1 * tab k 1 + c2 * tab k 2 + c3 * tab k 3 + c4 * tab k 4 + c5 * tab k 5 ≤ 2704 := by
    omega
  have h2704 : ((2704 : ℕ) : K) = 24 := by
    have h' : ((2704 : ℕ) : K) = ((24 : ℕ) : K) := cast_eq_of_mod K (by norm_num)
    simpa using h'
  have hcast : ((15 * (2704 - (c1 * tab k 1 + c2 * tab k 2 + c3 * tab k 3 + c4 * tab k 4 +
      c5 * tab k 5)) : ℕ) : K) = (ρ : K) := by
    rw [Nat.cast_mul, Nat.cast_sub hSle, h2704, ← h]
    push_cast
    rfl
  have hmod := mod_eq_of_cast K hcast
  have hρ' : ρ % 67 = ρ := Nat.mod_eq_of_lt (by omega)
  unfold traceVal
  rw [hmod, hρ']
  exact hρ

variable {G : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel G.Adj]

/-- `M = 3 − B`. -/
def Mmat (G : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel G.Adj] {K : Type*} [CommRing K]
    (χ : ZMod 11 → K) : Matrix (Fin 8) (Fin 8) K :=
  3 • (1 : Matrix (Fin 8) (Fin 8) K) - blockHat G χ

/-- `E = 15 M`, with `15 · 9 = 1` in characteristic 67. -/
def Emat (G : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel G.Adj] {K : Type*} [CommRing K]
    (χ : ZMod 11 → K) : Matrix (Fin 8) (Fin 8) K := (15 : K) • Mmat G χ

omit [CharP K 67] in
theorem Mmat_sq (hG : ShiftInvariant G) (hsrg : G.IsSRGWith 88 27 6 9) {χ : ZMod 11 → K}
    (hχ : NontrivialChar χ) : Mmat G χ * Mmat G χ = 9 • Mmat G χ := by
  have h := blockHat_sq G χ hG hχ hsrg
  have hBB : blockHat G χ * blockHat G χ =
      27 • (1 : Matrix (Fin 8) (Fin 8) K) + 6 • blockHat G χ - 9 • blockHat G χ -
        9 • (1 : Matrix (Fin 8) (Fin 8) K) :=
    eq_sub_of_add_eq (eq_sub_of_add_eq h)
  unfold Mmat
  rw [sub_mul, mul_sub, mul_sub, hBB]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_sub]
  abel

theorem Emat_idem (hG : ShiftInvariant G) (hsrg : G.IsSRGWith 88 27 6 9) {χ : ZMod 11 → K}
    (hχ : NontrivialChar χ) : Emat G χ * Emat G χ = Emat G χ := by
  have h9 : (9 : ℕ) • Mmat G χ = (9 : K) • Mmat G χ := by
    rw [← Nat.cast_smul_eq_nsmul K 9 (Mmat G χ)]
    norm_num
  have hone : (15 : K) * 15 * 9 = 15 := by
    have h' : ((15 * 15 * 9 : ℕ) : K) = ((15 : ℕ) : K) := cast_eq_of_mod K (by norm_num)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h'
    exact h'
  unfold Emat
  rw [Matrix.smul_mul, Matrix.mul_smul, Mmat_sq K hG hsrg hχ, h9, smul_smul, smul_smul, hone]

omit [CharP K 67] in
theorem trace_Emat (χ : ZMod 11 → K) :
    (Emat G χ).trace = 15 * (24 - ∑ d, (cnt G d : K) * χ d) := by
  unfold Emat Mmat
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, trace_blockHat,
    Fintype.card_fin, smul_eq_mul]
  norm_num

variable (hG : ShiftInvariant G) (hsrg : G.IsSRGWith 88 27 6 9)
include hG hsrg

/-- The rank of `E` is a number `ρ ≤ 8` with `15 (24 − Σ_d c_d chi k d) = ρ` in `K`. -/
theorem exists_rank {k : ZMod 11} (hk : k ≠ 0) :
    ∃ ρ : ℕ, ρ ≤ 8 ∧ (15 : K) * (24 - ∑ d, (cnt G d : K) * chi K k d) = (ρ : K) ∧
      (Emat G (chi K k)).rank = ρ := by
  have hid : Emat G (chi K k) * Emat G (chi K k) = Emat G (chi K k) :=
    Emat_idem K hG hsrg (chi_nontrivial K hk)
  have htr : (Emat G (chi K k)).trace = ((Emat G (chi K k)).rank : K) :=
    GraphCert.matrix_trace_eq_rank_of_idempotent (Emat G (chi K k)) hid
  have hle : (Emat G (chi K k)).rank ≤ 8 := Matrix.rank_le_width (Emat G (chi K k))
  rw [trace_Emat] at htr
  exact ⟨(Emat G (chi K k)).rank, hle, htr, rfl⟩

include K in
/-- `cnt_eq_three`, with the auxiliary field still visible. -/
theorem cnt_eq_three_aux : ∀ d : ZMod 11, d ≠ 0 → cnt G d = 3 := by
  have key : ∀ kn : ℕ, 0 < kn → kn < 11 →
      traceVal (cnt G 1) (cnt G 2) (cnt G 3) (cnt G 4) (cnt G 5) kn ≤ 8 := by
    intro kn hpos hlt
    have hk : ((kn : ℕ) : ZMod 11) ≠ 0 := by
      intro h0
      have := (ZMod.val_natCast_of_lt hlt).symm
      rw [h0, ZMod.val_zero] at this
      omega
    obtain ⟨ρ, hρ, htr, -⟩ := exists_rank K hG hsrg hk
    have q1 : chi K (kn : ZMod 11) 1 + chi K (kn : ZMod 11) 10 = ((tab kn 1 : ℕ) : K) := by
      simpa using chi_pair K (k := kn) (d := 1) hlt (by norm_num) (by norm_num)
    have q2 : chi K (kn : ZMod 11) 2 + chi K (kn : ZMod 11) 9 = ((tab kn 2 : ℕ) : K) := by
      simpa using chi_pair K (k := kn) (d := 2) hlt (by norm_num) (by norm_num)
    have q3 : chi K (kn : ZMod 11) 3 + chi K (kn : ZMod 11) 8 = ((tab kn 3 : ℕ) : K) := by
      simpa using chi_pair K (k := kn) (d := 3) hlt (by norm_num) (by norm_num)
    have q4 : chi K (kn : ZMod 11) 4 + chi K (kn : ZMod 11) 7 = ((tab kn 4 : ℕ) : K) := by
      simpa using chi_pair K (k := kn) (d := 4) hlt (by norm_num) (by norm_num)
    have q5 : chi K (kn : ZMod 11) 5 + chi K (kn : ZMod 11) 6 = ((tab kn 5 : ℕ) : K) := by
      simpa using chi_pair K (k := kn) (d := 5) hlt (by norm_num) (by norm_num)
    rw [sum_cnt_mul hG, q1, q2, q3, q4, q5] at htr
    exact traceVal_le K (cnt_le G 1) (cnt_le G 2) (cnt_le G 3) (cnt_le G 4) (cnt_le G 5) hρ htr
  have t1 := key 1 (by norm_num) (by norm_num)
  have t2 := key 2 (by norm_num) (by norm_num)
  have t3 := key 3 (by norm_num) (by norm_num)
  have t4 := key 4 (by norm_num) (by norm_num)
  have t5 := key 5 (by norm_num) (by norm_num)
  have hgood : good (cnt G 1) (cnt G 2) (cnt G 3) (cnt G 4) (cnt G 5) = true := by
    simp [good, t1, t2, t3, t4, t5]
  have lt9 : ∀ d, cnt G d < 9 := fun d => Nat.lt_succ_of_le (cnt_le G d)
  obtain ⟨c1, c2, c3, c4, c5⟩ := eq_three_of_good (lt9 1) (lt9 2) (lt9 3) (lt9 4) (lt9 5) hgood
  obtain ⟨f10, f9, f8, f7, f6⟩ := cnt_fold hG
  have c10 : cnt G 10 = 3 := f10.trans c1
  have c9 : cnt G 9 = 3 := f9.trans c2
  have c8 : cnt G 8 = 3 := f8.trans c3
  have c7 : cnt G 7 = 3 := f7.trans c4
  have c6 : cnt G 6 = 3 := f6.trans c5
  have hall : ∀ d : ZMod 11, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 := by decide
  intro d hd
  rcases hall d with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hd
  all_goals assumption

/-- **Every non-zero difference lies in the connection set of exactly three orbits.**  The field
has disappeared from the statement: this is a property of the graph. -/
theorem cnt_eq_three : ∀ d : ZMod 11, d ≠ 0 → cnt G d = 3 := by
  have : Fact (Nat.Prime 67) := ⟨by decide⟩
  exact cnt_eq_three_aux (ZMod 67) hG hsrg

/-- **`E` has rank three** for every non-trivial character. -/
theorem rank_Emat {k : ZMod 11} (hk : k ≠ 0) : (Emat G (chi K k)).rank = 3 := by
  obtain ⟨ρ, hρ, htr, hrank⟩ := exists_rank K hG hsrg hk
  have hsum : ∑ d, (cnt G d : K) * chi K k d = -3 := by
    have h : ∀ d, (cnt G d : K) * chi K k d = 3 * chi K k d - (if d = 0 then 3 else 0) := by
      intro d
      by_cases hd : d = 0
      · subst hd
        simp [cnt_zero, chi_zero]
      · rw [cnt_eq_three hG hsrg d hd, ite_eq_right hd]
        push_cast
        ring
    rw [Finset.sum_congr rfl (fun d _ => h d), Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_chi K hk]
    simp
  rw [hsum] at htr
  have h405 : ((405 : ℕ) : K) = ((3 : ℕ) : K) := cast_eq_of_mod K (by norm_num)
  have h3 : ((3 : ℕ) : K) = (ρ : K) := by
    rw [← htr, ← h405]
    push_cast
    norm_num
  have hmod := mod_eq_of_cast K h3
  rw [hrank]
  omega

/-- **Every `4 × 4` minor of `M = 3 − B` vanishes** for every non-trivial character. -/
theorem minor_eq_zero {k : ZMod 11} (hk : k ≠ 0) (r c : Fin 4 → Fin 8) :
    ((Mmat G (chi K k)).submatrix r c).det = 0 := by
  have hrk : (Emat G (chi K k)).rank < 4 := by
    rw [rank_Emat K hG hsrg hk]
    norm_num
  have hE : ((Emat G (chi K k)).submatrix r c).det = 0 :=
    det_submatrix_eq_zero_of_rank_lt (Emat G (chi K k)) r c hrk
  have h1 : (9 : K) * 15 = 1 := by
    have h' : ((9 * 15 : ℕ) : K) = ((1 : ℕ) : K) := cast_eq_of_mod K (by norm_num)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h'
    exact h'
  have hM : Mmat G (chi K k) = (9 : K) • Emat G (chi K k) := by
    unfold Emat
    rw [smul_smul, h1, one_smul]
  have hsub : (Mmat G (chi K k)).submatrix r c = (9 : K) • (Emat G (chi K k)).submatrix r c := by
    rw [hM]
    rfl
  rw [hsub, Matrix.det_smul, hE, mul_zero]

end Main

end SRG88O5O11
