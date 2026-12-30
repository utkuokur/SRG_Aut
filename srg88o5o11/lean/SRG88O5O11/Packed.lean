import SRG88O5O11.Witness
import SRG88O5O11.SearchSound
import SRG88K

/-!
# The positivity test of the kernel program

`SRG88K.pairBadP` and `SRG88K.triBadP` never fire on the blocks of a graph in standard form
(`pairBadP_false`, `triBadP_false`).

The program packs a polynomial of `ℤ[x]/(x¹¹ − 1)` with non-negative coefficients into the number
`Σ c_d W^d` modulo `N = W¹¹ − 1` (`W = 2⁶⁴`).  Here `pk` is that map into `ZMod N`, a ring
homomorphism; `Rep F v s` says that the number `v` represents the polynomial `F ≥ 0` with sum of
coefficients `s`; `digit0` recovers the coefficient of `x⁰` when the sum is below `W − 1`.  The
minors are written as `P − Q` with `P, Q ≥ 0`, and `witness_nonneg` gives the inequality that the
program tests.
-/

namespace SRG88O5O11

open Finset SRG88K SRG88Check

open scoped ComplexOrder

/-! ### Elements of the group ring with non-negative coefficients -/

/-- The indicator of a set. -/
def ind (s : Finset (ZMod 11)) : ZMod 11 → ℤ := fun d => if d ∈ s then 1 else 0

def gadd (a b : ZMod 11 → ℤ) : ZMod 11 → ℤ := fun d => a d + b d

def gsmul (n : ℤ) (a : ZMod 11 → ℤ) : ZMod 11 → ℤ := fun d => n * a d

/-- The constant `n`. -/
def gone (n : ℤ) : ZMod 11 → ℤ := fun d => if d = 0 then n else 0

theorem sum_ind (s : Finset (ZMod 11)) : ∑ d, ind s d = s.card := by
  simp only [ind]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp

theorem sum_gadd (a b : ZMod 11 → ℤ) : ∑ d, gadd a b d = ∑ d, a d + ∑ d, b d :=
  Finset.sum_add_distrib

theorem sum_gsmul (n : ℤ) (a : ZMod 11 → ℤ) : ∑ d, gsmul n a d = n * ∑ d, a d :=
  (Finset.mul_sum _ _ _).symm

theorem sum_gone (n : ℤ) : ∑ d, gone n d = n := by simp [gone]

theorem sum_gconv (a b : ZMod 11 → ℤ) : ∑ d, gconv a b d = (∑ d, a d) * ∑ d, b d := by
  simp only [gconv]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun d => rfl

theorem gconv_nonneg {a b : ZMod 11 → ℤ} (ha : ∀ d, 0 ≤ a d) (hb : ∀ d, 0 ≤ b d) (d : ZMod 11) :
    0 ≤ gconv a b d :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hb (d - i))

theorem gconv_sub_right (w P Q : ZMod 11 → ℤ) (d : ZMod 11) :
    gconv w (fun e => P e - Q e) d = gconv w P d - gconv w Q d := by
  simp only [gconv, mul_sub, Finset.sum_sub_distrib]

/-! ### Evaluation at a character -/

section Eval

variable {ζ : ℂ}

theorem gev_gadd (k : ZMod 11) (a b : ZMod 11 → ℤ) :
    gev ζ k (gadd a b) = gev ζ k a + gev ζ k b := gev_add k a b

theorem gev_gsmul (k : ZMod 11) (n : ℤ) (a : ZMod 11 → ℤ) :
    gev ζ k (gsmul n a) = n * gev ζ k a := by
  simp only [gev, gsmul, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem gev_gone (k : ZMod 11) (n : ℤ) : gev ζ k (gone n) = n := by
  simp [gev, gone, chiZ_zero]

theorem gev_ind_blk {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj] (k : ZMod 11)
    (i j : Fin 8) :
    gev ζ k (ind (blk H i j)) = (if i = j then 3 else 0) - Mmat H (chiZ ζ k) i j := by
  rw [Mmat_apply ℂ, blockHat_eq_sum]
  have h2 : gev ζ k (ind (blk H i j)) = ∑ d ∈ blk H i j, chiZ ζ k d := by
    simp only [gev, ind, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h2]
  ring

end Eval

/-! ### Packing into `ZMod N` -/

theorem raw_mod (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem Wb_pow_nat : Wb ^ 11 = Nw + 1 := by decide +kernel

theorem Wb_pow : ((Wb : ℕ) : ZMod Nw) ^ 11 = 1 := by
  rw [← Nat.cast_pow, Wb_pow_nat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

/-- The value of a polynomial at `x = W`, in `ZMod N`. -/
noncomputable def pk (a : ZMod 11 → ℤ) : ZMod Nw := ∑ d, (a d : ZMod Nw) * (Wb : ZMod Nw) ^ d.val

theorem wpow_add (i e : ZMod 11) :
    (Wb : ZMod Nw) ^ (i + e).val = (Wb : ZMod Nw) ^ i.val * (Wb : ZMod Nw) ^ e.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ Wb_pow]

theorem pk_gadd (a b : ZMod 11 → ℤ) : pk (gadd a b) = pk a + pk b := by
  simp only [pk, gadd, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem pk_gsmul (n : ℤ) (a : ZMod 11 → ℤ) : pk (gsmul n a) = n * pk a := by
  simp only [pk, gsmul, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem pk_gone (n : ℤ) : pk (gone n) = n := by
  simp [pk, gone]

theorem pk_gconv (a b : ZMod 11 → ℤ) : pk (gconv a b) = pk a * pk b := by
  simp only [pk, gconv, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Fintype.sum_equiv (Equiv.subRight i)
    (fun d => (a i : ZMod Nw) * (b (d - i) : ZMod Nw) * (Wb : ZMod Nw) ^ d.val)
    (fun e => (a i : ZMod Nw) * (Wb : ZMod Nw) ^ i.val * ((b e : ZMod Nw) * (Wb : ZMod Nw) ^ e.val)) ?_]
  intro d
  simp only [Equiv.subRight_apply]
  have hd : (Wb : ZMod Nw) ^ d.val = (Wb : ZMod Nw) ^ (d - i).val * (Wb : ZMod Nw) ^ i.val := by
    rw [← wpow_add, sub_add_cancel]
  rw [hd]
  ring

/-! ### The coefficient of `x⁰` -/

theorem mod_mod_digit (S N W n0 T : ℕ) (hS : S < N) (hST : S = n0 + W * T) (hn0 : n0 < W) :
    S % N % W = n0 := by
  rw [Nat.mod_eq_of_lt hS, hST, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn0]

theorem digit0 (c : ZMod 11 → ℤ) (hc : ∀ d, 0 ≤ c d) (hs : ∑ d, c d < (W1 : ℤ)) (v : ℕ)
    (hv : (v : ZMod Nw) = pk c) : ((v % Nw % Wb : ℕ) : ℤ) = c 0 := by
  have hle : ∀ d, c d < (W1 : ℤ) := fun d =>
    lt_of_le_of_lt (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ d)) hs
  have hn : (v : ZMod Nw) = ((∑ d : ZMod 11, (c d).toNat * Wb ^ d.val : ℕ) : ZMod Nw) := by
    rw [hv, pk, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.cast_mul, Nat.cast_pow, ← Int.cast_natCast (R := ZMod Nw) (c d).toNat,
      Int.toNat_of_nonneg (hc d)]
  rw [ZMod.natCast_eq_natCast_iff'] at hn
  rw [hn, sum_zmod11]
  have e0 : (0 : ZMod 11).val = 0 := rfl
  have e1 : (1 : ZMod 11).val = 1 := rfl
  have e2 : (2 : ZMod 11).val = 2 := rfl
  have e3 : (3 : ZMod 11).val = 3 := rfl
  have e4 : (4 : ZMod 11).val = 4 := rfl
  have e5 : (5 : ZMod 11).val = 5 := rfl
  have e6 : (6 : ZMod 11).val = 6 := rfl
  have e7 : (7 : ZMod 11).val = 7 := rfl
  have e8 : (8 : ZMod 11).val = 8 := rfl
  have e9 : (9 : ZMod 11).val = 9 := rfl
  have e10 : (10 : ZMod 11).val = 10 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  clear hn hv hs e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  obtain ⟨n0, h0⟩ := Int.eq_ofNat_of_zero_le (hc 0)
  obtain ⟨n1, h1⟩ := Int.eq_ofNat_of_zero_le (hc 1)
  obtain ⟨n2, h2⟩ := Int.eq_ofNat_of_zero_le (hc 2)
  obtain ⟨n3, h3⟩ := Int.eq_ofNat_of_zero_le (hc 3)
  obtain ⟨n4, h4⟩ := Int.eq_ofNat_of_zero_le (hc 4)
  obtain ⟨n5, h5⟩ := Int.eq_ofNat_of_zero_le (hc 5)
  obtain ⟨n6, h6⟩ := Int.eq_ofNat_of_zero_le (hc 6)
  obtain ⟨n7, h7⟩ := Int.eq_ofNat_of_zero_le (hc 7)
  obtain ⟨n8, h8⟩ := Int.eq_ofNat_of_zero_le (hc 8)
  obtain ⟨n9, h9⟩ := Int.eq_ofNat_of_zero_le (hc 9)
  obtain ⟨n10, h10⟩ := Int.eq_ofNat_of_zero_le (hc 10)
  have b0 := hle 0
  have b1 := hle 1
  have b2 := hle 2
  have b3 := hle 3
  have b4 := hle 4
  have b5 := hle 5
  have b6 := hle 6
  have b7 := hle 7
  have b8 := hle 8
  have b9 := hle 9
  have b10 := hle 10
  rw [h0] at b0 ⊢
  rw [h1] at b1 ⊢
  rw [h2] at b2 ⊢
  rw [h3] at b3 ⊢
  rw [h4] at b4 ⊢
  rw [h5] at b5 ⊢
  rw [h6] at b6 ⊢
  rw [h7] at b7 ⊢
  rw [h8] at b8 ⊢
  rw [h9] at b9 ⊢
  rw [h10] at b10 ⊢
  clear hle hc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [Int.toNat_natCast]
  refine congrArg Nat.cast (mod_mod_digit _ _ _ _ (n1 + (n2 * Wb ^ 1 + (n3 * Wb ^ 2 + (n4 * Wb ^ 3 +
    (n5 * Wb ^ 4 + (n6 * Wb ^ 5 + (n7 * Wb ^ 6 + (n8 * Wb ^ 7 + (n9 * Wb ^ 8 + n10 * Wb ^ 9)))))))))
    ?_ ?_ ?_)
  · simp only [Wb, W1, Nw] at *
    norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ⊢
    omega
  · ring
  · simp only [Wb, W1] at *
    omega

/-! ### Numbers that represent polynomials -/

/-- The number `v` represents the polynomial `F`, whose coefficients are non-negative and sum
to `s`. -/
structure Rep (F : ZMod 11 → ℤ) (v s : ℕ) : Prop where
  nonneg : ∀ d, 0 ≤ F d
  pk : (v : ZMod Nw) = pk F
  sum : ∑ d, F d = s

theorem Rep.add {F G : ZMod 11 → ℤ} {v v' s s' : ℕ} (hF : Rep F v s) (hG : Rep G v' s') :
    Rep (gadd F G) (Nat.add v v') (Nat.add s s') :=
  ⟨fun d => add_nonneg (hF.nonneg d) (hG.nonneg d), by
    rw [Nat.add_eq, Nat.cast_add, pk_gadd, hF.pk, hG.pk], by
    rw [Nat.add_eq, Nat.cast_add, sum_gadd, hF.sum, hG.sum]⟩

theorem Rep.mul {F G : ZMod 11 → ℤ} {v v' s s' : ℕ} (hF : Rep F v s) (hG : Rep G v' s') :
    Rep (gconv F G) (mulN v v') (Nat.mul s s') :=
  ⟨gconv_nonneg hF.nonneg hG.nonneg, by
    rw [mulN, raw_mod, Nat.mul_eq, ZMod.natCast_mod, Nat.cast_mul, pk_gconv, hF.pk, hG.pk], by
    rw [Nat.mul_eq, Nat.cast_mul, sum_gconv, hF.sum, hG.sum]⟩

/-- The product without the reduction modulo `N`. -/
theorem Rep.mul' {F G : ZMod 11 → ℤ} {v v' s s' : ℕ} (hF : Rep F v s) (hG : Rep G v' s') :
    Rep (gconv F G) (Nat.mul v v') (Nat.mul s s') :=
  ⟨gconv_nonneg hF.nonneg hG.nonneg, by
    rw [Nat.mul_eq, Nat.cast_mul, pk_gconv, hF.pk, hG.pk], by
    rw [Nat.mul_eq, Nat.cast_mul, sum_gconv, hF.sum, hG.sum]⟩

theorem Rep.smul (n : ℕ) {F : ZMod 11 → ℤ} {v s : ℕ} (hF : Rep F v s) :
    Rep (gsmul n F) (Nat.mul n v) (Nat.mul n s) :=
  ⟨fun d => mul_nonneg (Int.natCast_nonneg n) (hF.nonneg d), by
    rw [Nat.mul_eq, Nat.cast_mul, pk_gsmul, hF.pk, Int.cast_natCast], by
    rw [Nat.mul_eq, Nat.cast_mul, sum_gsmul, hF.sum]⟩

theorem Rep.one (n : ℕ) : Rep (gone n) n n :=
  ⟨fun d => by
    unfold gone
    split_ifs
    · exact Int.natCast_nonneg n
    · exact le_refl 0, by rw [pk_gone, Int.cast_natCast], sum_gone _⟩

theorem spread_eq : ∀ m, m < 2048 →
    spread m = ((List.range 11).map fun d => if m.testBit d then Wb ^ d else 0).sum := by
  decide +kernel

theorem spreadNeg_eq : ∀ m, m < 2048 →
    spreadNeg m = ((List.range 11).map fun d => if m.testBit d then Wb ^ ((11 - d) % 11) else 0).sum := by
  decide +kernel

theorem rep_ind (s : Finset (ZMod 11)) : Rep (ind s) (spread (maskOf s)) s.card := by
  refine ⟨fun d => ?_, ?_, sum_ind s⟩
  · unfold SRG88O5O11.ind
    split_ifs <;> norm_num
  · rw [spread_eq _ (maskOf_lt s), list_sum_range11, Nat.cast_sum]
    unfold SRG88O5O11.pk
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [testBit_maskOf_val]
    by_cases hd : d ∈ s <;> simp [SRG88O5O11.ind, hd]

theorem sum_gstar (a : ZMod 11 → ℤ) : ∑ d, gstar a d = ∑ d, a d :=
  Fintype.sum_equiv (Equiv.neg (ZMod 11)) _ _ fun _ => rfl

theorem rep_indNeg (s : Finset (ZMod 11)) : Rep (gstar (ind s)) (spreadNeg (maskOf s)) s.card := by
  refine ⟨fun d => (rep_ind s).nonneg (-d), ?_, by rw [sum_gstar, sum_ind]⟩
  rw [spreadNeg_eq _ (maskOf_lt s), list_sum_range11, Nat.cast_sum]
  unfold SRG88O5O11.pk
  rw [Fintype.sum_equiv (Equiv.neg (ZMod 11))
    (fun d => (((if (maskOf s).testBit d.val then Wb ^ ((11 - d.val) % 11) else 0 : ℕ)) : ZMod Nw))
    (fun e => (gstar (ind s) e : ZMod Nw) * (Wb : ZMod Nw) ^ e.val) ?_]
  intro d
  simp only [Equiv.neg_apply, gstar, neg_neg, ZMod.neg_val']
  rw [testBit_maskOf_val]
  by_cases hd : d ∈ s <;> simp [SRG88O5O11.ind, hd]

/-! ### The witnesses -/

/-- A list of 11 coefficients as an element of the group ring. -/
def ofList (l : List ℕ) : ZMod 11 → ℤ := fun d => ((l.getD d.val 0 : ℕ) : ℤ)

theorem betaP_pack : ∀ l ∈ betaP,
    packL l = ((List.range 11).map fun d => l.getD d 0 * Wb ^ d).sum := by decide +kernel

theorem betaP_sum : ∀ l ∈ betaP, SRG88K.sumL l = ((List.range 11).map fun d => l.getD d 0).sum := by
  decide +kernel

theorem betaP_sym : ∀ l ∈ betaP, ∀ d ∈ List.range 11, l.getD ((11 - d) % 11) 0 = l.getD d 0 := by
  decide +kernel

theorem rep_beta {l : List ℕ} (hl : l ∈ betaP) : Rep (ofList l) (packL l) (SRG88K.sumL l) := by
  refine ⟨fun d => Int.natCast_nonneg _, ?_, ?_⟩
  · rw [betaP_pack l hl, list_sum_range11, Nat.cast_sum]
    unfold SRG88O5O11.pk SRG88O5O11.ofList
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    rfl
  · rw [betaP_sum l hl, list_sum_range11, Nat.cast_sum]
    rfl

theorem gstar_ofList {l : List ℕ} (hl : l ∈ betaP) : gstar (ofList l) = ofList l := by
  funext d
  unfold gstar ofList
  rw [ZMod.neg_val', betaP_sym l hl d.val (List.mem_range.2 (ZMod.val_lt d))]

/-- **The test of one polynomial `P − Q` never fires** when `P − Q` is non-negative at every
non-trivial character. -/
theorem negAnyP_false {ζ : ℂ} (hζ : ζ ^ 11 = 1) (hζ1 : ζ ≠ 1) {P Q : ZMod 11 → ℤ} {p q sP sQ : ℕ}
    (hP : Rep P p sP) (hQ : Rep Q q sQ)
    (hμ : ∀ k : ZMod 11, k ≠ 0 → 0 ≤ gev ζ k (fun d => P d - Q d)) :
    negAnyP p q sP sQ = false := by
  rw [Bool.eq_false_iff]
  intro h
  unfold negAnyP witP at h
  rw [List.any_eq_true] at h
  obtain ⟨w, hw, hneg⟩ := h
  rw [List.mem_map] at hw
  obtain ⟨l, hl, rfl⟩ := hw
  have hβ := rep_beta hl
  have hw := hβ.mul' hβ
  have hwP := hw.mul' hP
  have hwQ := hw.mul' hQ
  simp only [negW1, Bool.and_eq_true, Nat.blt_eq, Nat.mul_eq, Nat.add_eq, raw_mod] at hneg
  obtain ⟨hb1, hb2, hlt⟩ := hneg
  have dP := digit0 _ hwP.nonneg (by rw [hwP.sum, Nat.mul_eq]; exact_mod_cast hb1) _ hwP.pk
  have dQ := digit0 _ hwQ.nonneg (by rw [hwQ.sum, Nat.mul_eq]; exact_mod_cast hb2) _ hwQ.pk
  rw [Nat.mul_eq] at dP dQ
  have hwit := witness_nonneg hζ hζ1 (ofList l) (fun d => P d - Q d) hμ
  rw [gstar_ofList hl, gconv_sub_right, Finset.sum_sub_distrib, hw.sum, hP.sum, hQ.sum, ← dP,
    ← dQ, Nat.mul_eq] at hwit
  have hlt' := Int.ofNat_lt.2 hlt
  simp only [Nat.mul_eq] at hwit
  push_cast at hlt' hwit
  linarith [hlt', hwit, mul_sub ((SRG88K.sumL l : ℤ) * (SRG88K.sumL l : ℤ)) (sP : ℤ) (sQ : ℤ)]

/-! ### The tests on the blocks of a graph -/

section Graph

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj]

theorem gstar_ind_blk (hH : ShiftInvariant H) (x y : Fin 8) :
    gstar (ind (blk H x y)) = ind (blk H y x) := by
  funext d
  simp only [gstar, ind, neg_mem_blk hH]

theorem rep_bm (x y : Fin 8) : Rep (ind (blk H x y)) (spread (bm H x y)) (blk H x y).card :=
  rep_ind _

theorem rep_bmNeg (hH : ShiftInvariant H) (x y : Fin 8) :
    Rep (ind (blk H y x)) (spreadNeg (bm H x y)) (blk H x y).card := by
  rw [← gstar_ind_blk hH]
  exact rep_indNeg _

variable (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9)
include hH hsrg

/-- **The pair test never fires on the blocks of a graph.** -/
theorem pairBadP_false {x y : Fin 8} (hxy : x ≠ y) :
    pairBadP (blk H x x).card (blk H y y).card (blk H x y).card (spread (bm H x x))
      (spread (bm H y y)) (spread (bm H x y)) (spreadNeg (bm H x y)) = false := by
  obtain ⟨ζ, hζ, hζ1⟩ := exists_root
  have ha := rep_bm (H := H) x x
  have he := rep_bm (H := H) y y
  have hb := rep_bm (H := H) x y
  have hbs := rep_bmNeg hH x y
  unfold pairBadP
  rw [Bool.or_eq_false_iff]
  constructor
  · refine negAnyP_false hζ hζ1 ((Rep.one 9).add (ha.mul he))
      (((ha.add he).smul 3).add (hb.mul hbs)) fun k hk => ?_
    have hdet := det_submatrix_Mmat_nonneg hH hsrg hζ hζ1 hk ![x, y]
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
    rw [gev_sub]
    simp only [gev_gadd, gev_gsmul, gev_gone, gev_conv hζ, gev_ind_blk, ite_true, ite_eq_right hxy,
      ite_eq_right hxy.symm]
    convert hdet using 1
    push_cast
    ring
  · refine negAnyP_false hζ hζ1 (((Rep.one 6).add ha).mul ((Rep.one 6).add he)) (hb.mul hbs)
      fun k hk => ?_
    have hdet := det_submatrix_Nmat_nonneg hH hsrg hζ hζ1 hk ![x, y]
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nmat_apply,
      ite_true, ite_eq_right hxy, ite_eq_right hxy.symm] at hdet
    rw [gev_sub]
    simp only [gev_gadd, gev_gone, gev_conv hζ, gev_ind_blk, ite_true, ite_eq_right hxy,
      ite_eq_right hxy.symm]
    convert hdet using 1
    push_cast
    ring

/-- **The triple test never fires on the blocks of a graph.** -/
theorem triBadP_false {x y z : Fin 8} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    triBadP (blk H x x).card (blk H y y).card (blk H z z).card (blk H x y).card (blk H x z).card
      (blk H y z).card (spread (bm H x x)) (spread (bm H y y)) (spread (bm H z z))
      (spread (bm H x y)) (spreadNeg (bm H x y)) (spread (bm H x z)) (spreadNeg (bm H x z))
      (spread (bm H y z)) (spreadNeg (bm H y z)) = false := by
  obtain ⟨ζ, hζ, hζ1⟩ := exists_root
  have ha := rep_bm (H := H) x x
  have he := rep_bm (H := H) y y
  have hi := rep_bm (H := H) z z
  have hb := rep_bm (H := H) x y
  have hbs := rep_bmNeg hH x y
  have hc := rep_bm (H := H) x z
  have hcs := rep_bmNeg hH x z
  have hf := rep_bm (H := H) y z
  have hfs := rep_bmNeg hH y z
  unfold triBadP
  rw [Bool.or_eq_false_iff]
  constructor
  · refine negAnyP_false hζ hζ1
      (((Rep.one 27).add ((((ha.mul he).add (ha.mul hi)).add (he.mul hi)).smul 3)).add
        ((((hf.mul hfs).mul ha).add ((hb.mul hbs).mul hi)).add ((hc.mul hcs).mul he)))
      (((((ha.add he).add hi).smul 9).add ((ha.mul he).mul hi)).add
        (((((hf.mul hfs).add (hb.mul hbs)).add (hc.mul hcs)).smul 3).add
          (((hb.mul hf).mul hcs).add ((hc.mul hbs).mul hfs)))) fun k hk => ?_
    have hdet := det_submatrix_Mmat_nonneg hH hsrg hζ hζ1 hk ![x, y, z]
    rw [Matrix.det_fin_three] at hdet
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hdet
    rw [gev_sub]
    simp only [gev_gadd, gev_gsmul, gev_gone, gev_conv hζ, gev_ind_blk, ite_true, ite_eq_right hxy,
      ite_eq_right hxy.symm, ite_eq_right hxz, ite_eq_right hxz.symm, ite_eq_right hyz, ite_eq_right hyz.symm]
    convert hdet using 1
    push_cast
    ring
  · refine negAnyP_false hζ hζ1
      (((((Rep.one 6).add ha).mul ((Rep.one 6).add he)).mul ((Rep.one 6).add hi)).add
        (((hb.mul hf).mul hcs).add ((hc.mul hbs).mul hfs)))
      ((((hf.mul hfs).mul ((Rep.one 6).add ha)).add ((hb.mul hbs).mul ((Rep.one 6).add hi))).add
        ((hc.mul hcs).mul ((Rep.one 6).add he))) fun k hk => ?_
    have hdet := det_submatrix_Nmat_nonneg hH hsrg hζ hζ1 hk ![x, y, z]
    rw [Matrix.det_fin_three] at hdet
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nmat_apply, ite_true, ite_eq_right hxy,
      ite_eq_right hxy.symm, ite_eq_right hxz, ite_eq_right hxz.symm, ite_eq_right hyz, ite_eq_right hyz.symm] at hdet
    rw [gev_sub]
    simp only [gev_gadd, gev_gone, gev_conv hζ, gev_ind_blk, ite_true, ite_eq_right hxy,
      ite_eq_right hxy.symm, ite_eq_right hxz, ite_eq_right hxz.symm, ite_eq_right hyz, ite_eq_right hyz.symm]
    convert hdet using 1
    push_cast
    ring

end Graph

end SRG88O5O11
