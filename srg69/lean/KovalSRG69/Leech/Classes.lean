import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.PiLex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Every class modulo 2 of a rootless even lattice contains a vector of norm at most 8

Let `G` be an integer Gram matrix of size 24, positive definite, even, without vectors of norm 2, whose shells of
norm 4, 6 and 8 have 196,560, 16,773,120 and 398,034,000 vectors (the numbers of the Leech lattice).  Then every
class of `ℤ²⁴/2ℤ²⁴` contains a vector of norm `0`, `4`, `6` or `8` (`exists_short_rep`).

Two vectors `x ≢ ±y` in one class have `|x ∓ y|² ≥ 16` (their halves are nonzero lattice vectors, of norm at least
4), so `|x|² + |y|² ≥ 16` by the parallelogram law.  Hence a class contains at most one pair `±x` of norm at most 6,
no such pair together with a vector of norm 8, and its vectors of norm 8 are pairwise orthogonal or opposite, so at
most 48 of them.  Counting, the short vectors meet `1 + 196560/2 + 16773120/2 + 398034000/48 = 2²⁴` classes, all of
them.
-/

namespace KovalSRG69.Leech

open Finset Matrix

/-- The bilinear form `xᵀ G y`. -/
def bf (G : Matrix (Fin 24) (Fin 24) ℤ) (x y : Fin 24 → ℤ) : ℤ := x ⬝ᵥ (G *ᵥ y)

/-- The quadratic form `xᵀ G x`. -/
def qf (G : Matrix (Fin 24) (Fin 24) ℤ) (x : Fin 24 → ℤ) : ℤ := bf G x x

/-- The class modulo 2. -/
def cls (x : Fin 24 → ℤ) : Fin 24 → ZMod 2 := fun i => (x i : ZMod 2)

variable {G : Matrix (Fin 24) (Fin 24) ℤ}

theorem bf_symm (hG : G.IsSymm) (x y : Fin 24 → ℤ) : bf G x y = bf G y x := by
  unfold bf
  rw [dotProduct_mulVec, ← mulVec_transpose, hG.eq, dotProduct_comm]

theorem bf_add_left (x x' y : Fin 24 → ℤ) : bf G (x + x') y = bf G x y + bf G x' y := by
  simp [bf, add_dotProduct]

theorem bf_add_right (x y y' : Fin 24 → ℤ) : bf G x (y + y') = bf G x y + bf G x y' := by
  simp [bf, mulVec_add, dotProduct_add]

theorem bf_neg_left (x y : Fin 24 → ℤ) : bf G (-x) y = -bf G x y := by
  simp [bf]

theorem bf_neg_right (x y : Fin 24 → ℤ) : bf G x (-y) = -bf G x y := by
  simp [bf, mulVec_neg]

theorem bf_smul_left (c : ℤ) (x y : Fin 24 → ℤ) : bf G (c • x) y = c * bf G x y := by
  unfold bf; rw [smul_dotProduct, smul_eq_mul]

theorem bf_smul_right (c : ℤ) (x y : Fin 24 → ℤ) : bf G x (c • y) = c * bf G x y := by
  unfold bf; rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem qf_neg (x : Fin 24 → ℤ) : qf G (-x) = qf G x := by
  simp [qf, bf_neg_left, bf_neg_right]

theorem qf_smul (c : ℤ) (x : Fin 24 → ℤ) : qf G (c • x) = c ^ 2 * qf G x := by
  simp only [qf, bf_smul_left, bf_smul_right]; ring

theorem qf_add (hG : G.IsSymm) (x y : Fin 24 → ℤ) : qf G (x + y) = qf G x + 2 * bf G x y + qf G y := by
  simp only [qf, bf_add_left, bf_add_right, bf_symm hG y x]; ring

theorem qf_sub (hG : G.IsSymm) (x y : Fin 24 → ℤ) : qf G (x - y) = qf G x - 2 * bf G x y + qf G y := by
  rw [sub_eq_add_neg, qf_add hG, qf_neg, bf_neg_right]; ring

theorem qf_zero : qf G 0 = 0 := by simp [qf, bf]

/-! ### Two vectors in one class -/

theorem cls_eq_iff {x y : Fin 24 → ℤ} : cls x = cls y ↔ ∀ i, (2 : ℤ) ∣ x i - y i := by
  simp only [cls, funext_iff]
  refine forall_congr' fun i => ?_
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg, neg_sub]
  rfl

theorem cls_neg (x : Fin 24 → ℤ) : cls (-x) = cls x := by
  rw [cls_eq_iff]
  intro i
  exact ⟨-x i, by simp; ring⟩

theorem cls_zero_of_eq {x y : Fin 24 → ℤ} (h : cls x = cls y) : ∃ z, x - y = (2 : ℤ) • z := by
  rw [cls_eq_iff] at h
  refine ⟨fun i => (x i - y i) / 2, funext fun i => ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (h i)).symm

variable (hG : G.IsSymm) (heven : ∀ x, Even (qf G x)) (hpos : ∀ x, x ≠ 0 → 0 < qf G x) (hroot : ∀ x, qf G x ≠ 2)
include hG heven hpos hroot

omit hG in
theorem four_le_qf {z : Fin 24 → ℤ} (hz : z ≠ 0) : 4 ≤ qf G z := by
  have h1 := hpos z hz
  have h2 := hroot z
  obtain ⟨k, hk⟩ := heven z
  omega

omit hG in
theorem sixteen_le {x y : Fin 24 → ℤ} (h : cls x = cls y) (hne : x ≠ y) : 16 ≤ qf G (x - y) := by
  obtain ⟨z, hz⟩ := cls_zero_of_eq h
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.1 (by simpa using hz))
  rw [hz, qf_smul]
  have := four_le_qf heven hpos hroot hz0
  nlinarith

/-- Two vectors of one class with `|x|² + |y|² < 16` are equal or opposite. -/
theorem eq_or_eq_neg {x y : Fin 24 → ℤ} (h : cls x = cls y) (hs : qf G x + qf G y < 16) : x = y ∨ x = -y := by
  by_contra hc
  push Not at hc
  have h1 := sixteen_le heven hpos hroot h hc.1
  have h2 := sixteen_le heven hpos hroot (h.trans (cls_neg y).symm) hc.2
  rw [sub_neg_eq_add] at h2
  rw [qf_sub hG] at h1
  rw [qf_add hG] at h2
  omega

/-- Two vectors of norm 8 of one class, not equal or opposite, are orthogonal. -/
theorem bf_eq_zero {y y' : Fin 24 → ℤ} (h : cls y = cls y') (h8 : qf G y = 8) (h8' : qf G y' = 8) (hne : y ≠ y')
    (hne' : y ≠ -y') : bf G y y' = 0 := by
  have h1 := sixteen_le heven hpos hroot h hne
  have h2 := sixteen_le heven hpos hroot (h.trans (cls_neg y').symm) hne'
  rw [sub_neg_eq_add] at h2
  rw [qf_sub hG] at h1
  rw [qf_add hG] at h2
  omega

omit hG heven hpos hroot in
/-- Pairwise orthogonal vectors of norm 8 are linearly independent over `ℚ`, so at most 24. -/
theorem card_le_of_orth (S : Finset (Fin 24 → ℤ)) (h8 : ∀ y ∈ S, qf G y = 8)
    (horth : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → bf G y y' = 0) : S.card ≤ 24 := by
  classical
  let v : S → (Fin 24 → ℚ) := fun y i => ((y : Fin 24 → ℤ) i : ℚ)
  let Gq : Matrix (Fin 24) (Fin 24) ℚ := G.map (Int.cast : ℤ → ℚ)
  have hcast : ∀ y y' : S, v y ⬝ᵥ (Gq *ᵥ v y') = (bf G y y' : ℚ) := by
    intro y y'
    simp only [v, Gq, bf, dotProduct, mulVec, Matrix.map_apply]
    push_cast
    rfl
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y'
    let L : (Fin 24 → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun w => w ⬝ᵥ (Gq *ᵥ v y')
        map_add' := fun a b => add_dotProduct a b _
        map_smul' := fun a b => smul_dotProduct a b _ }
    have hL := congrArg L hc
    rw [map_sum, map_zero] at hL
    have e : ∀ y : S, L (c y • v y) = c y * (bf G y y' : ℚ) := fun y => by
      rw [map_smul, smul_eq_mul]
      exact congrArg (c y * ·) (hcast y y')
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_eq_single y'] at hL
    · rw [show bf G y' y' = 8 from h8 _ y'.2] at hL
      push_cast at hL
      linarith
    · intro y _ hy
      rw [horth y y.2 y' y'.2 (fun h => hy (Subtype.ext h))]
      simp
    · simp
  have := LinearIndependent.fintype_card_le_finrank hli
  simpa using this

/-- **At most 48 vectors of norm 8 in a class.** -/
theorem card_fibre_le (S8 : Finset (Fin 24 → ℤ)) (hS8 : ∀ y ∈ S8, qf G y = 8) (hneg : ∀ y ∈ S8, -y ∈ S8)
    (γ : Fin 24 → ZMod 2) : (S8.filter fun y => cls y = γ).card ≤ 48 := by
  classical
  set F := S8.filter fun y => cls y = γ
  set Fp := F.filter fun y => toLex (-y) < toLex y
  have hne0 : ∀ y ∈ F, -y ≠ y := fun y hy h => by
    have hy0 : y = 0 := by
      have : y + y = 0 := by nth_rewrite 1 [← h]; exact neg_add_cancel y
      ext i; have := congrFun this i; simp at this; omega
    have := hS8 y (Finset.mem_filter.1 hy).1
    rw [hy0, qf_zero] at this
    omega
  have hsub : F ⊆ Fp ∪ Fp.image (fun y : Fin 24 → ℤ => -y) := by
    intro y hy
    have hyF := Finset.mem_filter.1 hy
    rcases lt_trichotomy (toLex (-y)) (toLex y) with hlt | heq | hgt
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hy, hlt⟩)
    · exact absurd (toLex.injective heq) (hne0 y hy)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨-y, Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨hneg y hyF.1, by rw [cls_neg]; exact hyF.2⟩, by rw [neg_neg]; exact hgt⟩, neg_neg y⟩)
  have hcard : F.card ≤ 2 * Fp.card :=
    calc F.card ≤ (Fp ∪ Fp.image (fun y : Fin 24 → ℤ => -y)).card := Finset.card_le_card hsub
      _ ≤ Fp.card + (Fp.image (fun y : Fin 24 → ℤ => -y)).card := Finset.card_union_le _ _
      _ ≤ Fp.card + Fp.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Fp.card := by ring
  have hFp : Fp.card ≤ 24 := by
    refine card_le_of_orth Fp (fun y hy => hS8 y (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).1)
      fun y hy y' hy' hne => ?_
    have hyF := Finset.mem_filter.1 (Finset.mem_filter.1 hy).1
    have hy'F := Finset.mem_filter.1 (Finset.mem_filter.1 hy').1
    refine bf_eq_zero hG heven hpos hroot (hyF.2.trans hy'F.2.symm) (hS8 y hyF.1) (hS8 y' hy'F.1) hne ?_
    rintro rfl
    have h1 := (Finset.mem_filter.1 hy).2
    have h2 := (Finset.mem_filter.1 hy').2
    rw [neg_neg] at h1
    exact absurd (h1.trans h2) (lt_irrefl _)
  omega

/-- **Every class modulo 2 contains a vector of norm at most 8.** -/
theorem classes_short (h4 : Nat.card {x // qf G x = 4} = 196560) (h6 : Nat.card {x // qf G x = 6} = 16773120)
    (h8 : Nat.card {x // qf G x = 8} = 398034000) (γ : Fin 24 → ZMod 2) : ∃ b, cls b = γ ∧ qf G b ≤ 8 := by
  classical
  have shell : ∀ k : ℤ, ∀ c : ℕ, Nat.card {x // qf G x = k} = c → c ≠ 0 →
      ∃ S : Finset (Fin 24 → ℤ), (∀ x, x ∈ S ↔ qf G x = k) ∧ S.card = c := by
    intro k c hk hc
    have : Finite {x // qf G x = k} := Nat.finite_of_card_ne_zero (by rw [hk]; exact hc)
    have hfin : Set.Finite {x | qf G x = k} := Set.toFinite _
    refine ⟨hfin.toFinset, fun x => by simp, ?_⟩
    rw [← hk, ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  obtain ⟨S4, hS4, hc4⟩ := shell 4 _ h4 (by norm_num)
  obtain ⟨S6, hS6, hc6⟩ := shell 6 _ h6 (by norm_num)
  obtain ⟨S8, hS8, hc8⟩ := shell 8 _ h8 (by norm_num)
  set A := insert 0 (S4 ∪ S6)
  have hA : ∀ x ∈ A, qf G x ≤ 6 := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [qf_zero]; norm_num
    · rcases Finset.mem_union.1 hx with hx | hx
      · rw [(hS4 x).1 hx]; norm_num
      · rw [(hS6 x).1 hx]
  -- the classes of `A` and of `S8` are disjoint
  have hdisj : Disjoint (A.image cls) (S8.image cls) := by
    rw [Finset.disjoint_left]
    intro γ' hA' hS'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA'
    obtain ⟨y, hy, hya⟩ := Finset.mem_image.1 hS'
    have hy8 := (hS8 y).1 hy
    have hle := hA a ha
    rcases eq_or_eq_neg hG heven hpos hroot hya (by omega) with rfl | rfl
    · omega
    · rw [qf_neg] at hy8; omega
  -- the class of `0` is not that of a vector of norm 4 or 6
  have hzero : cls 0 ∉ (S4 ∪ S6).image cls := by
    intro h
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h
    have hq : qf G x = 4 ∨ qf G x = 6 := by
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Or.inl ((hS4 x).1 hx)
      · exact Or.inr ((hS6 x).1 hx)
    rcases eq_or_eq_neg hG heven hpos hroot hx0 (by rw [qf_zero]; omega) with rfl | h0
    · rw [qf_zero] at hq; omega
    · rw [neg_zero] at h0; subst h0; rw [qf_zero] at hq; omega
  -- each class meets `S4 ∪ S6` in a pair `±x`
  have hpair : 2 * ((S4 ∪ S6).image cls).card = (S4 ∪ S6).card := by
    rw [Finset.card_eq_sum_card_image cls (S4 ∪ S6), mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun γ' hγ' => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hγ'
    have hxq : qf G x = 4 ∨ qf G x = 6 := by
      rcases Finset.mem_union.1 hx with hx | hx
      · exact Or.inl ((hS4 x).1 hx)
      · exact Or.inr ((hS6 x).1 hx)
    have hmem : ∀ z, z ∈ S4 ∪ S6 ↔ qf G z = 4 ∨ qf G z = 6 := fun z => by
      rw [Finset.mem_union, hS4, hS6]
    have hfib : (S4 ∪ S6).filter (fun z => cls z = cls x) = {x, -x} := by
      ext z
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmem]
      constructor
      · rintro ⟨hz, hzx⟩
        rcases eq_or_eq_neg hG heven hpos hroot hzx (by omega) with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨hxq, rfl⟩
        · rw [qf_neg, cls_neg]; exact ⟨hxq, rfl⟩
    have hx0 : x ≠ -x := by
      intro h
      have : x = 0 := by
        have : x + x = 0 := by nth_rewrite 2 [h]; exact add_neg_cancel x
        ext i; have := congrFun this i; simp at this; omega
      rw [this, qf_zero] at hxq; omega
    rw [hfib, Finset.card_pair hx0]
  -- each class contains at most 48 vectors of `S8`
  have h48 : S8.card ≤ 48 * (S8.image cls).card := by
    rw [Finset.card_eq_sum_card_image cls S8, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun γ' _ => card_fibre_le hG heven hpos hroot S8 (fun y hy => (hS8 y).1 hy)
      (fun y hy => (hS8 _).2 (by rw [qf_neg]; exact (hS8 y).1 hy)) γ'
  have hcard46 : (S4 ∪ S6).card = 196560 + 16773120 := by
    rw [Finset.card_union_of_disjoint, hc4, hc6]
    rw [Finset.disjoint_left]
    intro x h4' h6'
    rw [hS4] at h4'; rw [hS6] at h6'; omega
  have hAcard : (A.image cls).card = 1 + ((S4 ∪ S6).image cls).card := by
    rw [Finset.image_insert, Finset.card_insert_of_notMem hzero, add_comm]
  have hT : ((A ∪ S8).image cls) = Finset.univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    rw [Finset.image_union, Finset.card_union_of_disjoint hdisj, hAcard]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    omega
  have hγ : γ ∈ (A ∪ S8).image cls := by rw [hT]; exact Finset.mem_univ γ
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hγ
  refine ⟨b, rfl, ?_⟩
  rcases Finset.mem_union.1 hb with hb | hb
  · have := hA b hb; omega
  · rw [(hS8 b).1 hb]

/-- **Every vector is congruent modulo 2 to a vector of norm at most 8.** -/
theorem exists_short_rep (h4 : Nat.card {x // qf G x = 4} = 196560) (h6 : Nat.card {x // qf G x = 6} = 16773120)
    (h8 : Nat.card {x // qf G x = 8} = 398034000) (a : Fin 24 → ℤ) :
    ∃ b, (∀ i, (2 : ℤ) ∣ a i - b i) ∧ qf G b ≤ 8 := by
  obtain ⟨b, hb, hq⟩ := classes_short hG heven hpos hroot h4 h6 h8 (cls a)
  exact ⟨b, cls_eq_iff.1 hb.symm, hq⟩

end KovalSRG69.Leech
