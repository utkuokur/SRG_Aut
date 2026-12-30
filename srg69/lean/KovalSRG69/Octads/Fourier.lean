import KovalSRG69.Octads.Sextets

/-!
# A character identity on the sets of size 0, 2, 4

For a word `u` of the concrete Golay code, with `K_j(u) = Σ_{|y| = j} (−1)^{|y ∩ u|}` (Krawtchouk numbers),
`6 (1 + K₂(u)) + K₄(u)` is `12288` when `u` is empty or everything, and `0` otherwise (`krawtchouk_identity`).  The
weights of codewords are 0, 8, 12, 16, 24, and `K_j(u)` depends only on `|u|` (`card_filter_inter`).  This replaces
the orthogonality of characters over the 4096 cosets of the code: the cosets of weight 0 and 2 have one
representative each, those of weight 4 six (a sextet).
-/

namespace KovalSRG69.Octads

open Finset
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-- The number of `j`-sets meeting `u` in `i` points. -/
theorem card_filter_inter (u : Finset (Fin 24)) {i j : ℕ} (hij : i ≤ j) :
    ((univ.powersetCard j).filter fun y => (y ∩ u).card = i).card = u.card.choose i * (uᶜ).card.choose (j - i) := by
  classical
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 ∪ p.2) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun y hy => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powersetCard] at h1 h2
    have hd : Disjoint p.1 p.2 := Finset.disjoint_of_subset_left h1.1
      (Finset.disjoint_of_subset_right h2.1 disjoint_compl_right)
    have hi : (p.1 ∪ p.2) ∩ u = p.1 := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 h1.1,
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left h2.1 disjoint_compl_left),
        Finset.union_empty]
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, by rw [hi, h1.2]⟩
    rw [Finset.card_union_of_disjoint hd, h1.2, h2.2]
    omega
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    obtain ⟨h1', h2'⟩ := Finset.mem_product.1 hq
    rw [Finset.mem_powersetCard] at h1 h2 h1' h2'
    have e1 : ∀ a b : Finset (Fin 24), a ⊆ u → b ⊆ uᶜ → (a ∪ b) ∩ u = a := fun a b ha hb => by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 ha,
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hb disjoint_compl_left),
        Finset.union_empty]
    have e2 : ∀ a b : Finset (Fin 24), a ⊆ u → b ⊆ uᶜ → (a ∪ b) ∩ uᶜ = b := fun a b ha hb => by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hb,
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left ha disjoint_compl_right),
        Finset.empty_union]
    exact Prod.ext (by rw [← e1 p.1 p.2 h1.1 h2.1, ← e1 q.1 q.2 h1'.1 h2'.1, h])
      (by rw [← e2 p.1 p.2 h1.1 h2.1, ← e2 q.1 q.2 h1'.1 h2'.1, h])
  · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    rw [Finset.mem_powersetCard] at hy1
    refine ⟨(y ∩ u, y ∩ uᶜ), Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hy2⟩,
      Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, ?_⟩⟩, ?_⟩
    · show (y ∩ uᶜ).card = j - i
      have := Finset.card_sdiff_add_card_inter y u
      rw [Finset.sdiff_eq_inter_compl] at this
      have := hy1.2
      omega
    · simp only
      rw [← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]

/-- A sum over the `j`-sets of a function of `|y ∩ u|`. -/
theorem sum_powersetCard_inter (u : Finset (Fin 24)) (j : ℕ) (g : ℕ → ℤ) :
    ∑ y ∈ univ.powersetCard j, g (y ∩ u).card =
      ∑ i ∈ Finset.range (j + 1), g i * (u.card.choose i * (uᶜ).card.choose (j - i) : ℕ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => (y ∩ u).card) (t := Finset.range (j + 1))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2], Finset.sum_const, nsmul_eq_mul,
      card_filter_inter u (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), mul_comm]
  · intro y hy
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_powersetCard.1 hy).2.le

/-! ### Weights of codewords -/

theorem univ_mem_concrete : wordOf univ ∈ extendedBinaryGolayConcrete := by
  rw [mem_concrete_iff]
  decide

theorem card_mem_concrete {u : Finset (Fin 24)} (hu : wordOf u ∈ extendedBinaryGolayConcrete) :
    u.card = 0 ∨ u.card = 8 ∨ u.card = 12 ∨ u.card = 16 ∨ u.card = 24 := by
  have h4 := four_dvd_weight hu
  rw [weight_wordOf] at h4
  have hmin : ∀ v : Finset (Fin 24), wordOf v ∈ extendedBinaryGolayConcrete → v ≠ ∅ → 8 ≤ v.card := fun v hv hne => by
    have h := GolayBounds.hammingDist_ge_of_minDist_ge _
      (IsExtendedBinaryGolayCode.minDist_ge _ isExtendedBinaryGolayCode_extendedBinaryGolayConcrete) hv
      (extendedBinaryGolayConcrete_linear.1) (fun h => hne (by rw [← support_wordOf v, h]; simp [support]))
    have : (fun i => wordOf v i + (0 : BinWord 24) i) = wordOf v := funext fun i => by simp
    rwa [hammingDist, this, weight_wordOf] at h
  have hle : u.card ≤ 24 := (Finset.card_le_univ u).trans (by simp)
  by_cases h0 : u = ∅
  · left; rw [h0, Finset.card_empty]
  have h8 := hmin u hu h0
  -- the complement is a codeword too
  have hc : wordOf uᶜ ∈ extendedBinaryGolayConcrete := by
    have : uᶜ = symmDiff u univ := by
      ext p; simp [Finset.mem_symmDiff]
    rw [this, wordOf_symmDiff]
    exact extendedBinaryGolayConcrete_linear.2 _ _ hu univ_mem_concrete
  have hcard : uᶜ.card = 24 - u.card := by rw [Finset.card_compl, Fintype.card_fin]
  by_cases hU : uᶜ = ∅
  · right; right; right; right
    have := hcard; rw [hU, Finset.card_empty] at this; omega
  have h8c := hmin _ hc hU
  obtain ⟨a, ha⟩ := h4
  omega

/-- The Krawtchouk sum `K_j(u)`. -/
def kraw (j : ℕ) (u : Finset (Fin 24)) : ℤ := ∑ y ∈ univ.powersetCard j, (-1) ^ (y ∩ u).card

/-- **The character identity on the sets of size 0, 2, 4.** -/
theorem krawtchouk_identity {u : Finset (Fin 24)} (hu : wordOf u ∈ extendedBinaryGolayConcrete) :
    6 * (1 + kraw 2 u) + kraw 4 u = if u = ∅ ∨ u = univ then 12288 else 0 := by
  have hcard : (uᶜ).card = 24 - u.card := by rw [Finset.card_compl, Fintype.card_fin]
  unfold kraw
  rw [sum_powersetCard_inter u 2, sum_powersetCard_inter u 4, hcard]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have hemp : u = ∅ ↔ u.card = 0 := Finset.card_eq_zero.symm
  have huniv : u = univ ↔ u.card = 24 := by
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  rcases card_mem_concrete hu with h | h | h | h | h <;>
    simp only [hemp, huniv, h] <;> norm_num [Nat.choose]

/-! ### The identity for a design -/

section Design

variable {V : Type*} [Fintype V] {S : V → Finset (Fin 24)}

/-- `f̂(y) = Σ_k (−1)^{|S k ∩ y|}`. -/
def fhat (S : V → Finset (Fin 24)) (y : Finset (Fin 24)) : ℤ := ∑ k, (-1) ^ (S k ∩ y).card

theorem neg_one_pow_inter_symmDiff (y A B : Finset (Fin 24)) :
    ((-1 : ℤ) ^ (y ∩ symmDiff A B).card) = (-1) ^ (y ∩ A).card * (-1) ^ (y ∩ B).card := by
  rw [inf_symmDiff_distrib_left, ← pow_add, ← card_symmDiff_add (y ∩ A) (y ∩ B), pow_add, pow_mul]
  simp

theorem sum_kraw (j : ℕ) :
    ∑ k₁, ∑ k₂, ∑ k₃, kraw j (symmDiff (symmDiff (S k₁) (S k₂)) (S k₃)) =
      ∑ y ∈ univ.powersetCard j, fhat S y ^ 3 := by
  set g : V → Finset (Fin 24) → ℤ := fun k y => (-1) ^ (S k ∩ y).card
  have hk : ∀ k₁ k₂ k₃, kraw j (symmDiff (symmDiff (S k₁) (S k₂)) (S k₃)) =
      ∑ y ∈ univ.powersetCard j, g k₁ y * g k₂ y * g k₃ y := fun k₁ k₂ k₃ => by
    unfold kraw
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [g]
    rw [neg_one_pow_inter_symmDiff, neg_one_pow_inter_symmDiff, Finset.inter_comm y, Finset.inter_comm y,
      Finset.inter_comm y]
  have hr : ∀ y, fhat S y ^ 3 = ∑ k₁, ∑ k₂, ∑ k₃, g k₁ y * g k₂ y * g k₃ y := fun y => by
    simp only [fhat, pow_three, Finset.sum_mul, Finset.mul_sum, g]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₃ _ => ?_
    ring
  simp only [hk, hr]
  calc ∑ k₁, ∑ k₂, ∑ k₃, ∑ y ∈ univ.powersetCard j, g k₁ y * g k₂ y * g k₃ y
      = ∑ k₁, ∑ k₂, ∑ y ∈ univ.powersetCard j, ∑ k₃, g k₁ y * g k₂ y * g k₃ y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k₁, ∑ y ∈ univ.powersetCard j, ∑ k₂, ∑ k₃, g k₁ y * g k₂ y * g k₃ y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y ∈ univ.powersetCard j, ∑ k₁, ∑ k₂, ∑ k₃, g k₁ y * g k₂ y * g k₃ y := Finset.sum_comm

theorem mem_concrete_symmDiff {A B : Finset (Fin 24)} (hA : wordOf A ∈ extendedBinaryGolayConcrete)
    (hB : wordOf B ∈ extendedBinaryGolayConcrete) : wordOf (symmDiff A B) ∈ extendedBinaryGolayConcrete := by
  rw [wordOf_symmDiff]
  exact extendedBinaryGolayConcrete_linear.2 _ _ hA hB

/-- `(−1)^n` for `n ≤ 4` by binomial coefficients. -/
theorem neg_one_pow_eq_choose {n : ℕ} (hn : n ≤ 4) :
    ((-1 : ℤ) ^ n) = 1 - 2 * n + 4 * (n.choose 2 : ℕ) - 8 * (n.choose 3 : ℕ) + 16 * (n.choose 4 : ℕ) := by
  interval_cases n <;> norm_num [Nat.choose]

theorem fhat_eq (y : Finset (Fin 24)) (hy : y.card ≤ 4) :
    fhat S y = Fintype.card V - 2 * (∑ k, (S k ∩ y).card : ℕ) + 4 * (∑ k, ((S k ∩ y).card).choose 2 : ℕ) -
      8 * (∑ k, ((S k ∩ y).card).choose 3 : ℕ) + 16 * (∑ k, ((S k ∩ y).card).choose 4 : ℕ) := by
  unfold fhat
  rw [Finset.sum_congr rfl fun k _ => neg_one_pow_eq_choose
    ((Finset.card_le_card Finset.inter_subset_right).trans hy)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sum]

theorem fhat_pair (hS : IsOctadDesign S) {y : Finset (Fin 24)} (hy : y.card = 2) : fhat S y = 5 := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hy
  rw [fhat_eq _ (by rw [hy]; norm_num)]
  have h1 : (∑ k, (S k ∩ {p, q}).card) = 46 := by
    rw [Finset.sum_congr rfl fun k _ => by rw [Finset.inter_comm], sum_inter hS, hy]
  have hle : ∀ k, (S k ∩ {p, q}).card ≤ 2 := fun k => hy ▸ Finset.card_le_card Finset.inter_subset_right
  have h2 : (∑ k, ((S k ∩ {p, q}).card).choose 2) = 7 := by
    rw [← hS.pair p q hpq, Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hle k
    by_cases hk2 : (S k ∩ {p, q}).card = 2
    · have hsub : ({p, q} : Finset (Fin 24)) ⊆ S k := by
        have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : S k ∩ {p, q} ⊆ {p, q})
          (by rw [hk2, hy])
        rw [← this]; exact Finset.inter_subset_left
      have hpq' : p ∈ S k ∧ q ∈ S k := ⟨hsub (by simp), hsub (by simp)⟩
      simp only [hk2, hpq', and_self, ite_true]
      rfl
    · rw [ite_eq_right_iff.2 fun h => absurd h ?_]
      · interval_cases h : (S k ∩ {p, q}).card <;> simp_all
      · rintro ⟨hp, hq⟩
        apply hk2
        have : S k ∩ {p, q} = {p, q} := Finset.inter_eq_right.2 (by
          intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hp
          · rw [Finset.mem_singleton.1 hz]; exact hq)
        rw [this, hy]
  have h3 : (∑ k, ((S k ∩ {p, q}).card).choose 3) = 0 :=
    Finset.sum_eq_zero fun k _ => Nat.choose_eq_zero_of_lt (by have := hle k; omega)
  have h4 : (∑ k, ((S k ∩ {p, q}).card).choose 4) = 0 :=
    Finset.sum_eq_zero fun k _ => Nat.choose_eq_zero_of_lt (by have := hle k; omega)
  rw [h1, h2, h3, h4, card_eq_69 hS]
  norm_num

/-- The number of members which are unions of two tetrads of the sextet of `x`. -/
noncomputable def edges (S : V → Finset (Fin 24)) (x : Finset (Fin 24)) : ℕ :=
  (univ.filter fun k => IsEdge x (S k)).card

theorem choose_three_le_four {n : ℕ} (h : n ≤ 4) :
    n.choose 3 = (if n = 3 then 1 else 0) + 4 * (if n = 4 then 1 else 0) := by
  interval_cases n <;> rfl

theorem choose_four_le_four {n : ℕ} (h : n ≤ 4) : n.choose 4 = if n = 4 then 1 else 0 := by
  interval_cases n <;> rfl

theorem fhat_tetrad (hS : IsOctadDesign S) {x : Finset (Fin 24)} (hx : x.card = 4) :
    fhat S x = 21 - 16 * edges S x := by
  classical
  rw [fhat_eq _ (by rw [hx])]
  have hle : ∀ k, (S k ∩ x).card ≤ 4 := fun k => hx ▸ Finset.card_le_card Finset.inter_subset_right
  have h1 : (∑ k, (S k ∩ x).card) = 92 := by
    rw [Finset.sum_congr rfl fun k _ => by rw [Finset.inter_comm], sum_inter hS, hx]
  have h2 := sum_choose_two_tetrad hS hx
  have h3 : (∑ k, ((S k ∩ x).card).choose 3) =
      (univ.filter fun k => (S k ∩ x).card = 3).card + 4 * (univ.filter fun k => (S k ∩ x).card = 4).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => choose_three_le_four (hle k)
  have h4 : (∑ k, ((S k ∩ x).card).choose 4) = (univ.filter fun k => (S k ∩ x).card = 4).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun k _ => choose_four_le_four (hle k)
  have hid := tetrad_identity hS hx
  have hid' : ((univ.filter fun k => (S k ∩ x).card = 3).card : ℤ) +
      2 * (univ.filter fun k => (S k ∩ x).card = 4).card = 2 * (univ.filter fun k => IsEdge x (S k)).card + 4 := by
    exact_mod_cast hid
  rw [h1, h2, h3, h4, card_eq_69 hS]
  unfold edges
  push_cast
  linear_combination (-8 : ℤ) * hid'

end Design

/-! ### Every sextet contains at most two members -/

section Cap

variable {V : Type*} [Fintype V] {S : V → Finset (Fin 24)}

theorem card_tetrads : (univ.powersetCard 4 : Finset (Finset (Fin 24))).card = 10626 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; rfl

theorem card_pairs : (univ.powersetCard 2 : Finset (Finset (Fin 24))).card = 276 := by
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; rfl

/-- The number of tetrads meeting a member in `i` points. -/
theorem card_tetrads_inter (hS : IsOctadDesign S) (k : V) {i : ℕ} (hi : i ≤ 4) :
    ((univ.powersetCard 4).filter fun x => (S k ∩ x).card = i).card = (8 : ℕ).choose i * (16 : ℕ).choose (4 - i) := by
  have h := card_filter_inter (S k) hi
  have hc : (S k)ᶜ.card = 16 := by rw [Finset.card_compl, (hS.octad k).2, Fintype.card_fin]
  rw [(hS.octad k).2, hc] at h
  rw [← h]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.inter_comm (S k)]

theorem sum_tetrads_filter (hS : IsOctadDesign S) {i : ℕ} (hi : i ≤ 4) :
    ∑ x ∈ univ.powersetCard 4, (univ.filter fun k => (S k ∩ x).card = i).card =
      69 * ((8 : ℕ).choose i * (16 : ℕ).choose (4 - i)) := by
  calc ∑ x ∈ univ.powersetCard 4, (univ.filter fun k => (S k ∩ x).card = i).card
      = ∑ x ∈ univ.powersetCard 4, ∑ k, (if (S k ∩ x).card = i then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
    _ = ∑ k, ∑ x ∈ univ.powersetCard 4, (if (S k ∩ x).card = i then 1 else 0) := Finset.sum_comm
    _ = ∑ k, ((univ.powersetCard 4).filter fun x => (S k ∩ x).card = i).card :=
        Finset.sum_congr rfl fun k _ => (Finset.card_filter _ _).symm
    _ = ∑ _k : V, (8 : ℕ).choose i * (16 : ℕ).choose (4 - i) :=
        Finset.sum_congr rfl fun k _ => card_tetrads_inter hS k hi
    _ = 69 * ((8 : ℕ).choose i * (16 : ℕ).choose (4 - i)) := by
        rw [Finset.sum_const, Finset.card_univ, card_eq_69 hS, smul_eq_mul]

theorem sum_edges (hS : IsOctadDesign S) : ∑ x ∈ univ.powersetCard 4, edges S x = 14490 := by
  have h := Finset.sum_congr rfl fun x (hx : x ∈ univ.powersetCard 4) =>
    tetrad_identity hS (Finset.mem_powersetCard.1 hx).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    card_tetrads, sum_tetrads_filter hS (by norm_num : 3 ≤ 4), sum_tetrads_filter hS (by norm_num : 4 ≤ 4)] at h
  unfold edges
  norm_num [Nat.choose] at h
  omega

theorem card_common_edges (hS : IsOctadDesign S) {k l : V} (hkl : k ≠ l) :
    ((univ.powersetCard 4).filter fun x => IsEdge x (S k) ∧ IsEdge x (S l)).card =
      if (S k ∩ S l).card = 4 then 6 else 0 := by
  have hne : S k ≠ S l := fun h => by
    rcases inter_card_of_ne hS hkl with h' | h' <;> rw [h, Finset.inter_self, (hS.octad l).2] at h' <;> omega
  by_cases h4 : (S k ∩ S l).card = 4
  · rw [show (if (S k ∩ S l).card = 4 then 6 else 0) = 6 from by simp [h4], ← card_sextet h4]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hx4, hE, hE'⟩
      rcases common_edge hx4 hE hE' hne with h0 | ⟨-, hx⟩
      · omega
      · exact hx
    · intro hx
      have hx4 := card_of_mem_sextet h4 hx
      have hsx := sextet_eq_of_mem h4 hx
      have edge_of : ∀ m, S k ∩ S l ⊆ S m → IsEdge x (S m) := fun m hsub => by
        refine ⟨S k ∩ S l, by rw [hsx]; exact Finset.mem_insert_self _ _, S m \ (S k ∩ S l),
          by rw [hsx]; exact mem_sextet.2 (Or.inr ⟨S m, hS.octad m, hsub, rfl⟩), ?_, ?_⟩
        · intro h
          have : (S k ∩ S l) ∩ (S m \ (S k ∩ S l)) = S k ∩ S l := by rw [← h, Finset.inter_self]
          rw [Finset.inter_sdiff_self] at this
          rw [← this] at h4
          simp at h4
        · rw [Finset.union_sdiff_of_subset hsub]
      exact ⟨hx4, edge_of k Finset.inter_subset_left, edge_of l Finset.inter_subset_right⟩
  · rw [show (if (S k ∩ S l).card = 4 then 6 else 0) = 0 from by simp [h4], Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro x hx ⟨hE, hE'⟩
    rcases common_edge (Finset.mem_powersetCard.1 hx).2 hE hE' hne with h0 | ⟨h4', -⟩
    · rcases inter_card_of_ne hS hkl with h' | h' <;> omega
    · exact h4 h4'

theorem card_nbrs (hS : IsOctadDesign S) (k : V) : (univ.filter fun l => (S k ∩ S l).card = 4).card = 20 := by
  obtain ⟨-, -, h4, h8⟩ := counts hS (hS.octad k)
  simp only at h4 h8
  have hk8 : (S k ∩ S k).card = 8 := by rw [Finset.inter_self]; exact (hS.octad k).2
  have hn8 : 1 ≤ (univ.filter fun m => (S k ∩ S m).card = 8).card :=
    Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk8⟩⟩
  omega

theorem sum_edges_sq (hS : IsOctadDesign S) : ∑ x ∈ univ.powersetCard 4, edges S x ^ 2 = 22770 := by
  classical
  have hsq : ∀ x, edges S x ^ 2 = ∑ k, ∑ l, (if IsEdge x (S k) ∧ IsEdge x (S l) then 1 else 0) := fun x => by
    unfold edges
    rw [sq, Finset.card_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases a : IsEdge x (S k) <;> by_cases b : IsEdge x (S l) <;> simp [a, b]
  rw [Finset.sum_congr rfl fun x _ => hsq x, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm]
  have hrow : ∀ k, ∑ l, ∑ x ∈ univ.powersetCard 4, (if IsEdge x (S k) ∧ IsEdge x (S l) then 1 else 0) =
      (univ.powersetCard 4 |>.filter fun x => IsEdge x (S k)).card + 6 * 20 := fun k => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hA : ∑ x ∈ univ.powersetCard 4, (if IsEdge x (S k) ∧ IsEdge x (S k) then 1 else 0) =
        (univ.powersetCard 4 |>.filter fun x => IsEdge x (S k)).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun x _ => by simp
    have hB : ∑ l ∈ univ.erase k, ∑ x ∈ univ.powersetCard 4,
        (if IsEdge x (S k) ∧ IsEdge x (S l) then 1 else 0) = 6 * 20 := by
      rw [Finset.sum_congr rfl fun l hl => by
        rw [← Finset.card_filter, card_common_edges hS (Finset.ne_of_mem_erase hl).symm]]
      rw [← Finset.sum_filter_add_sum_filter_not _ fun l => (S k ∩ S l).card = 4]
      rw [Finset.sum_ite_of_true fun l hl => (Finset.mem_filter.1 hl).2,
        Finset.sum_ite_of_false fun l hl => (Finset.mem_filter.1 hl).2, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul]
      have : (univ.erase k |>.filter fun l => (S k ∩ S l).card = 4) = univ.filter fun l => (S k ∩ S l).card = 4 := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨fun hl => ?_, h⟩
          rw [hl, Finset.inter_self, (hS.octad k).2] at h
          omega
      rw [this, card_nbrs hS k, mul_comm]
    rw [hA, hB]
  rw [Finset.sum_congr rfl fun k _ => hrow k, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    card_eq_69 hS, smul_eq_mul]
  have he := sum_edges hS
  unfold edges at he
  simp only [Finset.card_filter] at he ⊢
  rw [Finset.sum_comm] at he
  rw [he]

/-- **Every sextet contains at most two members of a 2-(24, 8, 7) design of octads.** -/
theorem edges_le_two (hS : IsOctadDesign S) {x : Finset (Fin 24)} (hx : x.card = 4) : edges S x ≤ 2 := by
  classical
  set T := (univ.powersetCard 4 : Finset (Finset (Fin 24)))
  set N : ℕ := ∑ k₁, ∑ k₂, ∑ k₃,
    (if symmDiff (symmDiff (S k₁) (S k₂)) (S k₃) = ∅ ∨ symmDiff (symmDiff (S k₁) (S k₂)) (S k₃) = univ then 1 else 0)
  -- the character identity summed over all triples
  have hmain : (12288 : ℤ) * N = 6 * 69 ^ 3 + 6 * (276 * 125) + ∑ y ∈ T, (21 - 16 * (edges S y : ℤ)) ^ 3 := by
    have h := Finset.sum_congr rfl fun k₁ (_ : k₁ ∈ univ) => Finset.sum_congr rfl fun k₂ (_ : k₂ ∈ univ) =>
      Finset.sum_congr rfl fun k₃ (_ : k₃ ∈ univ) =>
        krawtchouk_identity (mem_concrete_symmDiff (mem_concrete_symmDiff (hS.octad k₁).1 (hS.octad k₂).1)
          (hS.octad k₃).1)
    have hL : (∑ k₁, ∑ k₂, ∑ k₃, (6 * (1 + kraw 2 (symmDiff (symmDiff (S k₁) (S k₂)) (S k₃))) +
        kraw 4 (symmDiff (symmDiff (S k₁) (S k₂)) (S k₃)))) =
        6 * 69 ^ 3 + 6 * ∑ y ∈ univ.powersetCard 2, fhat S y ^ 3 + ∑ y ∈ T, fhat S y ^ 3 := by
      rw [← sum_kraw, ← sum_kraw]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        card_eq_69 hS, nsmul_eq_mul]
      push_cast
      ring
    have e2 : ∑ y ∈ univ.powersetCard 2, fhat S y ^ 3 = 276 * 125 := by
      rw [Finset.sum_congr rfl fun y hy => by rw [fhat_pair hS (Finset.mem_powersetCard.1 hy).2],
        Finset.sum_const, card_pairs, nsmul_eq_mul]
      norm_num
    have e4 : ∑ y ∈ T, fhat S y ^ 3 = ∑ y ∈ T, (21 - 16 * (edges S y : ℤ)) ^ 3 :=
      Finset.sum_congr rfl fun y hy => by rw [fhat_tetrad hS (Finset.mem_powersetCard.1 hy).2]
    have hN : (∑ k₁, ∑ k₂, ∑ k₃, (if symmDiff (symmDiff (S k₁) (S k₂)) (S k₃) = ∅ ∨
        symmDiff (symmDiff (S k₁) (S k₂)) (S k₃) = univ then (12288 : ℤ) else 0)) = 12288 * N := by
      simp only [N, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      split_ifs <;> simp
    rw [hL, e2, e4, hN] at h
    linear_combination -h
  -- expand the cubes
  have hE1 := sum_edges hS
  have hE2 := sum_edges_sq hS
  have hexp : ∑ y ∈ T, (21 - 16 * (edges S y : ℤ)) ^ 3 =
      9261 * T.card - 21168 * (∑ y ∈ T, edges S y : ℕ) + 16128 * (∑ y ∈ T, edges S y ^ 2 : ℕ) -
        4096 * ∑ y ∈ T, (edges S y : ℤ) ^ 3 := by
    rw [Finset.sum_congr rfl fun y _ => (by ring : (21 - 16 * (edges S y : ℤ)) ^ 3 =
      9261 - 21168 * (edges S y : ℤ) + 16128 * (edges S y : ℤ) ^ 2 - 4096 * (edges S y : ℤ) ^ 3)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hP : ∑ y ∈ T, ((edges S y : ℤ) * (edges S y - 1) * (edges S y - 2)) = -3 * N := by
    have h3 : ∑ y ∈ T, ((edges S y : ℤ) * (edges S y - 1) * (edges S y - 2)) =
        ∑ y ∈ T, (edges S y : ℤ) ^ 3 - 3 * (∑ y ∈ T, edges S y ^ 2 : ℕ) + 2 * (∑ y ∈ T, edges S y : ℕ) := by
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h3, hE1, hE2]
    rw [hexp, hE1, hE2, card_tetrads] at hmain
    push_cast at hmain ⊢
    omega
  have hnonneg : ∀ y ∈ T, (0 : ℤ) ≤ (edges S y : ℤ) * (edges S y - 1) * (edges S y - 2) := fun y _ => by
    rcases Nat.lt_or_ge (edges S y) 3 with h | h
    · interval_cases edges S y <;> norm_num
    · have : (3 : ℤ) ≤ edges S y := by exact_mod_cast h
      have h1 : (0 : ℤ) ≤ edges S y := by omega
      have h2 : (0 : ℤ) ≤ edges S y - 1 := by omega
      have h3 : (0 : ℤ) ≤ edges S y - 2 := by omega
      exact mul_nonneg (mul_nonneg h1 h2) h3
  have hsum0 : ∑ y ∈ T, ((edges S y : ℤ) * (edges S y - 1) * (edges S y - 2)) = 0 := by
    have := Finset.sum_nonneg hnonneg
    have hN0 : (0 : ℤ) ≤ N := by positivity
    linarith
  have hx0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum0 x
    (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hx⟩)
  by_contra hgt
  push Not at hgt
  have : (3 : ℤ) ≤ edges S x := by exact_mod_cast hgt
  have hpos : (0 : ℤ) < (edges S x : ℤ) * (edges S x - 1) * (edges S x - 2) := by
    apply mul_pos (mul_pos (by omega) (by omega)) (by omega)
  omega

end Cap

end KovalSRG69.Octads
