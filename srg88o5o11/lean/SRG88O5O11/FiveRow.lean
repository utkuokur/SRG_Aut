import SRG88O5O11.FiveFixed

/-!
# Automorphisms of order 5: three fixed vertices

For a moved vertex `z` with orbit `O`, `φ` fixed neighbours and `E = Σ_{w ∈ O} |N(w) ∩ O|`, let
`c(x) = |N(x) ∩ O|` and let `T` be the moved vertices outside `O`.  Counting edges and paths of
length 2 with both ends in `O`:

  `Σ_T c = 135 − 5φ − E`,   `Σ_T c² ≤ 315 − 25φ − 4E`,

and the Cauchy–Schwarz inequality on the `83 − f` vertices of `T` (`f` fixed vertices) gives
`(135 − 5φ − E)² ≤ (83 − f)(315 − 25φ − 4E)` (`row_bound`).  Consequences:

* `f ≥ 28` is impossible (`phi_lt_twenty_eight`; the rows marked "nnfp" in Table 16 of Behbahani's
  thesis);
* `f = 23`: every moved vertex has at most 3 fixed neighbours, so the fixed vertices have at least
  426 edge ends among themselves, against at most 213 by the bound of `Hoffman.lean`;
* `f = 18`: every moved vertex has at most 5 fixed neighbours; the two bounds, the parity and the
  residues modulo 5 leave 136 edge ends, so every moved vertex has exactly 5 fixed neighbours; then
  the number of walks of length 2 from a moved vertex to the fixed vertices is 147, but it is
  divisible by 5.

With `FiveFixed.lean`: an automorphism of order 5 has exactly three fixed vertices
(`phi_eq_three_of_orderOf_eq_five`).
-/

namespace SRG88O5O11

open Finset

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

section Five

variable (σ : G ≃g G) (hord : orderOf σ = 5)
include hord

omit hord [DecidableRel G.Adj] in
/-- A fixed vertex is adjacent to a vertex iff it is adjacent to its images. -/
theorem adj_pow_iff {u x : Fin 88} (hu : σ u = u) (i : ℕ) :
    G.Adj u ((σ ^ i) x) ↔ G.Adj u x := by
  have h := (σ ^ i).map_rel_iff (a := u) (b := x)
  rw [pow_apply_eq_self σ hu i] at h
  exact h

/-- **The inequality of a moved vertex.** -/
theorem row_bound (hG : IsSRG88 G) {z : Fin 88} (hz : σ z ≠ z) :
    ∃ E, E ≤ 25 ∧ (135 - 5 * nbrIn G (fixedSet σ) z - E) ^ 2 ≤
      (83 - phi σ) * (315 - 25 * nbrIn G (fixedSet σ) z - 4 * E) := by
  set F := fixedSet σ with hF
  set O := orb σ 5 z with hO
  set T := (F ∪ O)ᶜ with hT
  have hOcard : O.card = 5 := card_orb σ Nat.prime_five hord hz
  have hdisj : Disjoint F O := by
    rw [Finset.disjoint_left]
    intro x hxF hxO
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxO
    exact pow_apply_moved σ hz i (mem_fixedSet.1 hxF)
  let c : Fin 88 → ℕ := fun x => nbrIn G O x
  -- fixed vertices see all of the orbit or nothing
  have hcF : ∀ x ∈ F, c x = if G.Adj x z then 5 else 0 := by
    intro x hx
    have hx' := mem_fixedSet.1 hx
    show ∑ w ∈ O, (if G.Adj x w then 1 else 0) = _
    have : ∀ w ∈ O, (if G.Adj x w then 1 else 0) = if G.Adj x z then 1 else 0 := by
      intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      simp only [adj_pow_iff σ hx' i]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hOcard]
    split_ifs <;> simp
  set φ := nbrIn G F z with hφ
  have hφ9 : φ ≤ 9 := nbrIn_fixedSet_le hG σ hz
  have hFsum : ∑ x ∈ F, c x = 5 * φ := by
    rw [Finset.sum_congr rfl hcF, hφ]
    unfold nbrIn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj x z
    · simp [h, h.symm]
    · have h' : ¬G.Adj z x := fun h' => h h'.symm
      simp [h, h']
  have hFsq : ∑ x ∈ F, c x * c x = 25 * φ := by
    have : ∀ x ∈ F, c x * c x = 5 * c x := by
      intro x hx
      rw [hcF x hx]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hFsum]
    ring
  set E := ∑ w ∈ O, c w with hE
  have hE25 : E ≤ 25 := by
    have : ∀ w ∈ O, c w ≤ 5 := by
      intro w _
      show ∑ w' ∈ O, (if G.Adj w w' then 1 else 0) ≤ 5
      calc ∑ w' ∈ O, (if G.Adj w w' then 1 else 0) ≤ ∑ _w' ∈ O, 1 :=
            Finset.sum_le_sum fun w' _ => by split_ifs <;> omega
        _ = 5 := by rw [Finset.sum_const, hOcard]; rfl
    calc E ≤ ∑ _w ∈ O, 5 := Finset.sum_le_sum this
      _ = 25 := by rw [Finset.sum_const, hOcard]; rfl
  have hOsq : E ≤ ∑ w ∈ O, c w * c w :=
    Finset.sum_le_sum fun w _ => Nat.le_mul_self (c w)
  -- the two counts over all vertices
  have h1 : ∑ x, c x = 135 := by
    show ∑ x, nbrIn G O x = 135
    rw [sum_nbrIn, Finset.sum_congr rfl fun w _ => hG.regular w, Finset.sum_const, hOcard]
    rfl
  have h2 : ∑ x, c x * c x + 3 * E = 315 := by
    show ∑ x, nbrIn G O x * nbrIn G O x + 3 * E = 315
    rw [sum_nbrIn_sq]
    have hrow : ∀ w ∈ O, ∑ w' ∈ O, (univ.filter fun x => G.Adj x w ∧ G.Adj x w').card + 3 * c w = 63 := by
      intro w hw
      show _ + 3 * ∑ w' ∈ O, (if G.Adj w w' then 1 else 0) = 63
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have : ∀ w' ∈ O, (univ.filter fun x => G.Adj x w ∧ G.Adj x w').card +
          3 * (if G.Adj w w' then 1 else 0) = 9 + if w' = w then 18 else 0 := by
        intro w' _
        by_cases hw' : w' = w
        · subst hw'
          rw [card_filter_adj_self hG w']
          simp
        · by_cases ha : G.Adj w w'
          · rw [card_filter_adj_adj hG ha]
            simp [hw', ha]
          · rw [card_filter_adj_not_adj hG (Ne.symm hw') ha]
            simp [hw', ha]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, hOcard,
        Finset.sum_ite_eq' O w, ite_eq_left hw]
      rfl
    have := Finset.sum_congr rfl hrow
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hOcard] at this
    rw [this]
    rfl
  -- split into fixed vertices, the orbit and the rest
  have split : ∀ g : Fin 88 → ℕ, ∑ x, g x = ∑ x ∈ F, g x + ∑ x ∈ O, g x + ∑ x ∈ T, g x := by
    intro g
    rw [← Finset.sum_union hdisj, hT, Finset.sum_add_sum_compl]
  have s1 := split c
  have s2 := split fun x => c x * c x
  rw [h1, hFsum] at s1
  have hTcard : T.card + (phi σ + 5) = 88 := by
    rw [hT, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hOcard,
      hF, card_fixedSet]
    have h33 := phi_le_of_orderOf_eq_five σ hord hG
    omega
  have hcs : (∑ x ∈ T, c x) ^ 2 ≤ T.card * ∑ x ∈ T, c x ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) c
    simpa using h
  have hsq : ∑ x ∈ T, c x ^ 2 = ∑ x ∈ T, c x * c x :=
    Finset.sum_congr rfl fun x _ => sq (c x)
  rw [hsq] at hcs
  refine ⟨E, hE25, ?_⟩
  generalize ∑ x ∈ T, c x = A at *
  generalize ∑ x ∈ T, c x * c x = B at *
  generalize ∑ w ∈ O, c w * c w = C at *
  generalize (∑ x, c x * c x) = D at *
  rw [hFsq] at s2
  have hTc : T.card = 83 - phi σ := by omega
  have hA : A = 135 - 5 * φ - E := by omega
  have hB : B ≤ 315 - 25 * φ - 4 * E := by omega
  rw [← hA, ← hTc]
  exact hcs.trans (Nat.mul_le_mul_left _ hB)

/-- **Order 5: fewer than 28 fixed vertices.** -/
theorem phi_lt_twenty_eight (hG : IsSRG88 G) : phi σ < 28 := by
  obtain ⟨z, hz⟩ := exists_moved σ Nat.prime_five hord
  obtain ⟨E, hE, h⟩ := row_bound σ hord hG hz
  have hφ9 := nbrIn_fixedSet_le hG σ hz
  by_contra hcon
  rw [not_lt] at hcon
  have h55 : 83 - phi σ ≤ 55 := by omega
  have h' := h.trans (Nat.mul_le_mul_right _ h55)
  generalize nbrIn G (fixedSet σ) z = φ at *
  clear h h55 hcon
  interval_cases φ <;> interval_cases E <;> omega

/-- With 23 fixed vertices a moved vertex has at most 3 fixed neighbours. -/
theorem nbrIn_le_three_of_phi (hG : IsSRG88 G) (h23 : phi σ = 23) {z : Fin 88} (hz : σ z ≠ z) :
    nbrIn G (fixedSet σ) z ≤ 3 := by
  obtain ⟨E, hE, h⟩ := row_bound σ hord hG hz
  have hφ9 := nbrIn_fixedSet_le hG σ hz
  rw [h23] at h
  generalize nbrIn G (fixedSet σ) z = φ at *
  by_contra hcon
  rw [not_le] at hcon
  interval_cases φ <;> interval_cases E <;> omega

/-- With 18 fixed vertices a moved vertex has at most 5 fixed neighbours. -/
theorem nbrIn_le_five_of_phi (hG : IsSRG88 G) (h18 : phi σ = 18) {z : Fin 88} (hz : σ z ≠ z) :
    nbrIn G (fixedSet σ) z ≤ 5 := by
  obtain ⟨E, hE, h⟩ := row_bound σ hord hG hz
  have hφ9 := nbrIn_fixedSet_le hG σ hz
  rw [h18] at h
  generalize nbrIn G (fixedSet σ) z = φ at *
  by_contra hcon
  rw [not_le] at hcon
  interval_cases φ <;> interval_cases E <;> omega

omit hord in
/-- The edges between fixed and moved vertices, counted from both sides. -/
theorem sum_nbrIn_fixed_add (hG : IsSRG88 G) :
    ∑ a ∈ fixedSet σ, nbrIn G (fixedSet σ) a + ∑ z ∈ (fixedSet σ)ᶜ, nbrIn G (fixedSet σ) z =
      27 * phi σ := by
  rw [Finset.sum_add_sum_compl, sum_nbrIn, Finset.sum_congr rfl fun c _ => hG.regular c,
    Finset.sum_const, smul_eq_mul, mul_comm, card_fixedSet]

/-- **Order 5: not 23 fixed vertices.** -/
theorem phi_ne_twenty_three (hG : IsSRG88 G) : phi σ ≠ 23 := by
  intro h23
  have h1 := sum_nbrIn_fixed_add σ hG
  have h2 : ∑ z ∈ (fixedSet σ)ᶜ, nbrIn G (fixedSet σ) z ≤ (fixedSet σ)ᶜ.card * 3 := by
    refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
    rw [Finset.mem_compl, mem_fixedSet] at hz
    exact nbrIn_le_three_of_phi σ hord hG h23 hz
  have h3 := sum_nbrIn_le hG (fixedSet σ)
  rw [Finset.card_compl, Fintype.card_fin, card_fixedSet, h23] at h2
  rw [card_fixedSet, h23] at h3
  rw [h23] at h1
  omega

end Five

/-- The number of edge ends inside a set is even. -/
theorem even_sum_nbrIn (S : Finset (Fin 88)) : Even (∑ a ∈ S, nbrIn G S a) := by
  have hsplit : ∀ a ∈ S, nbrIn G S a =
      ∑ c ∈ S, (if c < a ∧ G.Adj a c then 1 else 0) + ∑ c ∈ S, (if a < c ∧ G.Adj a c then 1 else 0) := by
    intro a _
    unfold nbrIn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : G.Adj a c
    · have hne : a ≠ c := G.ne_of_adj h
      rcases lt_or_gt_of_ne hne with h1 | h1
      · simp [h, h1, not_lt_of_gt h1]
      · simp [h, h1, not_lt_of_gt h1]
    · simp [h]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hswap : ∑ a ∈ S, ∑ c ∈ S, (if c < a ∧ G.Adj a c then 1 else 0) =
      ∑ a ∈ S, ∑ c ∈ S, (if a < c ∧ G.Adj a c then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [G.adj_comm c a]
  rw [hswap]
  exact ⟨_, rfl⟩

section Five

variable (σ : G ≃g G) (hord : orderOf σ = 5)
include hord

/-- **Order 5: not 18 fixed vertices.** -/
theorem phi_ne_eighteen (hG : IsSRG88 G) : phi σ ≠ 18 := by
  intro h18
  set F := fixedSet σ with hF
  have hFc : F.card = 18 := h18
  have h1 := sum_nbrIn_fixed_add σ hG
  rw [← hF] at h1
  have hle : ∀ z ∈ Fᶜ, nbrIn G F z ≤ 5 := by
    intro z hz
    rw [Finset.mem_compl, hF, mem_fixedSet] at hz
    exact nbrIn_le_five_of_phi σ hord hG h18 hz
  have hcc : Fᶜ.card = 70 := by
    rw [Finset.card_compl, Fintype.card_fin, hFc]
  have h2 : ∑ z ∈ Fᶜ, nbrIn G F z ≤ Fᶜ.card * 5 := Finset.sum_le_card_nsmul _ _ _ hle
  have h3 := sum_nbrIn_le hG F
  have h4 : (∑ a ∈ F, nbrIn G F a) % 5 = 1 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun a ha =>
      nbrIn_fixedSet_mod_five σ hord hG (mem_fixedSet.1 ha), Finset.sum_const, hFc]
    rfl
  have h5 := even_sum_nbrIn (G := G) F
  rw [hcc] at h2
  rw [hFc] at h3
  rw [h18] at h1
  -- 136 edge ends inside, so every moved vertex has exactly 5 fixed neighbours
  have hD : ∑ a ∈ F, nbrIn G F a = 136 := by
    obtain ⟨k, hk⟩ := h5
    omega
  have hsum : ∑ z ∈ Fᶜ, nbrIn G F z = 350 := by omega
  have hall : ∀ z ∈ Fᶜ, nbrIn G F z = 5 := by
    have h0 : ∑ z ∈ Fᶜ, (5 - nbrIn G F z) = 0 := by
      have hadd : ∑ z ∈ Fᶜ, (5 - nbrIn G F z) + ∑ z ∈ Fᶜ, nbrIn G F z = Fᶜ.card * 5 := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun z hz =>
          Nat.sub_add_cancel (hle z hz), Finset.sum_const, smul_eq_mul]
      omega
    intro z hz
    have := (Finset.sum_eq_zero_iff.1 h0) z hz
    have := hle z hz
    omega
  -- the walks of length 2 from a moved vertex to the fixed vertices
  obtain ⟨z, hz⟩ := exists_moved σ Nat.prime_five hord
  have hzc : z ∈ Fᶜ := by
    rw [Finset.mem_compl, hF, mem_fixedSet]
    exact hz
  have hzF : z ∉ F := Finset.mem_compl.1 hzc
  have hw := sum_adj_nbrIn hG F z
  rw [ite_eq_right hzF, hall z hzc, hFc] at hw
  have hwN : ∑ u, (if G.Adj z u then nbrIn G F u else 0) = 147 := by
    have : ((∑ u, (if G.Adj z u then nbrIn G F u else 0) : ℕ) : ℤ) = 147 := by
      push_cast
      rw [hw]
      norm_num
    exact_mod_cast this
  have hsplit := Finset.sum_add_sum_compl F fun u => if G.Adj z u then nbrIn G F u else 0
  rw [hwN] at hsplit
  have hmoved : ∑ u ∈ Fᶜ, (if G.Adj z u then nbrIn G F u else 0) =
      5 * ∑ u ∈ Fᶜ, (if G.Adj z u then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hall u hu]
    split_ifs <;> rfl
  have hfixed : (∑ u ∈ F, (if G.Adj z u then nbrIn G F u else 0)) % 5 = 0 := by
    rw [Finset.sum_nat_mod]
    have : ∀ u ∈ F, (if G.Adj z u then nbrIn G F u else 0) % 5 = if G.Adj z u then 2 else 0 := by
      intro u hu
      split_ifs
      · exact nbrIn_fixedSet_mod_five σ hord hG (mem_fixedSet.1 hu)
      · rfl
    rw [Finset.sum_congr rfl this]
    have h10 : ∑ u ∈ F, (if G.Adj z u then 2 else 0) = 2 * nbrIn G F z := by
      unfold nbrIn
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> rfl
    rw [h10, hall z hzc]
  rw [hmoved] at hsplit
  omega

/-- **An automorphism of order 5 has exactly three fixed vertices.** -/
theorem phi_eq_three_of_orderOf_eq_five (hG : IsSRG88 G) : phi σ = 3 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h1 := phi_eq_three_or_fifteen_le σ hord hG
  have h2 := phi_lt_twenty_eight σ hord hG
  have h3 := phi_ne_twenty_three σ hord hG
  have h4 := phi_ne_eighteen σ hord hG
  have hmod := phi_modEq 5 σ (perm_pow_of_orderOf_eq 5 σ hord)
  unfold Nat.ModEq at hmod
  omega

end Five

end SRG88O5O11
