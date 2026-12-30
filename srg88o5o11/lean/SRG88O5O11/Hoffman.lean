import SRG88O5O11.Clique

/-!
# A bound on the edges inside a set of vertices

In a strongly regular graph with parameters `(88, 27, 6, 9)` the adjacency matrix `A` satisfies
`A² = 18 − 3A + 9J`, so on the vectors orthogonal to the all-ones vector `(3 − A)² = 9 (3 − A)`:
`3 − A` is positive semidefinite there.  For a set `S` of `f` vertices and `y = 88 χ_S − f` this
gives

  `11 · Σ_{v ∈ S} |N(v) ∩ S| ≤ 33 f + 3 f²`      (`sum_nbrIn_le`),

a Hoffman-type bound: the average degree inside `S` is at most `3 + 3f/11`.  The proof below is the
computation with sums: `w = (3 − A) y` satisfies `A w = −6 w`, hence `Σ w² = 9 Σ y w`.

Used for the fixed vertices of an automorphism of order 5.
-/

namespace SRG88O5O11

open Finset

section Hoffman

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem card_filter_adj_not_adj {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) {c c' : V} (hne : c ≠ c')
    (h : ¬G.Adj c c') : (univ.filter fun x => G.Adj x c ∧ G.Adj x c').card = μ := by
  rw [← hG.of_not_adj hne h, ← Set.toFinset_card]
  congr 1
  ext x
  simp [SimpleGraph.mem_commonNeighbors, G.adj_comm]

/-- The number of walks of length 2 from `v` into `S`. -/
theorem sum_adj_nbrIn (hG : G.IsSRGWith 88 27 6 9) (S : Finset V) (v : V) :
    ∑ u, (if G.Adj v u then (nbrIn G S u : ℤ) else 0) =
      9 * S.card + (if v ∈ S then 18 else 0) - 3 * nbrIn G S v := by
  have h1 : ∑ u, (if G.Adj v u then (nbrIn G S u : ℤ) else 0) =
      ∑ s ∈ S, ((univ.filter fun u => G.Adj u v ∧ G.Adj u s).card : ℤ) := by
    unfold nbrIn
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have : ∀ u, (if G.Adj v u then ∑ s ∈ S, (if G.Adj u s then (1 : ℤ) else 0) else 0) =
        ∑ s ∈ S, (if G.Adj u v ∧ G.Adj u s then (1 : ℤ) else 0) := by
      intro u
      by_cases h : G.Adj v u
      · simp [h, h.symm]
      · have h' : ¬G.Adj u v := fun h' => h h'.symm
        simp [h, h']
    rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  have h2 : ∀ s ∈ S, ((univ.filter fun u => G.Adj u v ∧ G.Adj u s).card : ℤ) =
      9 + (if s = v then 18 else 0) - 3 * (if G.Adj v s then 1 else 0) := by
    intro s _
    by_cases hs : s = v
    · subst hs
      rw [card_filter_adj_self hG s]
      simp
    · by_cases ha : G.Adj v s
      · rw [card_filter_adj_adj hG ha]
        simp [hs, ha]
      · rw [card_filter_adj_not_adj hG (Ne.symm hs) ha]
        simp [hs, ha]
  rw [h1, Finset.sum_congr rfl h2]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_ite_eq' S v]
  unfold nbrIn
  push_cast
  ring

omit [DecidableEq V] in
theorem sum_adj_const (hG : G.IsSRGWith 88 27 6 9) (v : V) (c : ℤ) :
    ∑ u, (if G.Adj v u then c else 0) = 27 * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (univ.filter fun u => G.Adj v u).card = 27 := by
    rw [← hG.regular v, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp
  rw [this]
  norm_num

theorem sum_adj_mem (S : Finset V) (v : V) :
    ∑ u, (if G.Adj v u then (if u ∈ S then (1 : ℤ) else 0) else 0) = nbrIn G S v := by
  have h := Finset.sum_ite_mem univ S (fun c => if G.Adj v c then (1 : ℤ) else 0)
  rw [Finset.univ_inter] at h
  unfold nbrIn
  push_cast
  rw [← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : G.Adj v u <;> by_cases h2 : u ∈ S <;> simp [h1, h2]

omit [DecidableEq V] in
/-- **The bound.**  A set of `f` vertices has at most `(33 f + 3 f²) / 22` edges inside. -/
theorem sum_nbrIn_le (hG : G.IsSRGWith 88 27 6 9) (S : Finset V) :
    11 * ∑ v ∈ S, nbrIn G S v ≤ 33 * S.card + 3 * S.card ^ 2 := by
  classical
  set f : ℤ := (S.card : ℤ) with hf
  let χ : V → ℤ := fun v => if v ∈ S then 1 else 0
  let n : V → ℤ := fun v => nbrIn G S v
  let y : V → ℤ := fun v => 88 * χ v - f
  let w : V → ℤ := fun v => 264 * χ v - 88 * n v + 24 * f
  -- `A w = −6 w`
  have hAw : ∀ v, ∑ u, (if G.Adj v u then w u else 0) = -6 * w v := by
    intro v
    have e : ∀ u, (if G.Adj v u then w u else 0) =
        264 * (if G.Adj v u then (if u ∈ S then (1 : ℤ) else 0) else 0) -
          88 * (if G.Adj v u then (nbrIn G S u : ℤ) else 0) + (if G.Adj v u then 24 * f else 0) := by
      intro u
      by_cases h : G.Adj v u <;> simp [h, w, χ, n]
    rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_adj_mem, sum_adj_nbrIn hG, sum_adj_const hG]
    simp only [w, χ, n]
    split_ifs <;> ring
  -- `w = 3 y − A y`
  have hw : ∀ v, w v = 3 * y v - ∑ u, (if G.Adj v u then y u else 0) := by
    intro v
    have e : ∀ u, (if G.Adj v u then y u else 0) =
        88 * (if G.Adj v u then (if u ∈ S then (1 : ℤ) else 0) else 0) - (if G.Adj v u then f else 0) := by
      intro u
      by_cases h : G.Adj v u <;> simp [h, y, χ]
    rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_adj_mem,
      sum_adj_const hG]
    simp only [w, y, n]
    ring
  -- `Σ w² = 9 Σ y w`
  have hsq : ∑ v, w v * w v = 9 * ∑ v, y v * w v := by
    have h1 : ∑ v, w v * w v = 3 * ∑ v, y v * w v - ∑ v, ∑ u, (if G.Adj v u then w v * y u else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : ∀ u, w v * (if G.Adj v u then y u else 0) = if G.Adj v u then w v * y u else 0 := by
        intro u
        split_ifs <;> simp
      calc w v * w v = w v * (3 * y v - ∑ u, (if G.Adj v u then y u else 0)) :=
            congrArg (fun t => w v * t) (hw v)
        _ = 3 * (y v * w v) - ∑ u, (if G.Adj v u then w v * y u else 0) := by
            rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl fun u _ => this u]
            ring
    have h2 : ∑ v, ∑ u, (if G.Adj v u then w v * y u else 0) = -6 * ∑ u, y u * w u := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have : ∀ v, (if G.Adj v u then w v * y u else 0) = y u * (if G.Adj u v then w v else 0) := by
        intro v
        by_cases h : G.Adj v u
        · simp [h, h.symm, mul_comm]
        · have h' : ¬G.Adj u v := fun h' => h h'.symm
          simp [h, h']
      rw [Finset.sum_congr rfl fun v _ => this v, ← Finset.mul_sum, hAw u]
      ring
    rw [h1, h2]
    ring
  have hpos : 0 ≤ ∑ v, y v * w v := by
    have h0 : 0 ≤ ∑ v, w v * w v := Finset.sum_nonneg fun v _ => mul_self_nonneg (w v)
    rw [hsq] at h0
    linarith
  -- the value of `Σ y w`
  have hχ : ∑ v, χ v = f := by
    simp only [χ, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hf]
  have hn : ∑ v, n v = 27 * f := by
    simp only [n]
    rw [← Nat.cast_sum, sum_nbrIn, Finset.sum_congr rfl fun c _ => hG.regular c, Finset.sum_const,
      smul_eq_mul, hf]
    push_cast
    ring
  have hχn : ∑ v, χ v * n v = ∑ v ∈ S, (nbrIn G S v : ℤ) := by
    simp only [χ, n, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcard : (Fintype.card V : ℤ) = 88 := by exact_mod_cast hG.card
  have hval : ∑ v, y v * w v =
      23232 * f + 2112 * f ^ 2 - 7744 * ∑ v ∈ S, (nbrIn G S v : ℤ) := by
    have e : ∀ v, y v * w v =
        (23232 + 1848 * f) * χ v - 7744 * (χ v * n v) + 88 * f * n v - 24 * f ^ 2 := by
      intro v
      simp only [y, w, χ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hχ, hχn, hn,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    ring
  rw [hval] at hpos
  have hfin : (11 : ℤ) * ∑ v ∈ S, (nbrIn G S v : ℤ) ≤ 33 * f + 3 * f ^ 2 := by linarith
  rw [hf] at hfin
  exact_mod_cast hfin

end Hoffman

end SRG88O5O11
