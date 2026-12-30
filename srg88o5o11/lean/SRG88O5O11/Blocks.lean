import SRG88O5O11.RankThree
import GraphCert.StronglyRegular

/-!
# The blocks of a graph in standard form

A shift-invariant graph `H` on `Fin 8 × ZMod 11` is the family of its blocks

  `blk H i j = {d | (i, 0) ~ (j, d)}`,

since `(i, a) ~ (j, b)` iff `b − a ∈ blk H i j` (`adj_iff`).  This file states the equations of a
strongly regular graph with parameters `(88, 27, 6, 9)` in terms of the blocks; they are the
premises of the search (`SRG88Check`):

* `neg_mem_blk`, `zero_notMem_blk`: `blk H j i = − blk H i j`, and `0 ∉ blk H i i`;
* `sum_card_blk`: every row of block sizes sums to 27;
* `cn_add`: the number of common neighbours of `(i, 0)` and `(j, g)`, counted orbit by orbit;
* `orbit_eq`: the equations of the orbit matrix, `Σ_t Q_it Q_jt + 3 Q_ij = 99 + 18 [i = j]`;
* `sum_card_blk_diag`: the diagonal block sizes sum to 30;
* `blockHat_eq_sum`: the block matrix of `BlockForm` in terms of the blocks;
* `relabel`, `mem_blk_relabel`: permuting the orbits and rotating each of them gives another
  graph in standard form, with the blocks `blk H (π i) (π j) + c i − c j`.
-/

namespace SRG88O5O11

open Finset

section Defs

variable (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj]

/-- The block `D i j`: the differences `d` with `(i, 0) ~ (j, d)`. -/
def blk (i j : Fin 8) : Finset (ZMod 11) := univ.filter fun d => H.Adj (i, 0) (j, d)

/-- `Σ_t #{c ∈ D i t : c − g ∈ D j t}`: the common neighbours of `(i, 0)` and `(j, g)`, counted
orbit by orbit. -/
def cn (i j : Fin 8) (g : ZMod 11) : ℕ :=
  ∑ t, ((blk H i t).filter fun c => c - g ∈ blk H j t).card

end Defs

variable {H : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel H.Adj]

@[simp] theorem mem_blk {i j : Fin 8} {d : ZMod 11} : d ∈ blk H i j ↔ H.Adj (i, 0) (j, d) := by
  simp [blk]

theorem adj_iff (hH : ShiftInvariant H) (i j : Fin 8) (a b : ZMod 11) :
    H.Adj (i, a) (j, b) ↔ b - a ∈ blk H i j := by
  have h := hH i j 0 (b - a) a
  rw [zero_add, sub_add_cancel] at h
  rw [mem_blk]
  exact h

theorem neg_mem_blk (hH : ShiftInvariant H) {i j : Fin 8} {d : ZMod 11} :
    -d ∈ blk H j i ↔ d ∈ blk H i j := by
  rw [mem_blk, mem_blk]
  have h := hH j i 0 (-d) d
  rw [zero_add, neg_add_cancel] at h
  exact h.symm.trans (H.adj_comm _ _)

theorem zero_notMem_blk (i : Fin 8) : (0 : ZMod 11) ∉ blk H i i := by
  rw [mem_blk]
  exact H.irrefl

/-- The block matrix of `BlockForm` in terms of the blocks. -/
theorem blockHat_eq_sum {K : Type*} [CommRing K] (χ : ZMod 11 → K) (i j : Fin 8) :
    blockHat H χ i j = ∑ d ∈ blk H i j, χ d := by
  simp [blockHat, blk, Finset.sum_filter]

/-! ### Counting -/

/-- Counting a set of vertices orbit by orbit. -/
theorem card_filter_prod (p : Fin 8 × ZMod 11 → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ t : Fin 8, (univ.filter fun c : ZMod 11 => p (t, c)).card := by
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- Every row of block sizes sums to the degree. -/
theorem sum_card_blk (hsrg : H.IsSRGWith 88 27 6 9) (i : Fin 8) : ∑ t, (blk H i t).card = 27 := by
  have hdeg := hsrg.regular (i, 0)
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  have hset : H.neighborFinset (i, 0) = univ.filter fun p : Fin 8 × ZMod 11 => H.Adj (i, 0) p := by
    ext p
    simp
  rw [hset, card_filter_prod] at hdeg
  exact hdeg

theorem card_commonNeighbors_eq (hH : ShiftInvariant H) (i j : Fin 8) (g : ZMod 11) :
    Fintype.card (H.commonNeighbors (i, 0) (j, g)) = cn H i j g := by
  rw [← Set.toFinset_card]
  have hset : (H.commonNeighbors (i, 0) (j, g)).toFinset =
      univ.filter fun p : Fin 8 × ZMod 11 => H.Adj (i, 0) p ∧ H.Adj (j, g) p := by
    ext p
    simp [SimpleGraph.mem_commonNeighbors]
  rw [hset, card_filter_prod]
  unfold cn
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_blk]
  rw [adj_iff hH j t g c, mem_blk]

/-- The equation of the graph at two distinct vertices `(i, 0)` and `(j, g)`. -/
theorem cn_eq (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9) (i j : Fin 8) (g : ZMod 11)
    (hne : ¬(i = j ∧ g = 0)) : cn H i j g = if g ∈ blk H i j then 6 else 9 := by
  rw [← card_commonNeighbors_eq hH]
  by_cases hadj : H.Adj (i, 0) (j, g)
  · rw [ite_eq_left (mem_blk.2 hadj)]
    exact hsrg.of_adj _ _ hadj
  · rw [ite_eq_right fun h => hadj (mem_blk.1 h)]
    refine hsrg.of_not_adj ?_ hadj
    intro h
    exact hne ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩

/-- The equation of the graph at `(i, 0)` and `(j, g)`, the case of equal vertices included. -/
theorem cn_add (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9) (i j : Fin 8)
    (g : ZMod 11) :
    cn H i j g + 3 * (if g ∈ blk H i j then 1 else 0) =
      9 + (if i = j ∧ g = 0 then 18 else 0) := by
  by_cases h : i = j ∧ g = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_right (zero_notMem_blk i), ite_eq_left ⟨rfl, rfl⟩]
    have h27 : cn H i i 0 = 27 := by
      unfold cn
      simp only [sub_zero]
      rw [← sum_card_blk hsrg i]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      exact Finset.filter_true_of_mem fun c hc => hc
    omega
  · rw [cn_eq hH hsrg i j g h, ite_eq_right h]
    split_ifs <;> rfl

theorem card_eq_sum_ite (B : Finset (ZMod 11)) :
    B.card = ∑ g : ZMod 11, if g ∈ B then 1 else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]

theorem sum_card_filter_sub (A B : Finset (ZMod 11)) :
    ∑ g, (A.filter fun c => c - g ∈ B).card = A.card * B.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ c : ZMod 11, (∑ g : ZMod 11, if c - g ∈ B then 1 else 0) = B.card := by
    intro c
    rw [Fintype.sum_equiv (Equiv.subLeft c) (fun g => if c - g ∈ B then 1 else 0)
      (fun x => if x ∈ B then 1 else 0) (fun g => by simp)]
    simp
  simp only [h]
  simp

theorem sum_cn (i j : Fin 8) :
    ∑ g, cn H i j g = ∑ t, (blk H i t).card * (blk H j t).card := by
  unfold cn
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => sum_card_filter_sub _ _

/-- **The equations of the orbit matrix.** -/
theorem orbit_eq (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9) (i j : Fin 8) :
    ∑ t, (blk H i t).card * (blk H j t).card + 3 * (blk H i j).card =
      99 + (if i = j then 18 else 0) := by
  rw [← sum_cn]
  rw [card_eq_sum_ite (blk H i j), Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun g _ => cn_add hH hsrg i j g), Finset.sum_add_distrib]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- **The diagonal blocks have 30 elements in all.** -/
theorem sum_card_blk_diag (hH : ShiftInvariant H) (hsrg : H.IsSRGWith 88 27 6 9) :
    ∑ i, (blk H i i).card = 30 := by
  have h : ∀ i, (blk H i i).card = ∑ d : ZMod 11, if H.Adj (i, 0) (i, d) then 1 else 0 := by
    intro i
    unfold blk
    rw [Finset.card_filter]
  have h2 : ∀ d : ZMod 11, (∑ i : Fin 8, if H.Adj (i, 0) (i, d) then 1 else 0) = cnt H d := by
    intro d
    unfold cnt
    rw [Finset.card_filter]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [h2]
  rw [sum_zmod11, cnt_zero, cnt_eq_three hH hsrg 1 (by decide), cnt_eq_three hH hsrg 2 (by decide),
    cnt_eq_three hH hsrg 3 (by decide), cnt_eq_three hH hsrg 4 (by decide),
    cnt_eq_three hH hsrg 5 (by decide), cnt_eq_three hH hsrg 6 (by decide),
    cnt_eq_three hH hsrg 7 (by decide), cnt_eq_three hH hsrg 8 (by decide),
    cnt_eq_three hH hsrg 9 (by decide), cnt_eq_three hH hsrg 10 (by decide)]
  norm_num

/-! ### Relabellings -/

/-- The relabelling `(i, a) ↦ (π i, a + c i)`: a permutation of the orbits and a rotation of
each orbit. -/
def relabel (π : Equiv.Perm (Fin 8)) (c : Fin 8 → ZMod 11) :
    Fin 8 × ZMod 11 ≃ Fin 8 × ZMod 11 where
  toFun p := (π p.1, p.2 + c p.1)
  invFun p := (π.symm p.1, p.2 - c (π.symm p.1))
  left_inv p := by simp
  right_inv p := by simp

/-- The graph `H` after the relabelling. -/
abbrev relabelGraph (H : SimpleGraph (Fin 8 × ZMod 11)) (π : Equiv.Perm (Fin 8))
    (c : Fin 8 → ZMod 11) : SimpleGraph (Fin 8 × ZMod 11) :=
  H.comap (relabel π c).toEmbedding

omit [DecidableRel H.Adj] in
theorem relabelGraph_adj (π : Equiv.Perm (Fin 8)) (c : Fin 8 → ZMod 11) (i j : Fin 8)
    (a b : ZMod 11) :
    (relabelGraph H π c).Adj (i, a) (j, b) ↔ H.Adj (π i, a + c i) (π j, b + c j) := Iff.rfl

omit [DecidableRel H.Adj] in
theorem shiftInvariant_relabel (hH : ShiftInvariant H) (π : Equiv.Perm (Fin 8))
    (c : Fin 8 → ZMod 11) : ShiftInvariant (relabelGraph H π c) := by
  intro i j a b s
  rw [relabelGraph_adj, relabelGraph_adj]
  have h := hH (π i) (π j) (a + c i) (b + c j) s
  rw [add_right_comm a (c i) s, add_right_comm b (c j) s] at h
  exact h

theorem isSRGWith_relabel (hsrg : H.IsSRGWith 88 27 6 9) (π : Equiv.Perm (Fin 8))
    (c : Fin 8 → ZMod 11) [DecidableRel (relabelGraph H π c).Adj] :
    (relabelGraph H π c).IsSRGWith 88 27 6 9 :=
  GraphCert.isSRGWith_of_iso (SimpleGraph.Iso.comap (relabel π c) H).symm hsrg

theorem mem_blk_relabel (hH : ShiftInvariant H) (π : Equiv.Perm (Fin 8)) (c : Fin 8 → ZMod 11)
    [DecidableRel (relabelGraph H π c).Adj] (i j : Fin 8) (d : ZMod 11) :
    d ∈ blk (relabelGraph H π c) i j ↔ d + c j - c i ∈ blk H (π i) (π j) := by
  rw [mem_blk, relabelGraph_adj, adj_iff hH, zero_add]

end SRG88O5O11
