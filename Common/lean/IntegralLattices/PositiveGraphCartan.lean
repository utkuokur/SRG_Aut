import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Graphs with positive definite `2 − A`

`cartan G = 2 − A` for the adjacency matrix `A` of a finite graph `G`.  If `cartan G` is positive
definite, then `G` has no cycle (`isAcyclic`; more generally no nonempty set of vertices in which
every vertex has two neighbours, `no_two_neighbor_set`) and every vertex has degree at most three
(`degree_le_three`).  Both are shown with explicit test vectors.
-/

namespace IntegralLattices.PositiveGraphCartan

open scoped Matrix BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

def cartan : Matrix V V ℚ := (2 : ℚ) • (1 : Matrix V V ℚ) - G.adjMatrix ℚ

theorem cartan_mulVec_apply (x : V → ℚ) (i : V) :
    (cartan G *ᵥ x) i = 2*x i - ∑ j ∈ G.neighborFinset i, x j := by
  simp [cartan, Matrix.sub_mulVec, Matrix.smul_mulVec]

theorem energy_positive (hpos : (cartan G).PosDef) (x : V → ℚ) (hx : x ≠ 0) :
    0 < ∑ i, x i * (cartan G *ᵥ x) i := by
  simpa only [star_trivial, dotProduct] using hpos.dotProduct_mulVec_pos hx

omit [Fintype V] in
/-- No nonempty vertex set can give each of its vertices two distinct
neighbors within the set. Its indicator would have nonpositive energy. -/
theorem no_two_neighbor_set [Finite V] (hpos : (cartan G).PosDef) (s : Finset V)
    (hs : s.Nonempty)
    (hneighbors : ∀ v ∈ s, ∃ a ∈ s, ∃ b ∈ s,
      a ≠ b ∧ G.Adj v a ∧ G.Adj v b) : False := by
  let := Fintype.ofFinite V
  let x : V → ℚ := (s : Set V).indicator (fun _ => 1)
  have hnonneg (i : V) : 0 ≤ x i := by simp only [x, Set.indicator]; split_ifs <;> norm_num
  have hx : x ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    intro he
    have hi' := congrFun he i
    simp [x, hi] at hi'
  have hterm (i : V) : x i * (cartan G *ᵥ x) i ≤ 0 := by
    by_cases hi : i ∈ s
    · obtain ⟨a, ha, b, hb, hab, hia, hib⟩ := hneighbors i hi
      have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset i := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simpa
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => hnonneg j)
      have hsum' : (2 : ℚ) ≤ ∑ j ∈ G.neighborFinset i, x j := by
        norm_num [Finset.sum_pair hab, x, ha, hb] at hsum
        exact hsum
      rw [cartan_mulVec_apply]
      have hxi : x i = 1 := by simp [x, hi]
      rw [hxi]
      linarith
    · simp [x, hi]
  exact (not_lt_of_ge (Finset.sum_nonpos (fun i _ => hterm i))) (energy_positive G hpos x hx)

omit [Fintype V] in
theorem isAcyclic [Finite V] (hpos : (cartan G).PosDef) : G.IsAcyclic := by
  intro v p hp
  apply no_two_neighbor_set G hpos p.support.toFinset
    ⟨v, by simp⟩
  intro w hw
  have hw' : w ∈ p.support := by simpa using hw
  let q := p.rotate w hw'
  have hq : q.IsCycle := hp.rotate hw'
  have hsnd : q.snd ∈ p.support.toFinset := by
    exact List.mem_toFinset.mpr ((p.mem_support_rotate_iff w hw').mp
      (q.getVert_mem_support 1))
  have hpen : q.penultimate ∈ p.support.toFinset := by
    exact List.mem_toFinset.mpr ((p.mem_support_rotate_iff w hw').mp
      (q.getVert_mem_support (q.length - 1)))
  exact ⟨q.snd, hsnd, q.penultimate, hpen, hq.snd_ne_penultimate,
    q.adj_snd hq.not_nil, (q.adj_penultimate hq.not_nil).symm⟩

/-- Put weight 2 on the center and weight 1 on every neighbor. Four
or more neighbors give nonpositive energy, even if there are extra edges. -/
theorem degree_le_three (hpos : (cartan G).PosDef) (c : V) : G.degree c ≤ 3 := by
  let x : V → ℚ := fun i => if i = c then 2 else if G.Adj c i then 1 else 0
  have hxc : x c = 2 := by simp [x]
  have hnonneg (i : V) : 0 ≤ x i := by simp only [x]; split_ifs <;> norm_num
  have hx : x ≠ 0 := by
    intro he
    have := congrFun he c
    simp [hxc] at this
  have hcenter : ∑ j ∈ G.neighborFinset c, x j = (G.degree c : ℚ) := by
    calc
      _ = ∑ _j ∈ G.neighborFinset c, (1 : ℚ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have ha : G.Adj c j := by simpa using hj
        have hjc : j ≠ c := ha.ne.symm
        simp [x, hjc, ha]
      _ = _ := by simp
  have hc : x c * (cartan G *ᵥ x) c = 8 - 2*(G.degree c : ℚ) := by
    rw [cartan_mulVec_apply, hxc, hcenter]
    ring
  have hterm (i : V) : x i * (cartan G *ᵥ x) i ≤
      if i = c then 8 - 2*(G.degree c : ℚ) else 0 := by
    by_cases hic : i = c
    · subst i; simp [hc]
    · simp only [ite_eq_right hic]
      by_cases hai : G.Adj c i
      · have hxi : x i = 1 := by simp [x, hic, hai]
        have hm : c ∈ G.neighborFinset i := by simpa using hai.symm
        have hsum : (2 : ℚ) ≤ ∑ j ∈ G.neighborFinset i, x j := by
          simpa only [hxc] using Finset.single_le_sum (fun j _ => hnonneg j) hm
        rw [cartan_mulVec_apply, hxi]
        linarith
      · simp [x, hic, hai]
  have hu := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  have hu' : ∑ i, x i * (cartan G *ᵥ x) i ≤ 8 - 2*(G.degree c : ℚ) := by
    simpa using hu
  have hp := energy_positive G hpos x hx
  have hd : (G.degree c : ℚ) < 4 := by linarith
  have hd' : G.degree c < 4 := by exact_mod_cast hd
  omega

end IntegralLattices.PositiveGraphCartan
