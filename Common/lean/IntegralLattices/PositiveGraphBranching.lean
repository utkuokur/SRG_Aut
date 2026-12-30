import IntegralLattices.PositiveGraphCartan

/-! A positive simply-laced graph Cartan matrix allows at most one
branching vertex in each connected component. A weighted path witness
proves this without enumerating path lengths or assuming acyclicity. -/

namespace IntegralLattices.PositiveGraphCartan

open scoped Matrix BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Weight two on the core, one on its external neighbors, zero elsewhere. -/
def thickeningWeight (s : Finset V) (i : V) : ℚ :=
  if i ∈ s then 2 else if ∃ j ∈ s, G.Adj i j then 1 else 0

omit [Fintype V] in
theorem thickeningWeight_nonneg (s : Finset V) (i : V) :
    0 ≤ thickeningWeight G s i := by
  simp only [thickeningWeight]
  split_ifs <;> norm_num

omit [Fintype V] in
theorem thickeningWeight_mem (s : Finset V) {i : V} (hi : i ∈ s) :
    thickeningWeight G s i = 2 := by simp [thickeningWeight, hi]

omit [Fintype V] in
theorem thickeningWeight_adj_mem (s : Finset V) {i j : V}
    (hi : i ∈ s) (hij : G.Adj i j) : 1 ≤ thickeningWeight G s j := by
  have hj : ∃ a ∈ s, G.Adj j a := ⟨i, hi, hij.symm⟩
  by_cases hjs : j ∈ s <;> simp [thickeningWeight, hjs, hj]

/-- Every neighbor has weight at least one; one specified core neighbor
has weight two. Hence the neighbor-weight sum exceeds the degree by one. -/
theorem thickeningWeight_neighbor_sum (s : Finset V) {i a : V}
    (hi : i ∈ s) (ha : a ∈ s) (hia : G.Adj i a) :
    (G.degree i : ℚ) + 1 ≤ ∑ j ∈ G.neighborFinset i, thickeningWeight G s j := by
  have hm : a ∈ G.neighborFinset i := by simpa using hia
  have hbound : ∀ j ∈ G.neighborFinset i,
      (1 : ℚ) + (if j = a then 1 else 0) ≤ thickeningWeight G s j := by
    intro j hj
    by_cases hja : j = a
    · subst j
      norm_num [thickeningWeight_mem G s ha]
    · simpa [hja] using thickeningWeight_adj_mem G s hi (by simpa using hj)
  have hsum := Finset.sum_le_sum hbound
  simpa [Finset.sum_add_distrib, hm] using hsum

/-- A nonempty core cannot have two internal neighbors at each vertex,
except possibly at vertices with degree at least three and one internal
neighbor. These are precisely the local conditions used along a path
joining two branching vertices. -/
theorem no_branching_core (hpos : (cartan G).PosDef) (s : Finset V)
    (hs : s.Nonempty)
    (hlocal : ∀ i ∈ s,
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ G.Adj i a ∧ G.Adj i b) ∨
      (3 ≤ G.degree i ∧ ∃ a ∈ s, G.Adj i a)) : False := by
  let x := thickeningWeight G s
  have hx : x ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    intro he
    have := congrFun he i
    simp [x, thickeningWeight_mem G s hi] at this
  have hterm (i : V) : x i * (cartan G *ᵥ x) i ≤ 0 := by
    rw [cartan_mulVec_apply]
    by_cases hi : i ∈ s
    · have hxi : x i = 2 := thickeningWeight_mem G s hi
      have hsum : (4 : ℚ) ≤ ∑ j ∈ G.neighborFinset i, x j := by
        rcases hlocal i hi with ⟨a, ha, b, hb, hab, hia, hib⟩ | ⟨hd, a, ha, hia⟩
        · have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset i := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> simpa
          have ht := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ => thickeningWeight_nonneg G s j)
          norm_num [Finset.sum_pair hab, thickeningWeight_mem G s ha,
            thickeningWeight_mem G s hb] at ht
          exact ht
        · have ht := thickeningWeight_neighbor_sum G s hi ha hia
          have hd' : (3 : ℚ) ≤ G.degree i := by exact_mod_cast hd
          dsimp [x]
          linarith
      rw [hxi]
      linarith
    · by_cases hb : ∃ a ∈ s, G.Adj i a
      · obtain ⟨a, ha, hia⟩ := hb
        have hb' : ∃ a ∈ s, G.Adj i a := ⟨a, ha, hia⟩
        have hxi : x i = 1 := by simp [x, thickeningWeight, hi, hb']
        have hm : a ∈ G.neighborFinset i := by simpa using hia
        have hsum : (2 : ℚ) ≤ ∑ j ∈ G.neighborFinset i, x j := by
          simpa [x, thickeningWeight_mem G s ha] using
            Finset.single_le_sum (fun j _ => thickeningWeight_nonneg G s j) hm
        rw [hxi]
        linarith
      · have hxi : x i = 0 := by simp [x, thickeningWeight, hi, hb]
        simp [hxi]
  exact (not_lt_of_ge (Finset.sum_nonpos (fun i _ => hterm i))) (energy_positive G hpos x hx)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every internal vertex of a simple path has two distinct neighbors
in the path's support. This uses Mathlib's injectivity of path indices. -/
theorem path_internal_two_neighbors {u v i : V} (p : G.Walk u v) (hp : p.IsPath)
    (hi : i ∈ p.support) (hiu : i ≠ u) (hiv : i ≠ v) :
    ∃ a ∈ p.support, ∃ b ∈ p.support, a ≠ b ∧ G.Adj i a ∧ G.Adj i b := by
  obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hi
  have hk0 : k ≠ 0 := by intro h; subst k; simp at hk; exact hiu hk.symm
  have hkend : k ≠ p.length := by intro h; subst k; simp at hk; exact hiv hk.symm
  have hklt : k < p.length := by omega
  have hneq : p.getVert (k-1) ≠ p.getVert (k+1) := by
    intro he
    have := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) he
    omega
  refine ⟨p.getVert (k-1), p.getVert_mem_support _, p.getVert (k+1),
    p.getVert_mem_support _, hneq, ?_, ?_⟩
  · have hadj := (p.adj_getVert_succ (i := k-1) (by omega)).symm
    simpa only [show k-1+1 = k by omega, hk] using hadj
  · simpa only [hk] using p.adj_getVert_succ hklt

/-- Two distinct branching vertices cannot be joined by a path. -/
theorem branching_eq_of_reachable (hpos : (cartan G).PosDef) {u v : V}
    (hr : G.Reachable u v) (hu : 3 ≤ G.degree u) (hv : 3 ≤ G.degree v) : u = v := by
  by_contra huv
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hn : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne huv
  apply no_branching_core G hpos p.support.toFinset ⟨u, by simp⟩
  intro i hi
  by_cases hiu : i = u
  · subst i
    exact Or.inr ⟨hu, p.snd, List.mem_toFinset.mpr (p.getVert_mem_support 1), p.adj_snd hn⟩
  by_cases hiv : i = v
  · subst i
    exact Or.inr ⟨hv, p.penultimate, List.mem_toFinset.mpr (p.getVert_mem_support _),
      (p.adj_penultimate hn).symm⟩
  · obtain ⟨a, ha, b, hb, hab, hia, hib⟩ := path_internal_two_neighbors G p hp
      (List.mem_toFinset.mp hi) hiu hiv
    exact Or.inl ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb, hab, hia, hib⟩

/-- A connected diagram has no branch, or exactly one degree-three vertex
and degree at most two everywhere else. (`EvenUnimodularArmLengths` has the
arm lengths.) -/
theorem connected_branching_dichotomy (hpos : (cartan G).PosDef) (hc : G.Preconnected) :
    (∀ i, G.degree i ≤ 2) ∨ ∃ c, G.degree c = 3 ∧ ∀ i, i ≠ c → G.degree i ≤ 2 := by
  by_cases hno : ∀ i, G.degree i ≤ 2
  · exact Or.inl hno
  · push Not at hno
    obtain ⟨c, hdeg⟩ := hno
    have hc3 : G.degree c = 3 := by have := degree_le_three G hpos c; omega
    refine Or.inr ⟨c, hc3, ?_⟩
    intro i hic
    by_contra hi
    have hi3 : 3 ≤ G.degree i := by omega
    exact hic (branching_eq_of_reachable G hpos (hc i c) hi3 hc3.ge)

end IntegralLattices.PositiveGraphCartan
