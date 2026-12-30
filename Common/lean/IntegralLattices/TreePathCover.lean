import IntegralLattices.PositiveGraphBranching
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Maximal paths cover connected graphs with no branching. At a unique
branch vertex, maximal rooted paths give an exact cover by arms. -/

namespace IntegralLattices.TreePathCover

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem degree_ge_three {i a b c : V} (ha : G.Adj i a) (hb : G.Adj i b)
    (hc : G.Adj i c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ G.degree i := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simpa
  have := Finset.card_le_card hsub
  simpa [hab, hac, hbc] using this

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reachable_mem_of_neighbor_closed (s : Set V)
    (hs : ∀ u ∈ s, ∀ v, G.Adj u v → v ∈ s) {u v : V}
    (hu : u ∈ s) (hr : G.Reachable u v) : v ∈ s := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | cons h p ih => exact ih (hs _ hu _ h)

omit [DecidableEq V] in
theorem maximal_path_spans (hc : G.Preconnected) (hd : ∀ v, G.degree v ≤ 2)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hm : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    ∀ x, x ∈ p.support := by
  have hclosed : ∀ i ∈ p.support, ∀ j, G.Adj i j → j ∈ p.support := by
    intro i hi j hij
    by_contra hj
    by_cases hiu : i = u
    · subst i
      have h := hm j v (.cons hij.symm p) (hp.cons hj)
      simp only [Walk.length_cons] at h
      omega
    by_cases hiv : i = v
    · subst i
      have h := hm u j (p.concat hij) (hp.concat hj hij)
      simp only [Walk.length_concat] at h
      omega
    obtain ⟨a, ha, b, hb, hab, hia, hib⟩ :=
      PositiveGraphCartan.path_internal_two_neighbors G p hp hi hiu hiv
    have h3 := degree_ge_three G hia hib hij hab
      (by intro h; exact hj (h ▸ ha)) (by intro h; exact hj (h ▸ hb))
    have := hd i
    omega
  intro x
  exact reachable_mem_of_neighbor_closed G {i | i ∈ p.support} hclosed
    p.start_mem_support (hc u x)

omit [DecidableEq V] in
theorem exists_spanning_path [Nonempty V] (hc : G.Preconnected)
    (hd : ∀ v, G.degree v ≤ 2) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ x, x ∈ p.support := by
  obtain ⟨u, v, p, hp, hm⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  exact ⟨u, v, p, hp, maximal_path_spans G hc hd p hp hm⟩

/-- A longest simple path with prescribed first neighbor of the center. -/
structure Arm (c n : V) where
  tip : V
  walk : G.Walk c tip
  isPath : walk.IsPath
  first : walk.snd = n
  not_nil : ¬ walk.Nil
  maximal : ∀ (v : V) (q : G.Walk c v), q.IsPath → q.snd = n → q.length ≤ walk.length

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_arm [Finite V] {c n : V} (hn : G.Adj c n) : Nonempty (Arm G c n) := by
  let := Fintype.ofFinite V
  let s := {k | ∃ (v : V) (p : G.Walk c v), p.IsPath ∧ p.snd = n ∧ p.length = k}
  have hs : s.Finite := Set.Finite.subset (Set.finite_le_nat (Fintype.card V))
    (fun k ⟨_, _, hp, _, he⟩ => he ▸ hp.length_lt.le)
  have hne : s.Nonempty := ⟨1, n, hn.toWalk, by simp [hn.ne], by simp, by simp⟩
  obtain ⟨_, ⟨⟨v, p, hp, hf, _⟩, hm⟩⟩ := hs.exists_maximal hne
  refine ⟨⟨v, p, hp, hf, ?_, ?_⟩⟩
  · intro hnil
    have : p.snd = c := by cases p <;> simp_all
    exact hn.ne (this.symm.trans hf)
  · intro w q hq hfirst
    have := hm ⟨w, q, hq, hfirst, rfl⟩
    omega

omit [DecidableEq V] in
theorem arm_neighbor_closed {c n : V} (a : Arm G c n)
    (hd : ∀ v, v ≠ c → G.degree v ≤ 2)
    {i j : V} (hi : i ∈ a.walk.support) (hic : i ≠ c) (hij : G.Adj i j) :
    j ∈ a.walk.support := by
  by_contra hj
  by_cases hit : i = a.tip
  · subst i
    have hsnd : ∀ {u v w : V} (p : G.Walk u v) (h : G.Adj v w),
        ¬ p.Nil → (p.concat h).snd = p.snd := by
      intro u v w p h hn
      cases p with
      | nil => exact (hn (by simp)).elim
      | cons h p => simp
    have hf : (a.walk.concat hij).snd = n :=
      (hsnd a.walk hij a.not_nil).trans a.first
    have h := a.maximal j (a.walk.concat hij) (a.isPath.concat hj hij) hf
    simp only [Walk.length_concat] at h
    omega
  obtain ⟨x, hx, y, hy, hxy, hix, hiy⟩ :=
    PositiveGraphCartan.path_internal_two_neighbors G a.walk a.isPath hi hic hit
  have h3 := degree_ge_three G hix hiy hij hxy
    (by intro h; exact hj (h ▸ hx)) (by intro h; exact hj (h ▸ hy))
  have := hd i hic
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem distinct_arms_intersect_at_center (ha : G.IsAcyclic) {c n m x : V}
    (a : Arm G c n) (b : Arm G c m) (hnm : n ≠ m)
    (hx : x ∈ a.walk.support) (hy : x ∈ b.walk.support) : x = c := by
  classical
  by_contra hxc
  have he := congrArg Subtype.val ((ha.subsingleton_path _ _).elim
    ⟨a.walk.takeUntil x hx, a.isPath.takeUntil hx⟩
    ⟨b.walk.takeUntil x hy, b.isPath.takeUntil hy⟩)
  have he' := congrArg Walk.snd he
  rw [Walk.snd_takeUntil hxc, Walk.snd_takeUntil hxc, a.first, b.first] at he'
  exact hnm he'

omit [DecidableEq V] in
theorem arms_cover (hc : G.Preconnected) (c : V)
    (hd : ∀ v, v ≠ c → G.degree v ≤ 2)
    (arms : ∀ n : G.neighborSet c, Arm G c n) :
    ∀ x, x = c ∨ ∃ n, x ∈ (arms n).walk.support := by
  let s : Set V := {x | x = c ∨ ∃ n, x ∈ (arms n).walk.support}
  have hclosed : ∀ i ∈ s, ∀ j, G.Adj i j → j ∈ s := by
    intro i hi j hij
    by_cases hic : i = c
    · subst i
      let n : G.neighborSet c := ⟨j, hij⟩
      refine Or.inr ⟨n, ?_⟩
      have hm := (arms n).walk.getVert_mem_support 1
      change (arms n).walk.snd ∈ (arms n).walk.support at hm
      simpa only [(arms n).first] using hm
    · rcases hi with he | ⟨n, hn⟩
      · exact (hic he).elim
      · exact Or.inr ⟨n, arm_neighbor_closed G (arms n) hd hn hic hij⟩
  intro x
  exact reachable_mem_of_neighbor_closed G s hclosed (Or.inl rfl) (hc c x)

/-- Three nonempty paths, meeting only at the center, cover every vertex.
This is data for an explicit diagram isomorphism, not a coverage premise. -/
structure ThreeArmCover where
  center : V
  neighbor : Fin 3 ↪ V
  arms : ∀ r, Arm G center (neighbor r)
  covers : ∀ x, x = center ∨ ∃ r, x ∈ (arms r).walk.support
  separated : ∀ r s, r ≠ s → ∀ x,
    x ∈ (arms r).walk.support → x ∈ (arms s).walk.support → x = center

omit [DecidableEq V] in
theorem exists_three_arm_cover (hc : G.Preconnected) (ha : G.IsAcyclic)
    (c : V) (hdc : G.degree c = 3) (hd : ∀ v, v ≠ c → G.degree v ≤ 2) :
    Nonempty (ThreeArmCover G) := by
  classical
  let e : Fin 3 ≃ G.neighborSet c :=
    (Fintype.equivFinOfCardEq ((G.card_neighborSet_eq_degree c).trans hdc)).symm
  let arms : ∀ n : G.neighborSet c, Arm G c n :=
    fun n => (exists_arm G n.property).some
  let f : Fin 3 ↪ V := ⟨fun r => (e r).val, fun _ _ he => e.injective (Subtype.ext he)⟩
  refine ⟨⟨c, f, fun r => arms (e r), ?_, ?_⟩⟩
  · intro x
    rcases arms_cover G hc c hd arms x with hx | ⟨n, hn⟩
    · exact Or.inl hx
    · obtain ⟨r, rfl⟩ := e.surjective n
      exact Or.inr ⟨r, hn⟩
  · intro r s hrs x hx hy
    exact distinct_arms_intersect_at_center G ha (arms (e r)) (arms (e s))
      (fun he => hrs (f.injective he)) hx hy

omit [Fintype V] in
theorem positive_connected_path_or_three_arm [Finite V] [Nonempty V]
    (hp : (PositiveGraphCartan.cartan G).PosDef) (hc : G.Preconnected) :
    (∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ x, x ∈ p.support) ∨
      Nonempty (ThreeArmCover G) := by
  let := Fintype.ofFinite V
  rcases PositiveGraphCartan.connected_branching_dichotomy G hp hc with hd | ⟨c, hdc, hd⟩
  · exact Or.inl (exists_spanning_path G hc hd)
  · exact Or.inr (exists_three_arm_cover G hc (PositiveGraphCartan.isAcyclic G hp) c hdc hd)

end IntegralLattices.TreePathCover
