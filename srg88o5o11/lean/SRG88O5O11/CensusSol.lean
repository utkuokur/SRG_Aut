import SRG88K.SolK
import SRG88O5O11.CensusInst
import SRG88O5O11.PBCert

/-!
# From an unsatisfiable instance to the list of solutions

The certificate of an instance `cs` is `GraphCert.PB.PBUnsat (toPB cs)`: the formula of the instance, in
the shared form of the repository, is unsatisfiable.  For `cs = SRG88K.fullInst inst sols` (the instance of
a piece and one clause per listed solution) this is the statement that CakePB verifies for the file printed
by `SRG88K.opb`.  A list `x : List Bool` gives the value `x.getD j false` to the variable `x_{j+1}` of the
file (`SRG88O5O11/PBCert.lean`).

`config_sol`: if the full instance of a piece is unsatisfiable and the assignment of a
configuration (positions `idx t` of its 17 orbit vectors in the piece) satisfies the instance,
then the positions are those of a listed solution, in some order.
-/

namespace SRG88O5O11.Census

open SRG88K

/-- The left side of an excluding clause. -/
theorem lhs_exclude (x : List Bool) : ∀ s : List ℕ,
    -(s.length : ℤ) ≤ lhsPB (s.map fun j => ((-1 : ℤ), j)) x ∧
      ((∃ j ∈ s, x.getD j false = false) →
        1 - (s.length : ℤ) ≤ lhsPB (s.map fun j => ((-1 : ℤ), j)) x)
  | [] => ⟨le_refl _, fun ⟨j, hj, _⟩ => by simp at hj⟩
  | j :: l => by
    obtain ⟨h1, h2⟩ := lhs_exclude x l
    have e1 : lhsPB ((j :: l).map fun j => ((-1 : ℤ), j)) x =
        (if x.getD j false then (-1 : ℤ) else 0) + lhsPB (l.map fun j => ((-1 : ℤ), j)) x := by
      change (bif x.getD j false then (-1 : ℤ) else 0) + lhsPB _ x = _
      rw [Bool.cond_eq_ite]
    rw [e1, List.length_cons]
    push_cast
    refine ⟨by split_ifs <;> omega, ?_⟩
    rintro ⟨j', hj', hfalse⟩
    rcases List.mem_cons.mp hj' with rfl | hj'
    · rw [hfalse]
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have := h2 ⟨j', hj', hfalse⟩
      split_ifs <;> omega

/-- An excluding clause fails only if all its positions are selected. -/
theorem sel_of_exclude (x : List Bool) (s : List ℕ) (h : (exclude s).holds x = false) :
    ∀ j ∈ s, x.getD j false = true := by
  intro j hj
  by_contra hne
  have hfalse : x.getD j false = false := by simpa using hne
  have h2 := (lhs_exclude x s).2 ⟨j, hj, hfalse⟩
  have h3 : (exclude s).holds x = true := by
    change decide (1 - Int.ofNat s.length ≤ lhsPB (s.map fun j => ((-1 : ℤ), j)) x) = true
    rw [decide_eq_true_eq]
    exact h2
  rw [h3] at h
  exact Bool.noConfusion h

/-- **If the full instance is unsatisfiable, every solution of the instance selects all positions
of a listed solution.** -/
theorem sel_of_unsat (inst : List PBC) (sols : List (List ℕ))
    (hun : GraphCert.PB.PBUnsat (toPB (fullInst inst sols)))
    (x : List Bool) (hx : ∀ c ∈ inst, c.holds x = true) :
    ∃ s ∈ sols, ∀ j ∈ s, x.getD j false = true := by
  obtain ⟨c, hc, hfalse⟩ := exists_not_holds_of_pbUnsat hun x
  rcases List.mem_append.mp hc with hc | hc
  · rw [hx c hc] at hfalse
    exact Bool.noConfusion hfalse
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    exact ⟨s, hs, sel_of_exclude x s hfalse⟩

theorem incL_pairwise : ∀ s : List ℕ, incL s = true → s.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    rw [incL, Bool.and_eq_true] at h
    have ih := incL_pairwise (b :: l) h.2
    have hab : a < b := by simpa [Nat.blt] using h.1
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hab
    · exact lt_trans hab (List.rel_of_pairwise_cons ih hc)

/-- The positions of a configuration that cover a listed solution are that solution, in some
order. -/
theorem exists_equiv (idx : Fin 17 → ℕ) (s : List ℕ) (hs : solOK s = true)
    (hsel : ∀ j ∈ s, ∃ t, idx t = j) : ∃ τ : Fin 17 ≃ Fin 17, ∀ i : Fin 17, idx (τ i) = s.getD i 0 := by
  rw [solOK, Bool.and_eq_true] at hs
  have hlen : s.length = 17 := Nat.eq_of_beq_eq_true hs.1
  have hnd : s.Nodup := (incL_pairwise s hs.2).imp fun h => ne_of_lt h
  have hget : ∀ i : Fin 17, s.getD i 0 = s[(i : ℕ)]'(by rw [hlen]; exact i.2) := fun i =>
    List.getD_eq_getElem s 0 (by rw [hlen]; exact i.2)
  have hmem : ∀ i : Fin 17, ∃ t, idx t = s.getD i 0 := fun i =>
    hsel _ (by rw [hget i]; exact List.getElem_mem _)
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : s.getD i 0 = s.getD j 0 := by rw [← hf i, ← hf j, hij]
    rw [hget i, hget j] at h1
    exact Fin.ext ((hnd.getElem_inj_iff).mp h1)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

/-- **The orbit vectors of a configuration are those of a listed solution.**  `pc` is the piece,
`inst` its instance, `idx t` the position of the orbit vector `t` in the piece. -/
theorem config_sol (n : ℕ) (inst : List PBC) (sols : List (List ℕ))
    (hsols : sols.all solOK = true) (hun : GraphCert.PB.PBUnsat (toPB (fullInst inst sols)))
    (idx : Fin 17 → ℕ)
    (hsat : ∀ cn ∈ inst, cn.holds (assign n idx) = true) :
    ∃ s ∈ sols, ∃ τ : Fin 17 ≃ Fin 17, ∀ i : Fin 17, idx (τ i) = s.getD i 0 := by
  obtain ⟨s, hs, hsel⟩ := sel_of_unsat inst sols hun _ hsat
  refine ⟨s, hs, exists_equiv idx s (List.all_eq_true.mp hsols s hs) fun j hj => ?_⟩
  have h1 := hsel j hj
  by_cases hjn : j < n
  · rw [assign_getD n idx j hjn] at h1
    exact of_decide_eq_true h1
  · rw [List.getD_eq_default _ _ (by simp [assign]; omega)] at h1
    exact Bool.noConfusion h1

end SRG88O5O11.Census
