import SRG88O5O11.ConfSearchCore
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Basic

/-!
# The configuration search: a configuration satisfies its instance (generic part)

For a list `L` of orbits with candidate lists and a choice `sel t ∈ cs` for every entry, pairwise
compatible, the assignment `assign sel L` ("the first occurrence of the chosen vector") satisfies
every constraint of `instL C Q L`: one candidate per orbit, and every support clause.
-/

namespace SRG88O5O11.ConfSearch

open SRG88K

theorem lhsPB_eq (terms : List (Int × Nat)) (x : List Bool) :
    lhsPB terms x = (terms.map fun p => if x.getD p.2 false then p.1 else 0).sum := by
  induction terms with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, v⟩ := p
    change Int.add (bif x.getD v false then c else 0) (lhsPB l x) = _
    rw [List.map_cons, List.sum_cons, ih, Bool.cond_eq_ite]
    rfl

/-- The block of one orbit: `i ↦ (i = index of the chosen vector)`. -/
def blockOf (sel : Fin 17 → List Int) (p : Fin 17 × List (List Int)) : List Bool :=
  (List.range p.2.length).map fun i => decide (i = p.2.idxOf (sel p.1))

/-- The assignment. -/
def assign (sel : Fin 17 → List Int) (L : List (Fin 17 × List (List Int))) : List Bool :=
  L.flatMap (blockOf sel)

theorem mem_withOffs : ∀ (L : List (Fin 17 × List (List Int))) (o : Nat) (e : Fin 17 × Nat × List (List Int)),
    e ∈ withOffs L o → (e.1, e.2.2) ∈ L
  | [], _, _, h => by simp [withOffs] at h
  | (t, cs) :: L, o, e, h => by
    rw [withOffs, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (mem_withOffs L _ e h)

theorem assign_getD (sel : Fin 17 → List Int) : ∀ (L : List (Fin 17 × List (List Int))) (o : Nat)
    (e : Fin 17 × Nat × List (List Int)), e ∈ withOffs L o →
    o ≤ e.2.1 ∧ ∀ i < e.2.2.length,
      (assign sel L).getD (e.2.1 - o + i) false = decide (i = e.2.2.idxOf (sel e.1))
  | [], _, _, h => by simp [withOffs] at h
  | (t, cs) :: L, o, e, h => by
    rw [withOffs, List.mem_cons] at h
    have hb : (blockOf sel (t, cs)).length = cs.length := by simp [blockOf]
    rcases h with rfl | h
    · refine ⟨le_rfl, fun i hi => ?_⟩
      rw [Nat.sub_self, Nat.zero_add, assign, List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hb]; exact hi)]
      simp [blockOf, hi]
    · obtain ⟨hle, hget⟩ := assign_getD sel L _ e h
      refine ⟨by omega, fun i hi => ?_⟩
      rw [assign, List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hb]; omega), hb]
      have := hget i hi
      rw [assign, List.getD_eq_getElem?_getD] at this
      rw [show e.2.1 - o + i - cs.length = e.2.1 - (o + cs.length) + i by omega]
      exact this

theorem sum_range_indicator (n k : Nat) :
    ((List.range n).map fun i => if decide (i = k) = true then (1 : Int) else 0).sum = if k < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, decide_eq_true_eq]
    by_cases h1 : k < n
    · have h2 : n ≠ k := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (by omega)]; rfl
    · by_cases h2 : n = k
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; rfl

/-- **Every constraint holds.** -/
theorem instL_holds (C : Cls) (Q : Fin 17 → Fin 17 → Nat) (L : List (Fin 17 × List (List Int)))
    (sel : Fin 17 → List Int) (hsel : ∀ p ∈ L, sel p.1 ∈ p.2)
    (hcomp : ∀ p ∈ L, ∀ p' ∈ L, p.1 ≠ p'.1 →
      patWith (xAof C (sel p.1)) (sel p'.1) ∈ allowed (Q p.1 p'.1)) :
    ∀ c ∈ instL C Q L, c.holds (assign sel L) = true := by
  intro c hc
  unfold instL at hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · -- one candidate per orbit
    rw [List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    obtain ⟨-, hget⟩ := assign_getD sel L 0 e he
    have hmem : sel e.1 ∈ e.2.2 := hsel _ (mem_withOffs L 0 e he)
    have hidx : e.2.2.idxOf (sel e.1) < e.2.2.length := List.idxOf_lt_length_of_mem hmem
    simp only [PBC.holds, exactlyOne, Bool.cond_true]
    refine decide_eq_true ?_
    rw [lhsPB_eq, List.map_map]
    have : ∀ i ∈ List.range e.2.2.length,
        ((fun p : Int × Nat => if (assign sel L).getD p.2 false then p.1 else 0) ∘
          fun i => ((1 : Int), e.2.1 + i)) i =
          if decide (i = e.2.2.idxOf (sel e.1)) = true then (1 : Int) else 0 := by
      intro i hi
      have := hget i (List.mem_range.mp hi)
      simp only [Nat.sub_zero] at this
      simp only [Function.comp_apply, this]
    rw [List.map_congr_left this, sum_range_indicator, ite_eq_left hidx]
  · -- support clauses
    rw [List.mem_flatMap] at hc
    obtain ⟨a, ha, hc⟩ := hc
    rw [List.mem_flatMap] at hc
    obtain ⟨b, hb, hc⟩ := hc
    rw [List.mem_filter] at hb
    obtain ⟨hb, hab⟩ := hb
    have hab' : a.1 ≠ b.1 := fun h => by simp [h] at hab
    obtain ⟨-, hgeta⟩ := assign_getD sel L 0 a ha
    obtain ⟨-, hgetb⟩ := assign_getD sel L 0 b hb
    have hma : sel a.1 ∈ a.2.2 := hsel _ (mem_withOffs L 0 a ha)
    have hmb : sel b.1 ∈ b.2.2 := hsel _ (mem_withOffs L 0 b hb)
    have hcab := hcomp _ (mem_withOffs L 0 a ha) _ (mem_withOffs L 0 b hb) hab'
    unfold support at hc
    rw [List.mem_map] at hc
    obtain ⟨⟨xi, i⟩, hxi, rfl⟩ := hc
    have hi : i < a.2.2.length := by
      have := List.mem_zipIdx hxi
      omega
    simp only [PBC.holds, Bool.cond_false, decide_eq_true_eq]
    rw [lhsPB_eq, List.map_cons, List.sum_cons, List.map_map]
    have hgi := hgeta i hi
    simp only [Nat.sub_zero] at hgi
    simp only [hgi]
    have hnn : ∀ z ∈ ((List.filter (fun yj : List Int × Nat =>
        decide (patWith (xAof C xi) yj.1 ∈ allowed (Q a.1 b.1))) b.2.2.zipIdx).map
        ((fun p : Int × Nat => if (assign sel L).getD p.2 false then p.1 else 0) ∘
          fun yj : List Int × Nat => ((1 : Int), b.2.1 + yj.2))), 0 ≤ z := by
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨_, _, rfl⟩ := hz
      simp only [Function.comp_apply]
      split_ifs <;> omega
    have hpos0 := List.sum_nonneg hnn
    by_cases hsel_i : i = a.2.2.idxOf (sel a.1)
    · have hidxb : b.2.2.idxOf (sel b.1) < b.2.2.length := List.idxOf_lt_length_of_mem hmb
      have hidxa : a.2.2.idxOf (sel a.1) < a.2.2.length := List.idxOf_lt_length_of_mem hma
      have hxi_eq : xi = sel a.1 := by
        obtain ⟨-, -, h3⟩ := List.mem_zipIdx hxi
        rw [h3]
        simp only [Nat.sub_zero]
        have : a.2.2[i] = a.2.2[a.2.2.idxOf (sel a.1)] := by congr 1
        rw [this, List.getElem_idxOf]
      have hin : (sel b.1, b.2.2.idxOf (sel b.1)) ∈ List.filter (fun yj : List Int × Nat =>
          decide (patWith (xAof C xi) yj.1 ∈ allowed (Q a.1 b.1))) b.2.2.zipIdx := by
        rw [List.mem_filter]
        refine ⟨List.mem_zipIdx_iff_getElem?.mpr ?_, ?_⟩
        · rw [List.getElem?_eq_getElem hidxb, List.getElem_idxOf]
        · rw [hxi_eq]
          simpa using hcab
      have hone : (1 : Int) ∈ ((List.filter (fun yj : List Int × Nat =>
          decide (patWith (xAof C xi) yj.1 ∈ allowed (Q a.1 b.1))) b.2.2.zipIdx).map
          ((fun p : Int × Nat => if (assign sel L).getD p.2 false then p.1 else 0) ∘
            fun yj : List Int × Nat => ((1 : Int), b.2.1 + yj.2))) := by
        rw [List.mem_map]
        refine ⟨_, hin, ?_⟩
        have hgb := hgetb _ hidxb
        simp only [Nat.sub_zero] at hgb
        simp only [Function.comp_apply, hgb, decide_true, ite_true]
      have h1 := List.single_le_sum hnn _ hone
      rw [ite_eq_left (by simp [hsel_i])]
      omega
    · rw [ite_eq_right (by simp [hsel_i])]
      omega

end SRG88O5O11.ConfSearch
