import GraphCert.PB.Semantics
import KovalSRG69.Octads.Formulas
import KovalSRG69.Octads.CodeMasks

/-!
# Pseudo-Boolean formulas over the octads: the assignment of a design

The definitions are in `Formulas.lean` (without Mathlib).  The variable of the octad with message `msg` (its first twelve coordinates, `octMsg`) is `x_{msg+1}`; the other
variables of `x_1, …, x_4096` do not occur.  A constraint `Σ_O q(O) x_O ⋈ b` is given by the function `q` of the
octad's mask (`termsOf q`).  For a 2-(24, 8, 7) design of octads `S`, the assignment `assign S` (true exactly at the
variables of the members) gives `Σ_O q(O) x_O = Σ_k q(S k)` (`literalSum_assign`), so every constraint reduces to a
statement about the design.
-/

namespace KovalSRG69.Octads

open Finset GraphCert.PB
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-! ### The octad variables -/

theorem mem_octMsgs {msg : ℕ} : msg ∈ octMsgs ↔ msg < 4096 ∧ IsOctad (ofMask (xorSpan msg)) := by
  simp only [octMsgs, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨h, h8⟩
    exact ⟨h, isOctad_xorSpan h8⟩
  · rintro ⟨h, hO⟩
    exact ⟨h, by rw [← card_ofMask, hO.2]⟩

theorem octMsgs_nodup : octMsgs.Nodup := (List.nodup_range).filter _

theorem literalSum_map (a : ℕ → Bool) (L : List ℕ) (q : ℕ → ℤ) :
    literalSum a (L.map fun msg => (⟨((msg + 1 : ℕ) : ℤ), q (xorSpan msg)⟩ : SignedTerm)) =
      (L.map fun msg => if a (msg + 1) then q (xorSpan msg) else 0).sum := by
  induction L with
  | nil => rfl
  | cons msg L ih =>
    simp only [List.map_cons, literalSum, List.sum_cons, ih, litSat]
    have h1 : ¬ (((msg + 1 : ℕ) : ℤ) < 0) := by omega
    have h2 : (((msg + 1 : ℕ) : ℤ)).natAbs = msg + 1 := by omega
    simp only [h1, h2, ite_false]

theorem sum_map_filter_of_zero (L : List ℕ) (p : ℕ → Bool) (f : ℕ → ℤ) (h : ∀ x, p x = false → f x = 0) :
    ((L.filter p).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : p x = true
    · simp [hx, ih]
    · simp [hx, ih, h x (by simpa using hx)]

theorem literalSum_termsOf (a : ℕ → Bool) (q : ℕ → ℤ) :
    literalSum a (termsOf q) = ∑ msg ∈ octMsgs.toFinset, if a (msg + 1) then q (xorSpan msg) else 0 := by
  rw [termsOf, literalSum_map, List.sum_toFinset _ octMsgs_nodup]
  refine sum_map_filter_of_zero _ _ _ fun msg h => ?_
  have h0 : q (xorSpan msg) = 0 := by simpa using h
  simp [h0]

/-! ### The assignment of a design -/

variable {V : Type*} [Fintype V] {S : V → Finset (Fin 24)}

open Classical in
/-- The members of the design are the true variables. -/
noncomputable def assign (S : V → Finset (Fin 24)) (n : ℕ) : Bool := decide (∃ k, octMsg (S k) + 1 = n)

theorem members_distinct (hS : IsOctadDesign S) : Function.Injective S := fun k l h => by
  by_contra hkl
  rcases inter_card_of_ne hS hkl with h' | h' <;> rw [h, Finset.inter_self, (hS.octad l).2] at h' <;> omega

/-- **The left side of a constraint at the assignment of a design.** -/
theorem literalSum_assign (hS : IsOctadDesign S) (q : ℕ → ℤ) :
    literalSum (assign S) (termsOf q) = ∑ k, q (toMask (S k)) := by
  classical
  rw [literalSum_termsOf]
  have hset : (octMsgs.toFinset.filter fun msg => assign S (msg + 1) = true) = univ.image fun k => octMsg (S k) := by
    ext msg
    simp only [Finset.mem_filter, List.mem_toFinset, mem_octMsgs, Finset.mem_image, Finset.mem_univ, true_and,
      assign, decide_eq_true_eq, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨-, k, hk⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨octMsg_lt _, by rw [ofMask_xorSpan_octMsg (hS.octad k).1]; exact hS.octad k⟩, k, rfl⟩
  rw [← Finset.sum_filter, hset, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [octMsg, xorSpan_toMask_mod (hS.octad k).1]
  · intro k _ l _ h
    exact members_distinct hS (octMsg_injective (hS.octad k).1 (hS.octad l).1 h)

end KovalSRG69.Octads
