import SRG88K.InstK
import GraphCert.PB.Semantics
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs

/-!
# The pseudo-Boolean instances of this project as formulas of the repository

The search programs of this project work with constraints `SRG88K.PBC` (variables numbered from 0, no negated
variables) and with assignments which are lists of truth values, because the kernel evaluates them.  The
certificates are stated in the shared form of the repository: an instance `cs : List PBC` is the formula
`SRG88K.toPB cs`, its text for CakePB is `SRG88K.opb n cs` (the shared printer), and the hypothesis is
`GraphCert.PB.PBUnsat (toPB cs)`.

`exists_not_holds_of_pbUnsat` is the bridge back: if the formula is unsatisfiable, then every list of truth
values violates a constraint of the instance.  The list `x` is the assignment `assignOf x`, which gives the
variable `x_{j+1}` of the text the value at position `j` of the list.

Also here: a constraint whose bounds exclude its right side holds for no assignment (`not_holds_of_boundsBad`).
-/

namespace SRG88O5O11

open SRG88K GraphCert.PB

/-- The assignment of the variables `x_1, x_2, …` which a list of truth values stands for: `x_{j+1}` has the
value at position `j` (false beyond the end of the list). -/
def assignOf (x : List Bool) (v : ℕ) : Bool := x.getD (v - 1) false

/-- The left side of a constraint in the shared form has the value of the left side in the list form. -/
theorem literalSum_toPB (x : List Bool) : ∀ ts : List (ℤ × ℕ),
    literalSum (assignOf x)
      ((ts.filter fun t => t.1 != 0).map fun t => (⟨Int.ofNat (t.2 + 1), t.1⟩ : SignedTerm)) = lhsPB ts x
  | [] => rfl
  | (c, v) :: l => by
    have ih := literalSum_toPB x l
    have e1 : lhsPB ((c, v) :: l) x = (if x.getD v false then c else 0) + lhsPB l x := by
      change (bif x.getD v false then c else 0) + lhsPB l x = _
      rw [Bool.cond_eq_ite]
    have e2 : litSat (assignOf x) (Int.ofNat (v + 1)) = x.getD v false := by
      have h : ¬ ((Int.ofNat (v + 1) : ℤ) < 0) := by
        have : (0 : ℤ) ≤ Int.ofNat (v + 1) := Int.natCast_nonneg _
        omega
      simp only [litSat, h, ite_false]
      show x.getD (v + 1 - 1) false = x.getD v false
      rw [Nat.add_sub_cancel]
    rw [e1]
    by_cases hc : c = 0
    · subst hc
      have hf : ((((0 : ℤ), v) :: l).filter fun t => t.1 != 0) = l.filter fun t => t.1 != 0 := by
        simp
      rw [hf, ih]
      split_ifs <;> simp
    · have hf : (((c, v) :: l).filter fun t => t.1 != 0) = (c, v) :: l.filter fun t => t.1 != 0 := by
        simp [hc]
      rw [hf, List.map_cons, literalSum, ih, e2]

/-- A list of truth values satisfies a constraint if and only if its assignment satisfies the shared form. -/
theorem pbSat_toPB_iff (c : PBC) (x : List Bool) : pbSat (assignOf x) c.toPB ↔ c.holds x = true := by
  cases heq : c.eq
  · simp only [pbSat, PBC.toPB, heq, Bool.false_eq_true, ite_false, literalSum_toPB, PBC.holds, Bool.cond_false,
      decide_eq_true_eq]
  · simp only [pbSat, PBC.toPB, heq, ite_true, literalSum_toPB, PBC.holds, Bool.cond_true, decide_eq_true_eq]

/-- **From the certificate to the lists.**  If the formula of an instance is unsatisfiable, then every list of
truth values violates one of the constraints of the instance. -/
theorem exists_not_holds_of_pbUnsat {cs : List PBC} (h : PBUnsat (toPB cs)) (x : List Bool) :
    ∃ c ∈ cs, c.holds x = false := by
  by_contra hne
  refine h (assignOf x) fun c' hc' => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  refine (pbSat_toPB_iff c x).mpr ?_
  by_contra hf
  exact hne ⟨c, hc, by simpa using hf⟩

/-! ### Constraints that fail by their bounds -/

theorem lhsPB_bounds (x : List Bool) :
    ∀ terms : List (ℤ × ℕ), sumNeg terms ≤ lhsPB terms x ∧ lhsPB terms x ≤ sumPos terms
  | [] => ⟨le_refl _, le_refl _⟩
  | (c, v) :: l => by
    obtain ⟨h1, h2⟩ := lhsPB_bounds x l
    have e1 : lhsPB ((c, v) :: l) x = (if x.getD v false then c else 0) + lhsPB l x := by
      change (bif x.getD v false then c else 0) + lhsPB l x = _
      rw [Bool.cond_eq_ite]
    have e2 : sumPos ((c, v) :: l) = (if 0 < c then c else 0) + sumPos l := by
      change (bif decide (0 < c) then c else 0) + sumPos l = _
      rw [Bool.cond_eq_ite]
      simp
    have e3 : sumNeg ((c, v) :: l) = (if c < 0 then c else 0) + sumNeg l := by
      change (bif decide (c < 0) then c else 0) + sumNeg l = _
      rw [Bool.cond_eq_ite]
      simp
    rw [e1, e2, e3]
    constructor
    · split_ifs <;> omega
    · split_ifs <;> omega

/-- A constraint that fails by its bounds holds for no assignment. -/
theorem not_holds_of_boundsBad (c : PBC) (hc : boundsBad c = true) (x : List Bool) :
    c.holds x = false := by
  obtain ⟨h1, h2⟩ := lhsPB_bounds x c.terms
  simp only [boundsBad, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  cases heq : c.eq
  · rw [heq] at hc
    simp only [PBC.holds, heq, Bool.cond_false, decide_eq_false_iff_not, not_le]
    rcases hc with hc | ⟨hc, -⟩
    · omega
    · exact Bool.noConfusion hc
  · simp only [PBC.holds, heq, Bool.cond_true, decide_eq_false_iff_not]
    rcases hc with hc | ⟨-, hc⟩
    · omega
    · omega

end SRG88O5O11
