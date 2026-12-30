import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-! The integer solutions of the strict three-arm reciprocal inequality.
Lengths count vertices beyond the central vertex, and are positive/sorted. -/

namespace IntegralLattices.ThreeArmLengths

def Allowed (a b c : ℕ) : Prop :=
  a = 1 ∧ (b = 1 ∨ (b = 2 ∧ (c = 2 ∨ c = 3 ∨ c = 4)))

theorem reciprocal_antitone {a b : ℕ} (h : a ≤ b) :
    1 / ((b : ℚ)+1) ≤ 1 / ((a : ℚ)+1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

theorem allowed_of_reciprocal {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : 1 < 1 / ((a : ℚ)+1) + 1 / ((b : ℚ)+1) + 1 / ((c : ℚ)+1)) :
    Allowed a b c := by
  have ha1 : a = 1 := by
    by_contra han
    have ha2 : 2 ≤ a := by omega
    have h1 := reciprocal_antitone ha2
    have h2 := reciprocal_antitone (show 2 ≤ b by omega)
    have h3 := reciprocal_antitone (show 2 ≤ c by omega)
    norm_num at h h1 h2 h3
    linarith
  subst a
  have hb2 : b ≤ 2 := by
    by_contra hbn
    have hb3 : 3 ≤ b := by omega
    have h2 := reciprocal_antitone hb3
    have h3 := reciprocal_antitone (show 3 ≤ c by omega)
    norm_num at h h2 h3
    linarith
  refine ⟨rfl, ?_⟩
  by_cases hb1 : b = 1
  · exact Or.inl hb1
  · have hb : b = 2 := by omega
    subst b
    have hc4 : c ≤ 4 := by
      by_contra hcn
      have h3 := reciprocal_antitone (show 5 ≤ c by omega)
      norm_num at h h3
      linarith
    exact Or.inr ⟨rfl, by omega⟩

end IntegralLattices.ThreeArmLengths
