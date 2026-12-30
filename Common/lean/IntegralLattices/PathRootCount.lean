import IntegralLattices.PathRootCoordinates
import Mathlib.Data.Finset.Prod

/-!
# The number of roots of `A_n`

The integer vectors of norm 2 for the Cartan matrix of a path with `n` vertices are the intervals
`interval n a b` with `a ≠ b` in `Fin (n+1)` (`normTwo_iff_interval`); they correspond to the
ordered pairs `(a, b)` (`rootEquiv`), so there are `n(n+1)` of them (`root_count`).
-/

namespace IntegralLattices.PathRootCount

open scoped BigOperators
open PathRootCoordinates

abbrev Root (n : ℕ) := {x : Fin n → ℤ //
  IntegralGramCoordinates.pairing (PathCartanHarmonic.pathCartan n) x x = 2}

abbrev OrderedPair (n : ℕ) := {p : Fin (n+1) × Fin (n+1) // p.1 ≠ p.2}

theorem interval_norm (n : ℕ) (a b : Fin (n+1)) (hab : a ≠ b) :
    IntegralGramCoordinates.pairing (PathCartanHarmonic.pathCartan n)
      (interval n a b) (interval n a b) = 2 := by
  rw [← lift_norm, lift_interval, IntegerNormTwo.pairVector_norm a b hab]
  norm_num

theorem normTwo_iff_interval (n : ℕ) (x : Fin n → ℤ) :
    IntegralGramCoordinates.pairing (PathCartanHarmonic.pathCartan n) x x = 2 ↔
      ∃ a b : Fin (n+1), a ≠ b ∧ x = interval n a b := by
  constructor
  · intro h
    have hn : ∑ k, lift n x k ^ 2 = 2 := by
      have he := (lift_norm n x).trans h
      exact_mod_cast he
    obtain ⟨a, b, hab, he⟩ := (IntegerNormTwo.zeroSum_normTwo_iff (lift n x)).mp
      ⟨lift_sum n x, hn⟩
    exact ⟨a, b, hab, lift_injective n (he.trans (lift_interval n a b).symm)⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact interval_norm n a b hab

def ofPair (n : ℕ) (p : OrderedPair n) : Root n :=
  ⟨interval n p.val.1 p.val.2, interval_norm n _ _ p.property⟩

theorem ofPair_bijective (n : ℕ) : Function.Bijective (ofPair n) := by
  constructor
  · intro p q h
    have he := congrArg (fun r : Root n => lift n r.val) h
    simp only [ofPair, lift_interval] at he
    exact IntegerNormTwo.pairVector_injective he
  · intro x
    obtain ⟨a, b, hab, he⟩ := (normTwo_iff_interval n x.val).mp x.property
    exact ⟨⟨(a, b), hab⟩, Subtype.ext he.symm⟩

noncomputable def rootEquiv (n : ℕ) : OrderedPair n ≃ Root n :=
  Equiv.ofBijective (ofPair n) (ofPair_bijective n)

theorem orderedPair_card (n : ℕ) : Nat.card (OrderedPair n) = n * (n+1) := by
  let e : OrderedPair n ≃ ↥((Finset.univ : Finset (Fin (n+1))).offDiag) :=
    Equiv.subtypeEquivRight (fun p => by simp)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.offDiag_card]
  simp only [Finset.card_univ, Fintype.card_fin]
  have he : (n+1)*(n+1) = n*(n+1)+(n+1) := by ring
  rw [he, Nat.add_sub_cancel]

/-- The path on n vertices has exactly n(n+1) norm-two integer vectors. -/
theorem root_count (n : ℕ) : Nat.card (Root n) = n * (n+1) := by
  rw [← Nat.card_congr (rootEquiv n), orderedPair_card]

end IntegralLattices.PathRootCount
