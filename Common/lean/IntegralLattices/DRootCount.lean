import IntegralLattices.IntegerSphereTwo
import IntegralLattices.IntegralLatticeRoots
import IntegralLattices.RootLatticeD

/-!
# The number of roots of `D_n`

The roots of the lattice `D_n` are the integer vectors of norm 2 (`rootEquiv`); there are `2n(n−1)`
of them (`root_count`).
-/

namespace IntegralLattices.DRootCount

open scoped BigOperators
open RootLatticeD

abbrev Root (n : ℕ) := IntegralLatticeRoots.Root (dotForm n) (dLattice n)

def ofInteger (n : ℕ) (y : IntegerSphereTwo.Sphere (Fin n)) : Root n := by
  refine ⟨fun i => (y.val i : ℚ), ?_, ?_⟩
  · obtain ⟨m, hm⟩ := IntegerSphereTwo.sum_even y.val y.property
    refine ⟨fun i => ⟨y.val i, rfl⟩, m, ?_⟩
    have hsum : ∑ i, y.val i = 2*m := by omega
    change (∑ i, (y.val i : ℚ)) = 2 * (m : ℚ)
    exact_mod_cast hsum
  · change (∑ i, (y.val i : ℚ) * (y.val i : ℚ)) = 2
    have he := y.property
    simp only [pow_two] at he
    exact_mod_cast he

theorem ofInteger_bijective (n : ℕ) : Function.Bijective (ofInteger n) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    have he := congrArg (fun r : Root n => r.val i) h
    exact Int.cast_injective (α := ℚ) he
  · intro r
    choose z hz using r.property.1.1
    have hn : ∑ i, z i ^ 2 = 2 := by
      have he := r.property.2
      change (∑ i, r.val i * r.val i) = 2 at he
      simp_rw [hz, ← pow_two] at he
      exact_mod_cast he
    refine ⟨⟨z, hn⟩, ?_⟩
    apply Subtype.ext
    funext i
    exact (hz i).symm

noncomputable def rootEquiv (n : ℕ) : IntegerSphereTwo.Sphere (Fin n) ≃ Root n :=
  Equiv.ofBijective (ofInteger n) (ofInteger_bijective n)

theorem root_count (n : ℕ) : Nat.card (Root n) = 2 * n * (n-1) := by
  rw [← Nat.card_congr (rootEquiv n), IntegerSphereTwo.sphere_fin_card]

end IntegralLattices.DRootCount
