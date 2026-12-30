import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The automorphism group of a finite graph

The automorphisms as permutations of the vertices, and Cauchy's theorem: a prime which divides the order of the
automorphism group is the order of an automorphism.
-/

namespace GraphCert

open SimpleGraph Equiv

variable {V : Type*} (G : SimpleGraph V)

/-- Forget adjacency while retaining the group structure of graph
automorphisms. -/
def autToPerm : (G ≃g G) →* Equiv.Perm V :=
  MonoidHom.mk' (fun sigma => sigma.toEquiv) fun _ _ => rfl

/-- The forgetful map from graph automorphisms to vertex permutations loses no
information. -/
theorem autToPerm_injective : Function.Injective (autToPerm G) := fun _ _ h =>
  RelIso.ext fun v => Equiv.ext_iff.mp h v

/-- A finite graph has finitely many automorphisms.  So `Nat.card (G ≃g G)`, which would be `0` for an infinite type, is
the order of the automorphism group. -/
instance [Finite V] : Finite (G ≃g G) :=
  Finite.of_injective (autToPerm G) (autToPerm_injective G)

/-- Cauchy's theorem for the automorphism group of any finite graph. -/
theorem exists_graphAut_orderOf_eq_prime [Finite V] (p : Nat)
    [Fact p.Prime] (h : p ∣ Nat.card (G ≃g G)) :
    ∃ sigma : G ≃g G, orderOf sigma = p := by
  let := Fintype.ofFinite (G ≃g G)
  rw [Nat.card_eq_fintype_card] at h
  exact exists_prime_orderOf_dvd_card p h

end GraphCert
