import IntegralLattices.IntegralLatticeRoots
import IntegralLattices.PathRootCount

/-!
A lattice with an integral Gram model `C` has as many roots as there are integer vectors of norm 2
for `C` (`HasModel.root_equiv`); for the Cartan matrix of a path with `n` vertices this number is `n
(n + 1)` (`HasModel.path_root_count`).
-/

namespace IntegralLattices.IntegralGramCoordinates

open LinearMap (BilinForm)
open IntegralLatticeRoots

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    {B : BilinForm ℚ E} {L : Submodule ℤ E}

/-- A Gram model gives a bijection for all norm-two lattice vectors. -/
theorem HasModel.root_equiv {ι : Type*} [Fintype ι] {C : Matrix ι ι ℚ}
    (h : HasModel B L C) :
    Nonempty ({x : ι → ℤ // pairing C x x = 2} ≃ Root B L) := by
  obtain ⟨e, he⟩ := h
  refine ⟨{
    toFun := fun x => ⟨(e x.val : E), (e x.val).property, (he x.val x.val).trans x.property⟩
    invFun := fun r => ⟨e.symm ⟨r.val, r.property.1⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rw [← he, e.apply_symm_apply]
    exact r.property.2
  · intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.val
  · intro r
    apply Subtype.ext
    exact congrArg (fun x : L => x.val) (e.apply_symm_apply _)

theorem HasModel.path_root_count {n : ℕ}
    (h : HasModel B L (PathCartanHarmonic.pathCartan n)) :
    Nat.card (Root B L) = n * (n+1) := by
  obtain ⟨e⟩ := h.root_equiv
  exact (Nat.card_congr e).symm.trans (PathRootCount.root_count n)

end IntegralLattices.IntegralGramCoordinates

