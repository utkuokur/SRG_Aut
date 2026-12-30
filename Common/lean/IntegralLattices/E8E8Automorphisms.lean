import IntegralLattices.AmbientShortVectors
import IntegralLattices.E8Automorphisms

/-!
# Automorphisms of `E8 ⊕ E8`

`AutProd`: the rational linear automorphisms of `E 8 × E 8` that preserve the block form `e8e8Form` and map
`e8e8 = E8 × E8` onto itself, a `LatticeAut` (identity, composition, inverse).  A pair of automorphisms of `E8`
acts factorwise (`AutProd.ofPair`), and the two factors can be exchanged (`AutProd.swap`).
-/

namespace IntegralLattices.E8Automorphisms

open RootLatticeD E8Lattice AmbientShortVectors

/-- An automorphism of `E8 ⊕ E8`: a rational linear automorphism of `E 8 × E 8` preserving the block form and
mapping the lattice onto itself (`LatticeAut`: identity, composition, inverse). -/
abbrev AutProd : Type := LatticeAut e8e8Form e8e8

namespace AutProd

/-- The pair `(x, y) ↦ (φ x, ψ y)` of two automorphisms of `E8`. -/
def ofPair (φ ψ : Aut8) : AutProd :=
  ⟨φ.1.prodCongr ψ.1, fun x y => by
    simp only [LinearEquiv.prodCongr_apply, e8e8Form_apply, φ.isometry, ψ.isometry],
   fun x => by
    simp only [LinearEquiv.prodCongr_apply, mem_e8e8, φ.mem_iff, ψ.mem_iff]⟩

theorem ofPair_apply (φ ψ : Aut8) (x : E 8 × E 8) :
    (ofPair φ ψ).1 x = (φ.1 x.1, ψ.1 x.2) := rfl

/-- The swap `(x, y) ↦ (y, x)` of the two factors. -/
def swap : AutProd :=
  ⟨LinearEquiv.prodComm ℚ (E 8) (E 8), fun x y => by
    show dotForm 8 x.2 y.2 + dotForm 8 x.1 y.1 = dotForm 8 x.1 y.1 + dotForm 8 x.2 y.2
    exact add_comm _ _,
   fun x => by
    show x.2 ∈ e8Lattice ∧ x.1 ∈ e8Lattice ↔ x.1 ∈ e8Lattice ∧ x.2 ∈ e8Lattice
    exact and_comm⟩

end AutProd

end IntegralLattices.E8Automorphisms
