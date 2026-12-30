import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import KovalSRG69.MaximalHost

/-!
# Theorem 1.1 from the two kinds of host

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 9.  A maximal even
overlattice of the vertex lattice is a Niemeier lattice or lies in the genus `G8` (Proposition 4.3,
`exists_maximal_host`).  Kovaľ excludes configurations in the Niemeier lattices (Sections 5 and 6) and in the
lattices of `G8` (Sections 7 and 8).  Here the second step is the statement `NoG8Configuration`, stated for lattices
in an arbitrary rational vector space with a positive definite form; `Main.lean` excludes the Niemeier lattices and
derives Theorem 1.1.
-/

universe u

namespace KovalSRG69

open LinearMap (BilinForm)
open IntegralLattices EvenExtension DiscriminantGroup DiscriminantQuadratic MaximalEvenEnlargement ElementaryModels
  CyclicModels

/-- A **configuration** in a lattice `N` (Kovaľ, Definition 3.5): vectors `v_k ∈ N`, indexed by the vertices of a
strongly regular graph `Γ` with parameters `(69, 20, 7, 5)`, with the Gram matrix `3I + A + J`. -/
def IsConfiguration {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E) (N : Submodule ℤ E)
    {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V → E) : Prop :=
  Γ.IsSRGWith 69 20 7 5 ∧ (∀ k, v k ∈ N) ∧
    ∀ k l, B (v k) (v l) = (if k = l then 3 else 0) + Γ.adjMatrix ℚ k l + 1

/-- A positive definite even lattice of rank 24: `N` is a finitely generated, even, integral lattice spanning the
rational space `E` of dimension 24, and the form is symmetric and positive definite. -/
structure EvenLattice24 {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E) (N : Submodule ℤ E) :
    Prop where
  symm : B.IsSymm
  pos : ∀ x, x ≠ 0 → 0 < B x x
  rank : Module.finrank ℚ E = 24
  fg : N.FG
  span : Submodule.span ℚ (N : Set E) = ⊤
  integral : N ≤ B.dualSubmodule N
  even : EvenOn B N

/-- Kovaľ, Sections 7 and 8: no configuration lies in a lattice of the genus `G8`, a positive
definite even lattice of rank 24 with the discriminant form `⟨7/4⟩ ⊕ ⟨1/2⟩` (`pairNorm 3 0`). -/
def NoG8Configuration : Prop :=
  ∀ (E : Type u) [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E] (B : BilinForm ℚ E) (N : Submodule ℤ E)
    (hN : EvenLattice24 B N), Realizes (quadratic B hN.symm N hN.even) (pairNorm 3 0) →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V → E),
      ¬ IsConfiguration B N Γ v

/-- The vertex vectors form a configuration in every overlattice of the vertex lattice. -/
theorem vertexIn_configuration {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    (h : Γ.IsSRGWith 69 20 7 5) {N : Submodule ℤ (space Γ)} (hLN : latticeIn h ≤ N) :
    IsConfiguration (spaceForm Γ) N Γ (vertexIn h) :=
  ⟨h, fun k => hLN (vertexIn_mem h k), fun k l => form_vertex_vertex h k l⟩

end KovalSRG69
