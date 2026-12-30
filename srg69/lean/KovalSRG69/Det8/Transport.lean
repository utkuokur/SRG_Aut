import KovalSRG69.Det8.ZLemmas

/-!
# Moving a host with `u = 2z` along an isometry

Kovaľ's Lemma 7.3 ends with an isometry from `(U', t)` to a catalogue pair (Proposition 7.2), and the screens and
row rules are evaluated in the catalogue host.  A linear map `φ : E → E'` preserving the forms
(`B' (φ x) (φ y) = B x y`), with `B'` symmetric and positive definite, carries a configuration in a space
(`SpaceConfig.map`) and a host with `u = 2z` (`HalfHost.map`: the lattice `φ(U)`, the vertices `φ(v_k)`, `φ(z)`) to the
target; `uOf (φ ∘ v) = φ (uOf v)`.  For instance `φ` can be the coordinates of a `ℚ`-basis of `E` with values in
`ℚ²⁵` and `B'` the form of the Gram matrix.
-/

namespace KovalSRG69.Det8

open Finset Module
open LinearMap (BilinForm)

variable {E E' : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E']
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {B : BilinForm ℚ E} {B' : BilinForm ℚ E'} {v : V → E}

omit [DecidableEq V] in
theorem uOf_map (φ : E →ₗ[ℚ] E') (v : V → E) : uOf (fun k => φ (v k)) = φ (uOf v) := by
  rw [uOf, uOf, map_smul, map_sum]

theorem SpaceConfig.map (H : SpaceConfig B Γ v) (φ : E →ₗ[ℚ] E') (hφ : ∀ x y, B' (φ x) (φ y) = B x y)
    (hsymm : B'.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B' x x) : SpaceConfig B' Γ fun k => φ (v k) :=
  ⟨H.srg, hsymm, hpos, fun k l => by rw [hφ, H.gramMatrix]⟩

/-- **A host with `u = 2z` along an isometry.** -/
theorem HalfHost.map {U : Submodule ℤ E} {z : E} (H : HalfHost B Γ v U z) (φ : E →ₗ[ℚ] E')
    (hφ : ∀ x y, B' (φ x) (φ y) = B x y) (hsymm : B'.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B' x x) :
    HalfHost B' Γ (fun k => φ (v k)) (U.map (φ.restrictScalars ℤ)) (φ z) := by
  refine ⟨H.config.map φ hφ hsymm hpos, ?_, fun k => ⟨v k, H.mem k, rfl⟩, ⟨z, H.z_mem, rfl⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [LinearMap.restrictScalars_apply, hφ]
    exact H.integral hx y hy
  · rw [uOf_map, H.u_eq, map_smul]

end KovalSRG69.Det8
