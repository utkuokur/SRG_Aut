import IntegralLattices.IntegralLatticeRoots
import IntegralLattices.RootSaturation
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# The root system of a positive integral lattice

The roots of a positive integral lattice with finitely many roots form a root system in the sense of
Mathlib on `RootSpace B L`, the rational span of the roots (which need not be the whole space):
`rootPairing`, with `rootPairing_isRootSystem`, `rootPairing_isCrystallographic` and
`rootPairing_isReduced`.  The form restricted to the span, `spanForm`, is positive definite
(`spanForm_posDef`).
-/

namespace IntegralLattices.IntegralLatticeRoots

open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E)

abbrev RootSpace := RootSaturation.rootSpan B L

def rootVector (r : Root B L) : RootSpace B L :=
  ⟨r.val, Submodule.subset_span r.property⟩

def rootEmbedding : Root B L ↪ RootSpace B L where
  toFun := rootVector B L
  inj' := by
    intro r s h
    apply Subtype.ext
    exact congrArg (fun x : RootSpace B L => x.val) h

def spanForm : BilinForm ℚ (RootSpace B L) := B.restrict (RootSpace B L)

theorem spanForm_posDef (hpos : B.toQuadraticMap.PosDef) :
    (spanForm B L).toQuadraticMap.PosDef := by
  intro x hx
  exact hpos x.val (fun h => hx (Subtype.ext h))

instance rootSpace_finite [Finite (Root B L)] : FiniteDimensional ℚ (RootSpace B L) :=
  Module.Finite.span_of_finite ℚ (Set.toFinite (roots B L))

theorem span_rootVector : Submodule.span ℚ (Set.range (rootVector B L)) = ⊤ := by
  apply (Submodule.span_range_subtype_eq_top_iff _ _).mpr
  change Submodule.span ℚ (Set.range (fun r : Root B L => r.val)) = RootSpace B L
  rw [Subtype.range_coe_subtype]
  rfl

theorem spanForm_perfect [Finite (Root B L)] (hsym : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) : (spanForm B L).IsPerfPair := by
  have hinj : Function.Injective (spanForm B L) := by
    intro x y h
    apply sub_eq_zero.mp
    apply (spanForm_posDef B L hpos).anisotropic
    change spanForm B L (x-y) (x-y) = 0
    rw [BilinForm.sub_left, h, sub_self]
  have hflip : LinearMap.flip (spanForm B L) = spanForm B L := by
    ext x y
    exact hsym.eq y.val x.val
  exact LinearMap.IsPerfPair.of_injective hinj (by rwa [hflip])

variable [Finite (Root B L)] (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef)
    (hint : L ≤ B.dualSubmodule L)

/-- Roots and coroots coincide because every root has squared norm two. -/
noncomputable def rootPairing : RootPairing (Root B L) ℚ (RootSpace B L) (RootSpace B L) where
  toLinearMap := spanForm B L
  isPerfPair_toLinearMap := spanForm_perfect B L hsym hpos
  root := rootEmbedding B L
  coroot := rootEmbedding B L
  root_coroot_two r := r.property.2
  reflectionPerm := rootPermutation B L hsym hint
  reflectionPerm_root r s := by
    apply Subtype.ext
    change s.val - B s.val r.val • r.val = (rootPermutation B L hsym hint r s).val
    rw [rootPermutation_apply, hsym.eq s.val r.val]
  reflectionPerm_coroot r s := by
    apply Subtype.ext
    exact (rootPermutation_apply B L hsym hint r s).symm

instance rootPairing_isRootSystem : (rootPairing B L hsym hpos hint).IsRootSystem where
  span_root_eq_top := span_rootVector B L
  span_coroot_eq_top := span_rootVector B L

instance rootPairing_isCrystallographic :
    (rootPairing B L hsym hpos hint).IsCrystallographic where
  exists_value r s := by
    obtain ⟨k, hk⟩ := root_pairing_integral B L hint r s
    exact ⟨k, hk.symm⟩

instance rootPairing_isReduced : (rootPairing B L hsym hpos hint).IsReduced where
  eq_or_eq_neg r s h := by
    let P := rootPairing B L hsym hpos hint
    have he := P.pairing_smul_root_eq_of_not_linearIndependent h
    have hn := congrArg (fun x : RootSpace B L => spanForm B L x x) he
    change B (B s.val r.val • r.val) (B s.val r.val • r.val) =
      B ((2 : ℚ) • s.val) ((2 : ℚ) • s.val) at hn
    simp only [BilinForm.smul_left, BilinForm.smul_right, r.property.2,
      s.property.2, hsym.eq s.val r.val] at hn
    have hz : (B r.val s.val - 2) * (B r.val s.val + 2) = 0 := by nlinarith [hn]
    rcases mul_eq_zero.mp hz with hz | hz
    · have heq := (root_pairing_two_iff B L hsym hpos r s).mp (by linarith)
      exact Or.inl (congrArg (rootVector B L) heq)
    · have heq := (root_pairing_neg_two_iff B L hsym hpos r s).mp (by linarith)
      exact Or.inr (Subtype.ext heq)

end IntegralLattices.IntegralLatticeRoots
