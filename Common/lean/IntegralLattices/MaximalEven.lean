import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.BilinearForm.DualLattice

/-!
# A bounded family of submodules has a maximal member

`exists_maximal_bounded`: over a Noetherian ring, a nonempty family of submodules which are all
contained in one finitely generated submodule has a maximal member.  It is used for the integral
even lattices above a given lattice: they all lie in its dual, which is finitely generated, while
the rational space is not a Noetherian `ℤ`-module.
-/

namespace IntegralLattices.MaximalEven

/-- A bounded family of submodules inside a finitely generated module
over a Noetherian ring has a maximal member. In the application, the
whole rational vector space need not be Noetherian over the integers. -/
theorem exists_maximal_bounded {R E : Type*} [Ring R] [IsNoetherianRing R]
    [AddCommGroup E] [Module R E]
    (H : Submodule R E) (hfg : H.FG) (P : Submodule R E → Prop)
    (hne : ∃ M, P M) (hbound : ∀ M, P M → M ≤ H) :
    ∃ M, P M ∧ ∀ N, P N → M ≤ N → N ≤ M := by
  let : IsNoetherian R H := isNoetherian_of_fg_of_noetherian H hfg
  let S : Set (Submodule R H) := {N | P (N.map H.subtype)}
  have hS : S.Nonempty := by
    obtain ⟨M, hM⟩ := hne
    refine ⟨M.comap H.subtype, ?_⟩
    change P ((M.comap H.subtype).map H.subtype)
    rw [Submodule.map_comap_eq_self (by simpa using hbound M hM)]
    exact hM
  obtain ⟨K, hK, hmax⟩ :=
    (set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R H)) S hS
  refine ⟨K.map H.subtype, hK, ?_⟩
  intro N hN hKN
  have hNK : (N.comap H.subtype).map H.subtype = N :=
    Submodule.map_comap_eq_self (by simpa using hbound N hN)
  have hNS : N.comap H.subtype ∈ S := by
    change P ((N.comap H.subtype).map H.subtype)
    rwa [hNK]
  have hle : K ≤ N.comap H.subtype := Submodule.map_le_iff_le_comap.mp hKN
  have he : K = N.comap H.subtype := eq_of_le_of_not_lt hle (hmax _ hNS)
  rw [he, hNK]

end IntegralLattices.MaximalEven
