import IntegralLattices.DiscriminantNondegenerate
import IntegralLattices.ElementaryClassification
import IntegralLattices.MaximalEven
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Maximal even enlargement of a lattice with bounded dual exponent

From `MaximalEven`, `EvenExtension`, `DiscriminantNorm/Quadratic/Nondegenerate` and
`ElementaryClassification`, for an arbitrary positive definite even integral lattice `L` (finitely
generated, spanning) with `k · L^# ⊆ L`.  A maximal even integral overlattice `M` exists, its discriminant form
is anisotropic and nondegenerate, its discriminant group is finite and killed by `k`; for
`k = 8` anisotropy gives exponent `4`, and `two_primary_models` lists the possible forms. -/

namespace IntegralLattices.MaximalEvenEnlargement

open LinearMap (BilinForm)
open EvenExtension DiscriminantGroup DiscriminantNorm DiscriminantQuadratic
  DiscriminantNondegenerate LatticeDoubleDual MaximalEven PrimarySplit ElementaryClassification
  CyclicClassification

variable {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E) (L : Submodule ℤ E)

/-- Even integral overlattices of `L`. -/
def Admissible (M : Submodule ℤ E) : Prop :=
  L ≤ M ∧ M ≤ B.dualSubmodule M ∧ EvenOn B M

section Hull

variable (k : ℕ)

def divideBy : E →ₗ[ℤ] E :=
  (((1 / (k : ℚ)) • (LinearMap.id : E →ₗ[ℚ] E))).restrictScalars ℤ

def hull : Submodule ℤ E := L.map (divideBy k)

theorem hull_fg (hfg : L.FG) : (hull L k).FG := hfg.map (divideBy k)

theorem mem_hull_of_multiple [NeZero k] (x : E) (hx : (k : ℤ) • x ∈ L) : x ∈ hull L k := by
  apply Submodule.mem_map.mpr
  refine ⟨(k : ℤ) • x, hx, ?_⟩
  change (1 / (k : ℚ)) • ((k : ℤ) • x) = x
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
    one_div_mul_cancel (NeZero.ne (k : ℚ)), one_smul]

end Hull

theorem overlattice_le_dual (M : Submodule ℤ E) (hLM : L ≤ M) (hInt : M ≤ B.dualSubmodule M) :
    M ≤ B.dualSubmodule L :=
  fun _ hx y hy => hInt hx y (hLM hy)

variable (k : ℕ) [NeZero k] (hdual : ∀ x ∈ B.dualSubmodule L, (k : ℤ) • x ∈ L)

include hdual in
theorem dual_overlattice_le_hull (M : Submodule ℤ E) (hLM : L ≤ M) :
    B.dualSubmodule M ≤ hull L k := by
  intro x hx
  apply mem_hull_of_multiple L k x
  apply hdual x
  exact fun y hy => hx y (hLM hy)

include hdual in
/-- Every integral overlattice lies in `L` divided by `k`. -/
theorem overlattice_bounded (M : Submodule ℤ E) (hLM : L ≤ M) (hInt : M ≤ B.dualSubmodule M) :
    M ≤ hull L k :=
  (overlattice_le_dual B L M hLM hInt).trans (dual_overlattice_le_hull B L k hdual L le_rfl)

include hdual in
/-- Every even integral overlattice is contained in a maximal one. -/
theorem exists_maximal_even (hfg : L.FG) (hInt : L ≤ B.dualSubmodule L) (heven : EvenOn B L) :
    ∃ M, Admissible B L M ∧ ∀ N, Admissible B L N → M ≤ N → N ≤ M := by
  apply exists_maximal_bounded (hull L k) (hull_fg L k hfg) (Admissible B L)
    ⟨L, le_rfl, hInt, heven⟩
  exact fun M hM => overlattice_bounded B L k hdual M hM.1 hM.2.1

/-- Representative form of anisotropy: an even-norm dual vector of a maximal even
overlattice lies in it. -/
theorem maximal_even_dual_mem (hsym : B.IsSymm) (M : Submodule ℤ E) (hM : Admissible B L M)
    (hmax : ∀ N, Admissible B L N → M ≤ N → N ≤ M)
    (x : E) (hx : x ∈ B.dualSubmodule M) (hxx : ∃ n : ℤ, B x x = 2 * (n : ℚ)) :
    x ∈ M := by
  have hnew : Admissible B L (extension M x) := by
    refine ⟨hM.1.trans (le_extension M x), ?_, extension_even B hsym M hM.2.1 hM.2.2 x hx hxx⟩
    obtain ⟨n, hn⟩ := hxx
    exact extension_integral B hsym M hM.2.1 x hx ⟨2 * n, by push_cast; exact hn⟩
  exact hmax (extension M x) hnew (le_extension M x) (mem_extension M x)

theorem maximal_quadratic_anisotropic (hsym : B.IsSymm) (M : Submodule ℤ E)
    (hM : Admissible B L M) (hmax : ∀ N, Admissible B L N → M ≤ N → N ≤ M) :
    (quadratic B hsym M hM.2.2).Anisotropic := by
  intro q hq
  obtain ⟨x, rfl⟩ := (latticeInDual B M).mkQ_surjective q
  apply (classOf_zero_iff B M x).mpr
  exact maximal_even_dual_mem B L hsym M hM hmax x.val x.property
    ((halfNorm_class_zero_iff B hsym M hM.2.2 x).mp hq)

theorem finite_of_fg_killed {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (h : ∀ x : A, (k : ℤ) • x = 0) : Finite A := by
  have : AddGroup.FG A := Module.Finite.iff_addGroup_fg.mp inferInstance
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro x
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨k, Nat.pos_of_ne_zero (NeZero.ne k), by exact_mod_cast h x⟩

omit [NeZero k] in
include hdual in
theorem dual_killed (M : Submodule ℤ E) (hLM : L ≤ M) :
    ∀ x ∈ B.dualSubmodule M, (k : ℤ) • x ∈ M := by
  intro x hx
  apply hLM
  apply hdual x
  exact fun y hy => hx y (hLM hy)

include hdual in
theorem discriminant_finite (hfg : L.FG) (M : Submodule ℤ E) (hLM : L ≤ M) :
    Finite (Disc B M) := by
  let : Module.Finite ℤ (B.dualSubmodule M) :=
    Module.Finite.of_fg ((hull_fg L k hfg).of_le (dual_overlattice_le_hull B L k hdual M hLM))
  let : Module.Finite ℤ (Disc B M) :=
    Module.Finite.of_surjective (classOf B M) (latticeInDual B M).mkQ_surjective
  apply finite_of_fg_killed k
  exact quotient_killed B M k (dual_killed B L k hdual M hLM)

omit [NeZero k] in
include hdual in
theorem discriminant_killed (M : Submodule ℤ E) (hLM : L ≤ M) (q : Disc B M) :
    (k : ℤ) • q = 0 :=
  quotient_killed B M k (dual_killed B L k hdual M hLM) q

include hdual in
/-- Every integral overlattice is finitely generated. -/
theorem overlattice_fg (hfg : L.FG) (M : Submodule ℤ E) (hLM : L ≤ M)
    (hInt : M ≤ B.dualSubmodule M) : M.FG :=
  (hull_fg L k hfg).of_le (overlattice_bounded B L k hdual M hLM hInt)

theorem overlattice_span (hspan : Submodule.span ℚ (L : Set E) = ⊤) (M : Submodule ℤ E)
    (hLM : L ≤ M) : Submodule.span ℚ (M : Set E) = ⊤ :=
  eq_top_iff.mpr (hspan.symm.le.trans (Submodule.span_mono hLM))

include hdual in
theorem enlargement_pairing_nondegenerate (hsym : B.IsSymm) (hB : B.Nondegenerate) (hfg : L.FG)
    (hspan : Submodule.span ℚ (L : Set E) = ⊤) (M : Submodule ℤ E) (hM : Admissible B L M) :
    (quadratic B hsym M hM.2.2).polarBilin.Nondegenerate :=
  pairing_nondegenerate B hsym M hM.2.2 hB (overlattice_fg B L k hdual hfg M hM.1 hM.2.1)
    (overlattice_span L hspan M hM.1)

/-- **Structure input.**  For `8 · L^# ⊆ L`: a maximal even overlattice whose discriminant
form is finite, anisotropic, nondegenerate, of exponent dividing `4`, hence one of the
two-primary models. -/
theorem exists_maximal_model (hsym : B.IsSymm) (hB : B.Nondegenerate) (hfg : L.FG)
    (hspan : Submodule.span ℚ (L : Set E) = ⊤) (hInt : L ≤ B.dualSubmodule L)
    (heven : EvenOn B L) (h8 : ∀ x ∈ B.dualSubmodule L, (8 : ℤ) • x ∈ L) :
    ∃ (M : Submodule ℤ E) (hM : Admissible B L M), M.FG ∧
      Submodule.span ℚ (M : Set E) = ⊤ ∧
      (∀ N, Admissible B L N → M ≤ N → N ≤ M) ∧
      Finite (Disc B M) ∧
      (quadratic B hsym M hM.2.2).Anisotropic ∧
      (quadratic B hsym M hM.2.2).polarBilin.Nondegenerate ∧
      (∀ q : Disc B M, (4 : ℤ) • q = 0) ∧
      (HasElementaryModel (quadratic B hsym M hM.2.2) ∨
        HasCyclicModel (quadratic B hsym M hM.2.2)) := by
  have h8' : ∀ x ∈ B.dualSubmodule L, ((8 : ℕ) : ℤ) • x ∈ L := by exact_mod_cast h8
  obtain ⟨M, hM, hmax⟩ := exists_maximal_even B L 8 h8' hfg hInt heven
  have ha := maximal_quadratic_anisotropic B L hsym M hM hmax
  have hnd := enlargement_pairing_nondegenerate B L 8 h8' hsym hB hfg hspan M hM
  have hfin := discriminant_finite B L 8 h8' hfg M hM.1
  have h4 : ∀ q : Disc B M, (4 : ℤ) • q = 0 := fun q =>
    four_kills_of_eight _ ha q (by exact_mod_cast discriminant_killed B L 8 h8' M hM.1 q)
  exact ⟨M, hM, overlattice_fg B L 8 h8' hfg M hM.1 hM.2.1, overlattice_span L hspan M hM.1, hmax,
    hfin, ha, hnd, h4, two_primary_models _ ha hnd h4⟩

end IntegralLattices.MaximalEvenEnlargement
