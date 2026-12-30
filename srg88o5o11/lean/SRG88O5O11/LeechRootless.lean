import SpherePacking.Dim24.Uniqueness.BS81.KissingUniqueness
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.CE.LatticeIdentification
import SpherePacking.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.MinShell

/-!
# The rootless even unimodular lattice of rank 24 is the Leech lattice

`isometric_leech_of_rootless`: a lattice `L` in `ℝ²⁴` with even squared norms, covolume 1 and no
vectors of squared norm 2 is carried onto the Leech lattice by an isometry of `ℝ²⁴`.

Composed from the vendored `math-inc/Sphere-Packing-Lean` (`SpherePacking/README.md`):
* the minimal shell (squared norm 4) has 196,560 vectors (theta series: a modular form of weight 12);
* it is a kissing configuration (two distinct minimal vectors differ by a nonzero lattice vector,
  whose squared norm is even and not 2, so at least 4);
* by Bannai–Sloane (1981) it is isometric to the Leech kissing configuration;
* a unimodular lattice whose minimal vectors form the Leech kissing configuration is the Leech
  lattice (`lattice_isometric_leech_of_contactSet_is_leech`).

This is the formal input for the lattices without roots.
-/

namespace SRG88O5O11.LeechRootless

open SpherePacking.Dim24 SpherePacking.Dim24.Uniqueness SpherePacking.Dim24.Uniqueness.RigidityClassify
open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

theorem isometric_leech_of_rootless (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] [hZ : IsZLattice ℝ L]
    (hEven : EvenNormSq L) (hUnimod : Unimodular L) (hRootless : Rootless L) :
    ∃ e : ℝ²⁴ ≃ᵢ ℝ²⁴, e '' (L : Set ℝ²⁴) = (LeechLattice : Set ℝ²⁴) := by
  set X : Set ℝ²⁴ := {v : ℝ²⁴ | v ∈ (L : Set ℝ²⁴) ∧ ‖v‖ = (2 : ℝ)} with hXdef
  have hXθ : X = thetaShell L 2 := by
    ext v
    simp only [hXdef, thetaShell, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨hv, hn⟩
      exact ⟨hv, by rw [hn]; norm_num⟩
    · rintro ⟨hv, hn⟩
      refine ⟨hv, ?_⟩
      have h4 : ‖v‖ ^ 2 = (2 : ℝ) ^ 2 := by rw [hn]; norm_num
      exact (pow_left_inj₀ (norm_nonneg v) (by norm_num) (by norm_num)).1 h4
  have hXmin : X = NiemeierRootless.minShell L := by
    rw [hXθ]
    simp only [NiemeierRootless.minShell]
  have hcard : X.ncard = 196560 := by
    rw [hXmin]
    exact NiemeierRootless.minShell_ncard_eq_196560_of_even_unimodular_rootless L hEven hUnimod
      hRootless
  have hKiss : CE.IsKissingConfiguration X := by
    refine ⟨?_, fun x hx => hx.2, ?_⟩
    · rw [hXθ]
      exact (finite_thetaShell (L := L) 2).to_subtype
    · intro x y hx hy hxy
      have hmem : x - y ∈ L := sub_mem hx.1 hy.1
      obtain ⟨n, hn⟩ := hEven (x - y) hmem
      have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have h2 : ‖x - y‖ ^ 2 ≠ 2 := hRootless _ hmem hne
      have hpos : ‖x - y‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hne) 2).ne'
      have hn2 : 2 ≤ n := by
        rcases n with _ | _ | n
        · exact absurd (by simpa using hn) hpos
        · exact absurd (by simpa using hn) h2
        · omega
      have h4 : (4 : ℝ) ≤ ‖x - y‖ ^ 2 := by
        rw [hn]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      nlinarith [norm_nonneg (x - y)]
  obtain ⟨e, he⟩ := BS81.kissing_configuration_unique_24_bs81 X hKiss hcard
  exact CE.lattice_isometric_leech_of_contactSet_is_leech hZ hUnimod ⟨e, he⟩

end SRG88O5O11.LeechRootless
