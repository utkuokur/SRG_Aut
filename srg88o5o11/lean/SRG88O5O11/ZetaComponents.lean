import IntegralLattices.RootDecomposition
import IntegralLattices.IntegralLatticeCartan
import IntegralLattices.EvenUnimodularRoots
import Mathlib.Tactic.NormNum.Prime

/-!
# An automorphism of order 5 without fixed vectors preserves every root component

`ζ` is an isometry of the rational space preserving the lattice, with `ζ⁵ = 1` and no non-zero fixed vector.
* `comp_rootMap`: every component `c` of the root diagram (IntegralLattices) is `ζ`-stable.  The component of `ζ r`
  depends only on the component of `r` (a root of `c` is not orthogonal to some simple root of `c`, and the
  simple roots of `c` are connected in the diagram), giving a map `F` on components with `F⁵ = id`; if
  `F c ≠ c`, then `x = Σ_{k<5} ζ^k s` (`s` a root of `c`) is fixed and `B(x, s) = 2`.
* `five_dvd_card_component`: `ζ` permutes the roots of `c` without fixed points and `ζ⁵ = 1`, so
  `5 ∣ |R_c|`.
-/

namespace SRG88O5O11.ZetaComponents

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}

/-- An isometry of order dividing 5 of the lattice without non-zero fixed vectors. -/
structure IsZeta (B : BilinForm ℚ E) (L : Submodule ℤ E) (ζ : E ≃ₗ[ℚ] E) : Prop where
  isom : ∀ x y, B (ζ x) (ζ y) = B x y
  mem : ∀ x ∈ L, ζ x ∈ L
  pow5 : ∀ x, (⇑ζ)^[5] x = x
  nofix : ∀ x, ζ x = x → x = 0

variable {ζ : E ≃ₗ[ℚ] E}

/-- `ζ` on the roots. -/
def rootMap (hz : IsZeta B L ζ) (r : Root B L) : Root B L :=
  ⟨ζ r, hz.mem _ r.2.1, by rw [hz.isom]; exact r.2.2⟩

theorem rootMap_iterate_val (hz : IsZeta B L ζ) (k : ℕ) (r : Root B L) :
    ((rootMap hz)^[k] r : E) = (⇑ζ)^[k] r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

theorem isom_iterate (hz : IsZeta B L ζ) (k : ℕ) (x y : E) :
    B ((⇑ζ)^[k] x) ((⇑ζ)^[k] y) = B x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hz.isom]

theorem walk_const {V α : Type*} {G : SimpleGraph V} (F : V → α)
    (hF : ∀ u v, G.Adj u v → F u = F v) {u v : V} (p : G.Walk u v) : F u = F v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hF _ _ h).trans ih

section Components

variable [Finite (Root B L)] (h : PositiveEvenUnimodular B L 24)
  (b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base) (hz : IsZeta B L ζ)

/-- The component of a root. -/
noncomputable abbrev comp (r : Root B L) : (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent :=
  rootComponent B L h.2.1 h.2.2.1 h.integral b h.2.2.2.1 r

theorem comp_eq_of_ne_zero {r s : Root B L} (hrs : B r s ≠ 0) : comp h b r = comp h b s := by
  by_contra hne
  exact hrs (distinct_component_lattices_orthogonal B L _ _ _ b _ _ hne
    (rootComponent_mem B L _ _ _ b _ r) (rootComponent_mem B L _ _ _ b _ s))

theorem exists_simple_ne_zero (r : Root B L) :
    ∃ i : (comp h b r).supp, B r (componentVector B L h.2.1 h.2.2.1 h.integral b (comp h b r) i) ≠ 0 := by
  by_contra h0
  push Not at h0
  have hle : componentLattice B L h.2.1 h.2.2.1 h.integral b (comp h b r) ≤
      LinearMap.ker ((B r).restrictScalars ℤ) := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    exact h0 i
  have hr := hle (rootComponent_mem B L _ _ _ b h.2.2.2.1 r)
  rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, r.2.2] at hr
  norm_num at hr

include hz in
/-- Equal components go to equal components. -/
theorem comp_rootMap_congr {r s : Root B L} (hrs : comp h b r = comp h b s) :
    comp h b (rootMap hz r) = comp h b (rootMap hz s) := by
  classical
  set G := dynkinDiagram B L h.2.1 h.2.2.1 h.integral b
  let F' : b.support → G.ConnectedComponent := fun i => comp h b (rootMap hz i.val)
  have hF : ∀ i j, G.Adj i j → F' i = F' j := by
    intro i j hij
    apply comp_eq_of_ne_zero h b
    show B (ζ i.val.val) (ζ j.val.val) ≠ 0
    rw [hz.isom, ← cartan_eq_pairing]
    rw [dynkin_adj] at hij
    rw [hij]
    norm_num
  have hroot : ∀ a : Root B L, ∃ i : b.support, G.connectedComponentMk i = comp h b a ∧
      comp h b (rootMap hz a) = F' i := by
    intro a
    obtain ⟨i, hi⟩ := exists_simple_ne_zero h b a
    refine ⟨i.val, i.2, comp_eq_of_ne_zero h b ?_⟩
    show B (ζ a.val) (ζ i.val.val.val) ≠ 0
    rw [hz.isom]
    exact hi
  obtain ⟨i, hi, hri⟩ := hroot r
  obtain ⟨j, hj, hsj⟩ := hroot s
  rw [hri, hsj]
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hi.trans (hrs.trans hj.symm))
  exact walk_const F' hF p

/-- The simple roots of a component lie in it. -/
theorem comp_simple (i : b.support) :
    comp h b i.val = (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).connectedComponentMk i := by
  refine (rootComponent_eq_iff ..).mpr ?_
  exact Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩

include hz in
/-- **Every root component is `ζ`-stable.** -/
theorem comp_rootMap (r : Root B L) : comp h b (rootMap hz r) = comp h b r := by
  classical
  set G := dynkinDiagram B L h.2.1 h.2.2.1 h.integral b
  -- the induced map on components
  have hrep : ∀ c : G.ConnectedComponent, ∃ a : Root B L, comp h b a = c := by
    intro c
    obtain ⟨i, hi⟩ := c.nonempty_supp
    exact ⟨i.val, (comp_simple h b i).trans hi⟩
  choose rep hrep using hrep
  let F : G.ConnectedComponent → G.ConnectedComponent := fun c => comp h b (rootMap hz (rep c))
  have hF : ∀ a, comp h b (rootMap hz a) = F (comp h b a) :=
    fun a => comp_rootMap_congr h b hz (hrep _).symm
  have hiter : ∀ k a, comp h b ((rootMap hz)^[k] a) = F^[k] (comp h b a) := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply', hF, ih, ← Function.iterate_succ_apply' F]
  have h5 : ∀ a : Root B L, (rootMap hz)^[5] a = a := fun a =>
    Subtype.ext (by rw [rootMap_iterate_val]; exact hz.pow5 _)
  have hper : ∀ c, F^[5] c = c := by
    intro c
    rw [← hrep c, ← hiter, h5]
  by_contra hne
  set c := comp h b r
  have hFc : F c ≠ c := by rwa [← hF]
  have hkper : ∀ k ∈ Finset.range 5, k ≠ 0 → F^[k] c ≠ c := by
    intro k hk hk0 hkc
    have h1 : Function.IsPeriodicPt F k c := hkc
    have h2 : Function.IsPeriodicPt F 5 c := hper c
    have h3 := h1.gcd h2
    have hg : Nat.gcd k 5 = 1 := by
      rw [Finset.mem_range] at hk
      interval_cases k
      · exact absurd rfl hk0
      all_goals rfl
    rw [hg] at h3
    exact hFc h3
  -- the fixed vector
  set x : E := ∑ k ∈ Finset.range 5, (⇑ζ)^[k] r
  have hx : ζ x = x := by
    have e : ∀ k, ζ ((⇑ζ)^[k] r) = (⇑ζ)^[k+1] r := fun k =>
      (Function.iterate_succ_apply' _ _ _).symm
    have h1 : ζ x = ∑ k ∈ Finset.range 5, (⇑ζ)^[k+1] (r : E) := by
      simp only [x, map_sum, e]
    have h2 := Finset.sum_range_succ' (fun k => (⇑ζ)^[k] (r : E)) 5
    have h3 := Finset.sum_range_succ (fun k => (⇑ζ)^[k] (r : E)) 5
    rw [hz.pow5] at h3
    simp only [Function.iterate_zero, id] at h2
    rw [h1]
    exact add_right_cancel (h2.symm.trans h3)
  have hxr : B x r = 2 := by
    simp only [x, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single 0]
    · exact r.2.2
    · intro k hk hk0
      rw [← rootMap_iterate_val hz]
      by_contra hne'
      apply hkper k hk hk0
      rw [← hiter]
      exact comp_eq_of_ne_zero h b hne'
    · intro h0; exact absurd (Finset.mem_range.2 (by norm_num)) h0
  have hx0 := hz.nofix x hx
  rw [hx0, map_zero, LinearMap.zero_apply] at hxr
  norm_num at hxr

include hz in
/-- **`5` divides the number of roots of every component.** -/
theorem five_dvd_card_component (c : (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent) :
    5 ∣ Nat.card (Root B (componentLattice B L h.2.1 h.2.2.1 h.integral b c)) := by
  classical
  have : Fintype (Root B L) := Fintype.ofFinite _
  rw [← Nat.card_congr (fiberEquiv B L _ _ _ b h.2.2.2.1 c), Nat.card_eq_fintype_card]
  let σ : Function.End {r : Root B L // comp h b r = c} :=
    fun r => ⟨rootMap hz r.1, by rw [comp_rootMap h b hz]; exact r.2⟩
  have hσ : σ ^ 5 ^ 1 = 1 := by
    funext r
    show σ^[5] r = r
    apply Subtype.ext
    have : ∀ k, (σ^[k] r).1 = (rootMap hz)^[k] r.1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rw [this]
    exact Subtype.ext (by rw [rootMap_iterate_val]; exact hz.pow5 _)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) hσ
  have hempty : Fintype.card (Function.fixedPoints σ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨r, hr⟩
    have h1 : ζ r.1.1 = r.1.1 := congrArg (fun a => a.1.1) hr
    exact root_ne_zero B L r.1 (hz.nofix _ h1)
  rw [hempty] at hmod
  exact Nat.dvd_of_mod_eq_zero hmod

end Components

end SRG88O5O11.ZetaComponents
