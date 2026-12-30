import SRG88O5O11.ZetaExclusion
import SRG88O5O11.NiemeierTypes
import SRG88O5O11.VenkovCoxeter
import IntegralLattices.ComponentRootCountComplete
import IntegralLattices.Rank16Identification

/-!
# Even unimodular lattices of rank 24 with roots and an automorphism of order 5 without fixed vectors

`roots_types`: if `L` has roots, the components of its root diagram are six of type `A₄` or three of type `E₈`.
Venkov (`VenkovCoxeter`: 24 simple roots, equal Coxeter numbers), `ζ` (`ZetaComponents`: stable components,
`5 ∣ |R_c|`), the enumeration (`NiemeierTypes`) and the exclusions of `A₉`, `A₂₄`, `D₆`, `D₁₆`
(`ZetaExclusion`).
-/

namespace SRG88O5O11.ZetaRoots

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots
  IntegralLattices.IntegralGramCoordinates IntegralLattices.RootCountBound
  IntegralLattices.ThreeArmCartan IntegralLattices.DThreeArm IntegralLattices.ThreeArmPerm
  IntegralLattices.Rank16Identification SRG88O5O11.ZetaComponents SRG88O5O11.ZetaExclusion

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
  [Finite (Root B L)]

section Models

variable (B L) (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
  (b : (rootPairing B L hsym hpos hint).Base)

/-- A component of rank `k ≥ 9` with `k(k+1)` roots has the path model. -/
theorem path_model_of_card (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) {k : ℕ}
    (hk : 9 ≤ k) (hr : Nat.card c = k)
    (hroots : Nat.card (Root B (componentLattice B L hsym hpos hint b c)) = k * (k + 1)) :
    HasModel B (componentLattice B L hsym hpos hint b c) (IntegralLattices.PathCartanHarmonic.pathCartan k) := by
  rcases component_rank_model B L hsym hpos hint b c with ⟨n, hr', hm⟩ | ⟨len, hlen, ha, hr', hm⟩
  · have : n + 1 = k := by omega
    subst this
    exact hm
  · exfalso
    rcases allowedUnordered_shape len ha with ⟨r₀, hD⟩ | hE
    · have hc := HasModel.dShape_root_count len r₀ hD (hlen r₀) hm
      have hs := sum_of_dShape len r₀ hD
      have hk' : len r₀ + 3 = k := by omega
      rw [hroots, ← hk'] at hc
      have : len r₀ + 3 + 1 = 2 * (len r₀ + 2) := by
        have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < len r₀ + 3)
          (show (len r₀ + 3) * (len r₀ + 3 + 1) = (len r₀ + 3) * (2 * (len r₀ + 2)) by
            rw [hc]; ring)
        exact h1
      omega
    · obtain ⟨k', hk', hs, _⟩ := eShape_code_card_rank len hE
      omega

/-- A component of rank `m ≥ 5` with `2m(m−1)` roots has the `D_m` model. -/
theorem dee_model_of_card (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) {m : ℕ}
    (hm5 : 5 ≤ m) (hr : Nat.card c = m)
    (hroots : Nat.card (Root B (componentLattice B L hsym hpos hint b c)) = 2 * m * (m - 1)) :
    HasModel B (componentLattice B L hsym hpos hint b c) (IntegralLattices.DSimpleRoots.dCartan m) := by
  rcases component_rank_model B L hsym hpos hint b c with ⟨n, hr', hm⟩ | ⟨len, hlen, ha, hr', hm⟩
  · exfalso
    have hc := hm.path_root_count
    have hn : n + 1 = m := by omega
    rw [hroots, ← hn] at hc
    have : 2 * n = n + 2 := by
      have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < n + 1)
        (show (n + 1) * (2 * n) = (n + 1) * (n + 2) by
          rw [show n + 1 - 1 = n by omega] at hc; rw [← mul_assoc, mul_comm (n + 1) 2]; linarith)
      exact h1
    omega
  · rcases allowedUnordered_shape len ha with ⟨r₀, hD⟩ | hE
    · have hs := sum_of_dShape len r₀ hD
      exact HasModel.congr_dCartan (by omega) (HasModel.dCartan_of_dShape r₀ hD (hlen r₀) hm)
    · exfalso
      obtain ⟨k, hk, hs, hcard⟩ := eShape_code_card_rank len hE
      obtain ⟨e⟩ := hm.root_equiv
      have hcount : Nat.card (Root B (componentLattice B L hsym hpos hint b c)) =
          codeCount ![1, 2, k] := by
        rw [← Nat.card_congr e]
        exact hcard
      rw [hroots] at hcount
      have hX := IntegralLattices.IntegralLatticeRoots.exceptionalCounts
      rcases hk with rfl | rfl | rfl
      · rw [hX.e6] at hcount; have : m = 6 := by omega
        subst this; norm_num at hcount
      · rw [hX.e7] at hcount; have : m = 7 := by omega
        subst this; norm_num at hcount
      · rw [hX.e8] at hcount; have : m = 8 := by omega
        subst this; norm_num at hcount

end Models

section Main

variable {ζ : E ≃ₗ[ℚ] E}

omit [Finite (Root B L)] in
/-- `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`. -/
theorem _root_.SRG88O5O11.ZetaComponents.IsZeta.phi (hz : IsZeta B L ζ) (x : E) : ∑ j ∈ Finset.range 5, (⇑ζ)^[j] x = 0 := by
  apply hz.nofix
  have e : ∀ k, ζ ((⇑ζ)^[k] x) = (⇑ζ)^[k+1] x := fun k => (Function.iterate_succ_apply' _ _ _).symm
  have h1 : ζ (∑ j ∈ Finset.range 5, (⇑ζ)^[j] x) = ∑ k ∈ Finset.range 5, (⇑ζ)^[k+1] x := by
    simp only [map_sum, e]
  have h2 := Finset.sum_range_succ' (fun k => (⇑ζ)^[k] x) 5
  have h3 := Finset.sum_range_succ (fun k => (⇑ζ)^[k] x) 5
  rw [hz.pow5] at h3
  simp only [Function.iterate_zero, id] at h2
  rw [h1]
  exact add_right_cancel (h2.symm.trans h3)

variable (h : PositiveEvenUnimodular B L 24) (b : (rootPairing B L h.2.1 h.2.2.1 h.integral).Base)

include h in
theorem componentLattice_stable (hz : IsZeta B L ζ)
    (c : (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent) :
    ∀ x ∈ componentLattice B L h.2.1 h.2.2.1 h.integral b c,
      ζ x ∈ componentLattice B L h.2.1 h.2.2.1 h.integral b c := by
  intro x hx
  have hle : componentLattice B L h.2.1 h.2.2.1 h.integral b c ≤
      (componentLattice B L h.2.1 h.2.2.1 h.integral b c).comap
        (ζ.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    have hci : comp h b i.val.val = c := (comp_simple h b i.val).trans i.2
    have := rootComponent_mem B L _ _ _ b h.2.2.2.1 (rootMap hz i.val.val)
    have hc' : rootComponent B L _ _ _ b h.2.2.2.1 (rootMap hz i.val.val) = c :=
      (comp_rootMap h b hz _).trans hci
    rw [hc'] at this
    exact this
  exact hle hx

/-- **With roots: six `A₄` or three `E₈`.** -/
theorem roots_types (hz : IsZeta B L ζ) (hne : Nonempty (Root B L)) :
    ∃ t : (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent → ComponentType,
      (∀ c : (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent,
        Nat.card c = (t c).rank ∧
        Nat.card (Root B (componentLattice B L h.2.1 h.2.2.1 h.integral b c)) = (t c).roots) ∧
      ((∀ c, t c = .path 3) ∨ (∀ c, t c = .e8)) := by
  classical
  have : Fintype (Root B L) := Fintype.ofFinite _
  let : Fintype (dynkinDiagram B L h.2.1 h.2.2.1 h.integral b).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨t, hadm, hspec, hrank, hroots⟩ := exists_component_types B L h.2.1 h.2.2.1 h.integral b
    IntegralLattices.IntegralLatticeRoots.exceptionalCounts h.2.2.2.1
  rw [SRG88O5O11.VenkovCoxeter.base_card_eq B h hne b] at hrank
  have hcox : ∀ c, 24 * (t c).roots = Fintype.card (Root B L) * (t c).rank := by
    intro c
    have h1 := SRG88O5O11.VenkovCoxeter.coxeter_eq B h b c
    rw [(hspec c).1, (hspec c).2] at h1
    have h2 : ((24 * (t c).roots : ℕ) : ℚ) = ((Fintype.card (Root B L) * (t c).rank : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have h5 : ∀ c, 5 ∣ (t c).roots := fun c => (hspec c).2 ▸ five_dvd_card_component h b hz c
  rcases SRG88O5O11.NiemeierTypes.types_enum t hadm hrank _ hcox h5 with hA | hE | ⟨c, hc⟩
  · exact ⟨t, hspec, Or.inl hA⟩
  · exact ⟨t, hspec, Or.inr hE⟩
  · exfalso
    have hZ : ZetaOn B (componentLattice B L h.2.1 h.2.2.1 h.integral b c) ζ :=
      ⟨hz.isom, componentLattice_stable h b hz c, hz.pow5, hz.phi⟩
    have hr := (hspec c).1
    have hR := (hspec c).2
    rcases hc with hc | hc | hc | hc <;> rw [hc] at hr hR <;>
      simp only [ComponentType.rank, ComponentType.roots] at hr hR
    · exact no_path (Or.inl rfl)
        (path_model_of_card B L _ _ _ b c (k := 9) (by norm_num) hr (by rw [hR])) hZ
    · exact no_dee (m := 6) (by norm_num)
        (dee_model_of_card B L _ _ _ b c (m := 6) (by norm_num) hr (by rw [hR])) hZ
    · exact no_path (Or.inr rfl)
        (path_model_of_card B L _ _ _ b c (k := 24) (by norm_num) hr (by rw [hR])) hZ
    · exact no_dee (m := 16) (by norm_num)
        (dee_model_of_card B L _ _ _ b c (m := 16) (by norm_num) hr (by rw [hR])) hZ

end Main

end SRG88O5O11.ZetaRoots
