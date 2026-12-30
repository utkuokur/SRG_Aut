import SRG88O5O11.StructGlue
import SRG88O5O11.ZetaMaximal
import SRG88O5O11.ZetaComponents
import SRG88O5O11.Det150Close

/-!
# The structure theorem, part 6: an even unimodular `ζ`-stable lattice containing `L₀`

* `cyc_mem` (generic): for a maximal even `ζ`-stable overlattice `M`, a dual vector `x` with
  `B(x, x) ∈ 2ℤ` and `B(x, ζx), B(x, ζ²x) ∈ ℤ` lies in `M` (the span of `M` and `x, ζx, …, ζ⁴x`
  is an even `ζ`-stable overlattice);
* `exists_maxZ` (generic): maximal even `ζ`-stable overlattices exist when `k L^# ⊆ L`;
* **`exists_unimodular`**: for an automorphism `σ` of order 5 of srg(88, 27, 6, 9) there is an even
  unimodular lattice `N` of rank 24 in `E` (form `b`), stable under `ζ`, with `L₀ ⊆ N`: take `N`
  maximal over `L₁` (`StructGlue`, `9 L₁^# ⊆ L₁`, from `Census.no_five_torsion`), and apply
  `ZetaMax.dual_le`.
-/

namespace SRG88O5O11.Struct

open Finset Matrix
open LinearMap (BilinForm)
open SRG88O5O11.Census
open IntegralLattices IntegralLattices.DiscriminantGroup IntegralLattices.EvenExtension
  IntegralLattices.MaximalEvenEnlargement IntegralLattices.EvenUnimodular

section Generic

variable {E : Type*} [AddCommGroup E] [Module ℚ E] (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E)
  (L : Submodule ℤ E)

/-- Even integral `ζ`-stable overlattices of `L`. -/
def ZAdm (M : Submodule ℤ E) : Prop := Admissible B L M ∧ ∀ x ∈ M, ζ x ∈ M

/-- **Maximal even `ζ`-stable overlattices exist.** -/
theorem exists_maxZ (hfg : L.FG) (hint : L ≤ B.dualSubmodule L) (heven : EvenOn B L)
    (hζL : ∀ x ∈ L, ζ x ∈ L) (k : ℕ) [NeZero k] (hdual : ∀ x ∈ B.dualSubmodule L, (k : ℤ) • x ∈ L) :
    ∃ M, ZAdm B ζ L M ∧ ∀ M', ZAdm B ζ L M' → M ≤ M' → M' ≤ M :=
  MaximalEven.exists_maximal_bounded (hull L k) (hull_fg L k hfg) (ZAdm B ζ L) ⟨L, ⟨le_rfl, hint, heven⟩, hζL⟩
    (fun M hM => overlattice_bounded B L k hdual M hM.1.1 hM.1.2.1)

variable {B ζ L}

theorem iter_isom (hiso : ∀ x y, B (ζ x) (ζ y) = B x y) (k : ℕ) (x y : E) :
    B ((⇑ζ)^[k] x) ((⇑ζ)^[k] y) = B x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hiso]

theorem iter_five (h5 : ∀ x, ζ (ζ (ζ (ζ (ζ x)))) = x) (k : ℕ) (x : E) :
    (⇑ζ)^[k] x = (⇑ζ)^[k % 5] x := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < 5
    · rw [Nat.mod_eq_of_lt hk]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
      rw [Function.iterate_add_apply]
      have : (⇑ζ)^[5] x = x := h5 x
      rw [this, ih m (by omega), Nat.add_mod_right]

/-- **The cyclic extension.** -/
theorem cyc_mem (hsym : B.IsSymm) (hiso : ∀ x y, B (ζ x) (ζ y) = B x y)
    (h5 : ∀ x, ζ (ζ (ζ (ζ (ζ x)))) = x) (M : Submodule ℤ E) (hM : ZAdm B ζ L M)
    (hmax : ∀ M', ZAdm B ζ L M' → M ≤ M' → M' ≤ M) (x : E) (hx : x ∈ B.dualSubmodule M)
    (h0 : ∃ n : ℤ, B x x = 2 * n) (h1 : ∃ n : ℤ, B x (ζ x) = n)
    (h2 : ∃ n : ℤ, B x (ζ (ζ x)) = n) : x ∈ M := by
  -- all pairings `B(ζ^i x, ζ^j x)` are integral
  have hk : ∀ k : ℕ, ∃ n : ℤ, B x ((⇑ζ)^[k] x) = n := by
    intro k
    rw [iter_five h5]
    have hlt : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
    obtain ⟨n0, hn0⟩ := h0
    obtain ⟨n1, hn1⟩ := h1
    obtain ⟨n2, hn2⟩ := h2
    interval_cases (k % 5)
    · exact ⟨2 * n0, by rw [Function.iterate_zero, id, hn0]; push_cast; ring⟩
    · exact ⟨n1, hn1⟩
    · exact ⟨n2, hn2⟩
    · refine ⟨n2, ?_⟩
      have := iter_isom hiso 2 x ((⇑ζ)^[3] x)
      rw [← Function.iterate_add_apply] at this
      have e5 : (⇑ζ)^[2 + 3] x = x := h5 x
      rw [e5] at this
      rw [← this, hsym.eq]
      exact hn2
    · refine ⟨n1, ?_⟩
      have := iter_isom hiso 1 x ((⇑ζ)^[4] x)
      rw [← Function.iterate_add_apply] at this
      have e5 : (⇑ζ)^[1 + 4] x = x := h5 x
      rw [e5] at this
      rw [← this, hsym.eq]
      exact hn1
  have hij : ∀ i j : ℕ, ∃ n : ℤ, B ((⇑ζ)^[i] x) ((⇑ζ)^[j] x) = n := by
    intro i j
    rcases le_total i j with hij | hij
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Function.iterate_add_apply, iter_isom hiso]
      exact hk d
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Function.iterate_add_apply, iter_isom hiso, hsym.eq]
      exact hk d
  -- `ζ⁻¹` preserves `M`, so `ζ` preserves `M^#`
  have hsymm : ∀ y, ζ.symm y = ζ (ζ (ζ (ζ y))) := by
    intro y
    apply ζ.injective
    rw [LinearEquiv.apply_symm_apply, h5]
  have hdualζ : ∀ y ∈ B.dualSubmodule M, ζ y ∈ B.dualSubmodule M := by
    intro y hy z hz
    have e : B (ζ y) z = B y (ζ.symm z) := by
      rw [← hiso y (ζ.symm z), LinearEquiv.apply_symm_apply]
    rw [e, hsymm]
    exact hy _ (hM.2 _ (hM.2 _ (hM.2 _ (hM.2 _ hz))))
  have hdk : ∀ k : ℕ, (⇑ζ)^[k] x ∈ B.dualSubmodule M := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hdualζ _ ih
  set S : Set E := (M : Set E) ∪ Set.range (fun k : ℕ => (⇑ζ)^[k] x) with hS
  have hpair : ∀ a ∈ S, ∀ b ∈ S, ∃ n : ℤ, B a b = n := by
    have hdual_int : ∀ a ∈ B.dualSubmodule M, ∀ b ∈ M, ∃ n : ℤ, B a b = n := by
      intro a ha b hb
      obtain ⟨n, hn⟩ := Submodule.mem_one.mp (ha b hb)
      exact ⟨n, by rw [← hn, algebraMap_int_eq, eq_intCast]⟩
    rintro a (ha | ⟨i, rfl⟩) b (hb | ⟨j, rfl⟩)
    · exact hdual_int a (hM.1.2.1 ha) b hb
    · obtain ⟨n, hn⟩ := hdual_int _ (hdk j) a ha
      exact ⟨n, by rw [hsym.eq]; exact hn⟩
    · exact hdual_int _ (hdk i) b hb
    · exact hij i j
  have hInt := span_integral B S hpair
  have hEven := span_even B hsym S hInt (by
    rintro a (ha | ⟨i, rfl⟩)
    · exact hM.1.2.2 a ha
    · obtain ⟨n, hn⟩ := h0
      exact ⟨n, by rw [iter_isom hiso, hn]⟩)
  have hMS : M ≤ Submodule.span ℤ S := fun y hy => Submodule.subset_span (Or.inl hy)
  have hstab : ∀ y ∈ Submodule.span ℤ S, ζ y ∈ Submodule.span ℤ S := by
    intro y hy
    have : Submodule.span ℤ S ≤ (Submodule.span ℤ S).comap ((ζ : E →ₗ[ℚ] E).restrictScalars ℤ) := by
      rw [Submodule.span_le]
      rintro a (ha | ⟨i, rfl⟩)
      · exact Submodule.subset_span (Or.inl (hM.2 a ha))
      · show ζ ((⇑ζ)^[i] x) ∈ Submodule.span ℤ S
        rw [← Function.iterate_succ_apply' (⇑ζ) i x]
        exact Submodule.subset_span (Or.inr ⟨i + 1, rfl⟩)
    exact this hy
  have hle := hmax _ ⟨⟨hM.1.1.trans hMS, hInt, hEven⟩, hstab⟩ hMS
  exact hle (Submodule.subset_span (Or.inr ⟨0, rfl⟩))

end Generic

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

theorem L1_fg (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ))
    (hM : M ≤ (form σ).dualSubmodule M) : (L1 σ hσ5 M).FG := by
  apply (hull_fg (L0 σ hσ5) 45 (L0_fg σ hσ5)).of_le
  intro v hv
  apply MaximalEvenEnlargement.mem_hull_of_multiple
  have hv0 : v ∈ (bE σ hσ5).dualSubmodule (L0 σ hσ5) :=
    fun y hy => L1_integral hG σ hσ5 M hM hv y (L0_le_L1 σ hσ5 M hy)
  exact_mod_cast dual_L0 hG σ hσ5 v hv0

theorem zeta_sum (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    x + zetaE σ hσ5 x + zetaE σ hσ5 (zetaE σ hσ5 x) + zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x)) +
      zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x))) = 0 := by
  have h := rel5 σ hσ5 x
  rw [zeta3 σ hσ5 x, LinearEquiv.apply_symm_apply]
  exact h

/-- **The structure theorem, lattice part.**  For an automorphism `σ` of order 5 of an
srg(88, 27, 6, 9) there is an even unimodular lattice `N` of rank 24 in `E`, for the trace form `b`,
with `ζ N = N` and `L₀ ⊆ N`. -/
theorem exists_unimodular (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) (hσ5 : σ ^ 5 = 1) :
    ∃ N : Submodule ℤ (Esp σ), PositiveEvenUnimodular (bE σ hσ5) N 24 ∧
      ZetaComponents.IsZeta (bE σ hσ5) N (zetaE σ hσ5) ∧ L0 σ hσ5 ≤ N := by
  -- the census lattice and its maximal even overlattice
  have hphi := phi_eq_three_of_orderOf_eq_five σ hord hG
  obtain ⟨Lab⟩ := exists_labelling σ hord hphi
  obtain ⟨M, hM, -, -, hmax, -, -, -, h360⟩ := maximal_even hG σ hord
  have h5 := Census.no_five_torsion hG σ hord M hM hmax
  have h72 := dual72 σ M h360 h5
  -- `L₁`
  set L₁ := L1 σ hσ5 M
  have hL1fg := L1_fg hG σ hσ5 M hM.2.1
  have hL1int := L1_integral hG σ hσ5 M hM.2.1
  have hL1even := L1_even hG σ hσ5 M hM.2.1
  have hL1ζ : ∀ x ∈ L₁, zetaE σ hσ5 x ∈ L₁ := zeta_mem_L1 σ hσ5 M
  have hdual9 : ∀ x ∈ (bE σ hσ5).dualSubmodule L₁, ((9 : ℕ) : ℤ) • x ∈ L₁ := fun x hx =>
    L1_dual9 hG σ hσ5 Lab M hM.1 hM.2.1 h72 x hx
  -- `N`
  obtain ⟨N, hN, hNmax⟩ := exists_maxZ (bE σ hσ5) (zetaE σ hσ5) L₁ hL1fg hL1int hL1even hL1ζ 9 hdual9
  have hNfg : N.FG := overlattice_fg (bE σ hσ5) L₁ 9 hdual9 hL1fg N hN.1.1 hN.1.2.1
  have hL0N : L0 σ hσ5 ≤ N := (L0_le_L1 σ hσ5 M).trans hN.1.1
  have hspan : Submodule.span ℚ (N : Set (Esp σ)) = ⊤ := by
    apply top_unique
    rw [← L0_span σ hσ5]
    apply Submodule.span_mono
    intro y hy
    exact hL0N (Submodule.subset_span hy)
  have : Finite (Disc (bE σ hσ5) N) :=
    discriminant_finite (bE σ hσ5) L₁ 9 hdual9 hL1fg N hN.1.1
  have hyp : ZetaMax.Hyp (bE σ hσ5) (zetaE σ hσ5) N :=
    { symm := bE_symm σ hσ5
      isom := bE_zeta σ hσ5
      five := zeta_five σ hσ5
      sum := zeta_sum σ hσ5
      int := hN.1.2.1
      even := hN.1.2.2
      mem := hN.2
      nine := fun x hx => hN.1.1 (by
        have := hdual9 x (fun y hy => hx y (hN.1.1 hy))
        exact_mod_cast this)
      max := fun x hx h0 h1 h2 => cyc_mem (bE_symm σ hσ5) (bE_zeta σ hσ5) (zeta_five σ hσ5) N hN
        hNmax x hx h0 h1 h2 }
  have hdual : (bE σ hσ5).dualSubmodule N = N :=
    le_antisymm (ZetaMax.dual_le hyp (finrank_Esp hG σ hord) (bE_pos σ hσ5) hNfg hspan) hN.1.2.1
  have hlat : Submodule.IsFullLattice ℚ N :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ hNfg,
      span_eq_top := hspan }
  have := hlat
  have := Submodule.IsLattice.free ℚ N
  have := Submodule.IsLattice.finite ℚ N
  have hrank : Module.finrank ℤ N = 24 := by
    let bN := Module.finBasis ℤ N
    let b' : Module.Basis (Fin (Module.finrank ℤ N)) ℚ (Esp σ) := bN.extendOfIsFullLattice ℚ
    rw [← finrank_Esp hG σ hord, Module.finrank_eq_card_basis b', Fintype.card_fin]
  refine ⟨N, ⟨hlat, bE_symm σ hσ5, fun x hx => bE_pos σ hσ5 x hx, hN.1.2.2, hdual, hrank⟩,
    ⟨bE_zeta σ hσ5, hN.2, fun x => zeta_five σ hσ5 x, zeta_nofix σ hσ5⟩, hL0N⟩

end SRG88O5O11.Struct
