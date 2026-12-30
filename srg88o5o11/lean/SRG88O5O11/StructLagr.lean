import SRG88O5O11.StructMax

/-!
# The structure theorem, part 7: the vertex vectors span a Lagrangian modulo `(1 − ζ)N`

Let `N ⊇ L₀` be the even unimodular `ζ`-stable lattice of `exists_unimodular`, and
`Λ = L₀ + (1 − ζ)N` (`Lag`).  With `β(x, y) = b((1 − ζ)⁻¹x, y)` (`oinv` is `(1 − ζ)⁻¹` on `E`):
* `Lag_iso`: `β` is integral on `Λ` (Hermitian integrality `B₀(L₀, (1 − ζ)L₀) ⊆ ℤ`, `herm_L0`);
* `Lag_max`: an `x ∈ N` with `β(x, L₀) ⊆ ℤ` lies in `Λ`.  The key is `L0_dual9`:
  **`9 (1 − ζ) L₀^{#b} ⊆ L₀`** (`L₀` is Hermitian unimodular at 5): for `u ∈ L₀^{#b}`, `p = θu`
  (`θ = 3 + ζ + ζ⁻¹`) pairs integrally with the vertex vectors, so `3p = T c` is an integer vector;
  integrating it along the orbits gives `ℓ ∈ L₀` with `(1 − ζ)ℓ = 9θu`, and
  `−ζ(2 + ζ² + ζ⁻²)θ = (1 − ζ)²` on `E`.
So `Λ/(1 − ζ)N` is a Lagrangian subspace of `N/(1 − ζ)N ≅ F₅⁶` for `5β mod 5`.
-/

namespace SRG88O5O11.Struct

open Finset Matrix
open LinearMap (BilinForm)
open SRG88O5O11.Census
open IntegralLattices IntegralLattices.EvenExtension

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- `T c = 3 S c` for `Σ c = 0`. -/
theorem formVec_eq_three (c : Fin 88 → ℚ) (hc : ∑ x, c x = 0) :
    formVec G c = (3 : ℚ) • (censusRoot G).mulVec c := by
  funext z
  rw [Pi.smul_apply, censusRoot_mulVec_apply, hc, smul_eq_mul]
  ring

/-- **`S = 3` on `E`.** -/
theorem S_Esp (hG : IsSRG88 G) (σ : G ≃g G) (p : Esp σ) :
    (censusRoot G).mulVec p.val = (3 : ℚ) • p.val := by
  obtain ⟨c, hc, hcp⟩ := Submodule.mem_map.mp p.2
  have hcp' : (censusRoot G).mulVec c = p.val := hcp
  rw [← hcp', Labelling.censusRoot_mulVec_mulVec hG,
    formVec_eq_three c (sum_eq_zero_of_mem_antiQ σ c hc)]

/-- `B₀(x, (1 − ζ) y)`. -/
def Bh (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : BilinForm ℚ (Esp σ) :=
  (B0 σ).compl₂ ((LinearMap.id : Esp σ →ₗ[ℚ] Esp σ) - (zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ))

theorem Bh_apply (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ) :
    Bh σ hσ5 x y = B0 σ x (y - zetaE σ hσ5 y) := by
  simp only [Bh, LinearMap.compl₂_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe]

/-- **Hermitian integrality on `L₀`**: `B₀(x, (1 − ζ) y) ∈ ℤ`. -/
theorem herm_L0 (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ)
    (hx : x ∈ L0 σ hσ5) (hy : y ∈ L0 σ hσ5) : ∃ n : ℤ, B0 σ x (y - zetaE σ hσ5 y) = n := by
  have h := span_integral (Bh σ hσ5) (Set.range (wv σ hσ5)) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine ⟨censusForm G b a - censusForm G (σ b) a, ?_⟩
    rw [Bh_apply, map_sub, herm_wv hG σ hσ5 a b])
  obtain ⟨n, hn⟩ := Submodule.mem_one.mp (h hx y hy)
  exact ⟨n, by rw [← Bh_apply, ← hn, algebraMap_int_eq, eq_intCast]⟩

theorem omz_inj (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ)
    (h : x - zetaE σ hσ5 x = y - zetaE σ hσ5 y) : x = y := by
  have h0 : zetaE σ hσ5 (x - y) = x - y := by
    rw [map_sub]
    linear_combination (norm := module) (-1 : ℚ) • h
  exact sub_eq_zero.mp (zeta_nofix σ hσ5 _ h0)

/-- `−ζ(2 + ζ² + ζ⁻²)(3 + ζ + ζ⁻¹) = (1 − ζ)²` on `E`. -/
theorem unit_theta (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (y : Esp σ) :
    -zetaE σ hσ5 ((2 : ℚ) • ((3 : ℚ) • y + zetaE σ hσ5 y + (zetaE σ hσ5).symm y) +
        zetaE σ hσ5 (zetaE σ hσ5 ((3 : ℚ) • y + zetaE σ hσ5 y + (zetaE σ hσ5).symm y)) +
        (zetaE σ hσ5).symm ((zetaE σ hσ5).symm
          ((3 : ℚ) • y + zetaE σ hσ5 y + (zetaE σ hσ5).symm y))) =
      y - (2 : ℚ) • zetaE σ hσ5 y + zetaE σ hσ5 (zetaE σ hσ5 y) := by
  have hr := rel5 σ hσ5 y
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
    zeta3, zeta_symm3]
  linear_combination (norm := module) (-4 : ℚ) • hr

/-- **`9 (1 − ζ) L₀^{#b} ⊆ L₀`.** -/
theorem L0_dual9 (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) (hσ5 : σ ^ 5 = 1)
    (u : Esp σ) (hu : u ∈ (bE σ hσ5).dualSubmodule (L0 σ hσ5)) :
    (9 : ℤ) • (u - zetaE σ hσ5 u) ∈ L0 σ hσ5 := by
  obtain ⟨Lab⟩ := exists_labelling σ hord (phi_eq_three_of_orderOf_eq_five σ hord hG)
  set p : Esp σ := (3 : ℚ) • u + zetaE σ hσ5 u + (zetaE σ hσ5).symm u with hp
  have hpw : ∀ y, ∃ n : ℤ, B0 σ p (wv σ hσ5 y) = n := by
    intro y
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hu _ (Submodule.subset_span (Set.mem_range_self y)))
    refine ⟨n, ?_⟩
    rw [algebraMap_int_eq, eq_intCast] at hn
    rw [hn, bE_apply, hp, map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, B0_zeta_left, B0_zeta_symm_left]
    ring
  obtain ⟨c, hc, hcp⟩ := Submodule.mem_map.mp p.2
  have hcp' : (censusRoot G).mulVec c = p.val := hcp
  have hT3 : formVec G c = (3 : ℚ) • p.val := by
    rw [formVec_eq_three c (sum_eq_zero_of_mem_antiQ σ c hc), hcp']
  -- a preimage of `p` under `1 − ζ`
  obtain ⟨x'', hx''⟩ := omz_surj σ hσ5 p
  set h : Fin 88 → ℚ := (3 : ℚ) • x''.val with hh
  have hhg : h - (pm ℚ σ).mulVec h = formVec G c := by
    rw [hT3, ← hx'', hh, Matrix.mulVec_smul, ← smul_sub, Submodule.coe_sub, zetaE_val]
  have hint : ∀ y, ∃ n : ℤ, h y - h (σ y) = n := by
    intro y
    obtain ⟨n, hn⟩ := hpw (σ y)
    refine ⟨-n, ?_⟩
    have e1 := congrFun hhg (σ y)
    rw [Pi.sub_apply, pm_mulVec] at e1
    rw [← B0_wv hG σ hσ5 c hc (σ y) p hcp'.symm] at e1
    push_cast
    linarith
  obtain ⟨d, hd⟩ := lab_integrate Lab h hint
  -- `ℓ = Σ d_y w_y`
  set ℓ : Esp σ := ∑ y, d y • wv σ hσ5 y with hℓ
  have hℓL : ℓ ∈ L0 σ hσ5 :=
    Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self y))
  have hℓval : ℓ.val = (censusRoot G).mulVec (castVec d - (avg σ).mulVec (castVec d)) := by
    have hcd : castVec d = ∑ y, (d y : ℚ) • (Pi.single y (1 : ℚ) : Fin 88 → ℚ) := by
      funext z
      simp [castVec_apply, Finset.sum_apply, Pi.single_apply]
    rw [hℓ, Submodule.coe_sum]
    simp only [Submodule.coe_smul_of_tower, wv_val]
    rw [hcd, Matrix.mulVec_sum, ← Finset.sum_sub_distrib, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mulVec_smul, ← smul_sub, Matrix.mulVec_smul, ← Int.cast_smul_eq_zsmul ℚ]
  have hinvf : (pm ℚ σ).mulVec (castVec d - h) = castVec d - h := pm_mulVec_of_inv σ _ hd
  have hpavg : (pm ℚ σ).mulVec ((avg σ).mulVec (castVec d)) = (avg σ).mulVec (castVec d) :=
    pm_mulVec_of_inv σ _ (avg_mulVec_mem σ hσ5 _)
  have hX : ℓ - zetaE σ hσ5 ℓ = (9 : ℚ) • p := by
    apply Subtype.ext
    rw [Submodule.coe_sub, zetaE_val, hℓval]
    have e1 : (pm ℚ σ).mulVec ((censusRoot G).mulVec (castVec d - (avg σ).mulVec (castVec d))) =
        (censusRoot G).mulVec ((pm ℚ σ).mulVec (castVec d - (avg σ).mulVec (castVec d))) := by
      rw [Matrix.mulVec_mulVec, pm_censusRoot, ← Matrix.mulVec_mulVec]
    rw [e1, ← Matrix.mulVec_sub, Matrix.mulVec_sub (pm ℚ σ), hpavg]
    have e : castVec d - (avg σ).mulVec (castVec d) - ((pm ℚ σ).mulVec (castVec d) -
        (avg σ).mulVec (castVec d)) = formVec G c := by
      rw [← hhg]
      have := hinvf
      rw [Matrix.mulVec_sub] at this
      linear_combination (norm := module) (-1 : ℚ) • this
    rw [e, hT3, Matrix.mulVec_smul, S_Esp hG σ p, smul_smul, Submodule.coe_smul_of_tower]
    norm_num
  -- `q = −ζ(2ℓ + ζ²ℓ + ζ⁻²ℓ)` lies in `L₀` and equals `9(1 − ζ)u`
  have hζL := zeta_mem_L0 σ hσ5
  have hζsL := zeta_symm_mem_L0 σ hσ5
  set q : Esp σ := -zetaE σ hσ5 ((2 : ℚ) • ℓ + zetaE σ hσ5 (zetaE σ hσ5 ℓ) +
    (zetaE σ hσ5).symm ((zetaE σ hσ5).symm ℓ)) with hq
  have hqL : q ∈ L0 σ hσ5 := by
    rw [hq]
    refine neg_mem (hζL _ (add_mem (add_mem ?_ (hζL _ (hζL _ hℓL))) (hζsL _ (hζsL _ hℓL))))
    have : (2 : ℚ) • ℓ = (2 : ℤ) • ℓ := by rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num
    rw [this]
    exact Submodule.smul_mem _ _ hℓL
  have hqu : q = (9 : ℤ) • (u - zetaE σ hσ5 u) := by
    apply omz_inj σ hσ5
    have h9 : ((9 : ℤ) • (u - zetaE σ hσ5 u) : Esp σ) = (9 : ℚ) • (u - zetaE σ hσ5 u) := by
      rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num
    have key : ∀ v : Esp σ, -zetaE σ hσ5 ((2 : ℚ) • v + zetaE σ hσ5 (zetaE σ hσ5 v) +
        (zetaE σ hσ5).symm ((zetaE σ hσ5).symm v)) - zetaE σ hσ5 (-zetaE σ hσ5 ((2 : ℚ) • v +
          zetaE σ hσ5 (zetaE σ hσ5 v) + (zetaE σ hσ5).symm ((zetaE σ hσ5).symm v))) =
        -zetaE σ hσ5 ((2 : ℚ) • (v - zetaE σ hσ5 v) + zetaE σ hσ5 (zetaE σ hσ5 (v - zetaE σ hσ5 v)) +
          (zetaE σ hσ5).symm ((zetaE σ hσ5).symm (v - zetaE σ hσ5 v))) := by
      intro v
      simp only [map_add, map_sub, map_neg, map_smul, LinearEquiv.apply_symm_apply,
        LinearEquiv.symm_apply_apply]
      module
    have ut' : -zetaE σ hσ5 ((2 : ℚ) • p + zetaE σ hσ5 (zetaE σ hσ5 p) +
        (zetaE σ hσ5).symm ((zetaE σ hσ5).symm p)) =
        u - (2 : ℚ) • zetaE σ hσ5 u + zetaE σ hσ5 (zetaE σ hσ5 u) := by
      rw [hp]
      exact unit_theta σ hσ5 u
    have hL : q - zetaE σ hσ5 q = (9 : ℚ) • (u - (2 : ℚ) • zetaE σ hσ5 u + zetaE σ hσ5 (zetaE σ hσ5 u)) := by
      rw [hq, key ℓ, hX, ← ut']
      simp only [map_smul, map_add]
      module
    have hR : (9 : ℚ) • (u - zetaE σ hσ5 u) - zetaE σ hσ5 ((9 : ℚ) • (u - zetaE σ hσ5 u)) =
        (9 : ℚ) • (u - (2 : ℚ) • zetaE σ hσ5 u + zetaE σ hσ5 (zetaE σ hσ5 u)) := by
      simp only [map_smul, map_sub]
      module
    rw [h9, hL, hR]
  rw [← hqu]
  exact hqL

/-! ### The Lagrangian -/

/-- `(1 − ζ)⁻¹` on `E`. -/
noncomputable def oinv (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) : Esp σ :=
  Classical.choose (omz_surj σ hσ5 x)

theorem oinv_spec (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    oinv σ hσ5 x - zetaE σ hσ5 (oinv σ hσ5 x) = x :=
  Classical.choose_spec (omz_surj σ hσ5 x)

theorem oinv_eq (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x x' : Esp σ) (h : x' - zetaE σ hσ5 x' = x) :
    oinv σ hσ5 x = x' :=
  omz_inj σ hσ5 _ _ ((oinv_spec σ hσ5 x).trans h.symm)

/-- `Λ = L₀ + (1 − ζ)N`. -/
def Lag (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (N : Submodule ℤ (Esp σ)) : Submodule ℤ (Esp σ) :=
  L0 σ hσ5 ⊔ N.map (omz σ hσ5)

/-- `(1 − ζ)(2 + ζ + ζ⁻¹) v = (2 + ζ + ζ⁻¹)(1 − ζ) v`. -/
theorem wd_eq (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (v : Esp σ) :
    wd σ hσ5 v = (2 : ℚ) • (v - zetaE σ hσ5 v) + zetaE σ hσ5 (v - zetaE σ hσ5 v) +
      (zetaE σ hσ5).symm (v - zetaE σ hσ5 v) := by
  simp only [wd, map_sub, LinearEquiv.symm_apply_apply]
  module

theorem Lag_le (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (N : Submodule ℤ (Esp σ)) (hL0N : L0 σ hσ5 ≤ N)
    (hNζ : ∀ x ∈ N, zetaE σ hσ5 x ∈ N) : Lag σ hσ5 N ≤ N := by
  apply sup_le hL0N
  rintro _ ⟨n, hn, rfl⟩
  rw [omz_apply]
  exact sub_mem hn (hNζ _ hn)

/-- **`β` is integral on `Λ`.** -/
theorem Lag_iso (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (N : Submodule ℤ (Esp σ))
    (hL0N : L0 σ hσ5 ≤ N) (hNint : N ≤ (bE σ hσ5).dualSubmodule N)
    (hNζ : ∀ x ∈ N, zetaE σ hσ5 x ∈ N) (x y : Esp σ) (hx : x ∈ Lag σ hσ5 N)
    (hy : y ∈ Lag σ hσ5 N) : ∃ k : ℤ, bE σ hσ5 (oinv σ hσ5 x) y = k := by
  have hyN : y ∈ N := Lag_le σ hσ5 N hL0N hNζ hy
  have hint : ∀ a ∈ N, ∀ b ∈ N, ∃ k : ℤ, bE σ hσ5 a b = k := by
    intro a ha b hb
    obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hNint ha b hb)
    exact ⟨k, by rw [← hk, algebraMap_int_eq, eq_intCast]⟩
  obtain ⟨ℓ, hℓ, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.mp hm
  obtain ⟨ℓ', hℓ', m', hm', rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨n', hn', rfl⟩ := Submodule.mem_map.mp hm'
  obtain ⟨lt, hlts⟩ : ∃ lt, lt - zetaE σ hσ5 lt = ℓ := ⟨_, oinv_spec σ hσ5 ℓ⟩
  have e : oinv σ hσ5 (ℓ + omz σ hσ5 n) = lt + n := by
    apply oinv_eq
    rw [map_add, omz_apply, ← hlts]
    abel
  rw [e]
  simp only [map_add, LinearMap.add_apply]
  have hℓ'N : ℓ' ∈ N := hL0N hℓ'
  have hon' : omz σ hσ5 n' ∈ N := by rw [omz_apply]; exact sub_mem hn' (hNζ _ hn')
  obtain ⟨k1, hk1⟩ := hint n hn _ hℓ'N
  obtain ⟨k4, hk4⟩ := hint n hn _ hon'
  -- `b(lt, ℓ')` by Hermitian integrality
  have hwd : wd σ hσ5 lt ∈ L0 σ hσ5 := by
    rw [wd_eq, hlts]
    refine add_mem (add_mem ?_ (zeta_mem_L0 σ hσ5 _ hℓ)) (zeta_symm_mem_L0 σ hσ5 _ hℓ)
    have : (2 : ℚ) • ℓ = (2 : ℤ) • ℓ := by rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num
    rw [this]
    exact Submodule.smul_mem _ _ hℓ
  obtain ⟨k2, hk2⟩ := herm_L0 hG σ hσ5 _ _ hwd hℓ'
  -- `b(lt, (1 − ζ) n') = −b(ζ⁻¹ ℓ, n')`
  have e3 : bE σ hσ5 lt (omz σ hσ5 n') = -bE σ hσ5 ((zetaE σ hσ5).symm ℓ) n' := by
    have : bE σ hσ5 lt (zetaE σ hσ5 n') = bE σ hσ5 ((zetaE σ hσ5).symm lt) n' := by
      rw [← bE_zeta σ hσ5 ((zetaE σ hσ5).symm lt) n', LinearEquiv.apply_symm_apply]
    rw [omz_apply, map_sub, this, ← hlts, map_sub, LinearEquiv.symm_apply_apply]
    simp only [map_sub, LinearMap.sub_apply]
    ring
  obtain ⟨k3, hk3⟩ := hint _ (hL0N (zeta_symm_mem_L0 σ hσ5 _ hℓ)) n' hn'
  refine ⟨k2 - k3 + k1 + k4, ?_⟩
  rw [e3, bE_eq_B0_wd, hk2, hk3, hk1, hk4]
  push_cast
  ring

/-- **`Λ` is its own `β`-orthogonal in `N`.** -/
theorem Lag_max (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) (hσ5 : σ ^ 5 = 1)
    (N : Submodule ℤ (Esp σ)) (hNζ : ∀ x ∈ N, zetaE σ hσ5 x ∈ N) (x : Esp σ) (hx : x ∈ N)
    (hperp : ∀ y ∈ L0 σ hσ5, ∃ k : ℤ, bE σ hσ5 (oinv σ hσ5 x) y = k) : x ∈ Lag σ hσ5 N := by
  set u := oinv σ hσ5 x with hu
  have hus := oinv_spec σ hσ5 x
  have hud : u ∈ (bE σ hσ5).dualSubmodule (L0 σ hσ5) := by
    intro y hy
    obtain ⟨k, hk⟩ := hperp y hy
    exact Submodule.mem_one.mpr ⟨k, by rw [algebraMap_int_eq, eq_intCast, hk]⟩
  have h9 := L0_dual9 hG σ hord hσ5 u hud
  rw [hus] at h9
  -- `5u = (4 + 3ζ + 2ζ² + ζ³) x ∈ N`
  set w : Esp σ := (4 : ℤ) • x + (3 : ℤ) • zetaE σ hσ5 x + (2 : ℤ) • zetaE σ hσ5 (zetaE σ hσ5 x) +
    zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x)) with hw
  have hwN : w ∈ N := by
    have h1 := hNζ _ hx
    have h2 := hNζ _ h1
    have h3 := hNζ _ h2
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ h1))
      (Submodule.smul_mem _ _ h2)) h3
  have h5u : (5 : ℤ) • u = w := by
    apply omz_inj σ hσ5
    have hs := zeta_sum σ hσ5 x
    rw [map_zsmul, ← zsmul_sub, hus, hw]
    simp only [map_add, map_zsmul]
    rw [← sub_eq_zero]
    rw [show (5 : ℤ) • x - ((4 : ℤ) • x + (3 : ℤ) • zetaE σ hσ5 x +
        (2 : ℤ) • zetaE σ hσ5 (zetaE σ hσ5 x) + zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x)) -
        ((4 : ℤ) • zetaE σ hσ5 x + (3 : ℤ) • zetaE σ hσ5 (zetaE σ hσ5 x) +
          (2 : ℤ) • zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x)) +
          zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x))))) =
        x + zetaE σ hσ5 x + zetaE σ hσ5 (zetaE σ hσ5 x) + zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x)) +
          zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x))) by module]
    exact hs
  have h5x : omz σ hσ5 w = (5 : ℤ) • x := by
    rw [← h5u, omz_apply, map_zsmul, ← zsmul_sub, hus]
  have e : x = (2 : ℤ) • omz σ hσ5 w - (9 : ℤ) • x := by
    rw [h5x, smul_smul, ← sub_smul]
    norm_num
  rw [e]
  exact sub_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨w, hwN, rfl⟩))
    (Submodule.mem_sup_left h9)

end SRG88O5O11.Struct
