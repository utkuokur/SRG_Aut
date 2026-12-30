import SRG88O5O11.StructLattice
import SRG88O5O11.CensusConfig
import SRG88O5O11.CensusFivePart

/-!
# The structure theorem, part 4: an even `ζ`-stable overlattice of `L₀` without 5-torsion

Let `Ψ = S ℤ⁸⁸` (the lattice of the vertex vectors) and `M` an even overlattice of the census
lattice whose discriminant has no 5-torsion (`Census.no_five_torsion`).  Put `Z = (Ψ + M) ∩ E` and
`L₁ = {v ∈ E : (1 − ζ) v ∈ Z}`.
* `Zl_integral`: `B₀` is integral on `Z`: `B₀(x + m, x' + m') = ⟨x, x'⟩ − ⟨m, m'⟩` (as `E ⊥ M`);
* `L0_le_L1`: `(1 − ζ) w_y = S(e_y − e_{σy}) ∈ Ψ ∩ E`;
* `L1_even`: `b(v, v) = 2 B₀(z, z) + 2 B₀(z, ζz)` for `z = (1 − ζ) v`;
* `Zl_dual`: `K Z^{#B₀} ⊆ Z` with `K = 2⁹ 3⁶`: for `w ∈ Z^#`, `T c'` (with `w = S c'`) has integral
  differences along the orbits, so it is an integer vector `d` up to an invariant vector; `S d − 9w`
  is in the census space and pairs into `ℤ/576` with `M`, because every `m ∈ M` has `576 m ≡ S d''`
  modulo `E` (`S (73 − T) S = 576` on the range of `S`);
* `L1_dual`: `K L₁^{#b} ⊆ L₁`, because `b(v, v') = B₀((1 − ζ)(2 + ζ + ζ⁻¹) v, (1 − ζ) v')` and
  `2 + ζ + ζ⁻¹` is a unit (inverse `2 + ζ² + ζ⁻²`) on `E`.
-/

namespace SRG88O5O11.Struct

open Finset Matrix
open LinearMap (BilinForm)
open SRG88O5O11.Census

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-! ### The lattices `Ψ`, `Z`, `L₁` -/

/-- The lattice `Ψ = S ℤ⁸⁸` of the vertex vectors. -/
def Psi (G : SimpleGraph (Fin 88)) [DecidableRel G.Adj] : Submodule ℤ (Fin 88 → ℚ) :=
  LinearMap.range (((censusRoot G).mulVecLin.restrictScalars ℤ).comp castVec)

/-- The overlattice `M` of the census lattice, inside `ℚ⁸⁸`. -/
def Mt (σ : G ≃g G) (M : Submodule ℤ (Space σ)) : Submodule ℤ (Fin 88 → ℚ) :=
  M.map ((Space σ).subtype.restrictScalars ℤ)

/-- `Z = (Ψ + M) ∩ E`. -/
def Zl (σ : G ≃g G) (M : Submodule ℤ (Space σ)) : Submodule ℤ (Esp σ) :=
  (Psi G ⊔ Mt σ M).comap ((Esp σ).subtype.restrictScalars ℤ)

theorem mem_Zl (σ : G ≃g G) (M : Submodule ℤ (Space σ)) (z : Esp σ) :
    z ∈ Zl σ M ↔ ∃ d : Fin 88 → ℤ, ∃ m ∈ M,
      (censusRoot G).mulVec (castVec d) + (m : Fin 88 → ℚ) = z.val := by
  rw [Zl, Submodule.mem_comap, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨d, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨d, m, hm, hxy⟩
  · rintro ⟨d, m, hm, h⟩
    exact ⟨_, LinearMap.mem_range.mpr ⟨d, rfl⟩, _, Submodule.mem_map.mpr ⟨m, hm, rfl⟩, h⟩

theorem Esp_anti (σ : G ≃g G) (z : Esp σ) : z.val ∈ antiQ σ := by
  obtain ⟨c, hc, hcz⟩ := Submodule.mem_map.mp z.2
  rw [← hcz]
  exact censusRoot_mem_antiQ σ c hc

theorem Space_inv (σ : G ≃g G) (m : Space σ) : m.val ∈ invQ σ := by
  obtain ⟨c, hc, hcm⟩ := Submodule.mem_map.mp m.2
  rw [← hcm]
  exact censusRoot_mulVec_mem σ c hc

/-- `⟨S d, S d'⟩ ∈ ℤ` for integer vectors. -/
theorem dot_Psi (hG : IsSRG88 G) (d d' : Fin 88 → ℤ) :
    ∃ n : ℤ, (censusRoot G).mulVec (castVec d) ⬝ᵥ (censusRoot G).mulVec (castVec d') = n := by
  rw [censusRoot_dot' hG]
  refine ⟨∑ x, (∑ y, censusForm G x y * d y) * d' x, ?_⟩
  push_cast
  simp only [formVec_apply, castVec_apply]

/-- **`B₀` is integral on `Z`.** -/
theorem Zl_integral (hG : IsSRG88 G) (σ : G ≃g G) (M : Submodule ℤ (Space σ))
    (hM : M ≤ (form σ).dualSubmodule M) (z z' : Esp σ) (hz : z ∈ Zl σ M) (hz' : z' ∈ Zl σ M) :
    ∃ n : ℤ, B0 σ z z' = n := by
  obtain ⟨d, m, hm, h⟩ := (mem_Zl σ M z).mp hz
  obtain ⟨d', m', hm', h'⟩ := (mem_Zl σ M z').mp hz'
  have h1 : z.val ⬝ᵥ (m' : Fin 88 → ℚ) = 0 := dot_anti_inv σ _ _ (Esp_anti σ z) (Space_inv σ m')
  have h2 : (m : Fin 88 → ℚ) ⬝ᵥ z'.val = 0 := by
    rw [dotProduct_comm]
    exact dot_anti_inv σ _ _ (Esp_anti σ z') (Space_inv σ m)
  obtain ⟨n, hn⟩ := dot_Psi hG d d'
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hM hm m' hm')
  rw [form_apply, algebraMap_int_eq, eq_intCast] at hk
  refine ⟨n - k, ?_⟩
  rw [B0_apply]
  have e1 : z.val ⬝ᵥ z'.val = z.val ⬝ᵥ (censusRoot G).mulVec (castVec d') := by
    rw [← h', dotProduct_add, h1, add_zero]
  have e2 : (m : Fin 88 → ℚ) ⬝ᵥ (censusRoot G).mulVec (castVec d') =
      -((m : Fin 88 → ℚ) ⬝ᵥ (m' : Fin 88 → ℚ)) := by
    have : (censusRoot G).mulVec (castVec d') = z'.val - (m' : Fin 88 → ℚ) := by
      rw [← h']
      abel
    rw [this, dotProduct_sub, h2, zero_sub]
  rw [e1, ← h, add_dotProduct, e2, hn, ← hk]
  push_cast
  ring

omit [DecidableRel G.Adj] in
theorem pm_castVec (σ : G ≃g G) (d : Fin 88 → ℤ) :
    (pm ℚ σ).mulVec (castVec d) = castVec (fun y => d (σ.symm y)) := by
  funext y
  have h := pm_mulVec σ (castVec d) (σ.symm y)
  rw [RelIso.apply_symm_apply] at h
  rw [h]
  rfl

/-- `Z` is `ζ`-stable. -/
theorem zeta_mem_Zl (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ)) (z : Esp σ)
    (hz : z ∈ Zl σ M) : zetaE σ hσ5 z ∈ Zl σ M := by
  obtain ⟨d, m, hm, h⟩ := (mem_Zl σ M z).mp hz
  refine (mem_Zl σ M _).mpr ⟨fun y => d (σ.symm y), m, hm, ?_⟩
  rw [zetaE_val, ← h, Matrix.mulVec_add, Matrix.mulVec_mulVec, pm_censusRoot, ← Matrix.mulVec_mulVec,
    pm_castVec, pm_mulVec_of_inv σ _ (Space_inv σ m)]

/-- `1 − ζ` on `E`, over `ℤ`. -/
def omz (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : Esp σ →ₗ[ℤ] Esp σ :=
  (LinearMap.id - (zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ)).restrictScalars ℤ

theorem omz_apply (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (v : Esp σ) : omz σ hσ5 v = v - zetaE σ hσ5 v := rfl

/-- `L₁ = {v ∈ E : (1 − ζ) v ∈ Z}`. -/
def L1 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ)) : Submodule ℤ (Esp σ) :=
  (Zl σ M).comap (omz σ hσ5)

theorem mem_L1 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ)) (v : Esp σ) :
    v ∈ L1 σ hσ5 M ↔ v - zetaE σ hσ5 v ∈ Zl σ M := Iff.rfl

theorem zeta_mem_L1 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ)) (v : Esp σ)
    (hv : v ∈ L1 σ hσ5 M) : zetaE σ hσ5 v ∈ L1 σ hσ5 M := by
  rw [mem_L1] at hv ⊢
  rw [← map_sub]
  exact zeta_mem_Zl σ hσ5 M _ hv

/-- `(1 − ζ) w_y = S(e_y − e_{σy})`. -/
theorem sub_wv_val (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (y : Fin 88) :
    (wv σ hσ5 y - zetaE σ hσ5 (wv σ hσ5 y)).val =
      (censusRoot G).mulVec (castVec (Pi.single y 1 - Pi.single (σ y) 1)) := by
  rw [zeta_wv, Submodule.coe_sub, wv_val, wv_val]
  have ha : (avg σ).mulVec (Pi.single (σ y) 1) = (avg σ).mulVec (Pi.single y (1 : ℚ)) := by
    rw [← pm_single, Matrix.mulVec_mulVec, avg_mul_pm σ hσ5]
  have hc : castVec (Pi.single y 1 - Pi.single (σ y) 1) =
      (Pi.single y (1 : ℚ) - Pi.single (σ y) 1) := by
    funext x
    simp only [castVec_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [ha, hc, ← Matrix.mulVec_sub]
  congr 1
  abel

theorem sub_wv_mem_Zl (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ)) (y : Fin 88) :
    wv σ hσ5 y - zetaE σ hσ5 (wv σ hσ5 y) ∈ Zl σ M := by
  rw [mem_Zl]
  refine ⟨Pi.single y 1 - Pi.single (σ y) 1, 0, M.zero_mem, ?_⟩
  rw [sub_wv_val, Submodule.coe_zero, add_zero]

/-- **`L₀ ⊆ L₁`.** -/
theorem L0_le_L1 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ)) :
    L0 σ hσ5 ≤ L1 σ hσ5 M := by
  rw [L0, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  exact (mem_L1 σ hσ5 M _).mpr (sub_wv_mem_Zl σ hσ5 M y)

/-! ### Identities on `E` -/

theorem B0_zeta_left (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ) :
    B0 σ (zetaE σ hσ5 x) y = B0 σ x ((zetaE σ hσ5).symm y) :=
  (B0_zeta_symm σ hσ5 x y).symm

theorem B0_zeta_symm_left (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ) :
    B0 σ ((zetaE σ hσ5).symm x) y = B0 σ x (zetaE σ hσ5 y) := by
  rw [← B0_zeta σ hσ5, LinearEquiv.apply_symm_apply]

/-- `Σ_j ζ^j y = 0`, written with `ζ⁻¹`. -/
theorem rel5 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (y : Esp σ) :
    y + zetaE σ hσ5 y + zetaE σ hσ5 (zetaE σ hσ5 y) +
      (zetaE σ hσ5).symm ((zetaE σ hσ5).symm y) + (zetaE σ hσ5).symm y = 0 := by
  set Z := (zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ) with hZ
  have hs := sum_zeta_pow σ hσ5 y
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_apply_eq_self]
    at hs
  have h1 : zetaE σ hσ5 y = (Z ^ 1) y := by rw [pow_one]; rfl
  have h2 : zetaE σ hσ5 (zetaE σ hσ5 y) = (Z ^ 2) y := by rw [pow_two, mul_apply_eq_comp]; rfl
  have h4 : (zetaE σ hσ5).symm y = (Z ^ 4) y := rfl
  have h5 : ∀ v, (Z ^ 5) v = v := fun v => by
    have := zetaL_pow_five σ hσ5
    change (zetaL σ hσ5 ^ 5) v = v
    rw [this]
    rfl
  have h3 : (zetaE σ hσ5).symm ((zetaE σ hσ5).symm y) = (Z ^ 3) y := by
    rw [h4, zeta_symm_eq, ← mul_apply_eq_comp, ← pow_add,
      show 4 + 4 = 5 + 3 by rfl, pow_add, mul_apply_eq_comp, h5]
  rw [h2, h3, h4, h1]
  rw [← hs]

theorem B0_rel5 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Esp σ) :
    B0 σ x y + B0 σ x (zetaE σ hσ5 y) + B0 σ x (zetaE σ hσ5 (zetaE σ hσ5 y)) +
      B0 σ x ((zetaE σ hσ5).symm ((zetaE σ hσ5).symm y)) + B0 σ x ((zetaE σ hσ5).symm y) = 0 := by
  have := congrArg (B0 σ x) (rel5 σ hσ5 y)
  simp only [map_add, map_zero] at this
  exact this

/-- `b(v, v) = 2 B₀(z, z) + 2 B₀(z, ζz)` for `z = (1 − ζ) v`. -/
theorem bE_self_omz (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (v : Esp σ) :
    bE σ hσ5 v v = 2 * B0 σ (v - zetaE σ hσ5 v) (v - zetaE σ hσ5 v) +
      2 * B0 σ (v - zetaE σ hσ5 v) (zetaE σ hσ5 (v - zetaE σ hσ5 v)) := by
  have hr := B0_rel5 σ hσ5 v v
  have t1 : B0 σ (zetaE σ hσ5 v) v = B0 σ v (zetaE σ hσ5 v) := (B0_symm σ).eq _ _
  have t2 : B0 σ v ((zetaE σ hσ5).symm v) = B0 σ v (zetaE σ hσ5 v) := by
    rw [B0_zeta_symm, t1]
  have t3 : B0 σ v ((zetaE σ hσ5).symm ((zetaE σ hσ5).symm v)) =
      B0 σ v (zetaE σ hσ5 (zetaE σ hσ5 v)) := by
    rw [B0_zeta_symm, ← B0_zeta σ hσ5, LinearEquiv.apply_symm_apply]
    exact (B0_symm σ).eq _ _
  have t4 : B0 σ (zetaE σ hσ5 v) (zetaE σ hσ5 v) = B0 σ v v := B0_zeta σ hσ5 v v
  have t5 : B0 σ (zetaE σ hσ5 v) (zetaE σ hσ5 (zetaE σ hσ5 v)) = B0 σ v (zetaE σ hσ5 v) :=
    B0_zeta σ hσ5 v (zetaE σ hσ5 v)
  rw [t2, t3] at hr
  rw [bE_apply, t2]
  simp only [map_sub, LinearMap.sub_apply]
  rw [t1, t4, t5]
  linear_combination hr

/-- **`L₁` is even.** -/
theorem L1_even (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ))
    (hM : M ≤ (form σ).dualSubmodule M) :
    IntegralLattices.EvenExtension.EvenOn (bE σ hσ5) (L1 σ hσ5 M) := by
  intro v hv
  have hz : v - zetaE σ hσ5 v ∈ Zl σ M := (mem_L1 σ hσ5 M v).mp hv
  obtain ⟨n1, h1⟩ := Zl_integral hG σ M hM _ _ hz hz
  obtain ⟨n2, h2⟩ := Zl_integral hG σ M hM _ _ hz (zeta_mem_Zl σ hσ5 M _ hz)
  refine ⟨n1 + n2, ?_⟩
  rw [bE_self_omz, h1, h2]
  push_cast
  ring

/-- **`L₁` is integral** (polarization of `L1_even`). -/
theorem L1_integral (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ))
    (hM : M ≤ (form σ).dualSubmodule M) :
    L1 σ hσ5 M ≤ (bE σ hσ5).dualSubmodule (L1 σ hσ5 M) := by
  intro x hx y hy
  have he := L1_even hG σ hσ5 M hM
  obtain ⟨a, ha⟩ := he _ (add_mem hx hy)
  obtain ⟨b, hb⟩ := he _ hx
  obtain ⟨c, hc⟩ := he _ hy
  refine Submodule.mem_one.mpr ⟨a - b - c, ?_⟩
  have hs : bE σ hσ5 y x = bE σ hσ5 x y := (bE_symm σ hσ5).eq _ _
  simp only [map_add, LinearMap.add_apply] at ha
  rw [hs] at ha
  simp only [algebraMap_int_eq, eq_intCast]
  push_cast
  linear_combination (-1 / 2 : ℚ) * ha + (1 / 2 : ℚ) * hb + (1 / 2 : ℚ) * hc

/-! ### Orbits through a labelling -/

omit [DecidableRel G.Adj] in
theorem sum_range_five (g : ZMod 5 → ℚ) : ∑ j ∈ range 5, g j = ∑ c, g c := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective (fun i : Fin 5 => ((i : ℕ) : ZMod 5)) ⟨?_, ?_⟩ _ _ fun _ => rfl
  · intro i j hij
    have h := congrArg ZMod.val hij
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h
    exact Fin.ext h
  · intro c
    exact ⟨⟨c.val, ZMod.val_lt c⟩, ZMod.natCast_zmod_val c⟩

omit [DecidableRel G.Adj] in
theorem lab_pm_pow_apply_pt {σ : G ≃g G} (L : Labelling σ) (j : ℕ) (v : Fin 88 → ℚ) (t : Fin 17) (a : ZMod 5) :
    (pm ℚ σ ^ j).mulVec v (L.pt t a) = v (L.pt t (a - j)) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have h := pm_mulVec σ ((pm ℚ σ ^ j).mulVec v) (L.pt t (a - 1))
    rw [L.apply_pt, sub_add_cancel] at h
    rw [h, ih]
    congr 2
    push_cast
    ring

omit [DecidableRel G.Adj] in
theorem lab_avg_apply_pt {σ : G ≃g G} (L : Labelling σ) (v : Fin 88 → ℚ) (t : Fin 17) (a : ZMod 5) :
    (avg σ).mulVec v (L.pt t a) = (1 / 5 : ℚ) * ∑ c : ZMod 5, v (L.pt t c) := by
  rw [avg, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  simp only [lab_pm_pow_apply_pt L]
  rw [sum_range_five (fun j => v (L.pt t (a - j)))]
  exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun _ => rfl

omit [DecidableRel G.Adj] in
theorem pm_pow_apply_fixed (σ : G ≃g G) (j : ℕ) (v : Fin 88 → ℚ) (x : Fin 88) (hx : σ x = x) :
    (pm ℚ σ ^ j).mulVec v x = v x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have h := pm_mulVec σ ((pm ℚ σ ^ j).mulVec v) x
    rw [hx] at h
    rw [h, ih]

omit [DecidableRel G.Adj] in
theorem avg_apply_fixed (σ : G ≃g G) (v : Fin 88 → ℚ) (x : Fin 88) (hx : σ x = x) :
    (avg σ).mulVec v x = v x := by
  rw [avg, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  simp only [pm_pow_apply_fixed σ _ v x hx, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

omit [DecidableRel G.Adj] in
/-- **Integration along the orbits.**  A vector with integral differences `g y − g(σy)` is an
integer vector up to an invariant vector. -/
theorem lab_integrate {σ : G ≃g G} (L : Labelling σ) (g : Fin 88 → ℚ) (hint : ∀ y, ∃ n : ℤ, g y - g (σ y) = n) :
    ∃ d : Fin 88 → ℤ, castVec d - g ∈ invQ σ := by
  have key : ∀ (t : Fin 17) (k : ℕ), ∃ n : ℤ, g (L.pt t k) - g (L.pt t 0) = n := by
    intro t k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := hint (L.pt t k)
      rw [L.apply_pt] at hm
      refine ⟨n - m, ?_⟩
      push_cast
      rw [← hn, ← hm]
      ring
  choose N hN using key
  let d : Fin 88 → ℤ := fun y => match L.e.symm y with
    | Sum.inl _ => 0
    | Sum.inr (t, a) => N t a.val
  refine ⟨d, ?_⟩
  intro x
  obtain ⟨p, rfl⟩ := L.e.surjective x
  rcases p with i | ⟨t, a⟩
  · rw [L.fix i]
  · change (castVec d - g) (σ (L.pt t a)) = (castVec d - g) (L.pt t a)
    rw [L.apply_pt]
    have h1 := hN t (a + 1).val
    have h2 := hN t a.val
    rw [ZMod.natCast_zmod_val] at h1 h2
    simp only [Labelling.pt] at h1 h2
    simp only [Pi.sub_apply, castVec_apply, d, Labelling.pt, Equiv.symm_apply_apply]
    linarith

omit [DecidableRel G.Adj] in
/-- **Lifting an invariant vector through `avg`.** -/
theorem lab_avg_lift {σ : G ≃g G} (L : Labelling σ) (b : Fin 88 → ℚ) (hb : b ∈ invQ σ) (hfix : ∀ i, ∃ n : ℤ, b (L.fx i) = n)
    (horb : ∀ t, ∃ n : ℤ, ∑ c, b (L.pt t c) = n) : ∃ d : Fin 88 → ℤ, castVec d - b ∈ antiQ σ := by
  choose nf hnf using hfix
  choose no hno using horb
  let d : Fin 88 → ℤ := fun y => match L.e.symm y with
    | Sum.inl i => nf i
    | Sum.inr (t, a) => if a = 0 then no t else 0
  refine ⟨d, ?_⟩
  rw [mem_antiQ, Matrix.mulVec_sub, avg_mulVec_of_inv σ b hb, sub_eq_zero]
  funext x
  obtain ⟨p, rfl⟩ := L.e.surjective x
  rcases p with i | ⟨t, a⟩
  · change (avg σ).mulVec (castVec d) (L.fx i) = b (L.fx i)
    rw [avg_apply_fixed σ _ _ (L.apply_fx i), castVec_apply, hnf i]
    simp only [d, Labelling.fx, Equiv.symm_apply_apply]
  · change (avg σ).mulVec (castVec d) (L.pt t a) = b (L.pt t a)
    rw [lab_avg_apply_pt L, ← avg_mulVec_of_inv σ b hb, lab_avg_apply_pt L, hno t]
    congr 1
    simp only [castVec_apply, d, Labelling.pt, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single (0 : ZMod 5)]
    · simp
    · intro c _ hc
      simp [hc]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! ### The dual of `Z` -/

theorem censusRoot_transpose : (censusRoot G)ᵀ = censusRoot G := by
  ext x y
  rw [Matrix.transpose_apply, censusRoot_apply, censusRoot_apply, censusForm_symm]

theorem censusRoot_dot_swap (c d : Fin 88 → ℚ) :
    (censusRoot G).mulVec c ⬝ᵥ d = c ⬝ᵥ (censusRoot G).mulVec d := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, censusRoot_transpose]

theorem formVec_dot_swap (c d : Fin 88 → ℚ) : formVec G c ⬝ᵥ d = c ⬝ᵥ formVec G d := by
  simp only [dotProduct, formVec_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [censusForm_symm]
  ring

/-- `S (T c) = 9 S c + 5 Σ c`. -/
theorem censusRoot_formVec_gen (hG : IsSRG88 G) (c : Fin 88 → ℚ) (z : Fin 88) :
    (censusRoot G).mulVec (formVec G c) z = 9 * (censusRoot G).mulVec c z + 5 * ∑ y, c y := by
  rw [censusRoot_mulVec_apply, censusRoot_mulVec_apply, formVec_formVec hG, sum_formVec hG]
  ring

/-- **`576 m ≡ S d (mod E)`** for `m` in the dual of the census lattice. -/
theorem lift576 (hG : IsSRG88 G) (σ : G ≃g G) (L : Labelling σ) (m : Space σ)
    (hm : ∀ u ∈ lattice σ, ∃ n : ℤ, form σ m u = n) :
    ∃ d : Fin 88 → ℤ, (censusRoot G).mulVec (castVec d) - (576 : ℚ) • m.val ∈ Esp σ := by
  obtain ⟨h, hh, hhm⟩ := Submodule.mem_map.mp m.2
  have hhm' : (censusRoot G).mulVec h = m.val := hhm
  set a := formVec G h with ha
  set b := (73 : ℚ) • a - formVec G a with hb
  have hSb : (censusRoot G).mulVec b = (576 : ℚ) • m.val := by
    funext z
    rw [hb, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, ha, censusRoot_formVec_gen hG, censusRoot_formVec_gen hG,
      censusRoot_formVec_gen hG, sum_formVec hG, ← hhm']
    ring
  have hainv : a ∈ invQ σ := fun x => formVec_map σ h hh x
  have hbinv : b ∈ invQ σ := by
    intro x
    rw [hb, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hainv x,
      formVec_map σ a hainv x]
  -- integrality of `b` against invariant integer vectors
  have hint : ∀ u : Fin 88 → ℤ, (∀ y, u (σ y) = u y) → ∃ n : ℤ, b ⬝ᵥ castVec u = n := by
    intro u hu
    set u' : Fin 88 → ℤ := fun y => 73 * u y - ∑ x, censusForm G y x * u x with hu'
    have hu'inv : ∀ y, u' (σ y) = u' y := by
      intro y
      have := formVec_map σ (castVec u) (fun x => by rw [castVec_apply, castVec_apply, hu x]) y
      simp only [formVec_apply, castVec_apply] at this
      simp only [hu', hu y]
      exact_mod_cast congrArg (73 * (u y : ℚ) - ·) this
    have hcu' : castVec u' = (73 : ℚ) • castVec u - formVec G (castVec u) := by
      funext y
      simp only [hu', castVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, formVec_apply]
      push_cast
      ring
    have e : b ⬝ᵥ castVec u = a ⬝ᵥ castVec u' := by
      rw [hcu', dotProduct_sub, dotProduct_smul, hb, sub_dotProduct, smul_dotProduct,
        formVec_dot_swap a (castVec u)]
    have e2 : a ⬝ᵥ castVec u' = form σ m (toSpace σ ⟨u', hu'inv⟩) := by
      rw [form_apply, ha, ← Labelling.censusRoot_mulVec_mulVec hG, hhm', censusRoot_dot_swap]
      rfl
    obtain ⟨n, hn⟩ := hm _ ⟨⟨u', hu'inv⟩, rfl⟩
    exact ⟨n, by rw [e, e2, hn]⟩
  have hfix : ∀ i, ∃ n : ℤ, b (L.fx i) = n := by
    intro i
    obtain ⟨n, hn⟩ := hint (Pi.single (L.fx i) 1) (fun y => by
      have := L.single_inv i y
      simp only [Finset.mem_singleton] at this
      by_cases hy : y = L.fx i
      · rw [hy, L.apply_fx]
      · have h2 : σ y ≠ L.fx i := fun h => hy (this.mp h)
        rw [Pi.single_eq_of_ne h2, Pi.single_eq_of_ne hy])
    refine ⟨n, ?_⟩
    rw [← hn, dotProduct]
    rw [Finset.sum_eq_single (L.fx i)]
    · simp [castVec_apply]
    · intro y _ hy
      simp [castVec_apply, Pi.single_eq_of_ne hy]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have horb : ∀ t, ∃ n : ℤ, ∑ c, b (L.pt t c) = n := by
    intro t
    obtain ⟨n, hn⟩ := hint (fun y => if y ∈ L.orbS t then 1 else 0) (fun y => by
      simp only [L.orbS_inv t y])
    refine ⟨n, ?_⟩
    rw [← hn, dotProduct]
    simp only [castVec_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Labelling.orbS,
      Finset.sum_image fun a _ c _ h => L.pt_injective t h]
  obtain ⟨d, hd⟩ := lab_avg_lift L b hbinv hfix horb
  refine ⟨d, ?_⟩
  rw [← hSb, ← Matrix.mulVec_sub]
  exact Submodule.mem_map.mpr ⟨_, hd, rfl⟩

/-- **`K Z^{#B₀} ⊆ Z`, `K = 2⁹ 3⁶`.** -/
theorem Zl_dual (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (L : Labelling σ)
    (M : Submodule ℤ (Space σ)) (hLM : lattice σ ≤ M) (hM : M ≤ (form σ).dualSubmodule M)
    (h72 : ∀ y ∈ (form σ).dualSubmodule M, (72 : ℤ) • y ∈ M) (w : Esp σ)
    (hw : ∀ z ∈ Zl σ M, ∃ n : ℤ, B0 σ w z = n) : (373248 : ℤ) • w ∈ Zl σ M := by
  obtain ⟨c', hc', hw'⟩ := Submodule.mem_map.mp w.2
  have hw'' : (censusRoot G).mulVec c' = w.val := hw'
  set g := formVec G c' with hgdef
  have hg : ∀ y, ∃ n : ℤ, g y - g (σ y) = n := by
    intro y
    obtain ⟨n, hn⟩ := hw _ (sub_wv_mem_Zl σ hσ5 M y)
    refine ⟨n, ?_⟩
    rw [← hn, map_sub, zeta_wv, B0_wv hG σ hσ5 c' hc' y w hw''.symm,
      B0_wv hG σ hσ5 c' hc' (σ y) w hw''.symm]
  obtain ⟨d, hd⟩ := lab_integrate L g hg
  set m0v := (censusRoot G).mulVec (castVec d - g) with hm0v
  have hm0mem : m0v ∈ Space σ := Submodule.mem_map.mpr ⟨_, hd, rfl⟩
  set m0 : Space σ := ⟨m0v, hm0mem⟩ with hm0
  have hSg : (censusRoot G).mulVec g = (9 : ℚ) • w.val := by
    rw [hgdef, censusRoot_formVec hG c' (sum_eq_zero_of_mem_antiQ σ c' hc'), hw'']
  have hx : (censusRoot G).mulVec (castVec d) = (9 : ℚ) • w.val + m0v := by
    rw [hm0v, Matrix.mulVec_sub, hSg]
    abel
  have hdual : (576 : ℤ) • m0 ∈ (form σ).dualSubmodule M := by
    intro m hm
    obtain ⟨d'', hd''⟩ := lift576 hG σ L m (fun u hu => by
      obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hM hm u (hLM hu))
      exact ⟨n, by rw [← hn, algebraMap_int_eq, eq_intCast]⟩)
    set z'' : Esp σ := ⟨_, hd''⟩ with hz''
    have hz''mem : z'' ∈ Zl σ M := by
      refine (mem_Zl σ M _).mpr ⟨d'', -((576 : ℤ) • m), M.neg_mem (M.smul_mem _ hm), ?_⟩
      rw [hz'', Submodule.coe_neg, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ]
      push_cast
      abel
    obtain ⟨n1, hn1⟩ := hw _ hz''mem
    obtain ⟨n2, hn2⟩ := dot_Psi hG d d''
    have hwm : w.val ⬝ᵥ (m : Fin 88 → ℚ) = 0 := dot_anti_inv σ _ _ (Esp_anti σ w) (Space_inv σ m)
    have hmz : m0v ⬝ᵥ z''.val = 0 := by
      rw [dotProduct_comm]
      exact dot_anti_inv σ _ _ (Esp_anti σ z'') (censusRoot_mulVec_mem σ _ hd)
    have e1 : w.val ⬝ᵥ (censusRoot G).mulVec (castVec d'') = n1 := by
      rw [← hn1, B0_apply, hz'']
      change _ = w.val ⬝ᵥ ((censusRoot G).mulVec (castVec d'') - (576 : ℚ) • (m : Fin 88 → ℚ))
      rw [dotProduct_sub, dotProduct_smul, hwm, smul_zero, sub_zero]
    have e2 : (censusRoot G).mulVec (castVec d'') = z''.val + (576 : ℚ) • (m : Fin 88 → ℚ) := by
      rw [hz'']
      change _ = ((censusRoot G).mulVec (castVec d'') - (576 : ℚ) • (m : Fin 88 → ℚ)) + _
      abel
    have e3 : (576 : ℚ) * (m0v ⬝ᵥ (m : Fin 88 → ℚ)) = n2 - 9 * n1 := by
      rw [← hn2, hx, add_dotProduct, smul_dotProduct, e1, e2, dotProduct_add, hmz, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    refine Submodule.mem_one.mpr ⟨n2 - 9 * n1, ?_⟩
    rw [algebraMap_int_eq, eq_intCast, form_apply, Submodule.coe_smul_of_tower,
      ← Int.cast_smul_eq_zsmul ℚ, smul_dotProduct, smul_eq_mul]
    push_cast
    rw [← e3]
  have hM0 : (41472 : ℤ) • m0 ∈ M := by
    have := h72 _ hdual
    rwa [smul_smul] at this
  rw [mem_Zl]
  refine ⟨(41472 : ℤ) • d, -((41472 : ℤ) • m0), M.neg_mem hM0, ?_⟩
  rw [map_zsmul, Submodule.coe_neg, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
    Matrix.mulVec_smul, hx]
  change (41472 : ℚ) • ((9 : ℚ) • w.val + m0v) + -((41472 : ℚ) • m0v) = (373248 : ℚ) • w.val
  rw [smul_add, smul_smul]
  norm_num

/-! ### From `Z` to `L₁` -/

theorem zeta_five (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x)))) = x := by
  have h5 : ((zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ) ^ 5) x = x := by
    change (zetaL σ hσ5 ^ 5) x = x
    rw [zetaL_pow_five]
    rfl
  simpa only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, LinearEquiv.coe_coe] using h5

theorem zeta3 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 x)) = (zetaE σ hσ5).symm ((zetaE σ hσ5).symm x) := by
  apply (zetaE σ hσ5).injective
  apply (zetaE σ hσ5).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, zeta_five]

theorem zeta_symm3 (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x : Esp σ) :
    (zetaE σ hσ5).symm ((zetaE σ hσ5).symm ((zetaE σ hσ5).symm x)) = zetaE σ hσ5 (zetaE σ hσ5 x) := by
  rw [← zeta3]
  simp only [LinearEquiv.apply_symm_apply]

theorem zeta_symm_mem_Zl (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (M : Submodule ℤ (Space σ)) (z : Esp σ)
    (hz : z ∈ Zl σ M) : (zetaE σ hσ5).symm z ∈ Zl σ M := by
  have e : (zetaE σ hσ5).symm z = zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 (zetaE σ hσ5 z))) := by
    rw [zeta3, LinearEquiv.symm_apply_apply]
  rw [e]
  exact zeta_mem_Zl σ hσ5 M _ (zeta_mem_Zl σ hσ5 M _ (zeta_mem_Zl σ hσ5 M _ (zeta_mem_Zl σ hσ5 M _ hz)))

/-- `(1 − ζ)(2 + ζ + ζ⁻¹) v`. -/
def wd (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (v : Esp σ) : Esp σ :=
  v - zetaE σ hσ5 v + (zetaE σ hσ5).symm v - zetaE σ hσ5 (zetaE σ hσ5 v)

/-- `(2 + ζ² + ζ⁻²)(1 − ζ)(2 + ζ + ζ⁻¹) = 1 − ζ`. -/
theorem omz_wd (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (v : Esp σ) :
    v - zetaE σ hσ5 v = wd σ hσ5 v + wd σ hσ5 v + zetaE σ hσ5 (zetaE σ hσ5 (wd σ hσ5 v)) +
      (zetaE σ hσ5).symm ((zetaE σ hσ5).symm (wd σ hσ5 v)) := by
  simp only [wd, map_add, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
    zeta3, zeta_symm3]
  abel

/-- `b(v, v') = B₀((1 − ζ)(2 + ζ + ζ⁻¹) v, (1 − ζ) v')`. -/
theorem bE_eq_B0_wd (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (v v' : Esp σ) :
    bE σ hσ5 v v' = B0 σ (wd σ hσ5 v) (v' - zetaE σ hσ5 v') := by
  have hr := B0_rel5 σ hσ5 v v'
  rw [bE_apply]
  simp only [wd, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, B0_zeta_left,
    B0_zeta_symm_left, LinearEquiv.symm_apply_apply]
  linear_combination hr

theorem omz_surj (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (z : Esp σ) : ∃ v, v - zetaE σ hσ5 v = z := by
  have hinj : Function.Injective
      ((LinearMap.id : Esp σ →ₗ[ℚ] Esp σ) - (zetaE σ hσ5 : Esp σ →ₗ[ℚ] Esp σ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply zeta_nofix σ hσ5
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe] at hx
    exact (sub_eq_zero.mp hx).symm
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hinj) z
  exact ⟨v, hv⟩

/-- **`K L₁^{#b} ⊆ L₁`, `K = 2⁹ 3⁶`.** -/
theorem L1_dual (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (L : Labelling σ)
    (M : Submodule ℤ (Space σ)) (hLM : lattice σ ≤ M) (hM : M ≤ (form σ).dualSubmodule M)
    (h72 : ∀ y ∈ (form σ).dualSubmodule M, (72 : ℤ) • y ∈ M) (v : Esp σ)
    (hv : v ∈ (bE σ hσ5).dualSubmodule (L1 σ hσ5 M)) : (373248 : ℤ) • v ∈ L1 σ hσ5 M := by
  have hw : ∀ z ∈ Zl σ M, ∃ n : ℤ, B0 σ (wd σ hσ5 v) z = n := by
    intro z hz
    obtain ⟨v', hv'⟩ := omz_surj σ hσ5 z
    have hv'L : v' ∈ L1 σ hσ5 M := (mem_L1 σ hσ5 M v').mpr (hv' ▸ hz)
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hv v' hv'L)
    refine ⟨n, ?_⟩
    rw [← hv', ← bE_eq_B0_wd, ← hn, algebraMap_int_eq, eq_intCast]
  have hK := Zl_dual hG σ hσ5 L M hLM hM h72 _ hw
  rw [mem_L1]
  have e : (373248 : ℤ) • v - zetaE σ hσ5 ((373248 : ℤ) • v) = (373248 : ℤ) • (v - zetaE σ hσ5 v) := by
    rw [map_zsmul, zsmul_sub]
  have e2 : zetaE σ hσ5 (zetaE σ hσ5 ((373248 : ℤ) • wd σ hσ5 v)) =
      (373248 : ℤ) • zetaE σ hσ5 (zetaE σ hσ5 (wd σ hσ5 v)) := by
    rw [map_zsmul, map_zsmul]
  have e3 : (zetaE σ hσ5).symm ((zetaE σ hσ5).symm ((373248 : ℤ) • wd σ hσ5 v)) =
      (373248 : ℤ) • (zetaE σ hσ5).symm ((zetaE σ hσ5).symm (wd σ hσ5 v)) := by
    rw [map_zsmul, map_zsmul]
  rw [e, omz_wd, zsmul_add, zsmul_add, zsmul_add, ← e2, ← e3]
  exact add_mem (add_mem (add_mem hK hK) (zeta_mem_Zl σ hσ5 M _ (zeta_mem_Zl σ hσ5 M _ hK)))
    (zeta_symm_mem_Zl σ hσ5 M _ (zeta_symm_mem_Zl σ hσ5 M _ hK))

/-- **`9 L₁^{#b} ⊆ L₁`**: the discriminant group of `L₁` is a 3-group killed by 9. -/
theorem L1_dual9 (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (L : Labelling σ)
    (M : Submodule ℤ (Space σ)) (hLM : lattice σ ≤ M) (hM : M ≤ (form σ).dualSubmodule M)
    (h72 : ∀ y ∈ (form σ).dualSubmodule M, (72 : ℤ) • y ∈ M) (v : Esp σ)
    (hv : v ∈ (bE σ hσ5).dualSubmodule (L1 σ hσ5 M)) : (9 : ℤ) • v ∈ L1 σ hσ5 M := by
  have h1 := L1_dual hG σ hσ5 L M hLM hM h72 v hv
  have hv0 : v ∈ (bE σ hσ5).dualSubmodule (L0 σ hσ5) := fun y hy => hv y (L0_le_L1 σ hσ5 M hy)
  have h2 : (45 : ℤ) • v ∈ L1 σ hσ5 M := L0_le_L1 σ hσ5 M (dual_L0 hG σ hσ5 v hv0)
  have e : (9 : ℤ) • v = (3 : ℤ) • ((373248 : ℤ) • v) - (24883 : ℤ) • ((45 : ℤ) • v) := by
    rw [smul_smul, smul_smul, ← sub_smul]
    norm_num
  rw [e]
  exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

open IntegralLattices.DiscriminantGroup in
/-- The census input in the form used here: `72 M^# ⊆ M`. -/
theorem dual72 (σ : G ≃g G) (M : Submodule ℤ (Space σ))
    (h360 : ∀ q : Disc (form σ) M, (360 : ℤ) • q = 0)
    (h5 : ¬∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0) (y : Space σ)
    (hy : y ∈ (form σ).dualSubmodule M) : (72 : ℤ) • y ∈ M := by
  set y' : (form σ).dualSubmodule M := ⟨y, hy⟩
  have hq : classOf (form σ) M ((72 : ℤ) • y') = 0 := by
    by_contra hne
    apply h5
    refine ⟨_, hne, ?_⟩
    rw [← map_zsmul, smul_smul, map_zsmul]
    exact h360 _
  exact (classOf_zero_iff (form σ) M _).mp hq

end SRG88O5O11.Struct
