import IntegralLattices.RootOverlatticeTransport
import IntegralLattices.SignedPerm

/-! Even unimodular overlattices of `D_16`. Inside `Fin 16 → ℚ` with the dot
form, the dual of `D_16` consists of the all-integer and the all-half-integer
vectors. An even overlattice `Λ` of `D_16` inside the dual meets the integer
vectors only in `D_16` (an odd coordinate sum gives an odd norm), and any two
half-integer vectors of `Λ` differ by an element of `D_16`; if `Λ` is moreover
self-dual it must contain a half-integer vector (otherwise the all-halves
vector `h` would lie in `Λ* = Λ = D_16`). Every half-integer vector is congruent
modulo `D_16` to `h` or to `h' = h - e₀`, so `Λ` is one of the two lattices
`D16⁺ = D_16 ⊔ ℤ h` and `D_16 ⊔ ℤ h'`; both are even and self-dual, being
exchanged by the sign change of one coordinate. Signed permutations map the
two lattices to the two lattices, and those with an even number of minus signs
preserve `D16⁺`. Transport: an even self-dual lattice containing a full-rank
sublattice with the exact `D_16` Cartan model is carried by a rational
isometry onto one of these two lattices.
-/

namespace IntegralLattices.D16Overlattice

open LinearMap (BilinForm)
open RootLatticeD RootLatticeFinite DSimpleRoots IntegralGramCoordinates RootOverlatticeTransport
  EvenUnimodular EvenExtension SignedPerm
open scoped BigOperators

/-! ### Transport of lattices along a rational isometry -/

section Transport

variable {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]

/-- The underlying `ℤ`-linear map of a `ℚ`-linear equivalence. -/
def zmap (φ : E ≃ₗ[ℚ] F) : E →ₗ[ℤ] F := φ.toLinearMap.restrictScalars ℤ

theorem zmap_apply (φ : E ≃ₗ[ℚ] F) (x : E) : zmap φ x = φ x := rfl

theorem mem_map_zmap (φ : E ≃ₗ[ℚ] F) (L : Submodule ℤ E) (y : F) :
    y ∈ L.map (zmap φ) ↔ φ.symm y ∈ L := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [zmap_apply, LinearEquiv.symm_apply_apply]
  · intro hy
    exact ⟨φ.symm y, hy, by rw [zmap_apply, LinearEquiv.apply_symm_apply]⟩

theorem map_zmap_symm (φ : E ≃ₗ[ℚ] F) (L : Submodule ℤ E) :
    (L.map (zmap φ)).map (zmap φ.symm) = L := by
  ext x
  rw [mem_map_zmap, mem_map_zmap, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]

theorem map_zmap_eq_of_iff (φ : E ≃ₗ[ℚ] F) {L : Submodule ℤ E} {L' : Submodule ℤ F}
    (h : ∀ x, x ∈ L ↔ φ x ∈ L') : L.map (zmap φ) = L' := by
  ext y
  rw [mem_map_zmap, h, LinearEquiv.apply_symm_apply]

theorem zmap_trans {G : Type*} [AddCommGroup G] [Module ℚ G] (φ : E ≃ₗ[ℚ] F) (ψ : F ≃ₗ[ℚ] G)
    (L : Submodule ℤ E) : L.map (zmap (φ.trans ψ)) = (L.map (zmap φ)).map (zmap ψ) := by
  ext y
  rw [mem_map_zmap, mem_map_zmap, mem_map_zmap]
  rfl

/-- The image of an even lattice under an isometry is even. -/
theorem evenOn_map {B : BilinForm ℚ E} {B' : BilinForm ℚ F} (φ : E ≃ₗ[ℚ] F)
    (hφ : ∀ x y, B' (φ x) (φ y) = B x y) {L : Submodule ℤ E} (hL : EvenOn B L) :
    EvenOn B' (L.map (zmap φ)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  rw [zmap_apply, hφ]
  exact hL x hx

/-- The dual of the image is the image of the dual. -/
theorem dual_map {B : BilinForm ℚ E} {B' : BilinForm ℚ F} (φ : E ≃ₗ[ℚ] F)
    (hφ : ∀ x y, B' (φ x) (φ y) = B x y) (L : Submodule ℤ E) :
    B'.dualSubmodule (L.map (zmap φ)) = (B.dualSubmodule L).map (zmap φ) := by
  ext y
  rw [mem_map_zmap, LinearMap.BilinForm.mem_dualSubmodule, LinearMap.BilinForm.mem_dualSubmodule]
  constructor
  · intro hy x hx
    have h := hy (φ x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
    rwa [← hφ, LinearEquiv.apply_symm_apply]
  · intro hy y' hy'
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy'
    have h := hy x hx
    rwa [← hφ, LinearEquiv.apply_symm_apply] at h

/-- Two full-rank lattices with the same exact Gram model are related by a
rational isometry of the ambient spaces carrying one onto the other. -/
theorem exists_isometry_of_hasModel {ι : Type*} [Fintype ι]
    (B : BilinForm ℚ E) (B' : BilinForm ℚ F) {R : Submodule ℤ E} {R' : Submodule ℤ F}
    {C : Matrix ι ι ℚ} (hR : HasModel B R C) (hR' : HasModel B' R' C)
    (hspan : Submodule.span ℚ (R : Set E) = ⊤) (hspan' : Submodule.span ℚ (R' : Set F) = ⊤) :
    ∃ φ : E ≃ₗ[ℚ] F, (∀ x y, B' (φ x) (φ y) = B x y) ∧ ∀ x, x ∈ R ↔ φ x ∈ R' := by
  classical
  obtain ⟨e, he⟩ := hR
  obtain ⟨e', he'⟩ := hR'
  refine ⟨(coords e hspan).trans (coords e' hspan').symm, ?_, ?_⟩
  · intro x y
    rw [pairing_coords B' e' he' hspan', pairing_coords B e he hspan]
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  · intro x
    rw [mem_R_iff e hspan, mem_R_iff e' hspan']
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

end Transport

/-! ### The two half-integer generators -/

/-- The all-halves vector with its first coordinate negated. -/
def halfMinus : E 16 := half 16 - Pi.single 0 1

theorem halfMinus_apply (i : Fin 16) : halfMinus i = if i = 0 then -1/2 else 1/2 := by
  simp only [halfMinus, Pi.sub_apply, half_apply, Pi.single_apply]
  split_ifs <;> norm_num

/-- `D16⁺`: `D_16` together with the coset of the all-halves vector. -/
def d16plus : Submodule ℤ (E 16) := dLattice 16 ⊔ Submodule.span ℤ {half 16}

/-- The other even self-dual overlattice: `D_16` with the coset of `halfMinus`. -/
def d16minus : Submodule ℤ (E 16) := dLattice 16 ⊔ Submodule.span ℤ {halfMinus}

theorem dLattice_le_d16plus : dLattice 16 ≤ d16plus := le_sup_left

theorem half_mem_d16plus : half 16 ∈ d16plus :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

theorem mem_d16plus_iff (x : E 16) :
    x ∈ d16plus ↔ ∃ d ∈ dLattice 16, ∃ k : ℤ, d + k • half 16 = x := by
  rw [d16plus, Submodule.mem_sup]
  constructor
  · rintro ⟨d, hd, y, hy, rfl⟩
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨d, hd, k, rfl⟩
  · rintro ⟨d, hd, k, rfl⟩
    exact ⟨d, hd, k • half 16, Submodule.mem_span_singleton.mpr ⟨k, rfl⟩, rfl⟩

theorem half_not_mem : half 16 ∉ dLattice 16 := by
  rintro ⟨hc, -⟩
  obtain ⟨k, hk⟩ := hc 0
  rw [half_apply] at hk
  have h : ((1 : ℤ) : ℚ) = ((2 * k : ℤ) : ℚ) := by push_cast; linarith
  have h' : (1 : ℤ) = 2 * k := by exact_mod_cast h
  omega

theorem two_smul_half_mem : (2 : ℤ) • half 16 ∈ dLattice 16 := by
  refine ⟨fun i => ⟨1, by norm_num [half_apply]⟩, 8, ?_⟩
  simp only [Pi.smul_apply, half_apply, zsmul_eq_mul, sum_const_fin]
  norm_num

theorem two_smul_halfMinus_mem : (2 : ℤ) • halfMinus ∈ dLattice 16 := by
  refine ⟨fun i => ⟨if i = 0 then -1 else 1, ?_⟩, 7, ?_⟩
  · simp only [Pi.smul_apply, halfMinus_apply, zsmul_eq_mul]
    split_ifs <;> norm_num
  · simp only [Pi.smul_apply, zsmul_eq_mul, halfMinus, Pi.sub_apply, half_apply,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single', sum_const_fin]
    norm_num

/-! ### The dual of `D_16` -/

/-- A vector pairs integrally with `D_16` iff its coordinates are all integers
or all half-integers. -/
theorem mem_dual_iff (x : E 16) :
    x ∈ (dotForm 16).dualSubmodule (dLattice 16) ↔
      (∀ i, ∃ z : ℤ, x i = z) ∨ (∀ i, ∃ z : ℤ, x i = z + 1/2) := by
  constructor
  · intro hx
    obtain ⟨c, hc, hk⟩ := dual_integer_shift 16 (by norm_num) x hx
    rcases hc with rfl | rfl
    · exact Or.inl fun i => by simpa using hk i
    · refine Or.inr fun i => ?_
      obtain ⟨k, hk⟩ := hk i
      refine ⟨k, ?_⟩
      simp only [Pi.sub_apply, one_smul, half_apply] at hk
      linarith
  · intro hx
    rw [mem_dual_dLattice 16 (by norm_num)]
    rcases hx with hx | hx
    · choose k hk using hx
      exact ⟨fun i => ⟨2 * k i, by rw [hk i]; push_cast; ring⟩,
        fun i j => ⟨k i - k j, by rw [hk i, hk j]; push_cast; ring⟩⟩
    · choose k hk using hx
      exact ⟨fun i => ⟨2 * k i + 1, by rw [hk i]; push_cast; ring⟩,
        fun i j => ⟨k i - k j, by rw [hk i, hk j]; push_cast; ring⟩⟩

/-! ### Coset analysis of an even overlattice -/

/-- An integer vector of an even lattice has even coordinate sum, since the
sum of the squares is congruent to the sum modulo two. -/
theorem mem_dLattice_of_integer {Λ : Submodule ℤ (E 16)} (heven : EvenOn (dotForm 16) Λ)
    {x : E 16} (hx : x ∈ Λ) (hint : ∀ i, ∃ z : ℤ, x i = z) : x ∈ dLattice 16 := by
  choose k hk using hint
  obtain ⟨n, hn⟩ := heven x hx
  rw [dotForm_apply] at hn
  have hsq : ∑ i, k i * k i = 2 * n := by
    have h : ((∑ i, k i * k i : ℤ) : ℚ) = ((2 * n : ℤ) : ℚ) := by
      push_cast
      rw [← hn]
      exact Finset.sum_congr rfl (fun i _ => by rw [hk i])
    exact_mod_cast h
  have h1 : ∑ i, k i * k i = ∑ i, k i * (k i - 1) + ∑ i, k i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h2 : Even (∑ i, k i * (k i - 1) + ∑ i, k i) := by
    rw [← h1, hsq]
    exact even_two_mul n
  have h3 : Even (∑ i, k i * (k i - 1)) :=
    Finset.even_sum _ (fun i _ => Int.even_mul_pred_self (k i))
  obtain ⟨m, hm⟩ := (Int.even_add.mp h2).mp h3
  refine ⟨fun i => ⟨k i, hk i⟩, m, ?_⟩
  have h : ∑ i, x i = ((∑ i, k i : ℤ) : ℚ) := by
    push_cast
    exact Finset.sum_congr rfl (fun i _ => hk i)
  rw [h, hm]
  push_cast
  ring

/-- Two half-integer vectors of an even lattice differ by an element of `D_16`. -/
theorem sub_mem_dLattice_of_half {Λ : Submodule ℤ (E 16)} (heven : EvenOn (dotForm 16) Λ)
    {x y : E 16} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxh : ∀ i, ∃ z : ℤ, x i = z + 1/2)
    (hyh : ∀ i, ∃ z : ℤ, y i = z + 1/2) : x - y ∈ dLattice 16 := by
  refine mem_dLattice_of_integer heven (Λ.sub_mem hx hy) fun i => ?_
  obtain ⟨a, ha⟩ := hxh i
  obtain ⟨b, hb⟩ := hyh i
  exact ⟨a - b, by rw [Pi.sub_apply, ha, hb]; push_cast; ring⟩

/-- An even overlattice of `D_16` inside the dual of `D_16` is contained in
`D_16 ⊔ ℤ x₀` for any half-integer vector `x₀` it contains. -/
theorem le_sup_span_of_half {Λ : Submodule ℤ (E 16)} (heven : EvenOn (dotForm 16) Λ)
    (hdual : Λ ≤ (dotForm 16).dualSubmodule (dLattice 16)) {x₀ : E 16} (hx₀ : x₀ ∈ Λ)
    (hh : ∀ i, ∃ z : ℤ, x₀ i = z + 1/2) :
    Λ ≤ dLattice 16 ⊔ Submodule.span ℤ {x₀} := by
  intro x hx
  rcases (mem_dual_iff x).mp (hdual hx) with hint | hhalf
  · exact Submodule.mem_sup_left (mem_dLattice_of_integer heven hx hint)
  · have h := sub_mem_dLattice_of_half heven hx hx₀ hhalf hh
    rw [← sub_add_cancel x x₀]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀))

/-- Without a half-integer vector, an even overlattice of `D_16` inside the
dual is `D_16` itself. -/
theorem eq_dLattice_of_no_half {Λ : Submodule ℤ (E 16)} (heven : EvenOn (dotForm 16) Λ)
    (hD : dLattice 16 ≤ Λ) (hdual : Λ ≤ (dotForm 16).dualSubmodule (dLattice 16))
    (hno : ¬ ∃ x ∈ Λ, ∀ i, ∃ z : ℤ, x i = z + 1/2) : Λ = dLattice 16 := by
  refine le_antisymm (fun x hx => ?_) hD
  rcases (mem_dual_iff x).mp (hdual hx) with hint | hhalf
  · exact mem_dLattice_of_integer heven hx hint
  · exact absurd ⟨x, hx, hhalf⟩ hno

/-! ### Self-duality forces a half-integer vector -/

theorem le_dual_dLattice {Λ : Submodule ℤ (E 16)} (hD : dLattice 16 ≤ Λ)
    (hdual : (dotForm 16).dualSubmodule Λ = Λ) :
    Λ ≤ (dotForm 16).dualSubmodule (dLattice 16) :=
  Λ_le_dualR (dotForm 16) hD hdual.symm.le

/-- An even self-dual overlattice of `D_16` is generated over `D_16` by a
half-integer vector. -/
theorem exists_half_vector {Λ : Submodule ℤ (E 16)} (hD : dLattice 16 ≤ Λ)
    (hdual : (dotForm 16).dualSubmodule Λ = Λ) (heven : EvenOn (dotForm 16) Λ) :
    ∃ x₀ ∈ Λ, (∀ i, ∃ z : ℤ, x₀ i = z + 1/2) ∧
      Λ = dLattice 16 ⊔ Submodule.span ℤ {x₀} := by
  have hle := le_dual_dLattice hD hdual
  by_cases hex : ∃ x₀ ∈ Λ, ∀ i, ∃ z : ℤ, x₀ i = z + 1/2
  · obtain ⟨x₀, hx₀, hh⟩ := hex
    refine ⟨x₀, hx₀, hh, le_antisymm (le_sup_span_of_half heven hle hx₀ hh) ?_⟩
    exact sup_le hD ((Submodule.span_singleton_le_iff_mem x₀ Λ).mpr hx₀)
  · exfalso
    have hΛ : Λ = dLattice 16 := eq_dLattice_of_no_half heven hD hle hex
    have hmem : half 16 ∈ (dotForm 16).dualSubmodule Λ := by
      rw [hΛ]
      exact half_mem_dual 16 (by norm_num)
    rw [hdual, hΛ] at hmem
    exact half_not_mem hmem

/-! ### Normal form of the generator -/

theorem sup_span_congr {M : Type*} [AddCommGroup M] (D : Submodule ℤ M) {x y : M}
    (h : x - y ∈ D) : D ⊔ Submodule.span ℤ {x} = D ⊔ Submodule.span ℤ {y} := by
  apply le_antisymm
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem x _).mpr ?_)
    rw [← sub_add_cancel x y]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem y _).mpr ?_)
    rw [← sub_sub_cancel x y]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
      (Submodule.mem_sup_left h)

theorem neg_single_integer (i : Fin 16) : ∃ k : ℤ, (-Pi.single 0 (1 : ℚ) : E 16) i = k :=
  ⟨if i = 0 then -1 else 0, by rw [Pi.neg_apply, Pi.single_apply]; split_ifs <;> simp⟩

theorem neg_single_sum_odd : ∃ m : ℤ, ∑ i, (-Pi.single 0 (1 : ℚ) : E 16) i = 2 * m + 1 :=
  ⟨-1, by simp [Finset.sum_pi_single']; norm_num⟩

/-- A half-integer vector is congruent modulo `D_16` to `half` or to `halfMinus`. -/
theorem half_congr {x₀ : E 16} (hh : ∀ i, ∃ z : ℤ, x₀ i = z + 1/2) :
    x₀ - half 16 ∈ dLattice 16 ∨ x₀ - halfMinus ∈ dLattice 16 := by
  have hz : ∀ i, ∃ k : ℤ, (x₀ - half 16) i = k := fun i => by
    obtain ⟨z, hz⟩ := hh i
    exact ⟨z, by rw [Pi.sub_apply, hz, half_apply]; ring⟩
  rcases integer_vector_congr 16 (x₀ - half 16) (-Pi.single 0 1) hz neg_single_integer
    neg_single_sum_odd with h | h
  · exact Or.inl h
  · right
    have heq : x₀ - halfMinus = x₀ - half 16 - -Pi.single 0 1 := by
      rw [halfMinus]
      abel
    rw [heq]
    exact h

/-- Classification: an even self-dual overlattice of `D_16` is `D16⁺` or its
mirror image `D_16 ⊔ ℤ halfMinus`. -/
theorem classify {Λ : Submodule ℤ (E 16)} (hD : dLattice 16 ≤ Λ)
    (hdual : (dotForm 16).dualSubmodule Λ = Λ) (heven : EvenOn (dotForm 16) Λ) :
    Λ = d16plus ∨ Λ = d16minus := by
  obtain ⟨x₀, -, hh, hΛ⟩ := exists_half_vector hD hdual heven
  rcases half_congr hh with h | h
  · exact Or.inl (hΛ.trans (sup_span_congr _ h))
  · exact Or.inr (hΛ.trans (sup_span_congr _ h))

/-! ### `D16⁺` is even and self-dual -/

theorem d16plus_even : EvenOn (dotForm 16) d16plus := by
  intro x hx
  obtain ⟨d, hd, k, rfl⟩ := (mem_d16plus_iff x).mp hx
  obtain ⟨n, hn⟩ := dLattice_even 16 d hd
  obtain ⟨m, hm⟩ := dotForm_half_of_dLattice d hd
  refine ⟨n + k * m + 2 * k * k, ?_⟩
  have hsym := (dotForm_isSymm 16).eq (half 16) d
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [hn, hm, hsym, hm, dotForm_half_half]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem dLattice_le_dual_d16plus : dLattice 16 ≤ (dotForm 16).dualSubmodule d16plus := by
  intro d hd x hx
  obtain ⟨y, hy, k, rfl⟩ := (mem_d16plus_iff x).mp hx
  rw [map_add, map_zsmul]
  exact Submodule.add_mem _ (dLattice_integral 16 hd y hy)
    (Submodule.smul_mem _ k (dotForm_half_mem_one d hd))

theorem half_mem_dual_d16plus : half 16 ∈ (dotForm 16).dualSubmodule d16plus := by
  intro x hx
  obtain ⟨y, hy, k, rfl⟩ := (mem_d16plus_iff x).mp hx
  rw [map_add, map_zsmul]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ k ?_)
  · rw [(dotForm_isSymm 16).eq]
    exact dotForm_half_mem_one y hy
  · rw [dotForm_half_half]
    exact Submodule.mem_one.mpr ⟨4, by norm_num⟩

theorem d16plus_integral : d16plus ≤ (dotForm 16).dualSubmodule d16plus := by
  unfold d16plus
  exact sup_le dLattice_le_dual_d16plus
    ((Submodule.span_singleton_le_iff_mem _ _).mpr half_mem_dual_d16plus)

theorem dual_d16plus_le : (dotForm 16).dualSubmodule d16plus ≤ d16plus := by
  intro x hx
  have hxD : x ∈ (dotForm 16).dualSubmodule (dLattice 16) :=
    fun y hy => hx y (dLattice_le_d16plus hy)
  obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hx _ half_mem_d16plus)
  change (m : ℚ) = dotForm 16 x (half 16) at hm
  rw [dotForm_half_right] at hm
  rcases (mem_dual_iff x).mp hxD with hint | hhalf
  · exact dLattice_le_d16plus ⟨hint, m, by linarith⟩
  · rw [← sub_add_cancel x (half 16)]
    refine Submodule.add_mem _ (dLattice_le_d16plus ?_) half_mem_d16plus
    choose k hk using hhalf
    refine ⟨fun i => ⟨k i, by rw [Pi.sub_apply, hk i, half_apply]; ring⟩, m - 4, ?_⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, half_apply, sum_const_fin]
    push_cast
    linarith

theorem d16plus_unimodular : (dotForm 16).dualSubmodule d16plus = d16plus :=
  le_antisymm dual_d16plus_le d16plus_integral

/-! ### Signed permutations

A signed permutation (`SignedPerm.signedPerm`) maps `D_16` onto itself and half-integer vectors to
half-integer vectors, so it maps `D16⁺` and `D16⁻` onto `D16⁺` or `D16⁻` (`map_signedPerm_d16`).  The sign change of one
coordinate exchanges `D16⁺` and `D16⁻` (`map_signFlip_d16plus`, `map_signFlip_d16minus`), so an isometry onto
`D16⁻` followed by it is one onto `D16⁺` (`exists_isometry_d16plus`). -/

theorem map_signedPerm_dLattice (σ : Equiv.Perm (Fin 16)) (s : Fin 16 → ℤˣ) :
    (dLattice 16).map (zmap (signedPerm σ s)) = dLattice 16 :=
  map_zmap_eq_of_iff _ fun x => (signedPerm_mem_dLattice_iff σ s x).symm

theorem map_signedPerm_sup_span (σ : Equiv.Perm (Fin 16)) (s : Fin 16 → ℤˣ) (h : E 16) :
    (dLattice 16 ⊔ Submodule.span ℤ {h}).map (zmap (signedPerm σ s)) =
      dLattice 16 ⊔ Submodule.span ℤ {signedPerm σ s h} := by
  rw [Submodule.map_sup, map_signedPerm_dLattice, Submodule.map_span, Set.image_singleton, zmap_apply]

theorem halfMinus_pm (i : Fin 16) : halfMinus i = 1 / 2 ∨ halfMinus i = -1 / 2 := by
  rw [halfMinus_apply]
  split_ifs
  · right
    norm_num
  · left
    rfl

/-- **A signed permutation maps `D16⁺` and `D16⁻` onto `D16⁺` or `D16⁻`.** -/
theorem map_signedPerm_d16 (σ : Equiv.Perm (Fin 16)) (s : Fin 16 → ℤˣ) {L : Submodule ℤ (E 16)}
    (hL : L = d16plus ∨ L = d16minus) :
    L.map (zmap (signedPerm σ s)) = d16plus ∨ L.map (zmap (signedPerm σ s)) = d16minus := by
  have key : ∀ h : E 16, (∀ i, h i = 1 / 2 ∨ h i = -1 / 2) →
      (dLattice 16 ⊔ Submodule.span ℤ {h}).map (zmap (signedPerm σ s)) = d16plus ∨
        (dLattice 16 ⊔ Submodule.span ℤ {h}).map (zmap (signedPerm σ s)) = d16minus := by
    intro h hh
    have hc : ∀ i, ∃ z : ℤ, signedPerm σ s h i = z + 1 / 2 := by
      intro i
      rw [signedPerm_apply]
      rcases Int.units_eq_one_or (s i) with h1 | h1 <;> rcases hh (σ⁻¹ i) with h2 | h2 <;>
        rw [h1, h2]
      exacts [⟨0, by norm_num [sgn_one]⟩, ⟨-1, by norm_num [sgn_one]⟩,
        ⟨-1, by norm_num [sgn_neg_one]⟩, ⟨0, by norm_num [sgn_neg_one]⟩]
    rw [map_signedPerm_sup_span]
    rcases half_congr hc with hc | hc
    · exact Or.inl (sup_span_congr _ hc)
    · exact Or.inr (sup_span_congr _ hc)
  rcases hL with rfl | rfl
  · exact key (half 16) fun _ => Or.inl rfl
  · exact key halfMinus halfMinus_pm

theorem signFlip_half_sub (c : Fin 16) : signFlip c (half 16) - halfMinus = e 0 - e c := by
  funext i
  rw [Pi.sub_apply, signFlip_apply, halfMinus_apply, half_apply, Pi.sub_apply, e_apply, e_apply]
  split_ifs <;> norm_num

/-- **The sign change of one coordinate maps `D16⁺` onto `D16⁻`.** -/
theorem map_signFlip_d16plus (c : Fin 16) : d16plus.map (zmap (signFlip c)) = d16minus := by
  rw [d16plus, map_signedPerm_sup_span, d16minus]
  exact sup_span_congr _ (by rw [signFlip_half_sub]; exact singleSub_mem_dLattice 16 0 c)

/-- The sign change of one coordinate maps `D16⁻` onto `D16⁺`. -/
theorem map_signFlip_d16minus (c : Fin 16) : d16minus.map (zmap (signFlip c)) = d16plus := by
  have h := map_zmap_symm (signFlip c) d16plus
  rw [signFlip_symm, map_signFlip_d16plus] at h
  exact h

theorem mem_d16minus_iff (c : Fin 16) (y : E 16) : y ∈ d16minus ↔ signFlip c y ∈ d16plus := by
  rw [← map_signFlip_d16plus c, mem_map_zmap, signFlip_symm]

/-- An isometry onto `D16⁺` or `D16⁻`, followed if necessary by the sign change of a coordinate `c`, is
an isometry onto `D16⁺`. -/
theorem exists_isometry_d16plus {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V}
    {Λ : Submodule ℤ V} (c : Fin 16) (φ : V ≃ₗ[ℚ] E 16) (hφ : ∀ x y, dotForm 16 (φ x) (φ y) = B x y)
    (hmap : Λ.map (zmap φ) = d16plus ∨ Λ.map (zmap φ) = d16minus) :
    ∃ ψ : V ≃ₗ[ℚ] E 16, (∀ x y, dotForm 16 (ψ x) (ψ y) = B x y) ∧ Λ.map (zmap ψ) = d16plus ∧
      (ψ = φ ∨ ψ = φ.trans (signFlip c)) := by
  rcases hmap with h | h
  · exact ⟨φ, hφ, h, Or.inl rfl⟩
  · refine ⟨φ.trans (signFlip c), fun x y => ?_, ?_, Or.inr rfl⟩
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, signedPerm_isometry, hφ]
    · rw [zmap_trans, h, map_signFlip_d16minus]

/-! ### Transport to an abstract lattice -/

section Model

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V}

/-- An even self-dual lattice containing a full-rank sublattice with the exact
`D_16` Cartan model is carried by a rational isometry onto `D16⁺` or its mirror
image; the generator `s` over the root sublattice `R` has `2 s ∈ R` and maps to
`half` or `halfMinus`. -/
theorem eq_d16plus_core {Λ R : Submodule ℤ V} (heven : EvenOn B Λ)
    (hdual : B.dualSubmodule Λ = Λ) (hR : R ≤ Λ) (hmodel : HasModel B R (dCartan 16))
    (hspan : Submodule.span ℚ (R : Set V) = ⊤) :
    ∃ φ : V ≃ₗ[ℚ] E 16, (∀ x y, dotForm 16 (φ x) (φ y) = B x y) ∧
      (∀ x, x ∈ R ↔ φ x ∈ dLattice 16) ∧
      (Λ.map (zmap φ) = d16plus ∨ Λ.map (zmap φ) = d16minus) ∧
      ∃ s ∈ Λ, (2 : ℤ) • s ∈ R ∧ Λ = R ⊔ Submodule.span ℤ {s} ∧
        (φ s = half 16 ∨ φ s = halfMinus) := by
  obtain ⟨φ, hφ, hRD⟩ := exists_isometry_of_hasModel B (dotForm 16) hmodel
    (dLattice_hasModel 16 (by norm_num)) hspan (dLattice_span 16)
  have hmapR : R.map (zmap φ) = dLattice 16 := map_zmap_eq_of_iff φ hRD
  have hD : dLattice 16 ≤ Λ.map (zmap φ) := hmapR ▸ Submodule.map_mono hR
  have hdual' : (dotForm 16).dualSubmodule (Λ.map (zmap φ)) = Λ.map (zmap φ) := by
    rw [dual_map φ hφ, hdual]
  have heven' := evenOn_map φ hφ heven
  have hclass := classify hD hdual' heven'
  refine ⟨φ, hφ, hRD, hclass, ?_⟩
  have key : ∃ h₀ : E 16, (h₀ = half 16 ∨ h₀ = halfMinus) ∧ (2 : ℤ) • h₀ ∈ dLattice 16 ∧
      Λ.map (zmap φ) = dLattice 16 ⊔ Submodule.span ℤ {h₀} := by
    rcases hclass with h | h
    · exact ⟨half 16, Or.inl rfl, two_smul_half_mem, h⟩
    · exact ⟨halfMinus, Or.inr rfl, two_smul_halfMinus_mem, h⟩
  obtain ⟨h₀, hh₀, h2, hΛ⟩ := key
  refine ⟨φ.symm h₀, ?_, ?_, ?_, ?_⟩
  · rw [← mem_map_zmap, hΛ]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self h₀)
  · rw [hRD, map_zsmul, LinearEquiv.apply_symm_apply]
    exact h2
  · rw [← map_zmap_symm φ Λ, hΛ, Submodule.map_sup, Submodule.map_span, Set.image_singleton,
      zmap_apply, ← hmapR, map_zmap_symm]
  · rw [LinearEquiv.apply_symm_apply]
    exact hh₀

/-- The same for a positive even unimodular lattice of rank sixteen. -/
theorem eq_d16plus {Λ R : Submodule ℤ V} (hΛ : PositiveEvenUnimodular B Λ 16) (hR : R ≤ Λ)
    (hmodel : HasModel B R (dCartan 16)) (hspan : Submodule.span ℚ (R : Set V) = ⊤) :
    ∃ φ : V ≃ₗ[ℚ] E 16, (∀ x y, dotForm 16 (φ x) (φ y) = B x y) ∧
      (∀ x, x ∈ R ↔ φ x ∈ dLattice 16) ∧
      (Λ.map (zmap φ) = d16plus ∨ Λ.map (zmap φ) = d16minus) ∧
      ∃ s ∈ Λ, (2 : ℤ) • s ∈ R ∧ Λ = R ⊔ Submodule.span ℤ {s} ∧
        (φ s = half 16 ∨ φ s = halfMinus) :=
  eq_d16plus_core hΛ.2.2.2.1 hΛ.2.2.2.2.1 hR hmodel hspan

end Model

end IntegralLattices.D16Overlattice
