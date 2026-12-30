import SRG88O5O11.Det150Final

/-!
# The census lattice has determinant 6

`Census.no_five_torsion`: **for an automorphism `σ` of order 5 of a strongly regular graph with
parameters `(88, 27, 6, 9)` and a maximal even overlattice `M` of its census lattice, the
discriminant group of `M` has no element of order 5.**  So the hypothesis `h5` of the census theorems
(`Census.orbit_matrix_census` and the determinant-6 chain) always holds, and determinant 150 does not
occur.

Proof.  Otherwise `M` glues with `A₄ ⊕ A₂ ⊕ ⟨10⟩` to `E₈ ⊕ E₈` or `D₁₆⁺` (`Census.exists_unimodular_150`,
`identify16`, `exists_d16_frame`), which gives a census configuration of determinant 150
(`Census.config150`) in a lattice whose doubled coordinates reduce onto `F₅¹⁶` (`red_of_half`), and
`Det150.no_config150` says there is none.
-/

namespace SRG88O5O11.Det150

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors IntegralLattices.D16Overlattice
  IntegralLattices.LatticeProduct

/-! ### Reduction of half-integral coordinates -/

section Red

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V} {Λ₀ : Submodule ℤ V}
  (cat : V →ₗ[ℚ] E 16) (hcat : ∀ x y, B x y = dotForm 16 (cat x) (cat y))
  (hhalf : ∀ x ∈ Λ₀, ∀ i, ∃ k : ℤ, 2 * cat x i = k)
  (hlift : ∀ w : Fin 16 → ℤ, ∃ x ∈ Λ₀, ∀ i, cat x i = 2 * w i)

include hcat hhalf hlift in
/-- **The reduction of the doubled coordinates modulo 5.** -/
theorem red_of_half : ∃ red : Λ₀ →+ (Fin 16 → ZMod 5),
    (∀ x y : Λ₀, ∀ n : ℤ, B x y = n → B5 (red x) (red y) = n) ∧ Function.Surjective red := by
  classical
  choose dbl hdbl using fun (x : Λ₀) i => hhalf x x.2 i
  have hdbl_add : ∀ x y : Λ₀, ∀ i, dbl (x + y) i = dbl x i + dbl y i := by
    intro x y i
    have h : ((dbl (x + y) i : ℤ) : ℚ) = ((dbl x i + dbl y i : ℤ) : ℚ) := by
      rw [← hdbl, Submodule.coe_add, map_add, Pi.add_apply]
      push_cast
      rw [← hdbl, ← hdbl]
      ring
    exact_mod_cast h
  let red : Λ₀ →+ (Fin 16 → ZMod 5) :=
    { toFun := fun x i => (dbl x i : ZMod 5)
      map_zero' := by
        funext i
        have h : ((dbl 0 i : ℤ) : ℚ) = 0 := by
          rw [← hdbl, Submodule.coe_zero, map_zero, Pi.zero_apply, mul_zero]
        have h' : dbl 0 i = 0 := by exact_mod_cast h
        simp [h']
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply, hdbl_add]
        push_cast
        rfl }
  refine ⟨red, ?_, ?_⟩
  · intro x y n hxy
    have hsum : (∑ i, dbl x i * dbl y i : ℤ) = 4 * n := by
      have h : ((∑ i, dbl x i * dbl y i : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
        push_cast
        rw [← hxy, hcat, dotForm_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hdbl, ← hdbl]
        ring
      exact_mod_cast h
    change 4 * ∑ i, (dbl x i : ZMod 5) * (dbl y i : ZMod 5) = (n : ZMod 5)
    have h2 : (∑ i, (dbl x i : ZMod 5) * (dbl y i : ZMod 5)) = ((∑ i, dbl x i * dbl y i : ℤ) : ZMod 5) := by
      push_cast
      rfl
    rw [h2, hsum]
    push_cast
    have h16 : (4 : ZMod 5) * 4 = 1 := by decide
    rw [← mul_assoc, h16, one_mul]
  · intro v
    obtain ⟨x, hx, hxw⟩ := hlift (fun i => 4 * ((v i).val : ℤ))
    refine ⟨⟨x, hx⟩, ?_⟩
    funext i
    change (dbl ⟨x, hx⟩ i : ZMod 5) = v i
    have h : dbl ⟨x, hx⟩ i = 16 * ((v i).val : ℤ) := by
      have h' : ((dbl ⟨x, hx⟩ i : ℤ) : ℚ) = ((16 * ((v i).val : ℤ) : ℤ) : ℚ) := by
        rw [← hdbl]
        change 2 * cat x i = _
        rw [hxw]
        push_cast
        ring
      exact_mod_cast h'
    rw [h]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have h16 : (16 : ZMod 5) = 1 := by decide
    rw [h16, one_mul]

end Red

/-! ### The two ambient lattices -/

/-- Concatenation `E₈ × E₈ → ℚ¹⁶`. -/
def catE8 : (E 8 × E 8) →ₗ[ℚ] E 16 where
  toFun x := fun i => if h : i.val < 8 then x.1 ⟨i.val, h⟩ else x.2 ⟨i.val - 8, by omega⟩
  map_add' x y := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> rfl
  map_smul' c x := by
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> rfl

theorem catE8_apply (x : E 8 × E 8) (i : Fin 16) :
    catE8 x i = if h : i.val < 8 then x.1 ⟨i.val, h⟩ else x.2 ⟨i.val - 8, by omega⟩ := rfl

theorem sum16 (g : Fin 16 → ℚ) :
    ∑ i, g i = ∑ i : Fin 8, g ⟨i.val, by omega⟩ + ∑ j : Fin 8, g ⟨j.val + 8, by omega⟩ := by
  have h := Fin.sum_univ_add (a := 8) (b := 8) g
  rw [h]
  congr 1

theorem hcatE8 (x y : E 8 × E 8) : e8e8Form x y = dotForm 16 (catE8 x) (catE8 y) := by
  rw [e8e8Form_apply, dotForm_apply, dotForm_apply, dotForm_apply, sum16]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · simp [catE8_apply, i.isLt]
  · have h : ¬ (j.val + 8 < 8) := by omega
    simp only [catE8_apply, dite_eq_right h]
    congr 2

theorem half_e8 (z : E 8) (hz : z ∈ e8Lattice) (i : Fin 8) : ∃ k : ℤ, 2 * z i = k := by
  rcases hz.1 with h | h
  · obtain ⟨k, hk⟩ := h i
    exact ⟨2 * k, by rw [hk]; push_cast; ring⟩
  · obtain ⟨k, hk⟩ := h i
    exact ⟨2 * k + 1, by rw [hk]; push_cast; ring⟩

theorem hhalfE8 : ∀ x ∈ e8e8, ∀ i, ∃ k : ℤ, 2 * catE8 x i = k := by
  intro x hx i
  obtain ⟨h1, h2⟩ := (mem_e8e8 x).mp hx
  rw [catE8_apply]
  split_ifs
  · exact half_e8 _ h1 _
  · exact half_e8 _ h2 _

theorem two_int_e8 (w : Fin 8 → ℤ) : (fun i => 2 * (w i : ℚ)) ∈ e8Lattice := by
  refine ⟨Or.inl fun i => ⟨2 * w i, by push_cast; ring⟩, ∑ i, w i, ?_⟩
  push_cast
  rw [Finset.mul_sum]

theorem hliftE8 : ∀ w : Fin 16 → ℤ, ∃ x ∈ e8e8, ∀ i, catE8 x i = 2 * w i := by
  intro w
  refine ⟨(fun i => 2 * (w ⟨i.val, by omega⟩ : ℚ), fun j => 2 * (w ⟨j.val + 8, by omega⟩ : ℚ)),
    (mem_e8e8 _).mpr ⟨two_int_e8 _, two_int_e8 _⟩, fun i => ?_⟩
  rw [catE8_apply]
  split_ifs with h
  · rfl
  · simp only
    congr 3
    ext
    simp
    omega

theorem hhalfD : ∀ x ∈ d16plus, ∀ i, ∃ k : ℤ, 2 * (LinearMap.id : E 16 →ₗ[ℚ] E 16) x i = k := by
  intro x hx i
  rcases d16plus_decomp x hx with h | h
  · obtain ⟨k, hk⟩ := h.1 i
    exact ⟨2 * k, by simp only [LinearMap.id_apply]; rw [hk]; push_cast; ring⟩
  · obtain ⟨k, hk⟩ := h.1 i
    refine ⟨2 * k + 1, ?_⟩
    simp only [LinearMap.id_apply]
    rw [Pi.sub_apply, half_apply] at hk
    have : x i = k + 1 / 2 := by linarith
    rw [this]
    push_cast
    ring

theorem hliftD : ∀ w : Fin 16 → ℤ, ∃ x ∈ d16plus, ∀ i, (LinearMap.id : E 16 →ₗ[ℚ] E 16) x i = 2 * w i := by
  intro w
  refine ⟨fun i => 2 * (w i : ℚ), dLattice_le_d16plus ⟨fun i => ⟨2 * w i, by push_cast; ring⟩,
    ∑ i, w i, ?_⟩, fun i => rfl⟩
  push_cast
  rw [Finset.mul_sum]

end SRG88O5O11.Det150

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors IntegralLattices.D16Overlattice
  IntegralLattices.LatticeProduct IntegralLattices.MaximalEvenEnlargement
  IntegralLattices.DiscriminantGroup IntegralLattices.EvenExtension IntegralLattices.EvenUnimodular
  SRG88O5O11.Det150

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

theorem hint_of_dual {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V}
    {Λ₀ : Submodule ℤ V} (h : Λ₀ ≤ B.dualSubmodule Λ₀) :
    ∀ x ∈ Λ₀, ∀ y ∈ Λ₀, ∃ n : ℤ, B x y = n := by
  intro x hx y hy
  obtain ⟨n, hn⟩ := Submodule.mem_one.mp (h hx y hy)
  exact ⟨n, hn.symm⟩

/-- The images of the basis of `A₄ ⊕ A₂ ⊕ ⟨10⟩` have its Gram matrix. -/
theorem sVec_gram {σ : G ≃g G} {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V}
    (Φ : (Space σ × (Fin 7 → ℚ)) ≃ₗ[ℚ] V) (hΦ : ∀ x y, B (Φ x) (Φ y) = ambForm150 σ x y)
    (j k : Fin 7) : B (sVec Φ j) (sVec Φ k) = ComplementA4A2.gram j k := by
  rw [sVec, sVec, hΦ]
  change form σ 0 0 + ComplementA4A2.form (Pi.single j 1) (Pi.single k 1) = _
  rw [ComplementA4A2.form_single]
  simp

/-- **The discriminant group of a maximal even overlattice of the census lattice has no element of
order 5**: determinant 150 does not occur. -/
theorem no_five_torsion (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (hmax : ∀ N, Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M) :
    ¬∃ q : Disc (form σ) M, q ≠ 0 ∧ (5 : ℤ) • q = 0 := by
  intro h5
  obtain ⟨Λ, hΛ, hMΛ, hK⟩ := exists_unimodular_150 hG σ hord M hM hmax h5
  rcases identify16 hΛ with ⟨R₁, R₂, -, -, -, hmodel⟩ | ⟨R, -, -, φ, hφ, -, hmap⟩
  · -- `E₈ ⊕ E₈`
    obtain ⟨F₀⟩ := exists_frame hΛ hmodel
    obtain ⟨m, a, u, hc⟩ := config150 hG σ hord M hM hmax hMΛ F₀.map F₀.iso
      F₀.mem
    obtain ⟨red, hred, hsurj⟩ := red_of_half (Λ₀ := e8e8) catE8 hcatE8 hhalfE8 hliftE8
    have hB : e8e8Form.IsSymm := prodForm_isSymm _ _ (dotForm_isSymm 8) (dotForm_isSymm 8)
    have hpos : ∀ x, x ≠ 0 → 0 < e8e8Form x x :=
      fun x hx => prodForm_posDef _ _ (dotForm_posDef 8) (dotForm_posDef 8) x hx
    exact no_config150 hB hpos hc (fun j => (F₀.mem _).mp (hK _ (ComplementA4A2.single_mem j)))
      (sVec_gram F₀.map F₀.iso) (hint_of_dual e8e8_integral) red hred hsurj
  · -- `D₁₆⁺`
    obtain ⟨Φ, hΦ, hmapΦ, -⟩ := exists_d16_frame hK φ hφ hmap
    have hmem : ∀ z, z ∈ Λ ↔ Φ z ∈ d16plus := by
      intro z
      rw [← hmapΦ, mem_map_zmap, LinearEquiv.symm_apply_apply]
    obtain ⟨m, a, u, hc⟩ := config150 hG σ hord M hM hmax hMΛ Φ hΦ
      hmem
    obtain ⟨red, hred, hsurj⟩ := red_of_half (B := dotForm 16) (Λ₀ := d16plus) LinearMap.id
      (fun x y => rfl) hhalfD hliftD
    have hpos : ∀ x, x ≠ 0 → 0 < dotForm 16 x x := fun x hx => dotForm_posDef 16 x hx
    exact no_config150 (dotForm_isSymm 16) hpos hc
      (fun j => (hmem _).mp (hK _ (ComplementA4A2.single_mem j)))
      (sVec_gram Φ hΦ) (hint_of_dual d16plus_integral) red hred hsurj

end SRG88O5O11.Census
