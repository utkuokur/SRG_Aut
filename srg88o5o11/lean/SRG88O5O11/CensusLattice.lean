import SRG88O5O11.FiveCycles
import IntegralLattices.MaximalEvenEnlargement
import IntegralLattices.SubspaceDotForm
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat

/-!
# The census lattice of an automorphism of order 5

The vertices of the graph are the columns of the rational matrix `S` with `S² = T = 3 − A + J`
(`CensusRealization`).  For an automorphism `σ` the vectors `S u`, `u` an integer function on the
vertices that is constant on the orbits of `σ`, form the **census lattice** `lattice σ` (the lattice
of the orbit sums) inside the rational space `Space σ` of the vectors `S c`,
`c` rational and constant on orbits.

* `censusRoot_dot`: `⟨S c, S d⟩ = cᵀ T d`; `orbitVec_dot_of_const`: for two orbits this is the entry
  `3 |O ∩ O'| − |O| q + |O| |O'|` of the Gram matrix of the orbit sums;
* `lattice_fg`, `lattice_spans`, `lattice_integral`, `lattice_even`: the lattice is finitely
  generated, spans the space, is integral and even;
* `lattice_dual`: if `σ⁵ = 1` and `σ` has a fixed vertex, then `360 · Φ# ⊆ Φ`;
* `finrank_space`: for `σ` of order 5 the space has dimension 9;
* `exists_maximal_even`: a maximal even overlattice exists; its discriminant form is finite,
  anisotropic and nondegenerate, and its discriminant group is killed by 360.
-/

namespace SRG88O5O11

open Finset Matrix
open LinearMap (BilinForm)

section CensusLattice

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- `S` is invariant under automorphisms. -/
theorem censusRoot_map (τ : G ≃g G) (x y : Fin 88) : censusRoot G (τ x) (τ y) = censusRoot G x y := by
  rw [censusRoot_apply, censusRoot_apply, censusForm_map]

/-- **`W S = S`.** -/
theorem projW_mul_censusRoot (hG : IsSRG88 G) : projW ℚ G * censusRoot G = censusRoot G := by
  ext x y
  have h2 : (∑ z, (censusForm G x z : ℚ) * (censusForm G z y : ℚ)) = 9 * (censusForm G x y : ℚ) + 40 := by
    exact_mod_cast sum_censusForm_mul hG x y
  have hr : (∑ z, (censusForm G x z : ℚ)) = 64 := by
    exact_mod_cast sum_censusForm_row hG x
  have hc : (∑ z, (censusForm G z y : ℚ)) = 64 := by
    have h' : ∑ z, censusForm G z y = 64 := by
      rw [← sum_censusForm_row hG y]
      exact Finset.sum_congr rfl fun z _ => (censusForm_isSymm G).apply y z
    exact_mod_cast h'
  have hcard : (∑ _z : Fin 88, (1 : ℚ)) = 88 := by
    simp
  have e : ∀ z, projW ℚ G x z * censusRoot G z y =
      ((censusForm G x z : ℚ) * (censusForm G z y : ℚ)) * (11 / 297) - (censusForm G x z : ℚ) * (5 / 297)
        - (censusForm G z y : ℚ) * (55 / 2376) + 1 * (25 / 2376) := by
    intro z
    rw [projW_apply, censusRoot_apply]
    ring
  rw [Matrix.mul_apply, censusRoot_apply]
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, h2, hr, hc, hcard]
  ring

/-- **`24 W = 11 S − S²`**, entrywise. -/
theorem projW_eq (hG : IsSRG88 G) (x y : Fin 88) :
    24 * projW ℚ G x y = 11 * censusRoot G x y - ∑ z, censusRoot G x z * censusRoot G z y := by
  rw [censusRoot_mul_self hG, projW_apply, censusRoot_apply]
  ring

/-- The columns of `T` sum to 64. -/
theorem sum_censusForm_col (hG : IsSRG88 G) (y : Fin 88) : ∑ z, censusForm G z y = 64 := by
  rw [← sum_censusForm_row hG y]
  exact Finset.sum_congr rfl fun z _ => (censusForm_isSymm G).apply y z

/-- `T c` for a rational vector `c`. -/
def formVec (G : SimpleGraph (Fin 88)) [DecidableRel G.Adj] (c : Fin 88 → ℚ) : Fin 88 → ℚ :=
  fun z => ∑ y, (censusForm G z y : ℚ) * c y

theorem formVec_apply (c : Fin 88 → ℚ) (z : Fin 88) :
    formVec G c z = ∑ y, (censusForm G z y : ℚ) * c y := rfl

/-- `S c = (11 T c − 5 (Σ c) 1) / 33`. -/
theorem censusRoot_mulVec_apply (c : Fin 88 → ℚ) (z : Fin 88) :
    (censusRoot G).mulVec c z = (11 * formVec G c z - 5 * ∑ y, c y) / 33 := by
  simp only [Matrix.mulVec, dotProduct, formVec_apply]
  have e : ∀ y, censusRoot G z y * c y =
      ((censusForm G z y : ℚ) * c y) * (11 / 33) - c y * (5 / 33) := by
    intro y
    rw [censusRoot_apply]
    ring
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- `T (T c) = 9 T c + 40 (Σ c) 1`. -/
theorem formVec_formVec (hG : IsSRG88 G) (c : Fin 88 → ℚ) (w : Fin 88) :
    formVec G (formVec G c) w = 9 * formVec G c w + 40 * ∑ y, c y := by
  have h2 : ∀ y, (∑ z, (censusForm G w z : ℚ) * (censusForm G z y : ℚ)) =
      9 * (censusForm G w y : ℚ) + 40 := by
    intro y
    exact_mod_cast sum_censusForm_mul hG w y
  simp only [formVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : ∀ z, (censusForm G w z : ℚ) * ((censusForm G z y : ℚ) * c y) =
      ((censusForm G w z : ℚ) * (censusForm G z y : ℚ)) * c y := fun z => by ring
  simp only [e]
  rw [← Finset.sum_mul, h2]
  ring

/-- `1ᵀ T c = 64 (Σ c)`. -/
theorem sum_formVec (hG : IsSRG88 G) (c : Fin 88 → ℚ) : ∑ z, formVec G c z = 64 * ∑ y, c y := by
  simp only [formVec_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have hc : (∑ z, (censusForm G z y : ℚ)) = 64 := by
    exact_mod_cast sum_censusForm_col hG y
  rw [hc]

/-- **`⟨S c, S d⟩ = cᵀ T d`.** -/
theorem censusRoot_dot (hG : IsSRG88 G) (c d : Fin 88 → ℚ) :
    (censusRoot G).mulVec c ⬝ᵥ (censusRoot G).mulVec d = ∑ x, c x * formVec G d x := by
  simp only [dotProduct, Matrix.mulVec, formVec_apply]
  have e : ∀ z, (∑ x, censusRoot G z x * c x) * ∑ y, censusRoot G z y * d y =
      ∑ x, ∑ y, c x * d y * (censusRoot G x z * censusRoot G z y) := by
    intro z
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [censusRoot_symm G z x]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, censusRoot_mul_self hG x y]
  ring

/-- `⟨S c, S d⟩ = (T c)ᵀ d`. -/
theorem censusRoot_dot' (hG : IsSRG88 G) (c d : Fin 88 → ℚ) :
    (censusRoot G).mulVec c ⬝ᵥ (censusRoot G).mulVec d = ∑ x, formVec G c x * d x := by
  rw [dotProduct_comm, censusRoot_dot hG]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- `T c` is constant on the orbits of an automorphism when `c` is. -/
theorem formVec_map (τ : G ≃g G) (c : Fin 88 → ℚ) (hc : ∀ x, c (τ x) = c x) (z : Fin 88) :
    formVec G c (τ z) = formVec G c z := by
  simp only [formVec_apply]
  rw [← Equiv.sum_comp τ.toEquiv]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (censusForm G (τ z) (τ y) : ℚ) * c (τ y) = _
  rw [censusForm_map, hc]

/-- The indicator vector of a set of vertices. -/
def indVec (O : Finset (Fin 88)) : Fin 88 → ℚ := fun y => if y ∈ O then 1 else 0

/-- **The Gram matrix of the vectors `S · 1_O`** is given by the census form. -/
theorem orbitVec_dot (hG : IsSRG88 G) (O O' : Finset (Fin 88)) :
    (censusRoot G).mulVec (indVec O) ⬝ᵥ (censusRoot G).mulVec (indVec O') =
      ((∑ x ∈ O, ∑ y ∈ O', censusForm G x y : ℤ) : ℚ) := by
  rw [censusRoot_dot hG]
  simp only [formVec_apply, indVec, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- For two sets with a constant number of neighbours (two orbits of an automorphism):
`⟨S 1_O, S 1_O'⟩ = 3 |O ∩ O'| − |O| q + |O| |O'|`. -/
theorem orbitVec_dot_of_const (hG : IsSRG88 G) (O O' : Finset (Fin 88)) (q : ℕ)
    (h : ∀ x ∈ O, nbrIn G O' x = q) :
    (censusRoot G).mulVec (indVec O) ⬝ᵥ (censusRoot G).mulVec (indVec O') =
      3 * ((O ∩ O').card : ℚ) - (O.card : ℚ) * (q : ℚ) + (O.card : ℚ) * (O'.card : ℚ) := by
  rw [orbitVec_dot hG, sum_censusForm_of_const O O' q h]
  push_cast
  ring

/-! ### The space and the lattice -/

namespace Census

/-- Rational functions on the vertices that are constant on the orbits of `σ`. -/
def invQ (σ : G ≃g G) : Submodule ℚ (Fin 88 → ℚ) where
  carrier := {c | ∀ x, c (σ x) = c x}
  add_mem' := by
    intro a b ha hb x
    simp only [Pi.add_apply, ha x, hb x]
  zero_mem' := fun _ => rfl
  smul_mem' := by
    intro q a ha x
    simp only [Pi.smul_apply, ha x]

/-- Integer functions on the vertices that are constant on the orbits of `σ`. -/
def invZ (σ : G ≃g G) : Submodule ℤ (Fin 88 → ℤ) where
  carrier := {u | ∀ x, u (σ x) = u x}
  add_mem' := by
    intro a b ha hb x
    simp only [Pi.add_apply, ha x, hb x]
  zero_mem' := fun _ => rfl
  smul_mem' := by
    intro q a ha x
    simp only [Pi.smul_apply, ha x]

/-- The rational vector of an integer function: the cast `ℤ → ℚ` in every coordinate. -/
def castVec : (Fin 88 → ℤ) →ₗ[ℤ] (Fin 88 → ℚ) := (Int.castAddHom ℚ).toIntLinearMap.compLeft (Fin 88)

theorem castVec_apply (u : Fin 88 → ℤ) (x : Fin 88) : castVec u x = (u x : ℚ) := rfl

/-- The space of the census lattice: the vectors `S c`, `c` rational and constant on orbits. -/
abbrev Space (σ : G ≃g G) : Submodule ℚ (Fin 88 → ℚ) := (invQ σ).map (censusRoot G).mulVecLin

/-- The form of the census lattice: the dot product. -/
def form (σ : G ≃g G) : BilinForm ℚ (Space σ) :=
  IntegralLattices.SubspaceDotForm.form (Space σ)

set_option maxRecDepth 2048 in
theorem form_apply (σ : G ≃g G) (x y : Space σ) : form σ x y = x.val ⬝ᵥ y.val := rfl

theorem form_symm (σ : G ≃g G) : (form σ).IsSymm := IntegralLattices.SubspaceDotForm.form_symm _

theorem form_pos (σ : G ≃g G) (x : Space σ) (hx : x ≠ 0) : 0 < form σ x x :=
  IntegralLattices.SubspaceDotForm.form_pos _ x hx

theorem form_nondegenerate (σ : G ≃g G) : (form σ).Nondegenerate :=
  IntegralLattices.SubspaceDotForm.form_nondegenerate _

omit [DecidableRel G.Adj] in
theorem castVec_mem_invQ (σ : G ≃g G) (u : invZ σ) : castVec u.val ∈ invQ σ := by
  intro x
  rw [castVec_apply, castVec_apply, u.property x]

/-- `u ↦ S u` on the integer functions constant on orbits. -/
def toSpace (σ : G ≃g G) : invZ σ →ₗ[ℤ] Space σ where
  toFun u := ⟨(censusRoot G).mulVec (castVec u.val),
    Submodule.mem_map.mpr ⟨castVec u.val, castVec_mem_invQ σ u, rfl⟩⟩
  map_add' u v := by
    apply Subtype.ext
    change (censusRoot G).mulVec (castVec (u.val + v.val)) =
      (censusRoot G).mulVec (castVec u.val) + (censusRoot G).mulVec (castVec v.val)
    rw [map_add, Matrix.mulVec_add]
  map_smul' k u := by
    apply Subtype.ext
    change (censusRoot G).mulVec (castVec (k • u.val)) = k • (censusRoot G).mulVec (castVec u.val)
    rw [map_zsmul, Matrix.mulVec_smul]

/-- **The census lattice** of `σ`. -/
def lattice (σ : G ≃g G) : Submodule ℤ (Space σ) := LinearMap.range (toSpace σ)

theorem mem_lattice (σ : G ≃g G) (x : Space σ) :
    x ∈ lattice σ ↔ ∃ u : Fin 88 → ℤ, (∀ y, u (σ y) = u y) ∧
      x.val = (censusRoot G).mulVec (fun y => (u y : ℚ)) := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, u.property, rfl⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨⟨u, hu⟩, Subtype.ext hx.symm⟩

theorem lattice_fg (σ : G ≃g G) : (lattice σ).FG := by
  rw [lattice, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

/-- The lattice spans the space. -/
theorem lattice_spans (σ : G ≃g G) : Submodule.span ℚ (lattice σ : Set (Space σ)) = ⊤ := by
  apply top_unique
  rintro ⟨x, hx⟩ -
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hx
  have hint : ∀ y, ∃ k : ℤ, ((∏ z, (c z).den : ℕ) : ℚ) * c y = k := by
    intro y
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun z => (c z).den) (Finset.mem_univ y)
    refine ⟨m * (c y).num, ?_⟩
    rw [hm]
    push_cast
    rw [mul_comm ((c y).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  choose u hu using hint
  have hN : ((∏ z, (c z).den : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun z _ => (c z).den_pos).ne'
  have huinv : ∀ y, u (σ y) = u y := by
    intro y
    have h1 := hu (σ y)
    rw [hc y, hu y] at h1
    exact_mod_cast h1.symm
  have hmem : toSpace σ ⟨u, huinv⟩ ∈ lattice σ := ⟨_, rfl⟩
  have heq : (⟨(censusRoot G).mulVecLin c, hx⟩ : Space σ) =
      (1 / ((∏ z, (c z).den : ℕ) : ℚ)) • toSpace σ ⟨u, huinv⟩ := by
    apply Subtype.ext
    change (censusRoot G).mulVec c =
      (1 / ((∏ z, (c z).den : ℕ) : ℚ)) • (censusRoot G).mulVec (castVec u)
    rw [← Matrix.mulVec_smul]
    congr 1
    funext y
    rw [Pi.smul_apply, castVec_apply, ← hu y, smul_eq_mul]
    field_simp
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

/-- The lattice is integral. -/
theorem lattice_integral (hG : IsSRG88 G) (σ : G ≃g G) :
    lattice σ ≤ (form σ).dualSubmodule (lattice σ) := by
  intro x hx y hy
  obtain ⟨u, -, hxu⟩ := (mem_lattice σ x).mp hx
  obtain ⟨v, -, hyv⟩ := (mem_lattice σ y).mp hy
  refine Submodule.mem_one.mpr ⟨∑ a, u a * ∑ b, censusForm G a b * v b, ?_⟩
  rw [form_apply, hxu, hyv, censusRoot_dot hG]
  simp [formVec_apply]

/-- The lattice is even. -/
theorem lattice_even (hG : IsSRG88 G) (σ : G ≃g G) :
    IntegralLattices.EvenExtension.EvenOn (form σ) (lattice σ) := by
  intro x hx
  obtain ⟨u, -, hxu⟩ := (mem_lattice σ x).mp hx
  obtain ⟨m, hm⟩ := censusForm_even G u
  refine ⟨m, ?_⟩
  have key : (∑ a, (u a : ℚ) * formVec G (fun y => (u y : ℚ)) a) =
      ((u ⬝ᵥ (censusForm G).mulVec u : ℤ) : ℚ) := by
    simp [dotProduct, Matrix.mulVec, formVec_apply]
  rw [form_apply, hxu, censusRoot_dot hG, key, hm]
  push_cast
  ring

/-! ### The dual lattice: `360 · Φ# ⊆ Φ` -/

/-- If `T d = k T c` and `Σ d = k Σ c`, then `S d = k S c`. -/
theorem censusRoot_mulVec_eq_of (c d : Fin 88 → ℚ) (k : ℚ)
    (hT : ∀ w, formVec G d w = k * formVec G c w) (hs : ∑ y, d y = k * ∑ y, c y) :
    (censusRoot G).mulVec d = k • (censusRoot G).mulVec c := by
  funext w
  rw [Pi.smul_apply, censusRoot_mulVec_apply, censusRoot_mulVec_apply, hT, hs, smul_eq_mul]
  ring

/-- The integer function `27 e_a + 2 − 3 T e_a`.  Its vector `S ·` is the all-ones vector, eight times
the vector `w` of the census lattice. -/
def unitVec (G : SimpleGraph (Fin 88)) [DecidableRel G.Adj] (a : Fin 88) : Fin 88 → ℤ :=
  fun y => 27 * (if y = a then 1 else 0) + 2 - 3 * censusForm G y a

theorem unitVec_map (σ : G ≃g G) (a : Fin 88) (ha : σ a = a) (y : Fin 88) :
    unitVec G a (σ y) = unitVec G a y := by
  have h1 : censusForm G (σ y) a = censusForm G y a := by
    have h := censusForm_map σ y a
    rwa [ha] at h
  have h2 : (σ y = a) = (y = a) := by
    apply propext
    constructor
    · intro h
      apply σ.injective
      rw [h, ha]
    · intro h
      rw [h, ha]
  simp only [unitVec, h1, h2]

/-- `T (27 e_a + 2 − 3 T e_a) = 8 · 1`. -/
theorem formVec_unitVec (hG : IsSRG88 G) (a w : Fin 88) :
    formVec G (fun y => ((unitVec G a y : ℤ) : ℚ)) w = 8 := by
  have h2 : (∑ y, (censusForm G w y : ℚ) * (censusForm G y a : ℚ)) = 9 * (censusForm G w a : ℚ) + 40 := by
    exact_mod_cast sum_censusForm_mul hG w a
  have hr : (∑ y, (censusForm G w y : ℚ)) = 64 := by
    exact_mod_cast sum_censusForm_row hG w
  have e : ∀ y, (censusForm G w y : ℚ) * ((unitVec G a y : ℤ) : ℚ) =
      27 * (if y = a then (censusForm G w y : ℚ) else 0) + 2 * (censusForm G w y : ℚ)
        - 3 * ((censusForm G w y : ℚ) * (censusForm G y a : ℚ)) := by
    intro y
    simp only [unitVec]
    push_cast
    by_cases h : y = a
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  simp only [formVec_apply, e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h2, hr, Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
  ring

/-- `Σ (27 e_a + 2 − 3 T e_a) = 11`. -/
theorem sum_unitVec (hG : IsSRG88 G) (a : Fin 88) : ∑ y, ((unitVec G a y : ℤ) : ℚ) = 11 := by
  have hc : (∑ y, (censusForm G y a : ℚ)) = 64 := by
    exact_mod_cast sum_censusForm_col hG a
  have e : ∀ y, ((unitVec G a y : ℤ) : ℚ) =
      27 * (if y = a then (1 : ℚ) else 0) + 2 * 1 - 3 * (censusForm G y a : ℚ) := by
    intro y
    simp only [unitVec]
    push_cast
    ring
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hc, Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a)]
  simp
  norm_num

/-- **Integrality in the dual lattice.**  Let `σ⁵ = 1` and `σ a = a`.  Every `x` in the dual lattice
is `S c` with `c` constant on orbits such that `5 T c` is an integer function (pair `x` with the
orbit sums) and `(T c) a` is an integer (pair `x` with `S e_a`). -/
theorem dual_integrality (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (a : Fin 88) (ha : σ a = a)
    (x : Space σ) (hx : x ∈ (form σ).dualSubmodule (lattice σ)) :
    ∃ (c : Fin 88 → ℚ) (τ : Fin 88 → ℤ) (ta : ℤ), c ∈ invQ σ ∧ x.val = (censusRoot G).mulVec c ∧
      (∀ y, 5 * formVec G c y = τ y) ∧ formVec G c a = ta := by
  obtain ⟨c, hc, hxc⟩ := Submodule.mem_map.mp x.property
  have hxc' : x.val = (censusRoot G).mulVec c := hxc.symm
  have ht_inv : ∀ z, formVec G c (σ z) = formVec G c z := formVec_map σ c hc
  have ht_pow : ∀ (j : ℕ) (z : Fin 88), formVec G c ((σ ^ j) z) = formVec G c z := by
    intro j
    induction j with
    | zero => intro z; simp
    | succ j ih =>
      intro z
      rw [pow_succ']
      change formVec G c (σ ((σ ^ j) z)) = _
      rw [ht_inv, ih]
  -- pairing of `x` with the vectors of the lattice
  have hpair : ∀ u : Fin 88 → ℤ, (∀ y, u (σ y) = u y) →
      ∃ n : ℤ, ∑ y, formVec G c y * (u y : ℚ) = n := by
    intro u hu
    have h := hx (toSpace σ ⟨u, hu⟩) ⟨_, rfl⟩
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp h
    refine ⟨n, ?_⟩
    have h1 : form σ x (toSpace σ ⟨u, hu⟩) =
        (censusRoot G).mulVec c ⬝ᵥ (censusRoot G).mulVec (castVec u) := by
      rw [form_apply, hxc']
      rfl
    rw [h1, censusRoot_dot' hG] at hn
    exact hn.symm
  -- `5 t` is an integer function
  have h5 : ∀ y, ∃ n : ℤ, 5 * formVec G c y = n := by
    intro y
    have hu : ∀ z, (∑ j ∈ range 5, if (σ ^ j) (σ z) = y then (1 : ℤ) else 0) =
        ∑ j ∈ range 5, if (σ ^ j) z = y then (1 : ℤ) else 0 := by
      intro z
      have e : ∀ j : ℕ, (σ ^ j) (σ z) = (σ ^ (j + 1)) z := by
        intro j
        rw [pow_succ]
        rfl
      simp only [e]
      have h1 := Finset.sum_range_succ' (fun j => if (σ ^ j) z = y then (1 : ℤ) else 0) 5
      have h2 := Finset.sum_range_succ (fun j => if (σ ^ j) z = y then (1 : ℤ) else 0) 5
      simp only [hσ5, pow_zero] at h1 h2
      linarith
    obtain ⟨n, hn⟩ := hpair (fun z => ∑ j ∈ range 5, if (σ ^ j) z = y then (1 : ℤ) else 0) hu
    refine ⟨n, ?_⟩
    rw [← hn]
    have e1 : ∀ z, formVec G c z *
        (((∑ j ∈ range 5, if (σ ^ j) z = y then (1 : ℤ) else 0 : ℤ)) : ℚ) =
        ∑ j ∈ range 5, if z = (σ ^ j).symm y then formVec G c y else 0 := by
      intro z
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : (σ ^ j) z = y
      · have hz : z = (σ ^ j).symm y := by
          rw [← h]
          simp
        rw [ite_eq_left h, ite_eq_left hz, mul_one, ← h, ht_pow]
      · have hz : ¬z = (σ ^ j).symm y := by
          intro hz
          apply h
          rw [hz]
          simp
        rw [ite_eq_right h, ite_eq_right hz, mul_zero]
    simp only [e1]
    rw [Finset.sum_comm]
    simp
  -- `t a` is an integer
  have hta : ∃ n : ℤ, formVec G c a = n := by
    have hu : ∀ z, (if σ z = a then (1 : ℤ) else 0) = if z = a then (1 : ℤ) else 0 := by
      intro z
      have h2 : (σ z = a) = (z = a) := by
        apply propext
        constructor
        · intro h
          apply σ.injective
          rw [h, ha]
        · intro h
          rw [h, ha]
      simp only [h2]
    obtain ⟨n, hn⟩ := hpair (fun z => if z = a then (1 : ℤ) else 0) hu
    refine ⟨n, ?_⟩
    rw [← hn]
    push_cast
    simp
  choose τ hτ using h5
  obtain ⟨ta, hta⟩ := hta
  exact ⟨c, τ, ta, hc, hxc', hτ, hta⟩

/-- **`360 · Φ# ⊆ Φ`** for an automorphism with `σ⁵ = 1` and a fixed vertex `a`.  For `x = S c` in the
dual lattice put `t = T c`; then `5 t` is an integer function, `t a` is an integer, and
`360 x = S (8 · 5 t − E (27 e_a + 2 − 3 T e_a))` with the integer `E = (T (5 t)) a − 45 t a = 200 Σ c`. -/
theorem lattice_dual (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (a : Fin 88) (ha : σ a = a) :
    ∀ x ∈ (form σ).dualSubmodule (lattice σ), (360 : ℤ) • x ∈ lattice σ := by
  intro x hx
  obtain ⟨c, τ, ta, hc, hxc', hτ, hta⟩ := dual_integrality hG σ hσ5 a ha x hx
  have ht_inv : ∀ z, formVec G c (σ z) = formVec G c z := formVec_map σ c hc
  have hτinv : ∀ y, τ (σ y) = τ y := by
    intro y
    have h1 := hτ (σ y)
    rw [ht_inv, hτ y] at h1
    exact_mod_cast h1.symm
  have hE : ((∑ z, censusForm G a z * τ z - 45 * ta : ℤ) : ℚ) = 200 * ∑ y, c y := by
    push_cast
    have h1 : ∑ z, (censusForm G a z : ℚ) * (τ z : ℚ) = 5 * formVec G (formVec G c) a := by
      rw [formVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hτ z]
      ring
    rw [h1, formVec_formVec hG, ← hta]
    ring
  set E : ℤ := ∑ z, censusForm G a z * τ z - 45 * ta with hEdef
  have huinv : ∀ y, 8 * τ (σ y) - E * unitVec G a (σ y) = 8 * τ y - E * unitVec G a y := by
    intro y
    rw [hτinv, unitVec_map σ a ha]
  refine (mem_lattice σ _).mpr ⟨fun y => 8 * τ y - E * unitVec G a y, huinv, ?_⟩
  have hval : ((360 : ℤ) • x).val = (360 : ℚ) • (censusRoot G).mulVec c := by
    have h1 : ((360 : ℤ) • x).val = (360 : ℤ) • x.val := map_zsmul (Space σ).subtype 360 x
    rw [h1, hxc']
    funext w
    simp
  rw [hval]
  symm
  apply censusRoot_mulVec_eq_of
  · intro w
    have e : ∀ y, (censusForm G w y : ℚ) * ((8 * τ y - E * unitVec G a y : ℤ) : ℚ) =
        40 * ((censusForm G w y : ℚ) * formVec G c y) -
          (E : ℚ) * ((censusForm G w y : ℚ) * ((unitVec G a y : ℤ) : ℚ)) := by
      intro y
      push_cast
      rw [← hτ y]
      ring
    have h1 : ∑ y, (censusForm G w y : ℚ) * formVec G c y = formVec G (formVec G c) w := rfl
    have h2 : ∑ y, (censusForm G w y : ℚ) * ((unitVec G a y : ℤ) : ℚ) = 8 := formVec_unitVec hG a w
    rw [formVec_apply]
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, formVec_formVec hG, hE]
    ring
  · have e : ∀ y, ((8 * τ y - E * unitVec G a y : ℤ) : ℚ) =
        40 * formVec G c y - (E : ℚ) * ((unitVec G a y : ℤ) : ℚ) := by
      intro y
      push_cast
      rw [← hτ y]
      ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_formVec hG, sum_unitVec hG, hE]
    ring

/-- **`45 · Φ# ⊆ Φ + ℤ w`**, `w` the constant vector `1/8`: for `x` in the dual lattice there are an
integer function `τ` constant on orbits and an integer `E` with `45 x = S τ − E w`. -/
theorem dual_decomp (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (a : Fin 88) (ha : σ a = a)
    (x : Space σ) (hx : x ∈ (form σ).dualSubmodule (lattice σ)) :
    ∃ (τ : Fin 88 → ℤ) (E : ℤ), (∀ y, τ (σ y) = τ y) ∧
      ∀ z, 45 * x.val z = (censusRoot G).mulVec (fun y => (τ y : ℚ)) z - (E : ℚ) / 8 := by
  obtain ⟨c, τ, ta, hc, hxc', hτ, hta⟩ := dual_integrality hG σ hσ5 a ha x hx
  have ht_inv : ∀ z, formVec G c (σ z) = formVec G c z := formVec_map σ c hc
  have hτinv : ∀ y, τ (σ y) = τ y := by
    intro y
    have h1 := hτ (σ y)
    rw [ht_inv, hτ y] at h1
    exact_mod_cast h1.symm
  have hE : ((∑ z, censusForm G a z * τ z - 45 * ta : ℤ) : ℚ) = 200 * ∑ y, c y := by
    push_cast
    have h1 : ∑ z, (censusForm G a z : ℚ) * (τ z : ℚ) = 5 * formVec G (formVec G c) a := by
      rw [formVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hτ z]
      ring
    rw [h1, formVec_formVec hG, ← hta]
    ring
  refine ⟨τ, ∑ z, censusForm G a z * τ z - 45 * ta, hτinv, ?_⟩
  intro z
  have hτq : (fun y => (τ y : ℚ)) = fun y => 5 * formVec G c y := by
    funext y
    rw [hτ y]
  have h1 : formVec G (fun y => 5 * formVec G c y) z = 5 * formVec G (formVec G c) z := by
    simp only [formVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring_nf
  have h2 : ∑ y, 5 * formVec G c y = 5 * ∑ y, formVec G c y := by
    rw [Finset.mul_sum]
  rw [hxc', hE, hτq, censusRoot_mulVec_apply, censusRoot_mulVec_apply, h1, h2, formVec_formVec hG,
    sum_formVec hG]
  ring

/-! ### The dimension -/

/-- The averaging matrix `(1/5)(1 + P + P² + P³ + P⁴)`. -/
abbrev avg (σ : G ≃g G) : Matrix (Fin 88) (Fin 88) ℚ := (1 / 5 : ℚ) • ∑ j ∈ range 5, pm ℚ σ ^ j

omit [DecidableRel G.Adj] in
theorem pm_mulVec (σ : G ≃g G) (v : Fin 88 → ℚ) (x : Fin 88) : (pm ℚ σ).mulVec v (σ x) = v x := by
  simp only [Matrix.mulVec, dotProduct, pm_apply, ite_mul, one_mul, zero_mul]
  have e : ∀ y, (σ y = σ x) = (y = x) := fun y => propext σ.injective.eq_iff
  simp only [e]
  rw [Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)]

omit [DecidableRel G.Adj] in
theorem pm_mulVec_of_inv (σ : G ≃g G) (c : Fin 88 → ℚ) (hc : c ∈ invQ σ) :
    (pm ℚ σ).mulVec c = c := by
  funext z
  have h := pm_mulVec σ c (σ.symm z)
  rw [RelIso.apply_symm_apply] at h
  rw [h, ← hc (σ.symm z), RelIso.apply_symm_apply]

omit [DecidableRel G.Adj] in
theorem pm_pow_mulVec_of_inv (σ : G ≃g G) (c : Fin 88 → ℚ) (hc : c ∈ invQ σ) (j : ℕ) :
    (pm ℚ σ ^ j).mulVec c = c := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← Matrix.mulVec_mulVec, pm_mulVec_of_inv σ c hc, ih]

omit [DecidableRel G.Adj] in
/-- The averaging matrix fixes the functions constant on orbits. -/
theorem avg_mulVec_of_inv (σ : G ≃g G) (c : Fin 88 → ℚ) (hc : c ∈ invQ σ) :
    (avg σ).mulVec c = c := by
  rw [avg, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [pm_pow_mulVec_of_inv σ c hc]
  rw [Finset.sum_const, Finset.card_range]
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply]
  have h5 : ((5 : ℕ) : Fin 88 → ℚ) z = 5 := rfl
  rw [h5]
  ring

omit [DecidableRel G.Adj] in
theorem pm_mul_avg (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) : pm ℚ σ * avg σ = avg σ := by
  have hP5 : pm ℚ σ ^ 5 = 1 := by rw [pm_pow, hσ5, pm_one]
  have h1 := Finset.sum_range_succ' (fun j => pm ℚ σ ^ j) 5
  have h2 := Finset.sum_range_succ (fun j => pm ℚ σ ^ j) 5
  rw [hP5] at h2
  rw [pow_zero] at h1
  have h3 : ∑ j ∈ range 5, pm ℚ σ ^ (j + 1) = ∑ j ∈ range 5, pm ℚ σ ^ j :=
    add_right_cancel (h1.symm.trans h2)
  rw [avg, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  rw [← h3]
  exact Finset.sum_congr rfl fun j _ => (pow_succ' _ _).symm

omit [DecidableRel G.Adj] in
/-- The averaging matrix maps into the functions constant on orbits. -/
theorem avg_mulVec_mem (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (v : Fin 88 → ℚ) :
    (avg σ).mulVec v ∈ invQ σ := by
  intro x
  have h := pm_mulVec σ ((avg σ).mulVec v) x
  rw [Matrix.mulVec_mulVec, pm_mul_avg σ hσ5] at h
  exact h

theorem censusRoot_mulVec_mem (σ : G ≃g G) (c : Fin 88 → ℚ) (hc : c ∈ invQ σ) :
    (censusRoot G).mulVec c ∈ invQ σ := by
  intro x
  rw [censusRoot_mulVec_apply, censusRoot_mulVec_apply, formVec_map σ c hc]

/-- `W v = S ((11 v − S v) / 24)`. -/
theorem projW_mulVec (hG : IsSRG88 G) (v : Fin 88 → ℚ) : (projW ℚ G).mulVec v =
    (censusRoot G).mulVec ((1 / 24 : ℚ) • ((11 : ℚ) • v - (censusRoot G).mulVec v)) := by
  have hW : projW ℚ G = (1 / 24 : ℚ) • ((11 : ℚ) • censusRoot G - censusRoot G * censusRoot G) := by
    ext x y
    have h := projW_eq hG x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul]
    linarith
  rw [hW, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem avg_mul_projW (σ : G ≃g G) : avg σ * projW ℚ G = projW ℚ G * avg σ := by
  have hPW : pm ℚ σ * projW ℚ G = projW ℚ G * pm ℚ σ := pm_commute ℚ σ _ (projW_map ℚ σ)
  have hpowW : ∀ j : ℕ, pm ℚ σ ^ j * projW ℚ G = projW ℚ G * pm ℚ σ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hPW, ← mul_assoc, ih, mul_assoc]
  rw [avg, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => hpowW j

/-- The space of the census lattice is the space of the invariant vectors in the range of `T`. -/
theorem space_eq_range (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) :
    Space σ = LinearMap.range (avg σ * projW ℚ G).mulVecLin := by
  apply le_antisymm
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hx
    refine LinearMap.mem_range.mpr ⟨(censusRoot G).mulVec c, ?_⟩
    change (avg σ * projW ℚ G).mulVec ((censusRoot G).mulVec c) = (censusRoot G).mulVec c
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec c (projW ℚ G), projW_mul_censusRoot hG]
    exact avg_mulVec_of_inv σ _ (censusRoot_mulVec_mem σ c hc)
  · intro x hx
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hx
    change (avg σ * projW ℚ G).mulVec v ∈ Space σ
    rw [avg_mul_projW, ← Matrix.mulVec_mulVec, projW_mulVec hG]
    have ha := avg_mulVec_mem σ hσ5 v
    exact Submodule.mem_map.mpr ⟨_, (invQ σ).smul_mem _
      ((invQ σ).sub_mem ((invQ σ).smul_mem _ ha) (censusRoot_mulVec_mem σ _ ha)), rfl⟩

/-- **The census lattice of an automorphism of order 5 has rank 9.** -/
theorem finrank_space (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) :
    Module.finrank ℚ (Space σ) = 9 := by
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  rw [space_eq_range hG σ hσ5]
  exact rank_invariant_range hG σ hord

/-! ### The maximal even overlattice -/

theorem exists_fixed (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) : ∃ a, σ a = a := by
  have h := phi_eq_three_of_orderOf_eq_five σ hord hG
  have hpos : 0 < phi σ := by omega
  unfold phi at hpos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨a, by simpa using ha⟩

/-- **The maximal even overlattice of the census lattice.**  For an automorphism of order 5 the
census lattice `Φ` has a maximal even overlattice `M`; it is finitely generated and spans the space,
its discriminant group is finite and killed by 360, and its discriminant form is anisotropic and
nondegenerate. -/
theorem maximal_even (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) :
    ∃ (M : Submodule ℤ (Space σ))
      (hM : IntegralLattices.MaximalEvenEnlargement.Admissible (form σ) (lattice σ) M),
      M.FG ∧ Submodule.span ℚ (M : Set (Space σ)) = ⊤ ∧
      (∀ N, IntegralLattices.MaximalEvenEnlargement.Admissible (form σ) (lattice σ) N → M ≤ N → N ≤ M) ∧
      Finite (IntegralLattices.DiscriminantGroup.Disc (form σ) M) ∧
      (IntegralLattices.DiscriminantQuadratic.quadratic (form σ) (form_symm σ) M hM.2.2).Anisotropic ∧
      (IntegralLattices.DiscriminantQuadratic.quadratic (form σ) (form_symm σ) M
        hM.2.2).polarBilin.Nondegenerate ∧
      ∀ q : IntegralLattices.DiscriminantGroup.Disc (form σ) M, (360 : ℤ) • q = 0 := by
  have hσ5 : σ ^ 5 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  obtain ⟨a, ha⟩ := exists_fixed hG σ hord
  have hdual : ∀ x ∈ (form σ).dualSubmodule (lattice σ), ((360 : ℕ) : ℤ) • x ∈ lattice σ := by
    exact_mod_cast lattice_dual hG σ hσ5 a ha
  obtain ⟨M, hM, hmax⟩ := IntegralLattices.MaximalEvenEnlargement.exists_maximal_even (form σ) (lattice σ)
    360 hdual (lattice_fg σ) (lattice_integral hG σ) (lattice_even hG σ)
  refine ⟨M, hM,
    IntegralLattices.MaximalEvenEnlargement.overlattice_fg (form σ) (lattice σ) 360 hdual (lattice_fg σ) M hM.1
      hM.2.1,
    IntegralLattices.MaximalEvenEnlargement.overlattice_span (lattice σ) (lattice_spans σ) M hM.1, hmax,
    IntegralLattices.MaximalEvenEnlargement.discriminant_finite (form σ) (lattice σ) 360 hdual (lattice_fg σ)
      M hM.1,
    IntegralLattices.MaximalEvenEnlargement.maximal_quadratic_anisotropic (form σ) (lattice σ) (form_symm σ)
      M hM hmax,
    IntegralLattices.MaximalEvenEnlargement.enlargement_pairing_nondegenerate (form σ) (lattice σ) 360 hdual
      (form_symm σ) (form_nondegenerate σ) (lattice_fg σ) (lattice_spans σ) M hM, ?_⟩
  intro q
  exact_mod_cast IntegralLattices.MaximalEvenEnlargement.discriminant_killed (form σ) (lattice σ) 360 hdual
    M hM.1 q

end Census

end CensusLattice

end SRG88O5O11
