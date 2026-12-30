import IntegralLattices.E8Lattice
import IntegralLattices.SignedPerm
import IntegralLattices.LatticeAut

/-! Automorphisms of the `E8` lattice: rational isometries of `Fin 8 → ℚ`
preserving `e8Lattice`. Two explicit families are constructed: signed
permutations of the coordinates with an even number of sign changes, and
reflections in roots. Together they act transitively on the `240` roots:
an integer root `±e_i ± e_j` is moved to `e_0 + e_1` by an even signed
permutation, and a half root `(±1/2)^8` is first moved to the all-halves
vector by an even sign change and then reflected in the root
`half 8 - (e_0 + e_1)` onto `e_0 + e_1`. -/

namespace IntegralLattices.E8Automorphisms

open LinearMap (BilinForm)
open RootLatticeD E8Lattice SignedPerm
open scoped BigOperators

/-! ### Automorphisms -/

/-- An automorphism of `E8`: a rational linear automorphism of `E 8` preserving the dot form and mapping the
lattice onto itself (`LatticeAut`: identity, composition, inverse). -/
abbrev Aut8 : Type := LatticeAut (dotForm 8) e8Lattice

/-! ### Signed permutations -/

/-- An even signed permutation maps the lattice into itself: sign changes
preserve the parity of an integer vector, and an even number of sign changes
moves the all-halves coset to itself. -/
theorem signedPerm_mem (σ : Equiv.Perm (Fin 8)) (s : Fin 8 → ℤˣ) (hs : Even (minusCount s))
    (x : E 8) (hx : x ∈ e8Lattice) : signedPerm σ s x ∈ e8Lattice := by
  obtain ⟨t, ht⟩ := hs
  have hsh : ∑ i, (shift (s i) : ℚ) = -(t + t) := by
    have h := congrArg (fun z : ℤ => (z : ℚ)) (sum_shift s)
    simp only [ht] at h
    push_cast at h
    exact h
  obtain ⟨hint | hhalf, m, hm⟩ := hx
  · choose k hk using hint
    refine ⟨Or.inl fun i => ⟨(s i : ℤ) * k (σ⁻¹ i), ?_⟩,
      ∑ i, shift (s i) * k (σ⁻¹ i) + m, ?_⟩
    · rw [signedPerm_apply, hk, sgn]
      push_cast
      ring
    · rw [sum_signedPerm, hm]
      push_cast
      simp only [hk]
      ring
  · choose k hk using hhalf
    refine ⟨Or.inr fun i => ⟨(s i : ℤ) * k (σ⁻¹ i) + shift (s i), ?_⟩,
      ∑ i, shift (s i) * k (σ⁻¹ i) - t + m, ?_⟩
    · have hu := sgn_eq_shift (s i)
      rw [sgn] at hu
      rw [signedPerm_apply, hk, sgn]
      push_cast
      rw [hu]
      ring
    · rw [sum_signedPerm, hm]
      have h : ∑ i, (shift (s i) : ℚ) * x (σ⁻¹ i) =
          ∑ i, (shift (s i) : ℚ) * k (σ⁻¹ i) + (1/2) * ∑ i, (shift (s i) : ℚ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hk]
        ring
      rw [h, hsh]
      push_cast
      ring

/-- The automorphism given by an even signed permutation. -/
def signedPermAut (σ : Equiv.Perm (Fin 8)) (s : Fin 8 → ℤˣ) (hs : Even (minusCount s)) :
    Aut8 :=
  LatticeAut.ofMaps (signedPerm σ s) (signedPerm_isometry σ s) (signedPerm_mem σ s hs)
    (fun x hx => by
      rw [signedPerm_symm]
      exact signedPerm_mem σ⁻¹ (s ∘ σ) (by rwa [minusCount_comp]) x hx)

theorem signedPermAut_apply (σ : Equiv.Perm (Fin 8)) (s : Fin 8 → ℤˣ)
    (hs : Even (minusCount s)) (x : E 8) : (signedPermAut σ s hs).1 x = signedPerm σ s x := rfl

/-! ### Reflections in roots -/

/-- The reflection `x ↦ x - (x · r) r` in a vector `r`. -/
def reflect (r x : E 8) : E 8 := x - dotForm 8 x r • r

theorem reflect_reflect (r : E 8) (hr : dotForm 8 r r = 2) (x : E 8) :
    reflect r (reflect r x) = x := by
  simp only [reflect, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hr]
  module

theorem reflect_isometry (r : E 8) (hr : dotForm 8 r r = 2) (x y : E 8) :
    dotForm 8 (reflect r x) (reflect r y) = dotForm 8 x y := by
  simp only [reflect, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hr]
  rw [(dotForm_isSymm 8).eq r y]
  ring

theorem reflect_of_orthogonal (r x : E 8) (h : dotForm 8 x r = 0) : reflect r x = x := by
  rw [reflect, h, zero_smul, sub_zero]

/-- Reflections in lattice roots preserve the lattice, by integrality. -/
theorem reflect_mem (r : E 8) (hr : r ∈ e8Lattice) (x : E 8) (hx : x ∈ e8Lattice) :
    reflect r x ∈ e8Lattice := by
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (e8Lattice_integral hr x hx)
  change (k : ℚ) = dotForm 8 r x at hk
  rw [reflect, (dotForm_isSymm 8).eq x r, ← hk, Int.cast_smul_eq_zsmul]
  exact Submodule.sub_mem _ hx (Submodule.smul_mem _ k hr)

/-- The reflection in a norm-two vector as a linear automorphism. -/
def reflectEquiv (r : E 8) (hr : dotForm 8 r r = 2) : E 8 ≃ₗ[ℚ] E 8 where
  toFun := reflect r
  map_add' x y := by
    simp only [reflect, map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [reflect, map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub,
      smul_smul]
  invFun := reflect r
  left_inv := reflect_reflect r hr
  right_inv := reflect_reflect r hr

/-- The automorphism given by reflection in a root. -/
def reflectAut (r : E 8) (hr : r ∈ e8Lattice) (h2 : dotForm 8 r r = 2) : Aut8 :=
  LatticeAut.ofMaps (reflectEquiv r h2) (reflect_isometry r h2) (reflect_mem r hr)
    (fun x hx => reflect_mem r hr x hx)

theorem reflectAut_apply (r : E 8) (hr : r ∈ e8Lattice) (h2 : dotForm 8 r r = 2) (x : E 8) :
    (reflectAut r hr h2).1 x = reflect r x := rfl

/-! ### Transitivity on roots: integer roots -/

/-- Signs `a, b` at `0, 1`, the compensating sign `a * b` at `2`, and `1` elsewhere. -/
def pairSigns (a b : ℤˣ) : Fin 8 → ℤˣ :=
  fun k => if k = 0 then a else if k = 1 then b else if k = 2 then a * b else 1

theorem pairSigns_zero (a b : ℤˣ) : pairSigns a b 0 = a := rfl

theorem pairSigns_one (a b : ℤˣ) : pairSigns a b 1 = b := rfl

theorem pairSigns_even (a b : ℤˣ) : Even (minusCount (pairSigns a b)) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    decide

/-- Every integer root `±e_i ± e_j` is moved to `e_0 + e_1` by an even signed
permutation. -/
theorem exists_aut_pair (i j : Fin 8) (hij : i ≠ j) (a b : ℤˣ) :
    ∃ φ : Aut8, φ.1 (sgn a • e i + sgn b • e j) = e 0 + e 1 := by
  obtain ⟨σ, hi, hj⟩ := exists_perm_two hij
  refine ⟨signedPermAut σ (pairSigns a b) (pairSigns_even a b), ?_⟩
  rw [signedPermAut_apply, map_add, signedPerm_smul_e, signedPerm_smul_e, hi, hj, pairSigns_zero,
    pairSigns_one, sgn_mul_self, sgn_mul_self, one_smul, one_smul]

/-! ### Transitivity on roots: half roots -/

/-- The sign vector of a Boolean sign pattern (`true` = minus). -/
def halfSigns (t : Fin 8 → Bool) : Fin 8 → ℤˣ := fun i => if t i then -1 else 1

theorem minusCount_halfSigns (t : Fin 8 → Bool) :
    minusCount (halfSigns t) = (Finset.univ.filter (fun i => t i)).card := by
  unfold minusCount
  congr 1
  apply Finset.filter_congr
  intro i _
  unfold halfSigns
  cases t i <;> simp

/-- The even sign change with the signs of a half root moves it to the
all-halves vector. -/
theorem signedPerm_halfSigns (t : Fin 8 → Bool) :
    signedPerm 1 (halfSigns t) (fun i => if t i then -1/2 else 1/2) = half 8 := by
  funext i
  rw [signedPerm_apply, half_apply, inv_one, Equiv.Perm.one_apply]
  unfold halfSigns sgn
  cases t i <;> norm_num

/-- The root `half 8 - (e 0 + e 1)`, of half type with two minus signs. -/
def baseRoot : E 8 := half 8 - (e 0 + e 1)

theorem baseRoot_mem : baseRoot ∈ e8Lattice := Submodule.sub_mem _ half8_mem (e_add_mem 0 1)

theorem baseRoot_norm : dotForm 8 baseRoot baseRoot = 2 := by
  unfold baseRoot
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, dotForm_half_half,
    dotForm_e_left, dotForm_e_right, half_apply, e_apply]
  norm_num

theorem dotForm_half_baseRoot : dotForm 8 (half 8) baseRoot = 1 := by
  unfold baseRoot
  simp only [map_sub, map_add, dotForm_half_half, dotForm_e_right, half_apply]
  norm_num

theorem reflect_baseRoot_half : reflect baseRoot (half 8) = e 0 + e 1 := by
  rw [reflect, dotForm_half_baseRoot, one_smul, baseRoot]
  abel

/-! ### Transitivity on roots -/

/-- Every root of `E8` is moved to `e_0 + e_1` by an automorphism. -/
theorem exists_aut_root (x : E 8) (hx : x ∈ e8Lattice) (h2 : dotForm 8 x x = 2) :
    ∃ φ : Aut8, φ.1 x = Pi.single 0 1 + Pi.single 1 1 := by
  let r : Root8 := ⟨x, hx, h2⟩
  obtain ⟨p, hp⟩ : ∃ p, e8RootEquiv r = p := ⟨_, rfl⟩
  have hr : (e8RootEquiv.symm p).val = x := by rw [← hp, Equiv.symm_apply_apply]
  rcases p with y | t
  · rw [e8RootEquiv_symm_inl] at hr
    obtain ⟨i, j, a, b, hij, hy⟩ := sphere_eq y
    obtain ⟨φ, hφ⟩ := exists_aut_pair i j hij a b
    refine ⟨φ, ?_⟩
    rw [← hr, hy, hφ]
    rfl
  · rw [e8RootEquiv_symm_inr] at hr
    refine ⟨LatticeAut.comp (reflectAut baseRoot baseRoot_mem baseRoot_norm)
      (signedPermAut 1 (halfSigns t.val) (by rw [minusCount_halfSigns]; exact t.property)), ?_⟩
    rw [LatticeAut.comp_apply, signedPermAut_apply, ← hr, signedPerm_halfSigns, reflectAut_apply,
      reflect_baseRoot_half]
    rfl

/-! ### Pairs of roots at inner product `-1`

A root `y` with `(e 0 + e 1) · y = -1` is either `-e_p ± e_j` with `p ∈ {0, 1}`
and `j ∉ {0, 1}`, or a half root with minus signs at `0` and `1`. The
stabiliser of `e 0 + e 1` (signed permutations fixing it and the reflection
in the orthogonal root `half 8 - (e 1 + e 2)`) moves both to `e 2 - e 0`. -/

theorem dotForm_e01_left (y : E 8) : dotForm 8 (e 0 + e 1) y = y 0 + y 1 := by
  rw [map_add, LinearMap.add_apply, dotForm_e_left, dotForm_e_left]

theorem fin_cases_three (i : Fin 8) : i = 0 ∨ i = 1 ∨ (i ≠ 0 ∧ i ≠ 1) := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h0, h1⟩)

/-- Signs `b` at `2` and `3`, and `1` elsewhere. -/
def stabSigns (b : ℤˣ) : Fin 8 → ℤˣ := fun k => if k = 2 ∨ k = 3 then b else 1

theorem stabSigns_zero (b : ℤˣ) : stabSigns b 0 = 1 := rfl

theorem stabSigns_one (b : ℤˣ) : stabSigns b 1 = 1 := rfl

theorem stabSigns_two (b : ℤˣ) : stabSigns b 2 = b := rfl

theorem stabSigns_even (b : ℤˣ) : Even (minusCount (stabSigns b)) := by
  rcases Int.units_eq_one_or b with rfl | rfl <;> decide

/-- The stabiliser of `e 0 + e 1` moves `-e_p ± e_j` (`p ∈ {0, 1}`, `j ∉ {0, 1}`)
to `e 2 - e 0`. -/
theorem exists_stab_integer (p j : Fin 8) (hp : p = 0 ∨ p = 1) (hj0 : j ≠ 0) (hj1 : j ≠ 1)
    (b : ℤˣ) : ∃ ψ : Aut8, ψ.1 (e 0 + e 1) = e 0 + e 1 ∧
      ψ.1 (sgn (-1) • e p + sgn b • e j) = e 2 - e 0 := by
  have hp2 : p ≠ 2 := by rcases hp with rfl | rfl <;> decide
  have hpj : p ≠ j := by
    rcases hp with rfl | rfl
    · exact hj0.symm
    · exact hj1.symm
  let σ : Equiv.Perm (Fin 8) := Equiv.swap 0 p * Equiv.swap 2 j
  have hσp : σ p = 0 := by
    simp only [σ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hp2 hpj, Equiv.swap_apply_right]
  have hσj : σ j = 2 := by
    simp only [σ, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide) hp2.symm]
  refine ⟨signedPermAut σ (stabSigns b) (stabSigns_even b), ?_, ?_⟩
  · rw [signedPermAut_apply, map_add, signedPerm_e, signedPerm_e]
    rcases hp with rfl | rfl
    · have h0 : σ 0 = 0 := by
        simp only [σ, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm, Equiv.swap_apply_left]
      have h1 : σ 1 = 1 := by
        simp only [σ, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj1.symm,
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      rw [h0, h1, stabSigns_zero, stabSigns_one, sgn_one, one_smul, one_smul]
    · have h0 : σ 0 = 1 := by
        simp only [σ, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj0.symm, Equiv.swap_apply_left]
      have h1 : σ 1 = 0 := by
        simp only [σ, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj1.symm, Equiv.swap_apply_right]
      rw [h0, h1, stabSigns_zero, stabSigns_one, sgn_one, one_smul, one_smul, add_comm]
  · rw [signedPermAut_apply, map_add, signedPerm_smul_e, signedPerm_smul_e, hσp, hσj,
      stabSigns_zero, stabSigns_two, sgn_one, one_mul, sgn_mul_self, one_smul, sgn_neg_one,
      neg_one_smul, sub_eq_neg_add]

/-- An integer root at inner product `-1` with `e 0 + e 1` is moved to `e 2 - e 0`
by the stabiliser. -/
theorem exists_stab_of_integer (i j : Fin 8) (hij : i ≠ j) (a b : ℤˣ)
    (h : (sgn a • e i + sgn b • e j) 0 + (sgn a • e i + sgn b • e j) 1 = -1) :
    ∃ ψ : Aut8, ψ.1 (e 0 + e 1) = e 0 + e 1 ∧
      ψ.1 (sgn a • e i + sgn b • e j) = e 2 - e 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, e_apply, smul_eq_mul] at h
  have ha := Int.units_eq_one_or a
  have hb := Int.units_eq_one_or b
  rcases fin_cases_three i with rfl | rfl | ⟨hi0, hi1⟩ <;>
    rcases fin_cases_three j with rfl | rfl | ⟨hj0, hj1⟩
  · exact absurd rfl hij
  · exfalso
    simp at h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [sgn] at h
  · simp [hj0.symm, hj1.symm] at h
    obtain rfl := sgn_eq_neg_one a h
    exact exists_stab_integer 0 j (Or.inl rfl) hj0 hj1 b
  · exfalso
    simp at h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [sgn] at h
  · exact absurd rfl hij
  · simp [hj0.symm, hj1.symm] at h
    obtain rfl := sgn_eq_neg_one a h
    exact exists_stab_integer 1 j (Or.inr rfl) hj0 hj1 b
  · simp [hi0.symm, hi1.symm] at h
    obtain rfl := sgn_eq_neg_one b h
    obtain ⟨ψ, h1, h2⟩ := exists_stab_integer 0 i (Or.inl rfl) hi0 hi1 a
    exact ⟨ψ, h1, by rw [add_comm]; exact h2⟩
  · simp [hi0.symm, hi1.symm] at h
    obtain rfl := sgn_eq_neg_one b h
    obtain ⟨ψ, h1, h2⟩ := exists_stab_integer 1 i (Or.inr rfl) hi0 hi1 a
    exact ⟨ψ, h1, by rw [add_comm]; exact h2⟩
  · exfalso
    simp [hi0.symm, hi1.symm, hj0.symm, hj1.symm] at h

theorem baseRoot_apply (i : Fin 8) : baseRoot i = if i = 0 ∨ i = 1 then -1/2 else 1/2 := by
  simp only [baseRoot, Pi.sub_apply, Pi.add_apply, half_apply, e_apply]
  by_cases h0 : i = 0
  · subst h0
    norm_num
  · by_cases h1 : i = 1
    · subst h1
      norm_num
    · simp [h0, h1]

/-- Signs `1` at `0, 1` and the signs of `t` elsewhere. -/
def stabHalfSigns (t : Fin 8 → Bool) : Fin 8 → ℤˣ :=
  fun i => if i = 0 ∨ i = 1 then 1 else halfSigns t i

theorem minusCount_stabHalfSigns (t : Fin 8 → Bool) (h0 : t 0 = true) (h1 : t 1 = true) :
    (Finset.univ.filter (fun i => t i)).card = minusCount (stabHalfSigns t) + 2 := by
  have h2 : (Finset.univ.filter (fun i : Fin 8 => i = 0 ∨ i = 1)).card = 2 := by decide
  rw [minusCount, ← h2, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h01 : i = 0 ∨ i = 1
  · rcases h01 with rfl | rfl <;> simp [stabHalfSigns, h0, h1]
  · simp only [stabHalfSigns, h01, ite_false, halfSigns]
    cases t i <;> simp

theorem stabHalfSigns_even (t : Fin 8 → Bool)
    (ht : Even (Finset.univ.filter (fun i => t i)).card) (h0 : t 0 = true) (h1 : t 1 = true) :
    Even (minusCount (stabHalfSigns t)) := by
  rw [minusCount_stabHalfSigns t h0 h1] at ht
  obtain ⟨u, hu⟩ := ht
  exact ⟨u - 1, by omega⟩

theorem signedPerm_stabHalfSigns_e01 (t : Fin 8 → Bool) :
    signedPerm 1 (stabHalfSigns t) (e 0 + e 1) = e 0 + e 1 := by
  funext i
  rw [signedPerm_apply, inv_one, Equiv.Perm.one_apply]
  by_cases h01 : i = 0 ∨ i = 1
  · simp [stabHalfSigns, h01, sgn_one]
  · rw [not_or] at h01
    simp [e_apply, h01.1, h01.2]

theorem signedPerm_stabHalfSigns (t : Fin 8 → Bool) (h0 : t 0 = true) (h1 : t 1 = true) :
    signedPerm 1 (stabHalfSigns t) (fun i => if t i then -1/2 else 1/2) = baseRoot := by
  funext i
  rw [signedPerm_apply, inv_one, Equiv.Perm.one_apply, baseRoot_apply]
  by_cases h01 : i = 0 ∨ i = 1
  · rcases h01 with rfl | rfl <;> simp [stabHalfSigns, h0, h1, sgn_one]
  · simp only [stabHalfSigns, h01, ite_false, halfSigns]
    cases t i <;> norm_num [sgn_one, sgn_neg_one]

/-- The root `half 8 - (e 1 + e 2)`, orthogonal to `e 0 + e 1`. -/
def stabRoot : E 8 := baseRoot + (e 0 - e 2)

theorem stabRoot_mem : stabRoot ∈ e8Lattice := Submodule.add_mem _ baseRoot_mem (e_sub_mem 0 2)

theorem stabRoot_norm : dotForm 8 stabRoot stabRoot = 2 := by
  simp only [stabRoot, baseRoot, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    dotForm_half_half, dotForm_e_left, dotForm_e_right, half_apply, e_apply]
  norm_num [Fin.ext_iff]

theorem dotForm_e01_stabRoot : dotForm 8 (e 0 + e 1) stabRoot = 0 := by
  simp only [stabRoot, baseRoot, map_sub, map_add, LinearMap.add_apply, dotForm_e_left,
    dotForm_e_right, half_apply, e_apply]
  norm_num [Fin.ext_iff]

theorem dotForm_baseRoot_stabRoot : dotForm 8 baseRoot stabRoot = 1 := by
  simp only [stabRoot, baseRoot, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    dotForm_half_half, dotForm_e_left, dotForm_e_right, half_apply, e_apply]
  norm_num [Fin.ext_iff]

theorem reflect_stabRoot_e01 : reflect stabRoot (e 0 + e 1) = e 0 + e 1 :=
  reflect_of_orthogonal _ _ dotForm_e01_stabRoot

theorem reflect_stabRoot_baseRoot : reflect stabRoot baseRoot = e 2 - e 0 := by
  rw [reflect, dotForm_baseRoot_stabRoot, one_smul, stabRoot]
  abel

/-- A half root at inner product `-1` with `e 0 + e 1` is moved to `e 2 - e 0` by
the stabiliser. -/
theorem exists_stab_of_half (t : Fin 8 → Bool)
    (ht : Even (Finset.univ.filter (fun i => t i)).card)
    (h : (fun i => if t i then (-1/2 : ℚ) else 1/2) 0 +
      (fun i => if t i then (-1/2 : ℚ) else 1/2) 1 = -1) :
    ∃ ψ : Aut8, ψ.1 (e 0 + e 1) = e 0 + e 1 ∧
      ψ.1 (fun i => if t i then -1/2 else 1/2) = e 2 - e 0 := by
  have h2 : (if t 0 then (-1/2 : ℚ) else 1/2) + (if t 1 then (-1/2 : ℚ) else 1/2) = -1 := h
  have h01 : t 0 = true ∧ t 1 = true := by
    cases ht0 : t 0 <;> cases ht1 : t 1 <;> rw [ht0, ht1] at h2 <;> norm_num at h2
    exact ⟨rfl, rfl⟩
  refine ⟨LatticeAut.comp (reflectAut stabRoot stabRoot_mem stabRoot_norm)
    (signedPermAut 1 (stabHalfSigns t) (stabHalfSigns_even t ht h01.1 h01.2)), ?_, ?_⟩
  · rw [LatticeAut.comp_apply, signedPermAut_apply, signedPerm_stabHalfSigns_e01, reflectAut_apply,
      reflect_stabRoot_e01]
  · rw [LatticeAut.comp_apply, signedPermAut_apply, signedPerm_stabHalfSigns t h01.1 h01.2,
      reflectAut_apply, reflect_stabRoot_baseRoot]

/-- Every root at inner product `-1` with `e 0 + e 1` is moved to `e 2 - e 0` by an
automorphism fixing `e 0 + e 1`. -/
theorem exists_stab_aut (y : E 8) (hy : y ∈ e8Lattice) (hy2 : dotForm 8 y y = 2)
    (h : dotForm 8 (e 0 + e 1) y = -1) :
    ∃ ψ : Aut8, ψ.1 (e 0 + e 1) = e 0 + e 1 ∧ ψ.1 y = e 2 - e 0 := by
  rw [dotForm_e01_left] at h
  let r : Root8 := ⟨y, hy, hy2⟩
  obtain ⟨p, hp⟩ : ∃ p, e8RootEquiv r = p := ⟨_, rfl⟩
  have hr : (e8RootEquiv.symm p).val = y := by rw [← hp, Equiv.symm_apply_apply]
  rcases p with z | t
  · rw [e8RootEquiv_symm_inl] at hr
    obtain ⟨i, j, a, b, hij, hz⟩ := sphere_eq z
    rw [← hr, hz] at h ⊢
    exact exists_stab_of_integer i j hij a b h
  · rw [e8RootEquiv_symm_inr] at hr
    rw [← hr] at h ⊢
    exact exists_stab_of_half t.val t.property h

/-- Normal form of an `A2`: every pair of roots at inner product `-1` is moved to
`(e 0 + e 1, e 2 - e 0)` by an automorphism. -/
theorem exists_aut_two_roots (x y : E 8) (hx : x ∈ e8Lattice) (hx2 : dotForm 8 x x = 2)
    (hy : y ∈ e8Lattice) (hy2 : dotForm 8 y y = 2) (hxy : dotForm 8 x y = -1) :
    ∃ φ : Aut8, φ.1 x = e 0 + e 1 ∧ φ.1 y = e 2 - e 0 := by
  obtain ⟨φ₁, h1⟩ := exists_aut_root x hx hx2
  have h1e : φ₁.1 x = e 0 + e 1 := h1
  have hy1 : φ₁.1 y ∈ e8Lattice := (φ₁.mem_iff y).mpr hy
  have hy2 : dotForm 8 (φ₁.1 y) (φ₁.1 y) = 2 := by
    rw [φ₁.isometry]
    exact hy2
  have hxy1 : dotForm 8 (e 0 + e 1) (φ₁.1 y) = -1 := by
    rw [← h1e, φ₁.isometry]
    exact hxy
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_stab_aut (φ₁.1 y) hy1 hy2 hxy1
  refine ⟨LatticeAut.comp ψ φ₁, ?_, ?_⟩
  · rw [LatticeAut.comp_apply, h1e, hψ1]
  · rw [LatticeAut.comp_apply, hψ2]

end IntegralLattices.E8Automorphisms
