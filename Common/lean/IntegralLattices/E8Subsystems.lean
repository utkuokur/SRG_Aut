import IntegralLattices.AmbientShortVectors
import IntegralLattices.E8Automorphisms

/-! Normal forms under `Aut8` for root subsystems of `E8`: an `A2` pair is moved to
`(e 0 - e 1, e 1 - e 2)`, an `A3` chain to `(e 0 - e 1, e 1 - e 2, e 2 - e 3)`,
and a `D5` chain to `stdD5`. The tool is the reflection in `z - t` for roots
`z, t` at inner product `1`: it moves `z` to `t` and fixes every vector pairing
equally with `z` and `t`; roots orthogonal to the target are first moved to an
intermediate root at inner product `1` with both, and roots at inner product `2`
with the target are the target. The roots orthogonal to `stdD5` are the integer
roots supported on the coordinates `5, 6, 7` (`orth_stdD5_iff`). -/

namespace IntegralLattices.E8Subsystems

open LinearMap (BilinForm)
open RootLatticeD E8Lattice E8Automorphisms SignedPerm
open scoped BigOperators

/-! ### Negation and the norm in coordinates -/

theorem dotForm_neg_left (x y : E 8) : dotForm 8 (-x) y = -dotForm 8 x y := by
  rw [map_neg, LinearMap.neg_apply]

theorem dotForm_neg_right (x y : E 8) : dotForm 8 x (-y) = -dotForm 8 x y := by
  rw [map_neg]

theorem dotForm_self_eight (z : E 8) : dotForm 8 z z = z 0 * z 0 + z 1 * z 1 + z 2 * z 2 +
    z 3 * z 3 + z 4 * z 4 + z 5 * z 5 + z 6 * z 6 + z 7 * z 7 := by
  rw [dotForm_apply, Fin.sum_univ_eight]

theorem neg_norm (x : E 8) (h : dotForm 8 x x = 2) : dotForm 8 (-x) (-x) = 2 := by
  rw [dotForm_neg_left, dotForm_neg_right, neg_neg, h]

/-- The coordinates of a root are `-1, 0, 1` (integer type) or `±1/2` (half type). -/
theorem root_coord_cases (z : E 8) (hz : z ∈ e8Lattice) (hz2 : dotForm 8 z z = 2) :
    (∀ k, z k = -1 ∨ z k = 0 ∨ z k = 1) ∨ (∀ k, z k = -1/2 ∨ z k = 1/2) := by
  rcases hz.1 with hint | hhalf
  · left
    choose m hm using hint
    have hn : ∑ i, m i ^ 2 = 2 := by
      have h : ((∑ i, m i ^ 2 : ℤ) : ℚ) = 2 := by
        push_cast
        rw [← hz2, dotForm_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [hm i, sq]
      exact_mod_cast h
    intro k
    rw [hm k]
    rcases IntegerNormTwo.coordinate_bound m hn k with h | h | h <;> simp [h]
  · right
    choose m hm using hhalf
    intro k
    have hn : ∑ i, z i * z i = 2 := hz2
    rw [hm k]
    rcases half_root_coord z m hm hn k with h | h <;> rw [h] <;> norm_num

/-- A root with an integer coordinate is of integer type. -/
theorem int_of_coord_zero (z : E 8) (hz : z ∈ e8Lattice) (k : Fin 8) (hk : z k = 0) :
    ∀ i, ∃ m : ℤ, z i = m := by
  rcases hz.1 with hint | hhalf
  · exact hint
  · exfalso
    obtain ⟨m, hm⟩ := hhalf k
    rw [hk] at hm
    have h2 : ((2 * m : ℤ) : ℚ) = -1 := by push_cast; linarith
    have h3 : (2 * m : ℤ) = -1 := by exact_mod_cast h2
    omega

/-! ### Moving a root to another root by reflections

For roots `z, t` at inner product `1` the difference `z - t` is a root and the
reflection in it moves `z` to `t`, fixing every vector pairing equally with
`z` and `t`. Roots at inner product `2` are equal. -/

theorem dotForm_sub_self (z t : E 8) (hz2 : dotForm 8 z z = 2) (ht2 : dotForm 8 t t = 2)
    (h : dotForm 8 z t = 1) : dotForm 8 (z - t) (z - t) = 2 := by
  simp only [map_sub, LinearMap.sub_apply, hz2, ht2, h, (dotForm_isSymm 8).eq t z]
  norm_num

theorem reflect_sub_apply (z t : E 8) (hz2 : dotForm 8 z z = 2) (h : dotForm 8 z t = 1) :
    reflect (z - t) z = t := by
  rw [reflect, map_sub, hz2, h]
  norm_num

theorem reflect_sub_of_eq (z t p : E 8) (hp : dotForm 8 p z = dotForm 8 p t) :
    reflect (z - t) p = p := by
  apply reflect_of_orthogonal
  rw [map_sub, hp, sub_self]

/-- Two roots at inner product `2` are equal. -/
theorem eq_of_dotForm_two (z t : E 8) (hz2 : dotForm 8 z z = 2) (ht2 : dotForm 8 t t = 2)
    (h : dotForm 8 z t = 2) : z = t := by
  have h0 : dotForm 8 (z - t) (z - t) = 0 := by
    simp only [map_sub, LinearMap.sub_apply, hz2, ht2, h, (dotForm_isSymm 8).eq t z]
    norm_num
  exact sub_eq_zero.mp (AmbientShortVectors.eq_zero_of_dotForm_self _ h0)

/-- A root at inner product `1` with the root `t` is moved to `t` by an automorphism
fixing every vector pairing equally with both. -/
theorem exists_move_one (z t : E 8) (hz : z ∈ e8Lattice) (hz2 : dotForm 8 z z = 2)
    (ht : t ∈ e8Lattice) (ht2 : dotForm 8 t t = 2) (h : dotForm 8 z t = 1) :
    ∃ φ : Aut8, φ.1 z = t ∧ ∀ p, dotForm 8 p z = dotForm 8 p t → φ.1 p = p :=
  ⟨reflectAut (z - t) (Submodule.sub_mem _ hz ht) (dotForm_sub_self z t hz2 ht2 h),
    reflect_sub_apply z t hz2 h, fun p hp => reflect_sub_of_eq z t p hp⟩

/-- Two reflections through an intermediate root `w` at inner product `1` with `z`
and with `t`. -/
theorem exists_move_two (z w t : E 8) (hz : z ∈ e8Lattice) (hz2 : dotForm 8 z z = 2)
    (hw : w ∈ e8Lattice) (hw2 : dotForm 8 w w = 2) (ht : t ∈ e8Lattice)
    (ht2 : dotForm 8 t t = 2) (hzw : dotForm 8 z w = 1) (hwt : dotForm 8 w t = 1) :
    ∃ φ : Aut8, φ.1 z = t ∧
      ∀ p, dotForm 8 p z = dotForm 8 p w → dotForm 8 p w = dotForm 8 p t → φ.1 p = p := by
  obtain ⟨φ₁, h1, f1⟩ := exists_move_one z w hz hz2 hw hw2 hzw
  obtain ⟨φ₂, h2, f2⟩ := exists_move_one w t hw hw2 ht ht2 hwt
  exact ⟨LatticeAut.comp φ₂ φ₁, by rw [LatticeAut.comp_apply, h1, h2],
    fun p hp1 hp2 => by rw [LatticeAut.comp_apply, f1 p hp1, f2 p hp2]⟩

/-- A root at inner product `-1` with the root `t` is moved to `t` (through `-t`) by
an automorphism fixing every vector orthogonal to `z` and `t`. -/
theorem exists_move_neg (z t : E 8) (hz : z ∈ e8Lattice) (hz2 : dotForm 8 z z = 2)
    (ht : t ∈ e8Lattice) (ht2 : dotForm 8 t t = 2) (h : dotForm 8 z t = -1) :
    ∃ φ : Aut8, φ.1 z = t ∧ ∀ p, dotForm 8 p z = 0 → dotForm 8 p t = 0 → φ.1 p = p := by
  obtain ⟨φ₁, h1, f1⟩ := exists_move_one z (-t) hz hz2 (Submodule.neg_mem _ ht) (neg_norm t ht2)
    (by rw [dotForm_neg_right, h, neg_neg])
  refine ⟨LatticeAut.comp (reflectAut t ht ht2) φ₁, ?_, fun p hp1 hp2 => ?_⟩
  · rw [LatticeAut.comp_apply, h1, reflectAut_apply, reflect, dotForm_neg_left, ht2]
    module
  · rw [LatticeAut.comp_apply, f1 p (by rw [dotForm_neg_right, hp1, hp2, neg_zero]), reflectAut_apply,
      reflect_of_orthogonal _ _ hp2]

/-! ### The `A2` normal form `(e 0 - e 1, e 1 - e 2)` -/

/-- Minus signs at `1` and `2`. -/
def a2Signs : Fin 8 → ℤˣ := fun k => if k = 1 ∨ k = 2 then -1 else 1

theorem a2Signs_even : Even (minusCount a2Signs) := by decide

/-- The even signed permutation carrying `(e 0 + e 1, e 2 - e 0)` to
`(e 0 - e 1, e 1 - e 2)`. -/
def thetaA2 : Aut8 := signedPermAut (Equiv.swap 0 1) a2Signs a2Signs_even

theorem thetaA2_e01 : thetaA2.1 (e 0 + e 1) = e 0 - e 1 := by
  funext i
  fin_cases i <;> simp [thetaA2, signedPermAut_apply, signedPerm_apply, a2Signs, e_apply,
    Equiv.swap_apply_def, sgn_one, sgn_neg_one, Fin.ext_iff]

theorem thetaA2_e20 : thetaA2.1 (e 2 - e 0) = e 1 - e 2 := by
  funext i
  fin_cases i <;> simp [thetaA2, signedPermAut_apply, signedPerm_apply, a2Signs, e_apply,
    Equiv.swap_apply_def, sgn_one, sgn_neg_one, Fin.ext_iff]

/-- Normal form of an `A2` pair: `(e 0 - e 1, e 1 - e 2)`. -/
theorem exists_aut_pairA2 (x y : E 8) (hx : x ∈ e8Lattice) (hx2 : dotForm 8 x x = 2)
    (hy : y ∈ e8Lattice) (hy2 : dotForm 8 y y = 2) (hxy : dotForm 8 x y = -1) :
    ∃ φ : Aut8, φ.1 x = e 0 - e 1 ∧ φ.1 y = e 1 - e 2 := by
  obtain ⟨φ, h1, h2⟩ := exists_aut_two_roots x y hx hx2 hy hy2 hxy
  exact ⟨LatticeAut.comp thetaA2 φ, by rw [LatticeAut.comp_apply, h1, thetaA2_e01],
    by rw [LatticeAut.comp_apply, h2, thetaA2_e20]⟩

/-! ### Extending `A2` to `A3` -/

/-- The half root with minus signs at `0, 1, 3, 4`: orthogonal to `e 0 - e 1`, at `-1`
with `e 1 - e 2`, at `1` with `-(e 0 + e 1)` and with `e 2 - e 3`. -/
def auxA3 : E 8 := baseRoot - (e 3 + e 4)

theorem auxA3_mem : auxA3 ∈ e8Lattice := Submodule.sub_mem _ baseRoot_mem (e_add_mem 3 4)

theorem auxA3_apply (i : Fin 8) :
    auxA3 i = if i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 then -1/2 else 1/2 := by
  fin_cases i <;> norm_num [auxA3, baseRoot_apply, e_apply, Fin.ext_iff]

theorem auxA3_norm : dotForm 8 auxA3 auxA3 = 2 := by
  rw [dotForm_self_eight]
  simp [auxA3_apply]
  norm_num

/-- A root orthogonal to `e 0 - e 1` and at `-1` with `e 1 - e 2` is moved to
`e 2 - e 3` by an automorphism fixing both. -/
theorem extend_A3 (z : E 8) (hz : z ∈ e8Lattice) (hz2 : dotForm 8 z z = 2)
    (h0 : dotForm 8 (e 0 - e 1) z = 0) (h1 : dotForm 8 (e 1 - e 2) z = -1) :
    ∃ φ : Aut8, φ.1 (e 0 - e 1) = e 0 - e 1 ∧ φ.1 (e 1 - e 2) = e 1 - e 2 ∧
      φ.1 z = e 2 - e 3 := by
  rw [dotForm_e_sub_left] at h0 h1
  have ht2 : dotForm 8 (e 2 - e 3) (e 2 - e 3) = 2 := e_sub_norm 2 3 (by decide)
  rcases root_coord_cases z hz hz2 with hc | hc
  · rcases hc 1 with hz1 | hz1 | hz1
    · -- `z = -(e 0 + e 1)`: through the half root `auxA3`
      have hzeq : z = -(e 0 + e 1) := eq_of_dotForm_two z _ hz2
        (neg_norm _ (e_add_norm 0 1 (by decide)))
        (by rw [dotForm_neg_right, dotForm_e_add_right]; linarith)
      subst hzeq
      obtain ⟨φ, hφ, hfix⟩ := exists_move_two (-(e 0 + e 1)) auxA3 (e 2 - e 3) hz hz2 auxA3_mem
        auxA3_norm (e_sub_mem 2 3) ht2
        (by simp [dotForm_e_left, auxA3_apply]; norm_num)
        (by simp [dotForm_e_sub_right, auxA3_apply]; norm_num)
      refine ⟨φ, hfix _ ?_ ?_, hfix _ ?_ ?_, hφ⟩ <;>
        simp [dotForm_e_left, e_apply, auxA3_apply] <;> norm_num
    · have hz0 : z 0 = 0 := by linarith
      have hz2' : z 2 = 1 := by linarith
      rcases hc 3 with hz3 | hz3 | hz3
      · -- `z = e 2 - e 3`
        have hzeq : z = e 2 - e 3 := eq_of_dotForm_two z _ hz2 ht2
          (by rw [dotForm_e_sub_right]; linarith)
        exact ⟨LatticeAut.refl, rfl, rfl, hzeq⟩
      · -- `(z, e 2 - e 3) = 1`
        obtain ⟨φ, hφ, hfix⟩ := exists_move_one z (e 2 - e 3) hz hz2 (e_sub_mem 2 3) ht2
          (by rw [dotForm_e_sub_right]; linarith)
        refine ⟨φ, hfix _ ?_, hfix _ ?_, hφ⟩ <;>
          simp [dotForm_e_left, e_apply] <;> linarith
      · -- `z = e 2 + e 3`: through `e 2 - e 4`
        have hzeq : z = e 2 + e 3 := eq_of_dotForm_two z _ hz2 (e_add_norm 2 3 (by decide))
          (by rw [dotForm_e_add_right]; linarith)
        subst hzeq
        obtain ⟨φ, hφ, hfix⟩ := exists_move_two (e 2 + e 3) (e 2 - e 4) (e 2 - e 3) hz hz2
          (e_sub_mem 2 4) (e_sub_norm 2 4 (by decide)) (e_sub_mem 2 3) ht2
          (by simp [dotForm_e_left, e_apply])
          (by simp [dotForm_e_left, e_apply])
        refine ⟨φ, hfix _ ?_ ?_, hfix _ ?_ ?_, hφ⟩ <;>
          simp [dotForm_e_left, e_apply]
    · exfalso
      rcases hc 2 with hz2' | hz2' | hz2' <;> linarith
  · rcases hc 1 with hz1 | hz1
    · have hz0 : z 0 = -1/2 := by linarith
      have hz2' : z 2 = 1/2 := by linarith
      rcases hc 3 with hz3 | hz3
      · -- `(z, e 2 - e 3) = 1`
        obtain ⟨φ, hφ, hfix⟩ := exists_move_one z (e 2 - e 3) hz hz2 (e_sub_mem 2 3) ht2
          (by rw [dotForm_e_sub_right]; linarith)
        refine ⟨φ, hfix _ ?_, hfix _ ?_, hφ⟩ <;>
          simp [dotForm_e_left, e_apply] <;> linarith
      · rcases hc 4 with hz4 | hz4
        · -- through `e 2 - e 4`
          obtain ⟨φ, hφ, hfix⟩ := exists_move_two z (e 2 - e 4) (e 2 - e 3) hz hz2
            (e_sub_mem 2 4) (e_sub_norm 2 4 (by decide)) (e_sub_mem 2 3) ht2
            (by rw [dotForm_e_sub_right]; linarith)
            (by simp [dotForm_e_left, e_apply])
          refine ⟨φ, hfix _ ?_ ?_, hfix _ ?_ ?_, hφ⟩ <;>
            simp [dotForm_e_left, e_apply] <;> linarith
        · -- through `e 2 + e 4`
          obtain ⟨φ, hφ, hfix⟩ := exists_move_two z (e 2 + e 4) (e 2 - e 3) hz hz2
            (e_add_mem 2 4) (e_add_norm 2 4 (by decide)) (e_sub_mem 2 3) ht2
            (by rw [dotForm_e_add_right]; linarith)
            (by simp [dotForm_e_left, e_apply])
          refine ⟨φ, hfix _ ?_ ?_, hfix _ ?_ ?_, hφ⟩ <;>
            simp [dotForm_e_left, e_apply] <;> linarith
    · exfalso
      rcases hc 2 with hz2' | hz2' <;> linarith

/-- Normal form of an `A3` chain: `(e 0 - e 1, e 1 - e 2, e 2 - e 3)`. -/
theorem exists_aut_chainA3 (x y z : E 8) (hx : x ∈ e8Lattice) (hx2 : dotForm 8 x x = 2)
    (hy : y ∈ e8Lattice) (hy2 : dotForm 8 y y = 2) (hz : z ∈ e8Lattice)
    (hz2 : dotForm 8 z z = 2) (hxy : dotForm 8 x y = -1) (hyz : dotForm 8 y z = -1)
    (hxz : dotForm 8 x z = 0) :
    ∃ φ : Aut8, φ.1 x = e 0 - e 1 ∧ φ.1 y = e 1 - e 2 ∧ φ.1 z = e 2 - e 3 := by
  obtain ⟨φ, h1, h2⟩ := exists_aut_pairA2 x y hx hx2 hy hy2 hxy
  obtain ⟨ψ, f1, f2, hψ⟩ := extend_A3 (φ.1 z) ((φ.mem_iff z).mpr hz)
    (by rw [φ.isometry]; exact hz2) (by rw [← h1, φ.isometry]; exact hxz)
    (by rw [← h2, φ.isometry]; exact hyz)
  exact ⟨LatticeAut.comp ψ φ, by rw [LatticeAut.comp_apply, h1, f1], by rw [LatticeAut.comp_apply, h2, f2],
    by rw [LatticeAut.comp_apply, hψ]⟩

/-! ### Extending `A3` to `A4` and `D5` -/

/-- Three coordinates `-1` are impossible for a root. -/
theorem no_three_minus (z : E 8) (hz2 : dotForm 8 z z = 2) (h0 : z 0 = -1) (h1 : z 1 = -1)
    (h2 : z 2 = -1) : False := by
  have hn := dotForm_self_eight z
  rw [hz2, h0, h1, h2] at hn
  nlinarith [mul_self_nonneg (z 3), mul_self_nonneg (z 4), mul_self_nonneg (z 5),
    mul_self_nonneg (z 6), mul_self_nonneg (z 7)]

/-- A root orthogonal to `e 0 - e 1` and `e 1 - e 2` and at `-1` with `e 2 - e 3` is
moved to `e 3 - e 4` by an automorphism fixing the three. -/
theorem extend_A4 (z : E 8) (hz : z ∈ e8Lattice) (hz2 : dotForm 8 z z = 2)
    (h0 : dotForm 8 (e 0 - e 1) z = 0) (h1 : dotForm 8 (e 1 - e 2) z = 0)
    (h2 : dotForm 8 (e 2 - e 3) z = -1) :
    ∃ φ : Aut8, φ.1 (e 0 - e 1) = e 0 - e 1 ∧ φ.1 (e 1 - e 2) = e 1 - e 2 ∧
      φ.1 (e 2 - e 3) = e 2 - e 3 ∧ φ.1 z = e 3 - e 4 := by
  rw [dotForm_e_sub_left] at h0 h1 h2
  have ht2 : dotForm 8 (e 3 - e 4) (e 3 - e 4) = 2 := e_sub_norm 3 4 (by decide)
  rcases root_coord_cases z hz hz2 with hc | hc
  · rcases hc 2 with hz2' | hz2' | hz2'
    · exact (no_three_minus z hz2 (by linarith) (by linarith) hz2').elim
    · have hz3 : z 3 = 1 := by linarith
      rcases hc 4 with hz4 | hz4 | hz4
      · -- `z = e 3 - e 4`
        exact ⟨LatticeAut.refl, rfl, rfl, rfl,
          eq_of_dotForm_two z _ hz2 ht2 (by rw [dotForm_e_sub_right]; linarith)⟩
      · -- `(z, e 3 - e 4) = 1`
        obtain ⟨φ, hφ, hfix⟩ := exists_move_one z (e 3 - e 4) hz hz2 (e_sub_mem 3 4) ht2
          (by rw [dotForm_e_sub_right]; linarith)
        refine ⟨φ, hfix _ ?_, hfix _ ?_, hfix _ ?_, hφ⟩ <;>
          simp [dotForm_e_left, e_apply] <;> linarith
      · -- `z = e 3 + e 4`: through `e 3 - e 5`
        have hzeq : z = e 3 + e 4 := eq_of_dotForm_two z _ hz2 (e_add_norm 3 4 (by decide))
          (by rw [dotForm_e_add_right]; linarith)
        subst hzeq
        obtain ⟨φ, hφ, hfix⟩ := exists_move_two (e 3 + e 4) (e 3 - e 5) (e 3 - e 4) hz hz2
          (e_sub_mem 3 5) (e_sub_norm 3 5 (by decide)) (e_sub_mem 3 4) ht2
          (by simp [dotForm_e_left, e_apply])
          (by simp [dotForm_e_left, e_apply])
        refine ⟨φ, hfix _ ?_ ?_, hfix _ ?_ ?_, hfix _ ?_ ?_, hφ⟩ <;>
          simp [dotForm_e_left, e_apply]
    · exfalso
      rcases hc 3 with hz3 | hz3 | hz3 <;> linarith
  · rcases hc 2 with hz2' | hz2'
    · have hz3 : z 3 = 1/2 := by linarith
      rcases hc 4 with hz4 | hz4
      · -- `(z, e 3 - e 4) = 1`
        obtain ⟨φ, hφ, hfix⟩ := exists_move_one z (e 3 - e 4) hz hz2 (e_sub_mem 3 4) ht2
          (by rw [dotForm_e_sub_right]; linarith)
        refine ⟨φ, hfix _ ?_, hfix _ ?_, hfix _ ?_, hφ⟩ <;>
          simp [dotForm_e_left, e_apply] <;> linarith
      · rcases hc 5 with hz5 | hz5
        · -- through `e 3 - e 5`
          obtain ⟨φ, hφ, hfix⟩ := exists_move_two z (e 3 - e 5) (e 3 - e 4) hz hz2
            (e_sub_mem 3 5) (e_sub_norm 3 5 (by decide)) (e_sub_mem 3 4) ht2
            (by rw [dotForm_e_sub_right]; linarith)
            (by simp [dotForm_e_left, e_apply])
          refine ⟨φ, hfix _ ?_ ?_, hfix _ ?_ ?_, hfix _ ?_ ?_, hφ⟩ <;>
            simp [dotForm_e_left, e_apply] <;> linarith
        · -- through `e 3 + e 5`
          obtain ⟨φ, hφ, hfix⟩ := exists_move_two z (e 3 + e 5) (e 3 - e 4) hz hz2
            (e_add_mem 3 5) (e_add_norm 3 5 (by decide)) (e_sub_mem 3 4) ht2
            (by rw [dotForm_e_add_right]; linarith)
            (by simp [dotForm_e_left, e_apply])
          refine ⟨φ, hfix _ ?_ ?_, hfix _ ?_ ?_, hfix _ ?_ ?_, hφ⟩ <;>
            simp [dotForm_e_left, e_apply] <;> linarith
    · exfalso
      rcases hc 3 with hz3 | hz3 <;> linarith

/-- A root orthogonal to `e 0 - e 1`, `e 1 - e 2`, `e 3 - e 4` and at `-1` with
`e 2 - e 3` is moved to `e 3 + e 4` by an automorphism fixing the four. -/
theorem extend_D5 (z : E 8) (hz : z ∈ e8Lattice) (hz2 : dotForm 8 z z = 2)
    (h0 : dotForm 8 (e 0 - e 1) z = 0) (h1 : dotForm 8 (e 1 - e 2) z = 0)
    (h2 : dotForm 8 (e 2 - e 3) z = -1) (h3 : dotForm 8 (e 3 - e 4) z = 0) :
    ∃ φ : Aut8, φ.1 (e 0 - e 1) = e 0 - e 1 ∧ φ.1 (e 1 - e 2) = e 1 - e 2 ∧
      φ.1 (e 2 - e 3) = e 2 - e 3 ∧ φ.1 (e 3 - e 4) = e 3 - e 4 ∧ φ.1 z = e 3 + e 4 := by
  rw [dotForm_e_sub_left] at h0 h1 h2 h3
  have ht2 : dotForm 8 (e 3 + e 4) (e 3 + e 4) = 2 := e_add_norm 3 4 (by decide)
  rcases root_coord_cases z hz hz2 with hc | hc
  · rcases hc 2 with hz2' | hz2' | hz2'
    · exact (no_three_minus z hz2 (by linarith) (by linarith) hz2').elim
    · -- `z = e 3 + e 4`
      have hz3 : z 3 = 1 := by linarith
      exact ⟨LatticeAut.refl, rfl, rfl, rfl, rfl,
        eq_of_dotForm_two z _ hz2 ht2 (by rw [dotForm_e_add_right]; linarith)⟩
    · exfalso
      rcases hc 3 with hz3 | hz3 | hz3 <;> linarith
  · rcases hc 2 with hz2' | hz2'
    · -- `(z, e 3 + e 4) = 1`
      have hz3 : z 3 = 1/2 := by linarith
      obtain ⟨φ, hφ, hfix⟩ := exists_move_one z (e 3 + e 4) hz hz2 (e_add_mem 3 4) ht2
        (by rw [dotForm_e_add_right]; linarith)
      refine ⟨φ, hfix _ ?_, hfix _ ?_, hfix _ ?_, hfix _ ?_, hφ⟩ <;>
        simp [dotForm_e_left, e_apply] <;> linarith
    · exfalso
      rcases hc 3 with hz3 | hz3 <;> linarith

/-! ### `D5` chains -/

/-- The standard `D5` chain: branch node `e 2 - e 3`, arms `e 1 - e 2, e 0 - e 1` and
`e 3 - e 4`, `e 3 + e 4`. -/
def stdD5 : Fin 5 → E 8 := ![e 0 - e 1, e 1 - e 2, e 2 - e 3, e 3 - e 4, e 3 + e 4]

/-- The `D5` Cartan matrix with branch node `2`. -/
def cartanD5 : Fin 5 → Fin 5 → ℚ :=
  ![![2, -1, 0, 0, 0], ![-1, 2, -1, 0, 0], ![0, -1, 2, -1, -1], ![0, 0, -1, 2, 0],
    ![0, 0, -1, 0, 2]]

/-- A `D5` chain: five lattice vectors with Gram matrix `cartanD5`. -/
structure IsChainD5 (d : Fin 5 → E 8) : Prop where
  mem : ∀ k, d k ∈ e8Lattice
  gram : ∀ k l, dotForm 8 (d k) (d l) = cartanD5 k l

theorem IsChainD5.norm {d : Fin 5 → E 8} (hd : IsChainD5 d) (k : Fin 5) :
    dotForm 8 (d k) (d k) = 2 := by
  rw [hd.gram]
  fin_cases k <;> rfl

/-- Normal form of a `D5` chain. -/
theorem exists_aut_chainD5 (d : Fin 5 → E 8) (hd : IsChainD5 d) :
    ∃ φ : Aut8, ∀ k, φ.1 (d k) = stdD5 k := by
  obtain ⟨φ, h0, h1, h2⟩ := exists_aut_chainA3 (d 0) (d 1) (d 2) (hd.mem 0) (hd.norm 0)
    (hd.mem 1) (hd.norm 1) (hd.mem 2) (hd.norm 2) (hd.gram 0 1) (hd.gram 1 2) (hd.gram 0 2)
  obtain ⟨ψ, f0, f1, f2, hψ⟩ := extend_A4 (φ.1 (d 3)) ((φ.mem_iff _).mpr (hd.mem 3))
    (by rw [φ.isometry]; exact hd.norm 3) (by rw [← h0, φ.isometry]; exact hd.gram 0 3)
    (by rw [← h1, φ.isometry]; exact hd.gram 1 3) (by rw [← h2, φ.isometry]; exact hd.gram 2 3)
  have g0 : (LatticeAut.comp ψ φ).1 (d 0) = e 0 - e 1 := by rw [LatticeAut.comp_apply, h0, f0]
  have g1 : (LatticeAut.comp ψ φ).1 (d 1) = e 1 - e 2 := by rw [LatticeAut.comp_apply, h1, f1]
  have g2 : (LatticeAut.comp ψ φ).1 (d 2) = e 2 - e 3 := by rw [LatticeAut.comp_apply, h2, f2]
  have g3 : (LatticeAut.comp ψ φ).1 (d 3) = e 3 - e 4 := by rw [LatticeAut.comp_apply, hψ]
  obtain ⟨χ, k0, k1, k2, k3, hχ⟩ := extend_D5 ((LatticeAut.comp ψ φ).1 (d 4))
    (((LatticeAut.comp ψ φ).mem_iff _).mpr (hd.mem 4))
    (by rw [(LatticeAut.comp ψ φ).isometry]; exact hd.norm 4)
    (by rw [← g0, (LatticeAut.comp ψ φ).isometry]; exact hd.gram 0 4)
    (by rw [← g1, (LatticeAut.comp ψ φ).isometry]; exact hd.gram 1 4)
    (by rw [← g2, (LatticeAut.comp ψ φ).isometry]; exact hd.gram 2 4)
    (by rw [← g3, (LatticeAut.comp ψ φ).isometry]; exact hd.gram 3 4)
  refine ⟨LatticeAut.comp χ (LatticeAut.comp ψ φ), fun k => ?_⟩
  fin_cases k
  · show χ.1 ((LatticeAut.comp ψ φ).1 (d 0)) = e 0 - e 1
    rw [g0, k0]
  · show χ.1 ((LatticeAut.comp ψ φ).1 (d 1)) = e 1 - e 2
    rw [g1, k1]
  · show χ.1 ((LatticeAut.comp ψ φ).1 (d 2)) = e 2 - e 3
    rw [g2, k2]
  · show χ.1 ((LatticeAut.comp ψ φ).1 (d 3)) = e 3 - e 4
    rw [g3, k3]
  · show χ.1 ((LatticeAut.comp ψ φ).1 (d 4)) = e 3 + e 4
    exact hχ

/-! ### Roots orthogonal to the standard chain -/

theorem orth_stdD5_iff (z : E 8) :
    (∀ k, dotForm 8 (stdD5 k) z = 0) ↔ z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ z 4 = 0 := by
  constructor
  · intro h
    have h0 : z 0 - z 1 = 0 := by rw [← dotForm_e_sub_left]; exact h 0
    have h1 : z 1 - z 2 = 0 := by rw [← dotForm_e_sub_left]; exact h 1
    have h2 : z 2 - z 3 = 0 := by rw [← dotForm_e_sub_left]; exact h 2
    have h3 : z 3 - z 4 = 0 := by rw [← dotForm_e_sub_left]; exact h 3
    have h4 : z 3 + z 4 = 0 := by rw [← dotForm_e_add_left]; exact h 4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3, h4⟩ k
    fin_cases k <;> simp [stdD5, dotForm_e_left, h0, h1, h2, h3, h4]

/-! ### Conjugacy of roots fixing a family of vectors

Two roots `z, t` at inner product `1` or `2` pairing equally with every member of
a family `S` are conjugate by an automorphism fixing `S` pointwise; at nonzero
pairing this holds for roots orthogonal to `S`. Pairings of roots are integers
of absolute value at most `2`. -/

/-- Pairings of two roots lie in `{-2, …, 2}`. -/
theorem pairing_cases (z t : E 8) (hz : z ∈ e8Lattice) (hz2 : dotForm 8 z z = 2)
    (ht : t ∈ e8Lattice) (ht2 : dotForm 8 t t = 2) :
    dotForm 8 z t = -2 ∨ dotForm 8 z t = -1 ∨ dotForm 8 z t = 0 ∨ dotForm 8 z t = 1 ∨
      dotForm 8 z t = 2 := by
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (e8Lattice_integral hz t ht)
  change (k : ℚ) = dotForm 8 z t at hk
  have h1 := AmbientShortVectors.dotForm_self_nonneg (z + t)
  have h2 := AmbientShortVectors.dotForm_self_nonneg (z - t)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hz2, ht2,
    (dotForm_isSymm 8).eq t z] at h1 h2
  rw [← hk] at h1 h2 ⊢
  have hk1 : -2 ≤ k := by
    have : (-2 : ℚ) ≤ k := by linarith
    exact_mod_cast this
  have hk2 : k ≤ 2 := by
    have : (k : ℚ) ≤ 2 := by linarith
    exact_mod_cast this
  have hk3 : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Roots at inner product `1` or `2` pairing equally with `S` are conjugate by an
automorphism fixing `S` pointwise. -/
theorem exists_fix_of_pairing_pos {n : ℕ} (S : Fin n → E 8) (z t : E 8) (hz : z ∈ e8Lattice)
    (hz2 : dotForm 8 z z = 2) (ht : t ∈ e8Lattice) (ht2 : dotForm 8 t t = 2)
    (hS : ∀ k, dotForm 8 (S k) z = dotForm 8 (S k) t)
    (h : dotForm 8 z t = 1 ∨ dotForm 8 z t = 2) :
    ∃ φ : Aut8, (∀ k, φ.1 (S k) = S k) ∧ φ.1 z = t := by
  rcases h with h | h
  · obtain ⟨φ, hφ, hfix⟩ := exists_move_one z t hz hz2 ht ht2 h
    exact ⟨φ, fun k => hfix _ (hS k), hφ⟩
  · exact ⟨LatticeAut.refl, fun _ => rfl, eq_of_dotForm_two z t hz2 ht2 h⟩

/-- Roots orthogonal to `S` with nonzero pairing are conjugate by an automorphism
fixing `S` pointwise. -/
theorem exists_fix_of_pairing_ne {n : ℕ} (S : Fin n → E 8) (z t : E 8) (hz : z ∈ e8Lattice)
    (hz2 : dotForm 8 z z = 2) (ht : t ∈ e8Lattice) (ht2 : dotForm 8 t t = 2)
    (hSz : ∀ k, dotForm 8 (S k) z = 0) (hSt : ∀ k, dotForm 8 (S k) t = 0)
    (h : dotForm 8 z t ≠ 0) : ∃ φ : Aut8, (∀ k, φ.1 (S k) = S k) ∧ φ.1 z = t := by
  rcases pairing_cases z t hz hz2 ht ht2 with h2 | h1 | h0 | h1 | h2
  · have hzeq : z = -t := eq_of_dotForm_two z (-t) hz2 (neg_norm t ht2)
      (by rw [dotForm_neg_right, h2, neg_neg])
    refine ⟨reflectAut t ht ht2, fun k => reflect_of_orthogonal _ _ (hSt k), ?_⟩
    rw [hzeq, reflectAut_apply, reflect, dotForm_neg_left, ht2]
    module
  · obtain ⟨φ, hφ, hfix⟩ := exists_move_neg z t hz hz2 ht ht2 h1
    exact ⟨φ, fun k => hfix _ (hSz k) (hSt k), hφ⟩
  · exact absurd h0 h
  · exact exists_fix_of_pairing_pos S z t hz hz2 ht ht2 (fun k => by rw [hSz k, hSt k])
      (Or.inl h1)
  · exact exists_fix_of_pairing_pos S z t hz hz2 ht ht2 (fun k => by rw [hSz k, hSt k])
      (Or.inr h2)

end IntegralLattices.E8Subsystems
