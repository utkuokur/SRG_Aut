import IntegralLattices.DSimpleRoots
import IntegralLattices.ThreeArmCartan

/-! The `E8` lattice on `Fin 8 → ℚ`: vectors whose coordinates are all
integers or all half integers, with even coordinate sum. It is the union
of `D_8` and its translate by the all-halves vector, hence integral and
even. Its `240` roots split into the `112` integer roots (the norm-two
integer vectors) and the `128` sign vectors `(±1/2, …, ±1/2)` with an even
number of minus signs. The Bourbaki simple roots, indexed by the
three-arm vertex type with arm lengths `1, 2, 4`, have the three-arm
Cartan matrix as Gram matrix, generate the lattice over `ℤ` and are
rationally independent, so the lattice is an exact Gram model of that
Cartan matrix and its norm-two integer coordinate vectors number `240`.
In doubled coordinates `z / 2` (`ofDoubled`), the lattice consists of the
integer vectors `z` of one parity with sum divisible by `4`
(`ofDoubled_mem_iff`). -/

namespace IntegralLattices.E8Lattice

open LinearMap (BilinForm)
open RootLatticeD RootLatticeFinite IntegralGramCoordinates DSimpleRoots ThreeArmCartan
open scoped BigOperators

/-! ### The lattice -/

def e8Lattice : Submodule ℤ (E 8) where
  carrier := {x | ((∀ i, ∃ k : ℤ, x i = k) ∨ (∀ i, ∃ k : ℤ, x i = k + 1/2)) ∧
    ∃ m : ℤ, ∑ i, x i = 2*m}
  zero_mem' := ⟨Or.inl fun _ => ⟨0, by simp⟩, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, mx, hmx⟩ ⟨hy, my, hmy⟩
    refine ⟨?_, mx+my, ?_⟩
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · refine Or.inl fun i => ?_
        obtain ⟨a, ha⟩ := hx i
        obtain ⟨b, hb⟩ := hy i
        exact ⟨a+b, by simp [ha, hb]⟩
      · refine Or.inr fun i => ?_
        obtain ⟨a, ha⟩ := hx i
        obtain ⟨b, hb⟩ := hy i
        exact ⟨a+b, by simp [ha, hb]; ring⟩
      · refine Or.inr fun i => ?_
        obtain ⟨a, ha⟩ := hx i
        obtain ⟨b, hb⟩ := hy i
        exact ⟨a+b, by simp [ha, hb]; ring⟩
      · refine Or.inl fun i => ?_
        obtain ⟨a, ha⟩ := hx i
        obtain ⟨b, hb⟩ := hy i
        exact ⟨a+b+1, by simp [ha, hb]; ring⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hmx, hmy]
      push_cast
      ring
  smul_mem' := by
    rintro c x ⟨hx, mx, hmx⟩
    refine ⟨?_, c*mx, ?_⟩
    · rcases hx with hx | hx
      · refine Or.inl fun i => ?_
        obtain ⟨a, ha⟩ := hx i
        exact ⟨c*a, by simp [ha, zsmul_eq_mul]⟩
      · rcases Int.even_or_odd c with ⟨d, hd⟩ | ⟨d, hd⟩
        · refine Or.inl fun i => ?_
          obtain ⟨a, ha⟩ := hx i
          refine ⟨2*d*a + d, ?_⟩
          simp only [Pi.smul_apply, zsmul_eq_mul, ha, hd]
          push_cast
          ring
        · refine Or.inr fun i => ?_
          obtain ⟨a, ha⟩ := hx i
          refine ⟨2*d*a + a + d, ?_⟩
          simp only [Pi.smul_apply, zsmul_eq_mul, ha, hd]
          push_cast
          ring
    · simp only [Pi.smul_apply, zsmul_eq_mul, ← Finset.mul_sum, hmx]
      push_cast
      ring

theorem dLattice_le_e8 : dLattice 8 ≤ e8Lattice := fun _ hx => ⟨Or.inl hx.1, hx.2⟩

theorem half_mem : (fun _ => (1/2 : ℚ)) ∈ e8Lattice :=
  ⟨Or.inr fun _ => ⟨0, by norm_num⟩, 2, by rw [sum_const_fin]; norm_num⟩

theorem half8_mem : half 8 ∈ e8Lattice := half_mem

/-- A half-integer lattice vector becomes a `D_8` vector after subtracting
the all-halves vector. -/
theorem sub_half_mem_dLattice (x : E 8) (hx : x ∈ e8Lattice)
    (hh : ∀ i, ∃ k : ℤ, x i = k + 1/2) : x - half 8 ∈ dLattice 8 := by
  obtain ⟨m, hm⟩ := hx.2
  choose k hk using hh
  refine ⟨fun i => ⟨k i, by simp [hk i, half_apply]⟩, m - 2, ?_⟩
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hm, half_apply, sum_const_fin]
  push_cast
  ring

/-- Every lattice vector lies in `D_8` or in `half + D_8`. -/
theorem e8_decomp (x : E 8) (hx : x ∈ e8Lattice) :
    x ∈ dLattice 8 ∨ x - half 8 ∈ dLattice 8 := by
  rcases hx.1 with hint | hhalf
  · exact Or.inl ⟨hint, hx.2⟩
  · exact Or.inr (sub_half_mem_dLattice x hx hhalf)

/-! ### Integrality and evenness -/

theorem dLattice_le_dual_e8 : dLattice 8 ≤ (dotForm 8).dualSubmodule e8Lattice := by
  intro d hd y hy
  rcases e8_decomp y hy with hy' | hy'
  · exact dLattice_integral 8 hd y hy'
  · have h1 := dLattice_integral 8 hd (y - half 8) hy'
    have h2 := dotForm_half_mem_one d hd
    have h : dotForm 8 d y = dotForm 8 d (y - half 8) + dotForm 8 d (half 8) := by simp
    rw [h]
    exact Submodule.add_mem _ h1 h2

theorem half_mem_dual_e8 : half 8 ∈ (dotForm 8).dualSubmodule e8Lattice := by
  intro y hy
  rcases e8_decomp y hy with hy' | hy'
  · rw [(dotForm_isSymm 8).eq (half 8) y]
    exact dotForm_half_mem_one y hy'
  · have h1 : dotForm 8 (half 8) (y - half 8) ∈ (1 : Submodule ℤ ℚ) := by
      rw [(dotForm_isSymm 8).eq (half 8) (y - half 8)]
      exact dotForm_half_mem_one _ hy'
    have h2 : dotForm 8 (half 8) (half 8) ∈ (1 : Submodule ℤ ℚ) := by
      rw [dotForm_half_half]
      exact Submodule.mem_one.mpr ⟨2, by norm_num⟩
    have h : dotForm 8 (half 8) y =
        dotForm 8 (half 8) (y - half 8) + dotForm 8 (half 8) (half 8) := by simp
    rw [h]
    exact Submodule.add_mem _ h1 h2

theorem e8Lattice_integral : e8Lattice ≤ (dotForm 8).dualSubmodule e8Lattice := by
  intro x hx
  rcases e8_decomp x hx with hx' | hx'
  · exact dLattice_le_dual_e8 hx'
  · have h := Submodule.add_mem _ (dLattice_le_dual_e8 hx') half_mem_dual_e8
    rwa [sub_add_cancel] at h

/-- The pairing of two vectors of `E_8` is an integer. -/
theorem dotForm_int {x y : E 8} (hx : x ∈ e8Lattice) (hy : y ∈ e8Lattice) :
    ∃ k : ℤ, dotForm 8 x y = k := by
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (e8Lattice_integral hx y hy)
  exact ⟨k, hk.symm⟩

theorem e8Lattice_even : EvenExtension.EvenOn (dotForm 8) e8Lattice := by
  intro x hx
  rcases e8_decomp x hx with hx' | hx'
  · exact dLattice_even 8 x hx'
  · obtain ⟨n, hn⟩ := dLattice_even 8 (x - half 8) hx'
    obtain ⟨m, hm⟩ := dotForm_half_of_dLattice (x - half 8) hx'
    refine ⟨n + m + 1, ?_⟩
    have hx2 : x = (x - half 8) + half 8 := (sub_add_cancel x (half 8)).symm
    have hsym := (dotForm_isSymm 8).eq (half 8) (x - half 8)
    rw [hx2]
    simp only [map_add, LinearMap.add_apply]
    rw [hn, hm, hsym, hm, dotForm_half_half]
    push_cast
    ring

/-! ### The Bourbaki simple roots -/

/-- The half-integer simple root: entries `1/2` at `0` and `7`, `-1/2` elsewhere. -/
def alpha : E 8 := fun i => if i = 0 ∨ i = 7 then 1/2 else -1/2

theorem alpha_apply (i : Fin 8) : alpha i = if i = 0 ∨ i = 7 then 1/2 else -1/2 := rfl

/-- The simple root at position `i` of arm `r` (arm `0`: `e_0 + e_1`; arm `1`:
`e_1 - e_0`, then `alpha`; arm `2`: `e_{i+3} - e_{i+2}`). -/
def armVec : ℕ → ℕ → E 8
  | 0, _ => e 0 + e 1
  | 1, 0 => e 1 - e 0
  | 1, _ => alpha
  | 2, 0 => e 3 - e 2
  | 2, 1 => e 4 - e 3
  | 2, 2 => e 5 - e 4
  | 2, _ => e 6 - e 5
  | _, _ => 0

/-- The Bourbaki simple roots on the three-arm vertex type with arm lengths
`1, 2, 4`; the branch vertex carries `e_2 - e_1`. -/
def e8Simple : Vertex ![1, 2, 4] → E 8
  | none => e 2 - e 1
  | some ⟨r, i⟩ => armVec r.val i.val

theorem e8Simple_none : e8Simple none = e 2 - e 1 := rfl

theorem e8Simple_arm0 : e8Simple (some ⟨0, ⟨0, by decide⟩⟩) = e 0 + e 1 := rfl
theorem e8Simple_arm1_zero : e8Simple (some ⟨1, ⟨0, by decide⟩⟩) = e 1 - e 0 := rfl
theorem e8Simple_arm1_one : e8Simple (some ⟨1, ⟨1, by decide⟩⟩) = alpha := rfl
theorem e8Simple_arm2_zero : e8Simple (some ⟨2, ⟨0, by decide⟩⟩) = e 3 - e 2 := rfl
theorem e8Simple_arm2_one : e8Simple (some ⟨2, ⟨1, by decide⟩⟩) = e 4 - e 3 := rfl
theorem e8Simple_arm2_two : e8Simple (some ⟨2, ⟨2, by decide⟩⟩) = e 5 - e 4 := rfl
theorem e8Simple_arm2_three : e8Simple (some ⟨2, ⟨3, by decide⟩⟩) = e 6 - e 5 := rfl

/-- The eight vertices of the `E8` diagram. -/
theorem vertex_cases (v : Vertex ![1, 2, 4]) :
    v = none ∨ v = some ⟨0, ⟨0, by decide⟩⟩ ∨ v = some ⟨1, ⟨0, by decide⟩⟩ ∨
      v = some ⟨1, ⟨1, by decide⟩⟩ ∨ v = some ⟨2, ⟨0, by decide⟩⟩ ∨
      v = some ⟨2, ⟨1, by decide⟩⟩ ∨ v = some ⟨2, ⟨2, by decide⟩⟩ ∨
      v = some ⟨2, ⟨3, by decide⟩⟩ := by
  revert v
  decide

theorem vertex_card : Fintype.card (Vertex ![1, 2, 4]) = 8 := by decide

/-! ### Lattice membership of the simple roots -/

theorem e_sub_mem (a b : Fin 8) : e a - e b ∈ e8Lattice :=
  dLattice_le_e8 (singleSub_mem_dLattice 8 a b)

theorem e_add_mem (a b : Fin 8) : e a + e b ∈ e8Lattice :=
  dLattice_le_e8 (singleAdd_mem_dLattice 8 a b)

theorem e_sub_norm (a b : Fin 8) (h : a ≠ b) : dotForm 8 (e a - e b) (e a - e b) = 2 := by
  rw [dotForm_e_sub_left]
  simp [e_apply, h, h.symm]
  norm_num

theorem e_add_norm (a b : Fin 8) (h : a ≠ b) : dotForm 8 (e a + e b) (e a + e b) = 2 := by
  rw [dotForm_e_add_left]
  simp [e_apply, h, h.symm]
  norm_num

theorem alpha_mem : alpha ∈ e8Lattice := by
  refine ⟨Or.inr fun i => ⟨if i = 0 ∨ i = 7 then 0 else -1, ?_⟩, -1, ?_⟩
  · rw [alpha_apply]
    split_ifs <;> norm_num
  · simp [alpha_apply, Fin.sum_univ_eight]
    norm_num

theorem e8Simple_mem (v : Vertex ![1, 2, 4]) : e8Simple v ∈ e8Lattice := by
  rcases vertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e_sub_mem 2 1
  · exact e_add_mem 0 1
  · exact e_sub_mem 1 0
  · exact alpha_mem
  · exact e_sub_mem 3 2
  · exact e_sub_mem 4 3
  · exact e_sub_mem 5 4
  · exact e_sub_mem 6 5

/-! ### The Gram matrix -/

theorem dotForm_alpha_alpha : dotForm 8 alpha alpha = 2 := by
  simp [dotForm_apply, Fin.sum_univ_eight, alpha_apply]
  norm_num

theorem e8Simple_gram (v w : Vertex ![1, 2, 4]) :
    dotForm 8 (e8Simple v) (e8Simple w) = matrix ![1, 2, 4] v w := by
  rcases vertex_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases vertex_cases w with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [↓e8Simple_none, ↓e8Simple_arm0, ↓e8Simple_arm1_zero, ↓e8Simple_arm1_one,
      ↓e8Simple_arm2_zero, ↓e8Simple_arm2_one, ↓e8Simple_arm2_two, ↓e8Simple_arm2_three] <;>
    simp [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, dotForm_alpha_alpha,
      dotForm_e_left, dotForm_e_right, e_apply, alpha_apply, matrix] <;>
    norm_num

theorem e8Simple_gramMatrix :
    (fun v w => dotForm 8 (e8Simple v) (e8Simple w)) = matrix ![1, 2, 4] := by
  funext v w
  exact e8Simple_gram v w

/-! ### Roots of integer type and of sign type -/

abbrev Root8 := IntegralLatticeRoots.Root (dotForm 8) e8Lattice

/-- The value `∓1/2` of a sign bit (`true` = minus). -/
def signVal (b : Bool) : ℚ := if b then -1/2 else 1/2

theorem signVal_eq (b : Bool) : signVal b = 1/2 - (if b then 1 else 0) := by
  cases b <;> norm_num [signVal]

theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1/4 := by
  cases b <;> norm_num [signVal]

theorem signVal_injective : Function.Injective signVal := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exfalso; norm_num [signVal] at h)

/-- Sign vectors with an even number of minus signs (`true` = minus). -/
abbrev EvenSigns := {s : Fin 8 → Bool // Even (Finset.univ.filter (fun i => s i)).card}

theorem sum_signVal (s : Fin 8 → Bool) :
    ∑ i, signVal (s i) = 4 - ((Finset.univ.filter (fun i => s i)).card : ℚ) := by
  simp only [signVal_eq, Finset.sum_sub_distrib, sum_const_fin, Finset.sum_boole]
  norm_num

theorem sum_signVal_mul (s : Fin 8 → Bool) : ∑ i, signVal (s i) * signVal (s i) = 2 := by
  simp only [signVal_mul_self, sum_const_fin]
  norm_num

/-- The sign-type root attached to an even sign vector. -/
def ofSigns (s : EvenSigns) : Root8 := by
  refine ⟨fun i => signVal (s.val i), ⟨Or.inr fun i => ⟨if s.val i then -1 else 0, ?_⟩, ?_⟩, ?_⟩
  · cases hb : s.val i <;> norm_num [hb, signVal]
  · obtain ⟨j, hj⟩ := s.property
    refine ⟨2 - j, ?_⟩
    change ∑ i, signVal (s.val i) = _
    rw [sum_signVal, hj]
    push_cast
    ring
  · change ∑ i, signVal (s.val i) * signVal (s.val i) = 2
    exact sum_signVal_mul s.val

theorem ofSigns_injective : Function.Injective ofSigns := by
  intro a b h
  apply Subtype.ext
  funext i
  apply signVal_injective
  exact congrFun (congrArg Subtype.val h) i

/-- The integer-type root attached to a norm-two integer vector. -/
def ofSphere (y : IntegerSphereTwo.Sphere (Fin 8)) : Root8 :=
  ⟨fun i => (y.val i : ℚ), dLattice_le_e8 (DRootCount.ofInteger 8 y).property.1,
    (DRootCount.ofInteger 8 y).property.2⟩

theorem ofSphere_injective : Function.Injective ofSphere := by
  intro a b h
  apply Subtype.ext
  funext i
  exact Int.cast_injective (congrFun (congrArg Subtype.val h) i)

theorem ofSphere_ne_ofSigns (y : IntegerSphereTwo.Sphere (Fin 8)) (s : EvenSigns) :
    ofSphere y ≠ ofSigns s := by
  intro h
  have h0 : (y.val 0 : ℚ) = signVal (s.val 0) := congrFun (congrArg Subtype.val h) 0
  have h1 : (2 * y.val 0 : ℚ) = 1 ∨ (2 * y.val 0 : ℚ) = -1 := by
    cases hb : s.val 0
    · left
      rw [hb] at h0
      norm_num [signVal] at h0
      linarith
    · right
      rw [hb] at h0
      norm_num [signVal] at h0
      linarith
  rcases h1 with h1 | h1
  · have h2 : (2 * y.val 0 : ℤ) = 1 := by exact_mod_cast h1
    omega
  · have h2 : (2 * y.val 0 : ℤ) = -1 := by exact_mod_cast h1
    omega

/-- The coordinates of a half-integer root are `±1/2`: each square is at
least `1/4` and the eight squares sum to `2`. -/
theorem half_root_coord (x : E 8) (k : Fin 8 → ℤ) (hk : ∀ i, x i = k i + 1/2)
    (hn : ∑ i, x i * x i = 2) (i : Fin 8) : k i = 0 ∨ k i = -1 := by
  have hge : ∀ j ∈ (Finset.univ : Finset (Fin 8)), (1/4 : ℚ) ≤ x j * x j := by
    intro j _
    rw [hk j]
    have h0 : (0 : ℤ) ≤ k j * (k j + 1) := by
      rcases le_or_gt 0 (k j) with h | h <;> nlinarith
    have h0q : (0 : ℚ) ≤ k j * (k j + 1) := by exact_mod_cast h0
    nlinarith
  have hsum : ∑ j : Fin 8, (1/4 : ℚ) = ∑ j, x j * x j := by
    rw [hn, sum_const_fin]
    norm_num
  have heq := (Finset.sum_eq_sum_iff_of_le hge).mp hsum i (Finset.mem_univ i)
  rw [hk i] at heq
  have h0 : (k i : ℚ) * (k i + 1) = 0 := by linear_combination -heq
  have h0z : k i * (k i + 1) = 0 := by exact_mod_cast h0
  rcases mul_eq_zero.mp h0z with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem exists_signs_of_half (r : Root8) (hh : ∀ i, ∃ k : ℤ, r.val i = k + 1/2) :
    ∃ s : EvenSigns, ofSigns s = r := by
  choose k hk using hh
  have hn : ∑ i, r.val i * r.val i = 2 := r.property.2
  have hcoord := half_root_coord r.val k hk hn
  let s : Fin 8 → Bool := fun i => decide (k i = -1)
  have hs : ∀ i, signVal (s i) = r.val i := by
    intro i
    rw [hk i]
    rcases hcoord i with h | h <;> norm_num [s, signVal, h]
  have hsum : ∑ i, signVal (s i) = ∑ i, r.val i := Finset.sum_congr rfl (fun i _ => hs i)
  obtain ⟨m, hm⟩ := r.property.1.2
  have heven : Even (Finset.univ.filter (fun i => s i)).card := by
    rw [sum_signVal, hm] at hsum
    have h : ((Finset.univ.filter (fun i => s i)).card : ℤ) = 2 * (2 - m) := by
      have h2 : ((Finset.univ.filter (fun i => s i)).card : ℚ) = ((2 * (2 - m) : ℤ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast h2
    exact (Int.even_natCast _).mp ⟨2 - m, by rw [h]; ring⟩
  exact ⟨⟨s, heven⟩, Subtype.ext (funext fun i => hs i)⟩

/-- Both root types together, as one map on the disjoint union. -/
def ofSum : IntegerSphereTwo.Sphere (Fin 8) ⊕ EvenSigns → Root8 := Sum.elim ofSphere ofSigns

theorem ofSum_bijective : Function.Bijective ofSum := by
  refine ⟨ofSphere_injective.sumElim ofSigns_injective ofSphere_ne_ofSigns, ?_⟩
  intro r
  rcases r.property.1.1 with hint | hhalf
  · obtain ⟨y, hy⟩ := (DRootCount.ofInteger_bijective 8).2
      ⟨r.val, ⟨hint, r.property.1.2⟩, r.property.2⟩
    have hv : (DRootCount.ofInteger 8 y).val = r.val := congrArg Subtype.val hy
    exact ⟨Sum.inl y, Subtype.ext hv⟩
  · obtain ⟨s, hs⟩ := exists_signs_of_half r hhalf
    exact ⟨Sum.inr s, hs⟩

/-- The roots of `E8` are the norm-two integer vectors together with the
even sign vectors. -/
noncomputable def e8RootEquiv : Root8 ≃ IntegerSphereTwo.Sphere (Fin 8) ⊕ EvenSigns :=
  (Equiv.ofBijective ofSum ofSum_bijective).symm

theorem e8RootEquiv_symm_inl (y : IntegerSphereTwo.Sphere (Fin 8)) :
    (e8RootEquiv.symm (Sum.inl y)).val = fun i => (y.val i : ℚ) := rfl

theorem e8RootEquiv_symm_inr (s : EvenSigns) :
    (e8RootEquiv.symm (Sum.inr s)).val = fun i => if s.val i then -1/2 else 1/2 := rfl

/-! ### Counting the even sign vectors -/

/-- Flip the sign at coordinate `0`. -/
def flipSign (s : Fin 8 → Bool) : Fin 8 → Bool := Function.update s 0 (!s 0)

theorem flipSign_flipSign (s : Fin 8 → Bool) : flipSign (flipSign s) = s := by
  funext i
  by_cases h : i = 0
  · subst h
    simp [flipSign]
  · simp [flipSign, Function.update_of_ne h]

theorem minus_card_eq (s : Fin 8 → Bool) :
    (Finset.univ.filter (fun i => s i)).card =
      (if s 0 then 1 else 0) + ∑ i : Fin 7, if s i.succ then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_succ]

theorem even_flipSign_iff (s : Fin 8 → Bool) :
    Even (Finset.univ.filter (fun i => flipSign s i)).card ↔
      ¬ Even (Finset.univ.filter (fun i => s i)).card := by
  have h1 : ∀ i : Fin 7, flipSign s i.succ = s i.succ :=
    fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
  have h0 : flipSign s 0 = !s 0 := by simp [flipSign]
  rw [minus_card_eq, minus_card_eq, Nat.even_iff, Nat.even_iff]
  simp only [h1, h0]
  cases s 0 <;> simp <;> omega

/-- Flipping coordinate `0` exchanges even and odd sign vectors. -/
def flipEquiv :
    EvenSigns ≃ {s : Fin 8 → Bool // ¬ Even (Finset.univ.filter (fun i => s i)).card} where
  toFun s := ⟨flipSign s.val, fun h => (even_flipSign_iff s.val).mp h s.property⟩
  invFun s := ⟨flipSign s.val, (even_flipSign_iff s.val).mpr s.property⟩
  left_inv s := Subtype.ext (flipSign_flipSign s.val)
  right_inv s := Subtype.ext (flipSign_flipSign s.val)

theorem evenSigns_nat_card : Nat.card EvenSigns = 128 := by
  have h1 : Nat.card EvenSigns =
      Nat.card {s : Fin 8 → Bool // ¬ Even (Finset.univ.filter (fun i => s i)).card} :=
    Nat.card_congr flipEquiv
  have h2 : Nat.card EvenSigns +
      Nat.card {s : Fin 8 → Bool // ¬ Even (Finset.univ.filter (fun i => s i)).card} = 256 := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl _), Nat.card_eq_fintype_card]
    simp
  omega

/-! ### The root count -/

theorem e8_root_count : Nat.card Root8 = 240 := by
  have : Finite (IntegerSphereTwo.Sphere (Fin 8)) := IntegerSphereTwo.sphere_finite
  rw [Nat.card_congr e8RootEquiv, Nat.card_sum, IntegerSphereTwo.sphere_fin_card,
    evenSigns_nat_card]

/-! ### Integer span -/

theorem e8Simple_mem_span (v : Vertex ![1, 2, 4]) :
    e8Simple v ∈ Submodule.span ℤ (Set.range e8Simple) :=
  Submodule.subset_span (Set.mem_range_self v)

theorem e21_mem_span : e 2 - e 1 ∈ Submodule.span ℤ (Set.range e8Simple) :=
  e8Simple_mem_span none

theorem e01_mem_span : e 0 + e 1 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  rw [← e8Simple_arm0]
  exact e8Simple_mem_span _

theorem e10_mem_span : e 1 - e 0 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  rw [← e8Simple_arm1_zero]
  exact e8Simple_mem_span _

theorem alpha_mem_span : alpha ∈ Submodule.span ℤ (Set.range e8Simple) := by
  rw [← e8Simple_arm1_one]
  exact e8Simple_mem_span _

theorem e32_mem_span : e 3 - e 2 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  rw [← e8Simple_arm2_zero]
  exact e8Simple_mem_span _

theorem e43_mem_span : e 4 - e 3 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  rw [← e8Simple_arm2_one]
  exact e8Simple_mem_span _

theorem e54_mem_span : e 5 - e 4 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  rw [← e8Simple_arm2_two]
  exact e8Simple_mem_span _

theorem e65_mem_span : e 6 - e 5 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  rw [← e8Simple_arm2_three]
  exact e8Simple_mem_span _

theorem e20_mem_span : e 2 - e 0 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  have h : (e 2 - e 0 : E 8) = (e 2 - e 1) + (e 1 - e 0) := by abel
  rw [h]
  exact Submodule.add_mem _ e21_mem_span e10_mem_span

theorem e30_mem_span : e 3 - e 0 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  have h : (e 3 - e 0 : E 8) = (e 3 - e 2) + (e 2 - e 0) := by abel
  rw [h]
  exact Submodule.add_mem _ e32_mem_span e20_mem_span

theorem e40_mem_span : e 4 - e 0 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  have h : (e 4 - e 0 : E 8) = (e 4 - e 3) + (e 3 - e 0) := by abel
  rw [h]
  exact Submodule.add_mem _ e43_mem_span e30_mem_span

theorem e50_mem_span : e 5 - e 0 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  have h : (e 5 - e 0 : E 8) = (e 5 - e 4) + (e 4 - e 0) := by abel
  rw [h]
  exact Submodule.add_mem _ e54_mem_span e40_mem_span

theorem e60_mem_span : e 6 - e 0 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  have h : (e 6 - e 0 : E 8) = (e 6 - e 5) + (e 5 - e 0) := by abel
  rw [h]
  exact Submodule.add_mem _ e65_mem_span e50_mem_span

theorem two_e0_mem_span : (2 : ℤ) • e 0 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  have h : (2 : ℤ) • (e 0 : E 8) = (e 0 + e 1) - (e 1 - e 0) := by
    rw [two_smul]
    abel
  rw [h]
  exact Submodule.sub_mem _ e01_mem_span e10_mem_span

theorem e_add_mem_span (i j : Fin 8) (hi : e i - e 0 ∈ Submodule.span ℤ (Set.range e8Simple))
    (hj : e j - e 0 ∈ Submodule.span ℤ (Set.range e8Simple)) :
    e i + e j ∈ Submodule.span ℤ (Set.range e8Simple) := by
  have h : e i + e j = (e i - e 0) + (e j - e 0) + (2 : ℤ) • e 0 := by
    rw [two_smul]
    abel
  rw [h]
  exact Submodule.add_mem _ (Submodule.add_mem _ hi hj) two_e0_mem_span

theorem e07_eq : e 0 + e 7 = (2 : ℤ) • alpha + (e 1 + e 2) + (e 3 + e 4) + (e 5 + e 6) := by
  funext i
  fin_cases i <;> simp [alpha_apply, e_apply] <;> norm_num

theorem e07_mem_span : e 0 + e 7 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  rw [e07_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ alpha_mem_span) ?_) ?_) ?_
  · exact e_add_mem_span 1 2 e10_mem_span e20_mem_span
  · exact e_add_mem_span 3 4 e30_mem_span e40_mem_span
  · exact e_add_mem_span 5 6 e50_mem_span e60_mem_span

theorem e70_mem_span : e 7 - e 0 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  have h : (e 7 - e 0 : E 8) = (e 0 + e 7) - (2 : ℤ) • e 0 := by
    rw [two_smul]
    abel
  rw [h]
  exact Submodule.sub_mem _ e07_mem_span two_e0_mem_span

theorem e_sub_zero_mem_span (i : Fin 8) :
    e i - e 0 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  fin_cases i
  · simp
  · exact e10_mem_span
  · exact e20_mem_span
  · exact e30_mem_span
  · exact e40_mem_span
  · exact e50_mem_span
  · exact e60_mem_span
  · exact e70_mem_span

theorem half_eq : half 8 = alpha + (e 1 + e 2) + (e 3 + e 4) + (e 5 + e 6) := by
  funext i
  fin_cases i <;> simp [half_apply, alpha_apply, e_apply] <;> norm_num

theorem half_mem_span : half 8 ∈ Submodule.span ℤ (Set.range e8Simple) := by
  rw [half_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ alpha_mem_span ?_) ?_) ?_
  · exact e_add_mem_span 1 2 e10_mem_span e20_mem_span
  · exact e_add_mem_span 3 4 e30_mem_span e40_mem_span
  · exact e_add_mem_span 5 6 e50_mem_span e60_mem_span

theorem dLattice_le_span : dLattice 8 ≤ Submodule.span ℤ (Set.range e8Simple) := by
  intro x hx
  obtain ⟨k, m, rfl⟩ := dLattice_decomp 8 x hx 0
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ two_e0_mem_span)
  exact e_sub_zero_mem_span i

theorem e8Lattice_le_span : e8Lattice ≤ Submodule.span ℤ (Set.range e8Simple) := by
  intro x hx
  rcases e8_decomp x hx with hx' | hx'
  · exact dLattice_le_span hx'
  · have h := Submodule.add_mem _ (dLattice_le_span hx') half_mem_span
    rwa [sub_add_cancel] at h

theorem e8Simple_span : Submodule.span ℤ (Set.range e8Simple) = e8Lattice := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact e8Simple_mem v
  · exact e8Lattice_le_span

/-! ### Rational independence -/

theorem e8Simple_span_rat : Submodule.span ℚ (Set.range e8Simple) = ⊤ := by
  rw [← Submodule.span_span_of_tower ℤ ℚ (Set.range e8Simple), e8Simple_span]
  apply top_unique
  rw [← dLattice_span 8]
  exact Submodule.span_mono dLattice_le_e8

theorem e8Simple_independent : LinearIndependent ℚ e8Simple := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, e8Simple_span_rat, finrank_top,
    Module.finrank_fin_fun, vertex_card]

/-! ### The Gram model -/

/-- Integer coordinates on `E8` with respect to the simple roots. -/
noncomputable def e8Coordinates : (Vertex ![1, 2, 4] → ℤ) ≃ₗ[ℤ] e8Lattice :=
  (coordinates e8Simple e8Simple_independent).trans (LinearEquiv.ofEq _ _ e8Simple_span)

theorem e8Coordinates_apply (x : Vertex ![1, 2, 4] → ℤ) :
    ((e8Coordinates x : e8Lattice) : E 8) = ∑ v, x v • e8Simple v := by
  unfold e8Coordinates
  rw [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact coordinates_apply e8Simple e8Simple_independent x

theorem e8Coordinates_pairing (x y : Vertex ![1, 2, 4] → ℤ) :
    dotForm 8 (e8Coordinates x : E 8) (e8Coordinates y : E 8) =
      pairing (matrix ![1, 2, 4]) x y := by
  rw [e8Coordinates_apply, e8Coordinates_apply, pairing_sum, e8Simple_gramMatrix]

theorem e8_hasModel : HasModel (dotForm 8) e8Lattice (matrix ![1, 2, 4]) :=
  ⟨e8Coordinates, e8Coordinates_pairing⟩

/-- The norm-two integer coordinate vectors of the `E8` Cartan matrix number `240`. -/
theorem e8_code_count :
    Nat.card {x : Vertex ![1, 2, 4] → ℤ // pairing (matrix ![1, 2, 4]) x x = 2} = 240 := by
  obtain ⟨e⟩ := e8_hasModel.root_equiv
  rw [Nat.card_congr e]
  exact e8_root_count

/-! ### Doubled coordinates

The coordinates of a vector of `E8` lie in `½ℤ`; `ofDoubled z = z / 2` for an integer vector `z`.  The
dot form becomes `(z · w) / 4` (`dotForm_ofDoubled`), `z / 2` lies in `E8` exactly if the coordinates of
`z` have one parity and their sum is divisible by `4` (`ofDoubled_mem_iff`), and every vector of `E8`
arises so (`exists_ofDoubled`). -/

/-- The vector `z / 2` with the doubled coordinates `z`. -/
def ofDoubled (z : Fin 8 → ℤ) : E 8 := fun i => (z i : ℚ) / 2

theorem ofDoubled_apply (z : Fin 8 → ℤ) (i : Fin 8) : ofDoubled z i = (z i : ℚ) / 2 := rfl

theorem dotForm_ofDoubled (z w : Fin 8 → ℤ) :
    dotForm 8 (ofDoubled z) (ofDoubled w) = ((∑ i, z i * w i : ℤ) : ℚ) / 4 := by
  simp only [dotForm_apply, ofDoubled, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **`E8` in doubled coordinates**: `z / 2 ∈ E8` if and only if the coordinates of `z` have one
parity and their sum is divisible by `4`. -/
theorem ofDoubled_mem_iff (z : Fin 8 → ℤ) :
    ofDoubled z ∈ e8Lattice ↔ (∀ i, z i % 2 = z 0 % 2) ∧ (∑ i, z i) % 4 = 0 := by
  constructor
  · rintro ⟨hint | hhalf, m, hm⟩
    · choose k hk using hint
      have hz : ∀ i, z i = 2 * k i := fun i => by
        have h := hk i
        rw [ofDoubled_apply] at h
        have h' : (z i : ℚ) = ((2 * k i : ℤ) : ℚ) := by push_cast; linarith
        exact_mod_cast h'
      refine ⟨fun i => by rw [hz i, hz 0]; omega, ?_⟩
      have hs : ∑ i, k i = 2 * m := by
        have h1 : ((∑ i, k i : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
          push_cast
          rw [← hm]
          exact Finset.sum_congr rfl fun i _ => (hk i).symm
        exact_mod_cast h1
      rw [Finset.sum_congr rfl fun i _ => hz i, ← Finset.mul_sum, hs]
      omega
    · choose k hk using hhalf
      have hz : ∀ i, z i = 2 * k i + 1 := fun i => by
        have h := hk i
        rw [ofDoubled_apply] at h
        have h' : (z i : ℚ) = ((2 * k i + 1 : ℤ) : ℚ) := by push_cast; linarith
        exact_mod_cast h'
      refine ⟨fun i => by rw [hz i, hz 0]; omega, ?_⟩
      have hs : ∑ i, k i = 2 * m - 4 := by
        have h1 : ((∑ i, k i : ℤ) : ℚ) = ((2 * m - 4 : ℤ) : ℚ) := by
          push_cast
          rw [← hm, Finset.sum_congr rfl fun i _ => hk i, Finset.sum_add_distrib]
          simp
          ring
        exact_mod_cast h1
      rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
      simp
      omega
  · rintro ⟨hp, hs⟩
    refine ⟨?_, (∑ i, z i) / 4, ?_⟩
    · rcases Int.emod_two_eq_zero_or_one (z 0) with h0 | h0
      · refine Or.inl fun i => ⟨z i / 2, ?_⟩
        have h1 := hp i
        have h2 : z i = 2 * (z i / 2) := by omega
        have h3 : (z i : ℚ) = 2 * ((z i / 2 : ℤ) : ℚ) := by exact_mod_cast h2
        rw [ofDoubled_apply, h3]
        ring
      · refine Or.inr fun i => ⟨z i / 2, ?_⟩
        have h1 := hp i
        have h2 : z i = 2 * (z i / 2) + 1 := by omega
        have h3 : (z i : ℚ) = 2 * ((z i / 2 : ℤ) : ℚ) + 1 := by exact_mod_cast h2
        rw [ofDoubled_apply, h3]
        ring
    · have h2 : (∑ i, z i : ℤ) = 4 * ((∑ i, z i) / 4) := by omega
      have h3 : ((∑ i, z i : ℤ) : ℚ) = 4 * (((∑ i, z i) / 4 : ℤ) : ℚ) := by exact_mod_cast h2
      simp only [ofDoubled_apply]
      rw [← Finset.sum_div]
      push_cast at h3 ⊢
      rw [h3]
      ring

/-- Every vector of `E8` has doubled coordinates. -/
theorem exists_ofDoubled {y : E 8} (hy : y ∈ e8Lattice) : ∃ z : Fin 8 → ℤ, y = ofDoubled z := by
  obtain ⟨hint | hhalf, -⟩ := hy
  · choose k hk using hint
    exact ⟨fun i => 2 * k i, funext fun i => by rw [ofDoubled_apply, hk]; push_cast; ring⟩
  · choose k hk using hhalf
    exact ⟨fun i => 2 * k i + 1, funext fun i => by rw [ofDoubled_apply, hk]; push_cast; ring⟩

end IntegralLattices.E8Lattice
