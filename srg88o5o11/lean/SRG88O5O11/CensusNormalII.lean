import SRG88O5O11.CensusNormalI
import SRG88O5O11.E8Lists

/-!
# The census in `⟨6⟩ ⊕ E₈`: normal form of the three fixed-vertex vectors

For `m = (v₆, 4e₀)` the fixed-vertex vectors are `a_i = (0, z_i)` with `z_i ∈ E₈` of norm 4 and
`z_i(0) = 1`, pairwise orthogonal (`a_shape`).  The stabiliser of `e₀` in the Weyl group of `E₈`
contains the reflections in the roots `e_p ± e_q`, `1 ≤ p < q ≤ 7` (the group `W(D₇)`).

`triple_normal`: after an automorphism of `E₈` that fixes `e₀` and a reordering, the triple
`(z₀, z₁, z₂)` is one of three explicit triples (doubled coordinates):

* `tripleI`: one support, `e₀ + e₁ + e₂ + e₃`, `e₀ + e₁ − e₂ − e₃`, `e₀ − e₁ + e₂ − e₃`;
* `tripleII`: two vectors with the same support, `e₀ + e₁ + e₂ + e₃`, `e₀ + e₁ − e₂ − e₃`,
  `e₀ − e₁ + e₄ + e₅`;
* `tripleIII`: pairwise one common coordinate, `e₀ + e₁ + e₂ + e₃`, `e₀ − e₃ + e₄ + e₅`,
  `e₀ − e₂ − e₅ + e₆`.

Proof: three times the fundamental chamber (`chamberL`), for the roots that fix the vectors already
normalised, and each time the list of the vectors of the chamber (`enumI`, evaluated by the kernel:
1, 2, and 2 or 3 vectors).  Of the five outcomes two are reorderings of `tripleII`; they are
separated by the relation `x − y ∈ 2E₈` (`Tied`, the vectors with the same support).

`normal_a` is the statement for configurations.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-! ### One stage -/

/-- A vector of `E₈` of norm 4 with first coordinate 1. -/
structure IsA (z : E 8) : Prop where
  mem : z ∈ e8Lattice
  zero : z 0 = 1
  norm : dotForm 8 z z = 4

theorem IsA.map {z : E 8} (hz : IsA z) (φ : Aut8) (he : φ.1 (e 0) = e 0) : IsA (φ.1 z) := by
  refine ⟨(φ.mem_iff z).mpr hz.mem, ?_, by rw [φ.isometry]; exact hz.norm⟩
  rw [← dotForm_e_left 0 (φ.1 z)]
  have h : dotForm 8 (φ.1 (e 0)) (φ.1 z) = 1 := by
    rw [φ.isometry, dotForm_e_left]
    exact hz.zero
  rw [he] at h
  exact h

theorem orth_map (φ : Aut8) {x y x' y' : E 8} (hx : φ.1 x = x') (hy : φ.1 y = y')
    (h : dotForm 8 x y = 0) : dotForm 8 x' y' = 0 := by
  rw [← hx, ← hy, φ.isometry]
  exact h

/-- A lattice vector `w` with `⟨w, r⟩ > 0` for the roots of `rootsD7`. -/
def wD7 : List ℤ := [0, 14, 12, 10, 8, 6, 4, 2]

theorem rootsD7_root : rootsD7.all isRootL = true := by decide +kernel

theorem rootsD7_pos : (rootsD7.all fun r => decide (0 < dotI wD7 r)) = true := by decide +kernel

theorem rootsD7_zero : (rootsD7.all fun r => decide (r.getD 0 0 = 0)) = true := by decide +kernel

theorem wD7_lat : isLatL wD7 = true := by decide +kernel

/-- The test of a stage: in the chamber of the roots of `rootsD7` orthogonal to the vectors of
`Fx`, and orthogonal to the vectors of `Fx`. -/
def finalA (Fx : List (List ℤ)) (p : List ℤ) : Bool :=
  nonnegAll (rootsFix rootsD7 Fx) p && orthAll Fx p

/-- **One stage of the normal form**: a vector `y` of norm 4 with first coordinate 1 that is
orthogonal to the vectors of `Fx` is moved, by an automorphism that fixes `e₀` and the vectors of
`Fx`, to a vector of the list `enumI (keepAt 8 (finalA Fx)) 0 7 12 [2]`. -/
theorem stage (Fx : List (List ℤ)) (hFx : ∀ f ∈ Fx, f.length = 8) (y : E 8) (hy : IsA y)
    (horth : ∀ f ∈ Fx, dotForm 8 y (vec2 f) = 0) :
    ∃ φ : Aut8, φ.1 (e 0) = e 0 ∧ (∀ f ∈ Fx, φ.1 (vec2 f) = vec2 f) ∧
      ∃ L ∈ enumI (keepAt 8 (finalA Fx)) 0 7 12 [2], φ.1 y = vec2 L := by
  have hsub : ∀ r ∈ rootsFix rootsD7 Fx, r ∈ rootsD7 ∧ orthAll Fx r = true :=
    fun r hr => List.mem_filter.mp hr
  have hroot : ∀ r ∈ rootsD7, isRootL r = true := List.all_eq_true.mp rootsD7_root
  have hlenR : ∀ r ∈ rootsFix rootsD7 Fx, r.length = 8 := fun r hr => by
    have h := hroot r (hsub r hr).1
    simp only [isRootL, Bool.and_eq_true] at h
    exact isLatL_length h.1
  obtain ⟨φ, hφ1, F, hF, hlat, hnn⟩ := chamberL (rootsFix rootsD7 Fx) wD7
    (List.all_eq_true.mpr fun r hr => hroot r (hsub r hr).1) wD7_lat
    (List.all_eq_true.mpr fun r hr => List.all_eq_true.mp rootsD7_pos r (hsub r hr).1) y hy.mem
  have he0 : φ.1 (e 0) = e 0 := by
    apply hφ1
    intro r hr
    rw [dotForm_e_left]
    have h0 := List.all_eq_true.mp rootsD7_zero r (hsub r hr).1
    rw [decide_eq_true_eq] at h0
    change ((r.getD 0 0 : ℤ) : ℚ) / 2 = 0
    rw [h0]
    norm_num
  have hfix : ∀ f ∈ Fx, φ.1 (vec2 f) = vec2 f := by
    intro f hf
    apply hφ1
    intro r hr
    rw [(dotForm_isSymm 8).eq (vec2 f) (vec2 r)]
    rw [dotForm_vec2L (hlenR r hr) (hFx f hf)]
    have h := (hsub r hr).2
    rw [orthAll, List.all_eq_true] at h
    have h2 := h f hf
    rw [decide_eq_true_eq] at h2
    rw [h2]
    norm_num
  have hy' : IsA (φ.1 y) := hy.map φ he0
  have hF0 : F 0 = 2 := by
    have h := hy'.zero
    rw [hF, vec2_toL] at h
    have h2 : (F 0 : ℚ) = ((2 : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hsq : dotI (toL F) (toL F) = F 0 * F 0 + (12 : ℕ) := by
    have h := hy'.norm
    rw [hF, dotForm_vec2] at h
    have h2 : (dotI (toL F) (toL F) : ℚ) = ((16 : ℤ) : ℚ) := by
      push_cast
      linarith
    have h3 : dotI (toL F) (toL F) = 16 := by exact_mod_cast h2
    rw [h3, hF0]
    norm_num
  have hp : ∀ i, (F i).natAbs % 2 = 0 := fun i => by
    rw [((isLatL_toL F).mp hlat).1 i, hF0]
    rfl
  have hfinal : finalA Fx (toL F) = true := by
    rw [finalA, Bool.and_eq_true]
    refine ⟨hnn, ?_⟩
    rw [orthAll, List.all_eq_true]
    intro f hf
    rw [decide_eq_true_eq]
    have h := orth_map φ rfl (hfix f hf) (horth f hf)
    rw [hF, dotForm_vec2L rfl (hFx f hf)] at h
    have h2 : (dotI (toL F) f : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hmem := mem_enum8 (finalA Fx) 0 12 (by norm_num) F hp hsq hfinal
  rw [hF0] at hmem
  exact ⟨φ, he0, hfix, toL F, hmem, hF⟩

/-! ### The vectors of the chambers -/

/-- `e₀ + e₁ + e₂ + e₃`. -/
def t1 : List ℤ := [2, 2, 2, 2, 0, 0, 0, 0]
/-- `e₀ + e₁ − e₂ − e₃`. -/
def t2a : List ℤ := [2, 2, -2, -2, 0, 0, 0, 0]
/-- `e₀ − e₃ + e₄ + e₅`. -/
def t2b : List ℤ := [2, 0, 0, -2, 2, 2, 0, 0]
/-- `e₀ − e₁ + e₂ − e₃`. -/
def t3i : List ℤ := [2, -2, 2, -2, 0, 0, 0, 0]
/-- `e₀ − e₁ + e₄ + e₅`. -/
def t3ii : List ℤ := [2, -2, 0, 0, 2, 2, 0, 0]
/-- `e₀ − e₂ − e₅ + e₆`. -/
def t3iii : List ℤ := [2, 0, -2, 0, 0, -2, 2, 0]
/-- `e₀ − e₃ − e₄ − e₅` (same support as `t2b`). -/
def l3 : List ℤ := [2, 0, 0, -2, -2, -2, 0, 0]
/-- `e₀ − e₁ − e₂ + e₃` (same support as `t1`). -/
def l5 : List ℤ := [2, -2, -2, 2, 0, 0, 0, 0]

theorem enumA : enumI (keepAt 8 (finalA [])) 0 7 12 [2] = [t1] := by decide +kernel

theorem enumB : enumI (keepAt 8 (finalA [t1])) 0 7 12 [2] = [t2b, t2a] := by decide +kernel

theorem enumCa : enumI (keepAt 8 (finalA [t1, t2a])) 0 7 12 [2] = [t3ii, t3i] := by decide +kernel

theorem enumCb : enumI (keepAt 8 (finalA [t1, t2b])) 0 7 12 [2] = [l3, t3iii, l5] := by
  decide +kernel

/-- The three stages: the five outcomes for an ordered triple. -/
theorem triple_core (z : Fin 3 → E 8) (hz : ∀ i, IsA (z i))
    (horth : ∀ i j, i ≠ j → dotForm 8 (z i) (z j) = 0) :
    ∃ φ : Aut8, φ.1 (e 0) = e 0 ∧ φ.1 (z 0) = vec2 t1 ∧
      ((φ.1 (z 1) = vec2 t2a ∧ (φ.1 (z 2) = vec2 t3i ∨ φ.1 (z 2) = vec2 t3ii)) ∨
        (φ.1 (z 1) = vec2 t2b ∧
          (φ.1 (z 2) = vec2 l3 ∨ φ.1 (z 2) = vec2 t3iii ∨ φ.1 (z 2) = vec2 l5))) := by
  obtain ⟨φ₁, h1e, -, L1, hL1, h1⟩ := stage [] (by simp) (z 0) (hz 0) (by simp)
  rw [enumA, List.mem_singleton] at hL1
  subst hL1
  obtain ⟨φ₂, h2e, h2f, L2, hL2, h2⟩ := stage [t1] (by simp [t1]) (φ₁.1 (z 1))
    ((hz 1).map φ₁ h1e) (by
      intro f hf
      rw [List.mem_singleton] at hf
      subst hf
      exact orth_map φ₁ rfl h1 (horth 1 0 (by decide)))
  have h2t1 : φ₂.1 (vec2 t1) = vec2 t1 := h2f t1 (by simp)
  have h20 : φ₂.1 (φ₁.1 (z 0)) = vec2 t1 := by rw [h1, h2t1]
  rw [enumB] at hL2
  have hz2 : IsA (φ₂.1 (φ₁.1 (z 2))) := ((hz 2).map φ₁ h1e).map φ₂ h2e
  have ho20 : dotForm 8 (φ₂.1 (φ₁.1 (z 2))) (vec2 t1) = 0 :=
    orth_map φ₂ rfl h20 (orth_map φ₁ rfl rfl (horth 2 0 (by decide)))
  have ho21 : dotForm 8 (φ₂.1 (φ₁.1 (z 2))) (vec2 L2) = 0 :=
    orth_map φ₂ rfl h2 (orth_map φ₁ rfl rfl (horth 2 1 (by decide)))
  have hcases : L2 = t2b ∨ L2 = t2a := by simpa using hL2
  rcases hcases with rfl | rfl
  · obtain ⟨φ₃, h3e, h3f, L3, hL3, h3⟩ := stage [t1, t2b] (by simp [t1, t2b])
      (φ₂.1 (φ₁.1 (z 2))) hz2 (by
        intro f hf
        have hf' : f = t1 ∨ f = t2b := by simpa using hf
        rcases hf' with rfl | rfl
        · exact ho20
        · exact ho21)
    rw [enumCb] at hL3
    have hc : L3 = l3 ∨ L3 = t3iii ∨ L3 = l5 := by simpa using hL3
    refine ⟨LatticeAut.comp φ₃ (LatticeAut.comp φ₂ φ₁), ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [LatticeAut.comp_apply, LatticeAut.comp_apply, h1e, h2e, h3e]
    · rw [LatticeAut.comp_apply, LatticeAut.comp_apply, h20]
      exact h3f t1 (by simp)
    · rw [LatticeAut.comp_apply, LatticeAut.comp_apply, h2]
      exact h3f t2b (by simp)
    · rw [LatticeAut.comp_apply, LatticeAut.comp_apply, h3]
      rcases hc with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · obtain ⟨φ₃, h3e, h3f, L3, hL3, h3⟩ := stage [t1, t2a] (by simp [t1, t2a])
      (φ₂.1 (φ₁.1 (z 2))) hz2 (by
        intro f hf
        have hf' : f = t1 ∨ f = t2a := by simpa using hf
        rcases hf' with rfl | rfl
        · exact ho20
        · exact ho21)
    rw [enumCa] at hL3
    have hc : L3 = t3ii ∨ L3 = t3i := by simpa using hL3
    refine ⟨LatticeAut.comp φ₃ (LatticeAut.comp φ₂ φ₁), ?_, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [LatticeAut.comp_apply, LatticeAut.comp_apply, h1e, h2e, h3e]
    · rw [LatticeAut.comp_apply, LatticeAut.comp_apply, h20]
      exact h3f t1 (by simp)
    · rw [LatticeAut.comp_apply, LatticeAut.comp_apply, h2]
      exact h3f t2a (by simp)
    · rw [LatticeAut.comp_apply, LatticeAut.comp_apply, h3]
      rcases hc with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl

/-! ### Vectors with the same support -/

/-- `x − y ∈ 2E₈`. -/
def Tied (x y : E 8) : Prop := (1 / 2 : ℚ) • (x - y) ∈ e8Lattice

theorem tied_map (φ : Aut8) (x y : E 8) : Tied (φ.1 x) (φ.1 y) ↔ Tied x y := by
  unfold Tied
  rw [← map_sub, ← map_smul, φ.mem_iff]

theorem not_mem_of_mixed (x : E 8) (i j : Fin 8) (hi : x i = 0) (hj : x j = 1 / 2) :
    x ∉ e8Lattice := by
  rintro ⟨hint | hhalf, -⟩
  · obtain ⟨k, hk⟩ := hint j
    rw [hj] at hk
    have h2 : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      push_cast
      linarith
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega
  · obtain ⟨k, hk⟩ := hhalf i
    rw [hi] at hk
    have h2 : ((2 * k : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by
      push_cast
      linarith
    have h3 : 2 * k = -1 := by exact_mod_cast h2
    omega

theorem half_sub_vec2 (a b c : Fin 8 → ℤ) (h : ∀ i, a i - b i = 2 * c i) :
    (1 / 2 : ℚ) • (vec2 (toL a) - vec2 (toL b)) = vec2 (toL c) := by
  funext i
  have h2 : (a i : ℚ) - b i = 2 * c i := by exact_mod_cast h i
  simp only [Pi.smul_apply, Pi.sub_apply, vec2_toL, smul_eq_mul]
  linear_combination (1 / 4 : ℚ) * h2

theorem tied_t1_t2a : Tied (vec2 t1) (vec2 t2a) := by
  have h := half_sub_vec2 ![2, 2, 2, 2, 0, 0, 0, 0] ![2, 2, -2, -2, 0, 0, 0, 0]
    ![0, 0, 2, 2, 0, 0, 0, 0] (by decide)
  have h2 : vec2 (toL ![0, 0, 2, 2, 0, 0, 0, 0]) ∈ e8Lattice := vec2_mem (by decide)
  rw [← h] at h2
  exact h2

theorem tied_t2b_l3 : Tied (vec2 t2b) (vec2 l3) := by
  have h := half_sub_vec2 ![2, 0, 0, -2, 2, 2, 0, 0] ![2, 0, 0, -2, -2, -2, 0, 0]
    ![0, 0, 0, 0, 2, 2, 0, 0] (by decide)
  have h2 : vec2 (toL ![0, 0, 0, 0, 2, 2, 0, 0]) ∈ e8Lattice := vec2_mem (by decide)
  rw [← h] at h2
  exact h2

theorem tied_t1_l5 : Tied (vec2 t1) (vec2 l5) := by
  have h := half_sub_vec2 ![2, 2, 2, 2, 0, 0, 0, 0] ![2, -2, -2, 2, 0, 0, 0, 0]
    ![0, 2, 2, 0, 0, 0, 0, 0] (by decide)
  have h2 : vec2 (toL ![0, 2, 2, 0, 0, 0, 0, 0]) ∈ e8Lattice := vec2_mem (by decide)
  rw [← h] at h2
  exact h2

theorem not_tied_t1_t2b : ¬Tied (vec2 t1) (vec2 t2b) := by
  have h := half_sub_vec2 ![4, 4, 4, 4, 0, 0, 0, 0] ![4, 0, 0, -4, 4, 4, 0, 0]
    ![0, 2, 2, 4, -2, -2, 0, 0] (by decide)
  have h1 : vec2 (toL ![4, 4, 4, 4, 0, 0, 0, 0]) = (2 : ℚ) • vec2 t1 := by
    funext i
    fin_cases i <;> simp [vec2, toL, t1] <;> norm_num
  have h2 : vec2 (toL ![4, 0, 0, -4, 4, 4, 0, 0]) = (2 : ℚ) • vec2 t2b := by
    funext i
    fin_cases i <;> simp [vec2, toL, t2b] <;> norm_num
  rw [h1, h2, ← smul_sub, smul_smul] at h
  norm_num at h
  intro ht
  unfold Tied at ht
  refine not_mem_of_mixed _ 0 1 ?_ ?_ ht
  · rw [Pi.smul_apply, h, vec2_toL]
    simp
  · rw [Pi.smul_apply, h, vec2_toL]
    norm_num

/-! ### The normal form -/

/-- One support. -/
def tripleI : Fin 3 → List ℤ := ![t1, t2a, t3i]
/-- Two vectors with the same support. -/
def tripleII : Fin 3 → List ℤ := ![t1, t2a, t3ii]
/-- Pairwise one common coordinate. -/
def tripleIII : Fin 3 → List ℤ := ![t1, t2b, t3iii]

theorem exists_perm3 : ∀ i j : Fin 3, i ≠ j → ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j := by
  decide

/-- **Normal form of three pairwise orthogonal vectors of norm 4 with first coordinate 1** under
the automorphisms of `E₈` that fix `e₀`, up to their order. -/
theorem triple_normal (z : Fin 3 → E 8) (hz : ∀ i, IsA (z i))
    (horth : ∀ i j, i ≠ j → dotForm 8 (z i) (z j) = 0) :
    ∃ (π : Equiv.Perm (Fin 3)) (φ : Aut8), φ.1 (e 0) = e 0 ∧
      ((∀ i, φ.1 (z (π i)) = vec2 (tripleI i)) ∨ (∀ i, φ.1 (z (π i)) = vec2 (tripleII i)) ∨
        (∀ i, φ.1 (z (π i)) = vec2 (tripleIII i))) := by
  by_cases htied : ∃ i j, i ≠ j ∧ Tied (z i) (z j)
  · obtain ⟨i, j, hij, ht⟩ := htied
    obtain ⟨π, hπ0, hπ1⟩ := exists_perm3 i j hij
    obtain ⟨φ, he, h0, hrest⟩ := triple_core (fun k => z (π k)) (fun k => hz (π k))
      (fun k l hkl => horth _ _ (π.injective.ne hkl))
    refine ⟨π, φ, he, ?_⟩
    rcases hrest with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rcases h2 with h2 | h2
      · refine Or.inl fun k => ?_
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
      · refine Or.inr (Or.inl fun k => ?_)
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
    · exfalso
      have ht' : Tied (φ.1 (z (π 0))) (φ.1 (z (π 1))) := by
        rw [tied_map, hπ0, hπ1]
        exact ht
      have h0' : φ.1 (z (π 0)) = vec2 t1 := h0
      have h1' : φ.1 (z (π 1)) = vec2 t2b := h1
      rw [h0', h1'] at ht'
      exact not_tied_t1_t2b ht'
  · obtain ⟨φ, he, h0, hrest⟩ := triple_core z hz horth
    refine ⟨1, φ, he, ?_⟩
    rcases hrest with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exfalso
      apply htied
      refine ⟨0, 1, by decide, ?_⟩
      rw [← tied_map φ, h0, h1]
      exact tied_t1_t2a
    · rcases h2 with h2 | h2 | h2
      · exfalso
        apply htied
        refine ⟨1, 2, by decide, ?_⟩
        rw [← tied_map φ, h1, h2]
        exact tied_t2b_l3
      · refine Or.inr (Or.inr fun k => ?_)
        fin_cases k
        · exact h0
        · exact h1
        · exact h2
      · exfalso
        apply htied
        refine ⟨0, 2, by decide, ?_⟩
        rw [← tied_map φ, h0, h2]
        exact tied_t1_l5

/-! ### Configurations -/

/-- The fixed vertices of a configuration may be reordered. -/
theorem IsConfig.perm {second : Bool} {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8}
    {u : Fin 17 → E 8 × E 8} (h : IsConfig second m a u) (π : Equiv.Perm (Fin 3)) :
    IsConfig second m (fun i => a (π i)) u :=
  { m_mem := h.m_mem
    a_mem := fun i => h.a_mem _
    u_mem := h.u_mem
    m_orth := h.m_orth
    a_orth := fun i => h.a_orth _
    u_orth := h.u_orth
    m_m := h.m_m
    m_a := fun i => h.m_a _
    m_u := h.m_u
    m_even := h.m_even
    a_a := fun i j => by
      rw [h.a_a]
      simp only [EmbeddingLike.apply_eq_iff_eq]
    a_u := fun i t => h.a_u _ t
    u_self := h.u_self
    u_u := h.u_u
    u_norms := h.u_norms
    sum := by
      rw [Equiv.sum_comp π a]
      exact h.sum
    frame := fun b hb => by
      rw [Equiv.sum_comp π (fun i => (e8e8Form (a i) b) ^ 2)]
      exact h.frame b hb }

/-- **Normal form of the fixed-vertex vectors** for `m = (v₆, 4e₀)`: after a symmetry and a
reordering of the fixed vertices, `(a₀, a₁, a₂)` is `(0, ·)` of one of the three triples; the inner
products of the configuration are unchanged. -/
theorem normal_a {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) :
    ∃ (π : Equiv.Perm (Fin 3)) (a' : Fin 3 → E 8 × E 8) (u' : Fin 17 → E 8 × E 8),
      IsConfig false (v6, (4 : ℚ) • e 0) a' u' ∧
      (∀ i j, e8e8Form (a' i) (a' j) = e8e8Form (a (π i)) (a (π j))) ∧
      (∀ i t, e8e8Form (a' i) (u' t) = e8e8Form (a (π i)) (u t)) ∧
      (∀ s t, e8e8Form (u' s) (u' t) = e8e8Form (u s) (u t)) ∧
      ((∀ i, a' i = (0, vec2 (tripleI i))) ∨ (∀ i, a' i = (0, vec2 (tripleII i))) ∨
        (∀ i, a' i = (0, vec2 (tripleIII i)))) := by
  have hsh := a_shape h
  have horth : ∀ i j, i ≠ j → dotForm 8 (a i).2 (a j).2 = 0 := by
    intro i j hij
    have h1 := h.a_a i j
    rw [ite_eq_right hij, e8e8Form_apply, (hsh i).1] at h1
    simpa using h1
  obtain ⟨π, φ, he, hcases⟩ := triple_normal (fun i => (a i).2)
    (fun i => ⟨(hsh i).2.1, (hsh i).2.2.2, (hsh i).2.2.1⟩) horth
  have h1 := (h.perm π).map (onSecond φ)
  have hm : (onSecond φ).map (v6, (4 : ℚ) • e 0) = (v6, (4 : ℚ) • e 0) := by
    rw [onSecond_apply]
    refine Prod.ext rfl ?_
    change φ.1 ((4 : ℚ) • e 0) = (4 : ℚ) • e 0
    rw [map_smul, he]
  rw [hm] at h1
  have ha : ∀ (T : Fin 3 → List ℤ), (∀ i, φ.1 (a (π i)).2 = vec2 (T i)) →
      ∀ i, (onSecond φ).map (a (π i)) = (0, vec2 (T i)) := by
    intro T hT i
    rw [onSecond_apply]
    exact Prod.ext (hsh (π i)).1 (hT i)
  refine ⟨π, _, _, h1, fun i j => (onSecond φ).iso _ _, fun i t => (onSecond φ).iso _ _,
    fun s t => (onSecond φ).iso _ _, ?_⟩
  rcases hcases with hc | hc | hc
  · exact Or.inl (ha _ hc)
  · exact Or.inr (Or.inl (ha _ hc))
  · exact Or.inr (Or.inr (ha _ hc))

end SRG88O5O11.Census
