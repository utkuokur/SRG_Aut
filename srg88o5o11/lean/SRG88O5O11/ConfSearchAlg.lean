import SRG88O5O11.ConfSearchLin
import SRG88O5O11.ConfSearchPat
import SRG88O5O11.ShortVectorsI

/-!
# The configuration search: algebra of the class data

Hypotheses on a class (`ClsOK`, checked once per class) and the consequences used by the
soundness proof: checked automorphisms (`autB`) preserve `b` and commute with `ζ`
(`aut_bil`, `aut_comm`); the patterns are `b(x, ζ^d y)` (`pat5_eq`), invariant under
automorphisms (`pat5_aut`) and under rotating both vectors, and rotate when one vector is
rotated (`pat5_zpow_right`).
-/

namespace SRG88O5O11.ConfSearch

open Matrix

/-- Length 24. -/
def V24 (x : List ℤ) : Prop := x.length = 24

/-- The hypotheses on the data of a class. -/
structure ClsOK (C : Cls) : Prop where
  wfG : WF C.G
  wfZ : WF C.Z
  zG : toM C.Z * toM C.G * (toM C.Z)ᵀ = toM C.G
  z5 : (toM C.Z) ^ 5 = 1
  hA : ∀ d < 5, WF (C.A.getD d []) ∧ toM (C.A.getD d []) = toM C.G * ((toM C.Z)ᵀ) ^ d
  Lpos : 0 < C.Lsc
  wfc : FPI.WFC C.as C.cols
  alen : C.as.length = 24
  apos : ∀ a ∈ C.as, 0 < a
  gramI : ∃ S : ℤ, 0 < S ∧ C.R8 = 8 * S ∧ ∀ j l : Fin 24,
    ∑ k : Fin 24, (C.as.getD k 0 : ℤ) * FPI.Ut C.Lsc C.cols k j * FPI.Ut C.Lsc C.cols k l = S * toM C.G j l

theorem toF_inj (x y : List ℤ) (hx : V24 x) (hy : V24 y) (h : toF x = toF y) : x = y := by
  apply List.ext_getElem (by rw [hx, hy])
  intro i hi hi'
  have := congrFun h ⟨i, by rw [hx] at hi; exact hi⟩
  simp only [toF] at this
  rwa [getD_lt _ _ _ hi, getD_lt _ _ _ hi'] at this

theorem vm_V24 (x : List ℤ) (A : List (List ℤ)) (hA : WF A) : V24 (vm x A) := by
  unfold V24; rw [vm_length]; exact hA.1

theorem zpow_V24 (C : Cls) (hC : ClsOK C) (y : List ℤ) (hy : V24 y) : ∀ d, V24 (zpow C y d)
  | 0 => hy
  | _ + 1 => vm_V24 _ _ hC.wfZ

theorem toF_zpow (C : Cls) (hC : ClsOK C) (y : List ℤ) (hy : V24 y) :
    ∀ d, toF (zpow C y d) = vecMul (toF y) ((toM C.Z) ^ d)
  | 0 => by simp [zpow]
  | d + 1 => by
    rw [zpow, toF_vm _ _ (zpow_V24 C hC y hy d) hC.wfZ, toF_zpow C hC y hy d, vecMul_vecMul,
      pow_succ]

theorem toF_unit (i : Fin 24) : toF (unit i) = Pi.single i 1 := by
  funext k
  simp only [toF, unit]
  rw [getD_lt _ _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range, Pi.single_apply]
  by_cases h : k = i
  · subst h; simp
  · have : (k : ℕ) ≠ i := fun e => h (Fin.ext e)
    simp [h, this]

theorem unit_V24 (i : ℕ) : V24 (unit i) := by simp [V24, unit]

theorem wf_of_wfB (g : List (List ℤ)) (h : wfB g = true) : WF g := by
  simp only [wfB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun c hc => by simpa using h.2 c hc⟩

/-- `x A yᵀ` as an entry of the matrix. -/
theorem bil_units (G g : List (List ℤ)) (hG : WF G) (hg : WF g) (i j : Fin 24) :
    bil G (vm (unit i) g) (vm (unit j) g) = (toM g * toM G * (toM g)ᵀ) i j := by
  rw [bil_eq G hG _ _ (vm_V24 _ _ hg) (vm_V24 _ _ hg), toF_vm _ _ (unit_V24 i) hg,
    toF_vm _ _ (unit_V24 j) hg, toF_unit, toF_unit, vecMul_vecMul,
    ← mulVec_transpose (toM g) (Pi.single j 1), dotProduct_mulVec, vecMul_vecMul, single_one_vecMul,
    dotProduct_single_one]
  rfl

theorem bil_units1 (G : List (List ℤ)) (hG : WF G) (i j : Fin 24) :
    bil G (unit i) (unit j) = toM G i j := by
  rw [bil_eq G hG _ _ (unit_V24 i) (unit_V24 j), toF_unit, toF_unit, single_one_vecMul,
    dotProduct_single_one]
  rfl

theorem gram_of_gramB (C : Cls) (hC : ClsOK C) (g : List (List ℤ)) (hg : WF g)
    (h : gramB C g = true) : toM g * toM C.G * (toM g)ᵀ = toM C.G := by
  simp only [gramB, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  ext i j
  rw [← bil_units C.G g hC.wfG hg, ← bil_units1 C.G hC.wfG]
  exact h i i.2 j j.2

theorem comm_of_commB (C : Cls) (hC : ClsOK C) (g : List (List ℤ)) (hg : WF g)
    (h : commB C g = true) : toM g * toM C.Z = toM C.Z * toM g := by
  simp only [commB, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  apply Matrix.ext_of_single_vecMul
  intro i
  have e := congrArg toF (h i i.2)
  rw [toF_vm _ _ (vm_V24 _ _ hg) hC.wfZ, toF_vm _ _ (unit_V24 i) hg,
    toF_vm _ _ (vm_V24 _ _ hC.wfZ) hg, toF_vm _ _ (unit_V24 i) hC.wfZ, toF_unit,
    vecMul_vecMul, vecMul_vecMul] at e
  exact e

/-- What a checked automorphism gives. -/
structure IsAut (C : Cls) (g : List (List ℤ)) : Prop where
  wf : WF g
  gram : toM g * toM C.G * (toM g)ᵀ = toM C.G
  comm : toM g * toM C.Z = toM C.Z * toM g

theorem isAut_of_autB (C : Cls) (hC : ClsOK C) (g : List (List ℤ)) (h : autB C g = true) :
    IsAut C g := by
  simp only [autB, Bool.and_eq_true] at h
  have hw := wf_of_wfB g h.1.1
  exact ⟨hw, gram_of_gramB C hC g hw h.1.2, comm_of_commB C hC g hw h.2⟩

theorem zpow_vm (C : Cls) (hC : ClsOK C) (g : List (List ℤ)) (hg : IsAut C g) (y : List ℤ)
    (hy : V24 y) (d : ℕ) : zpow C (vm y g) d = vm (zpow C y d) g := by
  apply toF_inj _ _ (zpow_V24 C hC _ (vm_V24 _ _ hg.wf) d) (vm_V24 _ _ hg.wf)
  rw [toF_zpow C hC _ (vm_V24 _ _ hg.wf), toF_vm _ _ hy hg.wf,
    toF_vm _ _ (zpow_V24 C hC y hy d) hg.wf, toF_zpow C hC y hy, vecMul_vecMul, vecMul_vecMul,
    ((Commute.pow_right hg.comm d).eq)]

theorem zpow_add (C : Cls) (hC : ClsOK C) (y : List ℤ) (hy : V24 y) (a b : ℕ) :
    zpow C (zpow C y a) b = zpow C y (a + b) := by
  apply toF_inj _ _ (zpow_V24 C hC _ (zpow_V24 C hC y hy a) b) (zpow_V24 C hC y hy _)
  rw [toF_zpow C hC _ (zpow_V24 C hC y hy a), toF_zpow C hC y hy, toF_zpow C hC y hy,
    vecMul_vecMul, pow_add]

theorem zpow_mod (C : Cls) (hC : ClsOK C) (y : List ℤ) (hy : V24 y) (a : ℕ) :
    zpow C y a = zpow C y (a % 5) := by
  apply toF_inj _ _ (zpow_V24 C hC y hy _) (zpow_V24 C hC y hy _)
  rw [toF_zpow C hC y hy, toF_zpow C hC y hy]
  conv_lhs => rw [← Nat.mod_add_div a 5, pow_add, pow_mul, hC.z5, one_pow, mul_one]

theorem bil_zpow (C : Cls) (hC : ClsOK C) (x y : List ℤ) (hx : V24 x) (hy : V24 y) (d : ℕ) :
    bil C.G (zpow C x d) (zpow C y d) = bil C.G x y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [zpow, zpow, bil_vm_vm C.G C.Z hC.wfG hC.wfZ hC.zG _ _ (zpow_V24 C hC x hx d)
      (zpow_V24 C hC y hy d), ih]

theorem bil_aut (C : Cls) (hC : ClsOK C) (g : List (List ℤ)) (hg : IsAut C g) (x y : List ℤ)
    (hx : V24 x) (hy : V24 y) : bil C.G (vm x g) (vm y g) = bil C.G x y :=
  bil_vm_vm C.G g hC.wfG hg.wf hg.gram x y hx hy

/-- `x A_d yᵀ = b(x, ζ^d y)`. -/
theorem dotA (C : Cls) (hC : ClsOK C) (x y : List ℤ) (hx : V24 x) (hy : V24 y) (d : ℕ)
    (hd : d < 5) : dot (vm x (C.A.getD d [])) y = bil C.G x (zpow C y d) := by
  obtain ⟨hw, hA⟩ := hC.hA d hd
  have e1 : dot (vm x (C.A.getD d [])) y = vecMul (toF x) (toM (C.A.getD d [])) ⬝ᵥ toF y := by
    rw [dot_eq _ _ (vm_V24 _ _ hw) hy, toF_vm _ _ hx hw]
    rfl
  rw [e1, hA, ← vecMul_vecMul, bil_eq C.G hC.wfG _ _ hx (zpow_V24 C hC y hy d),
    toF_zpow C hC y hy, ← dotProduct_mulVec, ← transpose_pow, mulVec_transpose]

/-- **The patterns are `b(x, ζ^d y)`.** -/
theorem pat5_eq (C : Cls) (hC : ClsOK C) (x y : List ℤ) (hx : V24 x) (hy : V24 y) :
    pat5 C x y = (List.range 5).map fun d => bil C.G x (zpow C y d) := by
  unfold pat5 patWith xAof
  rw [List.map_map]
  refine List.map_congr_left fun d hd => ?_
  exact dotA C hC x y hx hy d (List.mem_range.mp hd)

/-- **Every vector of norm at most 8 is enumerated.** -/
theorem mem_all8 (C : Cls) (hC : ClsOK C) (x : List ℤ) (hx : V24 x) (h8 : bil C.G x x ≤ 8) :
    x ∈ all8 C := by
  obtain ⟨S, hS, hR, hU⟩ := hC.gramI
  apply FPI.mem_enum C.Lsc hC.Lpos C.as C.cols hC.wfc hC.apos C.R8 x (by rw [hx, hC.alen])
  rw [FPI.tailS_gram C.Lsc C.as C.cols 24 hC.alen hC.wfc S (toM C.G) hU x hx, hR]
  have hb : ∑ j : Fin 24, ∑ l : Fin 24, toM C.G j l * x.getD j 0 * x.getD l 0 = bil C.G x x := by
    rw [bil_eq C.G hC.wfG x x hx hx]
    simp only [dotProduct, vecMul, toF, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hb]
  nlinarith

end SRG88O5O11.ConfSearch
