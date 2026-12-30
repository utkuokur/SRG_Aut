import SRG88O5O11.ConfSearchAlg

/-!
# The configuration search: the per-class conditions as one Boolean check

`checkB C S = true` (evaluated by `decide +kernel` once per class) gives `ClsOK C`
(`clsOK_of_checkB`): shapes, `ζ` preserves `b` (`gramB C C.Z`), `ζ⁵ = 1` on the unit vectors,
the products `A_d` entrywise, the integer triangular data and the identity `Ũᵀ diag(a) Ũ = S G`
(`S = R8 / 8`).
-/

namespace SRG88O5O11.ConfSearch

open Matrix

/-- `ζ⁵ e_i = e_i`. -/
def z5B (C : Cls) : Bool := (List.range 24).all fun i => zpow C (unit i) 5 == unit i

/-- `e_i A_d e_jᵀ = b(e_i, ζ^d e_j)`. -/
def aB (C : Cls) : Bool :=
  (List.range 5).all fun d => wfB (C.A.getD d []) &&
    (List.range 24).all fun i => (List.range 24).all fun j =>
      dot (vm (unit i) (C.A.getD d [])) (unit j) == bil C.G (unit i) (zpow C (unit j) d)

/-- The columns of `K` have the right lengths. -/
def wfcB : List Nat → List (List Int) → Bool
  | [], _ => true
  | _ :: as, col :: cols => col.length == as.length && wfcB as cols
  | _ :: _, [] => false

/-- `Σ_k a_k Ũ_kj Ũ_kl = S G_jl`. -/
def gramIB (C : Cls) (S : Int) : Bool :=
  (List.range 24).all fun j => (List.range 24).all fun l =>
    ((List.range 24).map fun k => (C.as.getD k 0 : Int) * FPI.Ut C.Lsc C.cols k j * FPI.Ut C.Lsc C.cols k l).sum ==
      S * (C.G.getD l []).getD j 0

/-- **All conditions on a class.** -/
def checkB (C : Cls) (S : Int) : Bool :=
  wfB C.G && wfB C.Z && gramB C C.Z && z5B C && aB C && decide (0 < C.Lsc) && wfcB C.as C.cols &&
    C.as.length == 24 && C.as.all (fun a => decide (0 < a)) && decide (0 < S) && C.R8 == 8 * S &&
    gramIB C S

theorem wfc_of_wfcB : ∀ (as : List ℕ) (cols : List (List ℤ)), wfcB as cols = true → FPI.WFC as cols
  | [], _, _ => trivial
  | _ :: as, col :: cols, h => by
    simp only [wfcB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, wfc_of_wfcB as cols h.2⟩
  | _ :: _, [], h => by simp [wfcB] at h

theorem z5_of_z5B (C : Cls) (hZ : WF C.Z) (h : z5B C = true) : (toM C.Z) ^ 5 = 1 := by
  simp only [z5B, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  apply Matrix.ext_of_single_vecMul
  intro i
  have e := congrArg toF (h i i.2)
  -- `toF (zpow C (unit i) 5) = e_i Z⁵`
  have hz : ∀ d, toF (zpow C (unit i) d) = vecMul (toF (unit i)) ((toM C.Z) ^ d) := by
    intro d
    induction d with
    | zero => simp [zpow]
    | succ d ih =>
      have hV : (zpow C (unit i) d).length = 24 := by
        cases d with
        | zero => exact unit_V24 i
        | succ d => simp [zpow, vm, hZ.1]
      rw [zpow, toF_vm _ _ hV hZ, ih, vecMul_vecMul, pow_succ]
  rw [hz, toF_unit] at e
  rw [e, Matrix.vecMul_one]

theorem toF_zpow_wf (C : Cls) (hZ : WF C.Z) (y : List ℤ) (hy : V24 y) :
    ∀ d, toF (zpow C y d) = vecMul (toF y) ((toM C.Z) ^ d) ∧ V24 (zpow C y d)
  | 0 => ⟨by simp [zpow], hy⟩
  | d + 1 => by
    obtain ⟨ih, hV⟩ := toF_zpow_wf C hZ y hy d
    refine ⟨?_, vm_V24 _ _ hZ⟩
    rw [zpow, toF_vm _ _ hV hZ, ih, vecMul_vecMul, pow_succ]

theorem gram_of_gramB' (C : Cls) (hG : WF C.G) (g : List (List ℤ)) (hg : WF g)
    (h : gramB C g = true) : toM g * toM C.G * (toM g)ᵀ = toM C.G := by
  simp only [gramB, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  ext i j
  rw [← bil_units C.G g hG hg, ← bil_units1 C.G hG]
  exact h i i.2 j j.2

theorem dot_units (A : List (List ℤ)) (hA : WF A) (i j : Fin 24) :
    dot (vm (unit i) A) (unit j) = toM A i j := by
  rw [dot_eq _ _ (vm_V24 _ _ hA) (unit_V24 j), toF_vm _ _ (unit_V24 i) hA, toF_unit, toF_unit]
  change vecMul (Pi.single i 1) (toM A) ⬝ᵥ Pi.single j 1 = _
  rw [dotProduct_single_one, single_one_vecMul]
  rfl

theorem bil_unit_zpow (C : Cls) (hG : WF C.G) (hZ : WF C.Z) (i j : Fin 24) (d : ℕ) :
    bil C.G (unit i) (zpow C (unit j) d) = (toM C.G * ((toM C.Z)ᵀ) ^ d) i j := by
  obtain ⟨hzj, hVj⟩ := toF_zpow_wf C hZ (unit j) (unit_V24 j) d
  rw [bil_eq C.G hG _ _ (unit_V24 i) hVj, hzj, toF_unit, toF_unit, single_one_vecMul,
    single_one_vecMul, ← transpose_pow, Matrix.mul_apply]
  simp only [dotProduct, Matrix.row_apply, Matrix.transpose_apply]

theorem hA_of_aB (C : Cls) (hG : WF C.G) (hZ : WF C.Z) (h : aB C = true) :
    ∀ d < 5, WF (C.A.getD d []) ∧ toM (C.A.getD d []) = toM C.G * ((toM C.Z)ᵀ) ^ d := by
  intro d hd
  simp only [aB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hw, he⟩ := h d hd
  have hwf := wf_of_wfB _ hw
  refine ⟨hwf, ?_⟩
  ext i j
  have e := he i i.2 j j.2
  rwa [dot_units _ hwf, bil_unit_zpow C hG hZ] at e

theorem gramI_of_gramIB (C : Cls) (S : ℤ) (h : gramIB C S = true) :
    ∀ j l : Fin 24, ∑ k : Fin 24, (C.as.getD k 0 : ℤ) * FPI.Ut C.Lsc C.cols k j * FPI.Ut C.Lsc C.cols k l =
      S * toM C.G j l := by
  intro j l
  simp only [gramIB, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have e := h j j.2 l l.2
  rw [Fin.sum_univ_def, show toM C.G j l = (C.G.getD l []).getD j 0 from rfl, ← e,
    ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- **The Boolean check gives the conditions.** -/
theorem clsOK_of_checkB (C : Cls) (S : ℤ) (h : checkB C S = true) : ClsOK C := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hG, hZ⟩, hzg⟩, hz5⟩, haB⟩, hL⟩, hwc⟩, hal⟩, hap⟩, hS⟩, hR⟩, hgi⟩ := h
  have hGw := wf_of_wfB _ hG
  have hZw := wf_of_wfB _ hZ
  exact { wfG := hGw, wfZ := hZw, zG := gram_of_gramB' C hGw C.Z hZw hzg, z5 := z5_of_z5B C hZw hz5,
          hA := hA_of_aB C hGw hZw haB, Lpos := hL, wfc := wfc_of_wfcB _ _ hwc, alen := hal,
          apos := hap, gramI := ⟨S, hS, hR, gramI_of_gramIB C S hgi⟩ }

end SRG88O5O11.ConfSearch
