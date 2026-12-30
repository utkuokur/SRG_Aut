import SRG88O5O11.LagrChart
import SRG88O5O11.LagrCheck
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The meaning of the kernel check of the Lagrangian certificate

`lagr_sound`: if the letter tables are right (`hT`, from `tabOKr`) and every chart point is checked
(`hM`, from `sweep`), then for every Lagrangian `W` of `(F₅⁶, J)` there is a word `w` whose matrix product
`wordMat mat 16 (w / 32)` moves `W` `J`-orthogonal to the three rows of the representative `rep (w % 32)`.
The chart point of `W` is its first transverse chart (`first_chart`); its `S` is read off the rows.
-/

namespace SRG88O5O11.LagrSem

open Finset SRG88O5O11.LagrChart SRG88O5O11.LagrCheck
open scoped Matrix

/-- The vector of a code. -/
def dec (c : ℕ) : V := fun q => (dig c q : F)

/-- The matrix of a packed code: entry `(i, j)` is digit `6 i + j`. -/
def matOf (A : ℕ) : Matrix (Fin 6) (Fin 6) F := Matrix.of fun i j => (dig A (6 * i + j) : F)

/-- The matrix of a word, in the order `applyW` applies the letters. -/
def wordMat (mat : ℕ → ℕ) : ℕ → ℕ → Matrix (Fin 6) (Fin 6) F
  | 0, _ => 1
  | fuel + 1, w => if w = 0 then 1 else matOf (mat (w % 16 - 1)) * wordMat mat fuel (w / 16)

theorem four_eq : (4 : F) = -1 := by decide

theorem cast_eq_zero {n : ℕ} (hn : n < 5) (h : (n : F) = 0) : n = 0 := by
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero] at this
  omega

/-! ### Codes -/

theorem dig_enc6 (d : ℕ → ℕ) (hd : ∀ q, q < 6 → d q < 5) (q : ℕ) (hq : q < 6) : dig (enc6 d) q = d q := by
  have h0 := hd 0 (by norm_num); have h1 := hd 1 (by norm_num); have h2 := hd 2 (by norm_num)
  have h3 := hd 3 (by norm_num); have h4 := hd 4 (by norm_num); have h5 := hd 5 (by norm_num)
  unfold dig enc6
  interval_cases q <;> simp <;> omega

theorem enc6_lt (d : ℕ → ℕ) (hd : ∀ q, q < 6 → d q < 5) : enc6 d < 15625 := by
  have h0 := hd 0 (by norm_num); have h1 := hd 1 (by norm_num); have h2 := hd 2 (by norm_num)
  have h3 := hd 3 (by norm_num); have h4 := hd 4 (by norm_num); have h5 := hd 5 (by norm_num)
  unfold enc6; omega

theorem vmCol_lt (c A j : ℕ) : vmCol c A j < 5 := Nat.mod_lt _ (by norm_num)

theorem vmC_lt (c A : ℕ) : vmC c A < 15625 := enc6_lt _ fun q _ => vmCol_lt c A q

theorem dec_vmC (c A : ℕ) : dec (vmC c A) = dec c ᵥ* matOf A := by
  funext j
  simp only [dec, vmC, dig_enc6 _ (fun q _ => vmCol_lt c A q) j j.2, vmCol, ZMod.natCast_mod,
    Matrix.vecMul, dotProduct, Fin.sum_univ_six, matOf, Matrix.of_apply]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, mul_one, zero_add]
  rfl

/-- The tables give the matrices. -/
theorem applyW_sem (tab mat : ℕ → ℕ) (hT : ∀ k c, c < 15625 → app (tab k) c = vmC c (mat k)) :
    ∀ fuel w x, x < 15625 → applyW tab fuel w x < 15625 ∧ dec (applyW tab fuel w x) = dec x ᵥ* wordMat mat fuel w := by
  intro fuel
  induction fuel with
  | zero => intro w x hx; exact ⟨hx, by simp [applyW, wordMat]⟩
  | succ fuel ih =>
    intro w x hx
    by_cases hw : w = 0
    · subst hw; exact ⟨by simpa [applyW] using hx, by simp [applyW, wordMat]⟩
    · have hy := hT (w % 16 - 1) x hx
      obtain ⟨h1, h2⟩ := ih (w / 16) (app (tab (w % 16 - 1)) x) (hy ▸ vmC_lt _ _)
      refine ⟨by simpa [applyW, hw] using h1, ?_⟩
      simp only [applyW, hw, ite_false, wordMat]
      rw [h2, hy, dec_vmC, Matrix.vecMul_vecMul]

theorem tabOKr_sound (T A lo : ℕ) : ∀ n, tabOKr T A lo n = true → ∀ c, lo ≤ c → c < lo + n →
    app T c = vmC c A := by
  intro n
  induction n with
  | zero => intro _ c h1 h2; omega
  | succ n ih =>
    intro h c h1 h2
    simp only [tabOKr, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hc : c = lo + n
    · subst hc; exact h.1
    · exact ih h.2 c h1 (by omega)

/-- The tables of letters `0, …, m` (letters beyond `m` are letter `m`) from their chunks. -/
theorem tables_ok (tabR matR : ℕ → ℕ) (m : ℕ)
    (hch : ∀ k ≤ m, ∀ j < 16, tabChunk (tabR k) (matR k) j = true) (k c : ℕ) (hc : c < 15625) :
    app (tabR (min k m)) c = vmC c (matR (min k m)) :=
  tabOKr_sound _ _ _ _ (hch (min k m) (min_le_right _ _) (c / 1000) (by omega)) c (by omega) (by omega)

/-! ### The form and the minors -/

theorem bet_cast (x y : ℕ) : (bet x y : F) = J (dec x) (dec y) := by
  simp only [bet, ZMod.natCast_mod, J_apply, Fin.sum_univ_three, dec, lo, hi]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add]
  norm_num
  linear_combination ((dig x 3 : F) * dig y 0 + dig x 4 * dig y 1 + dig x 5 * dig y 2) * four_eq

theorem inRep_sem (x : ℕ) (R : ℕ × ℕ × ℕ) (h : inRep x R = true) :
    J (dec x) (dec R.1) = 0 ∧ J (dec x) (dec R.2.1) = 0 ∧ J (dec x) (dec R.2.2) = 0 := by
  simp only [inRep, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [← bet_cast] <;> simp [h0, h1, h2]

theorem det3_cast (m : ℕ → ℕ → ℕ) : (det3 m : F) = (Matrix.of fun i j : Fin 3 => (m i j : F)).det := by
  rw [Matrix.det_fin_three]
  simp only [det3, ZMod.natCast_mod, Matrix.of_apply]
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  linear_combination ((m 0 2 : F) * m 1 1 * m 2 0 + m 0 0 * m 1 2 * m 2 1 + m 0 1 * m 1 0 * m 2 2) * four_eq

theorem transv_false (r0 r1 r2 c' : ℕ)
    (h : (Matrix.of fun i j : Fin 3 => (dig (pick r0 r1 r2 i) (posB c' j) : F)).det = 0) :
    transv r0 r1 r2 c' = false := by
  have e := det3_cast (fun i j => dig (pick r0 r1 r2 i) (posB c' j))
  rw [h] at e
  have hlt : det3 (fun i j => dig (pick r0 r1 r2 i) (posB c' j)) < 5 := by
    unfold det3; exact Nat.mod_lt _ (by norm_num)
  have := cast_eq_zero hlt e
  unfold transv; rw [this]; rfl

theorem earlier_false (r0 r1 r2 : ℕ) : ∀ c, (∀ c' < c, transv r0 r1 r2 c' = false) →
    earlier r0 r1 r2 c = false := by
  intro c
  induction c with
  | zero => intro _; rfl
  | succ c ih =>
    intro h
    simp only [earlier, h c (Nat.lt_succ_self c), ih fun c' hc' => h c' (by omega), Bool.or_self]

/-! ### The sweep -/

def rowsOf (idx i : ℕ) : ℕ := row (idx / 15625) (idx % 15625) i

/-- Chart point `idx` is transverse to an earlier chart or moved into a representative. -/
def Moved (tab : ℕ → ℕ) (rep : ℕ → ℕ × ℕ × ℕ) (idx : ℕ) : Prop :=
  earlier (rowsOf idx 0) (rowsOf idx 1) (rowsOf idx 2) (idx / 15625) = false →
    ∃ w, inRep (applyW tab 16 (w / 32) (rowsOf idx 0)) (rep (w % 32)) = true ∧
      inRep (applyW tab 16 (w / 32) (rowsOf idx 1)) (rep (w % 32)) = true ∧
      inRep (applyW tab 16 (w / 32) (rowsOf idx 2)) (rep (w % 32)) = true

theorem sweep_sound (tab : ℕ → ℕ) (rep : ℕ → ℕ × ℕ × ℕ) :
    ∀ k idx ws, sweep tab rep k idx ws = true → ∀ t < k, Moved tab rep (idx + t) := by
  intro k
  induction k with
  | zero => intro idx ws _ t ht; omega
  | succ k ih =>
    intro idx ws h t ht
    simp only [sweep] at h
    split at h
    · rename_i hE
      rcases t with _ | t
      · intro hE'; simp only [rowsOf, Nat.add_zero] at hE'; rw [hE'] at hE; exact absurd hE (by simp)
      · have := ih (idx + 1) ws h t (by omega)
        rwa [show idx + 1 + t = idx + (t + 1) by omega] at this
    · cases ws with
      | nil => simp at h
      | cons w ws =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h0, h1⟩, h2⟩, hrest⟩ := h
        rcases t with _ | t
        · intro _; exact ⟨w, by simpa [rowsOf] using h0, by simpa [rowsOf] using h1, by simpa [rowsOf] using h2⟩
        · have := ih (idx + 1) ws hrest t (by omega)
          rwa [show idx + 1 + t = idx + (t + 1) by omega] at this

theorem all_moved (tab : ℕ → ℕ) (rep : ℕ → ℕ × ℕ × ℕ) (words : ℕ → List ℕ)
    (hS : ∀ j < 125, sweep tab rep 1000 (1000 * j) (words j) = true) : ∀ idx < 125000, Moved tab rep idx := by
  intro idx hidx
  have := sweep_sound tab rep 1000 (1000 * (idx / 1000)) (words (idx / 1000)) (hS _ (by omega))
    (idx % 1000) (Nat.mod_lt _ (by norm_num))
  rwa [show 1000 * (idx / 1000) + idx % 1000 = idx by omega] at this

/-! ### Charts on codes -/

theorem chartK_eq (c : ℕ) (i : Fin 3) : chartK c i = inK c i := rfl

theorem posB_val (c : ℕ) (j : Fin 3) : (LagrChart.posB (chartK c) j : ℕ) = LagrCheck.posB c j := by
  simp only [LagrChart.posB, LagrCheck.posB, chartK_eq]
  by_cases h : inK c j = true <;> simp [h, lo, hi]; omega

theorem posB'_val (c : ℕ) (j : Fin 3) : (LagrChart.posB' (chartK c) j : ℕ) = LagrCheck.posB' c j := by
  simp only [LagrChart.posB', LagrCheck.posB', chartK_eq]
  by_cases h : inK c j = true <;> simp [h, lo, hi]; omega

theorem sgn_cast (c : ℕ) (i : Fin 3) : (sgn c i : F) = sg (chartK c) i := by
  simp only [sgn, sg, chartK_eq]
  by_cases h : inK c i = true <;> simp [h, four_eq]

theorem sEnt_lt (c s i j : ℕ) : sEnt c s i j < 5 := by
  unfold sEnt sd; split_ifs <;> omega

theorem rowDig_lt (c s i q : ℕ) : rowDig c s i q < 5 := by
  unfold rowDig; split_ifs <;> first | exact sEnt_lt _ _ _ _ | norm_num

theorem row_lt (c s i : ℕ) : row c s i < 15625 := enc6_lt _ fun q _ => rowDig_lt c s i q

theorem dig_row (c s i q : ℕ) (hq : q < 6) : dig (row c s i) q = rowDig c s i q :=
  dig_enc6 _ (fun q _ => rowDig_lt c s i q) q hq

theorem posB_ne_posB'_nat (c i j : ℕ) (hi : i < 3) (hj : j < 3) : LagrCheck.posB c i ≠ LagrCheck.posB' c j := by
  unfold LagrCheck.posB LagrCheck.posB'
  by_cases hij : i = j
  · subst hij; split_ifs <;> omega
  · split_ifs <;> omega

theorem posB_inj_nat (c i j : ℕ) (hi : i < 3) (hj : j < 3) (h : LagrCheck.posB c i = LagrCheck.posB c j) : i = j := by
  unfold LagrCheck.posB at h; split_ifs at h <;> omega

theorem posB'_inj_nat (c i j : ℕ) (hi : i < 3) (hj : j < 3) (h : LagrCheck.posB' c i = LagrCheck.posB' c j) : i = j := by
  unfold LagrCheck.posB' at h; split_ifs at h <;> omega

theorem rowDig_posB (c s : ℕ) (i j : Fin 3) : rowDig c s i (LagrCheck.posB c j) = if i = j then 1 else 0 := by
  unfold rowDig
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right fun h => hij (Fin.ext (posB_inj_nat c _ _ i.2 j.2 h.symm)),
      ite_eq_right (posB_ne_posB'_nat c j 0 j.2 (by norm_num)), ite_eq_right (posB_ne_posB'_nat c j 1 j.2 (by norm_num)),
      ite_eq_right (posB_ne_posB'_nat c j 2 j.2 (by norm_num)), ite_eq_right hij]

theorem rowDig_posB' (c s : ℕ) (i j : Fin 3) : rowDig c s i (LagrCheck.posB' c j) = sEnt c s i j := by
  unfold rowDig
  rw [ite_eq_right fun h => posB_ne_posB'_nat c i j i.2 j.2 h.symm]
  fin_cases j
  · simp
  · rw [ite_eq_right fun h => absurd (posB'_inj_nat c 1 0 (by norm_num) (by norm_num) h) (by norm_num)]; simp
  · rw [ite_eq_right fun h => absurd (posB'_inj_nat c 2 0 (by norm_num) (by norm_num) h) (by norm_num),
      ite_eq_right fun h => absurd (posB'_inj_nat c 2 1 (by norm_num) (by norm_num) h) (by norm_num)]; simp

/-- The code of `S` from the rows (`S₀₀, S₁₁, S₂₂, S₀₁, S₀₂, S₁₂`). -/
def sOf (K : Fin 3 → Bool) (r : Fin 3 → V) : ℕ :=
  (r 0 (LagrChart.posB' K 0)).val * 3125 + (r 1 (LagrChart.posB' K 1)).val * 625 +
    (r 2 (LagrChart.posB' K 2)).val * 125 + (r 0 (LagrChart.posB' K 1)).val * 25 +
    (r 0 (LagrChart.posB' K 2)).val * 5 + (r 1 (LagrChart.posB' K 2)).val

theorem sOf_lt (K : Fin 3 → Bool) (r : Fin 3 → V) : sOf K r < 15625 := by
  have := fun i q => ZMod.val_lt (r i q)
  have h0 := this 0 (LagrChart.posB' K 0); have h1 := this 1 (LagrChart.posB' K 1)
  have h2 := this 2 (LagrChart.posB' K 2); have h3 := this 0 (LagrChart.posB' K 1)
  have h4 := this 0 (LagrChart.posB' K 2); have h5 := this 1 (LagrChart.posB' K 2)
  unfold sOf; omega

theorem sEnt_sOf (c : ℕ) (r : Fin 3 → V)
    (hsym : ∀ i j, r j (LagrChart.posB' (chartK c) i) = sg (chartK c) i * sg (chartK c) j * r i (LagrChart.posB' (chartK c) j))
    (i j : Fin 3) : (sEnt c (sOf (chartK c) r) i j : F) = r i (LagrChart.posB' (chartK c) j) := by
  have := fun i q => ZMod.val_lt (r i q)
  set K := chartK c
  have h0 := this 0 (LagrChart.posB' K 0); have h1 := this 1 (LagrChart.posB' K 1)
  have h2 := this 2 (LagrChart.posB' K 2); have h3 := this 0 (LagrChart.posB' K 1)
  have h4 := this 0 (LagrChart.posB' K 2); have h5 := this 1 (LagrChart.posB' K 2)
  have d0 : sd (sOf K r) 0 = (r 0 (LagrChart.posB' K 0)).val := by simp only [sd, sOf]; norm_num; omega
  have d1 : sd (sOf K r) 1 = (r 1 (LagrChart.posB' K 1)).val := by simp only [sd, sOf]; norm_num; omega
  have d2 : sd (sOf K r) 2 = (r 2 (LagrChart.posB' K 2)).val := by simp only [sd, sOf]; norm_num; omega
  have d3 : sd (sOf K r) 3 = (r 0 (LagrChart.posB' K 1)).val := by simp only [sd, sOf]; norm_num; omega
  have d4 : sd (sOf K r) 4 = (r 0 (LagrChart.posB' K 2)).val := by simp only [sd, sOf]; norm_num; omega
  have d5 : sd (sOf K r) 5 = (r 1 (LagrChart.posB' K 2)).val := by simp only [sd, sOf]; norm_num; omega
  have s0 : (sgn c 0 : F) = sg K 0 := sgn_cast c 0
  have s1 : (sgn c 1 : F) = sg K 1 := sgn_cast c 1
  have s2 : (sgn c 2 : F) = sg K 2 := sgn_cast c 2
  fin_cases i <;> fin_cases j <;> simp [sEnt, offd, d0, d1, d2, d3, d4, d5, ZMod.natCast_mod, s0, s1, s2]
  · rw [hsym 0 1]; ring
  · rw [hsym 0 2]; ring
  · rw [hsym 1 2]; ring

/-! ### Soundness -/

theorem chart_cover : ∀ (K : Fin 3 → Bool) (q : Fin 6), ∃ j, q = LagrChart.posB K j ∨ q = LagrChart.posB' K j := by
  decide

theorem dec_row (c : ℕ) (r : Fin 3 → V)
    (hr : ∀ i j, r i (LagrChart.posB (chartK c) j) = if i = j then 1 else 0)
    (hsym : ∀ i j, r j (LagrChart.posB' (chartK c) i) =
      sg (chartK c) i * sg (chartK c) j * r i (LagrChart.posB' (chartK c) j))
    (i : Fin 3) : dec (row c (sOf (chartK c) r) i) = r i := by
  funext q
  obtain ⟨j, rfl | rfl⟩ := chart_cover (chartK c) q
  · have h6 := (LagrChart.posB (chartK c) j).2
    rw [posB_val] at h6
    simp only [dec]
    rw [posB_val, dig_row _ _ _ _ h6, rowDig_posB, hr]
    split_ifs <;> simp
  · have h6 := (LagrChart.posB' (chartK c) j).2
    rw [posB'_val] at h6
    simp only [dec]
    rw [posB'_val, dig_row _ _ _ _ h6, rowDig_posB', sEnt_sOf c r hsym]

/-- **The kernel check is sound**: every Lagrangian `W` is moved by some word `J`-orthogonal to the rows of a
representative. -/
theorem lagr_sound (tab mat : ℕ → ℕ) (rep : ℕ → ℕ × ℕ × ℕ)
    (hT : ∀ k c, c < 15625 → app (tab k) c = vmC c (mat k))
    (hM : ∀ idx < 125000, Moved tab rep idx)
    (W : Submodule F V) (hiso : Isotropic W) (hmax : CoIsotropic W) :
    ∃ w : ℕ, ∀ x ∈ W, J (x ᵥ* wordMat mat 16 (w / 32)) (dec (rep (w % 32)).1) = 0 ∧
      J (x ᵥ* wordMat mat 16 (w / 32)) (dec (rep (w % 32)).2.1) = 0 ∧
      J (x ᵥ* wordMat mat 16 (w / 32)) (dec (rep (w % 32)).2.2) = 0 := by
  obtain ⟨c, hc8, r, hrW, hr, hsp, hdet⟩ := first_chart W hiso hmax
  have hsym := graph_symm (chartK c) r hr fun i j => hiso _ (hrW i) _ (hrW j)
  have hs := sOf_lt (chartK c) r
  have hrow := dec_row c r hr hsym
  set s := sOf (chartK c) r with hs_def
  have hic : (15625 * c + s) / 15625 = c := by omega
  have his : (15625 * c + s) % 15625 = s := by omega
  have hro : ∀ i, rowsOf (15625 * c + s) i = row c s i := fun i => by simp only [rowsOf, hic, his]
  have hE : earlier (row c s 0) (row c s 1) (row c s 2) c = false := by
    apply earlier_false
    intro c' hc'
    apply transv_false
    have hm : (Matrix.of fun i j : Fin 3 =>
        (dig (pick (row c s 0) (row c s 1) (row c s 2) i) (LagrCheck.posB c' j) : F)) =
        Matrix.of fun i j => r i (LagrChart.posB (chartK c') j) := by
      ext i j
      simp only [Matrix.of_apply]
      have hp : pick (row c s 0) (row c s 1) (row c s 2) i = row c s i := by fin_cases i <;> rfl
      rw [hp, ← posB_val, ← hrow i]
      rfl
    rw [hm]; exact hdet c' hc'
  obtain ⟨w, h0, h1, h2⟩ := hM (15625 * c + s) (by omega) (by rw [hro, hro, hro, hic]; exact hE)
  rw [hro] at h0 h1 h2
  have key : ∀ i : Fin 3, J (r i ᵥ* wordMat mat 16 (w / 32)) (dec (rep (w % 32)).1) = 0 ∧
      J (r i ᵥ* wordMat mat 16 (w / 32)) (dec (rep (w % 32)).2.1) = 0 ∧
      J (r i ᵥ* wordMat mat 16 (w / 32)) (dec (rep (w % 32)).2.2) = 0 := by
    intro i
    have hi : inRep (applyW tab 16 (w / 32) (row c s i)) (rep (w % 32)) = true := by
      fin_cases i
      exacts [h0, h1, h2]
    have := inRep_sem _ _ hi
    rwa [(applyW_sem tab mat hT 16 (w / 32) (row c s i) (row_lt _ _ _)).2, hrow] at this
  refine ⟨w, fun x hx => ?_⟩
  rw [hsp x hx, Matrix.sum_vecMul]
  simp only [Matrix.smul_vecMul, map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, (key _).1, (key _).2.1, (key _).2.2, smul_zero, sum_const_zero, and_self]

end SRG88O5O11.LagrSem
