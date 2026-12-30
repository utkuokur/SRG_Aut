import SRG88O5O11.ConfSearchCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Fin

/-!
# Completeness of the integer Fincke–Pohst enumeration (`FPI.enum` of `ConfSearchCore`)

`tailS L as cols cs ys` is `Σ_k a_k (L y_k + c_k)²` along the recursion of `enumAux` (the centres
`c` updated by the columns `cols`).  `mem_enumAux`: every `ys` with `tailS ≤ R` is listed.
-/

namespace SRG88O5O11.FPI

theorem newton_step (n x : ℕ) (hx : 0 < x) : n < ((x + n / x) / 2 + 1) * ((x + n / x) / 2 + 1) := by
  set q := n / x with hq
  set y := (x + q) / 2 with hy
  have h1 : n < x * (q + 1) := by
    have := Nat.lt_div_mul_add (a := n) hx
    rw [← hq] at this; nlinarith
  have h2 : x + q + 1 ≤ 2 * (y + 1) := by omega
  have h3 : 4 * (x * (q + 1)) ≤ (x + q + 1) * (x + q + 1) := by
    nlinarith [sq_nonneg ((x : ℤ) - q - 1)]
  nlinarith

theorem isqrtN_spec (n : ℕ) : ∀ x, n < (x + 1) * (x + 1) → n < (isqrtN n x + 1) * (isqrtN n x + 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rw [isqrtN]
    split_ifs with h
    · exact ih _ h.2 (newton_step n x h.1)
    · exact hx

theorem isqrt_spec (n : ℕ) : n < (isqrt n + 1) * (isqrt n + 1) := by
  apply isqrtN_spec
  have h1 := @Nat.lt_log2_self n
  have h2 : 2 ^ (n.log2 + 1) ≤ 2 ^ (n.log2 / 2 + 1) * 2 ^ (n.log2 / 2 + 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (n.log2 / 2 + 1) = X at h2 ⊢
  generalize 2 ^ (n.log2 + 1) = Y at h1 h2
  nlinarith

theorem natAbs_le_isqrt (u : ℤ) (n : ℕ) (h : u.natAbs * u.natAbs ≤ n) : u.natAbs ≤ isqrt n := by
  by_contra hc
  push Not at hc
  have h1 := isqrt_spec n
  have h2 : (isqrt n + 1) * (isqrt n + 1) ≤ u.natAbs * u.natAbs := Nat.mul_le_mul hc hc
  omega

theorem mem_window (c : ℤ) (L s : ℕ) (hL : 0 < L) (t : ℤ) (h : |(L : ℤ) * t + c| ≤ s) :
    t ∈ window c L s := by
  rw [abs_le] at h
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hlo : (-(s : ℤ) - c) / L ≤ t := by
    have h1 := Int.ediv_mul_le (-(s : ℤ) - c) (ne_of_gt hL')
    have h2 : (-(s : ℤ) - c) / L * L ≤ t * L := by nlinarith
    exact le_of_mul_le_mul_right h2 hL'
  have hhi : t ≤ ((s : ℤ) - c) / L := Int.le_ediv_of_mul_le hL' (by nlinarith)
  unfold window
  rw [List.mem_map]
  refine ⟨(t - (-(s : ℤ) - c) / L).toNat, ?_, ?_⟩
  · rw [List.mem_range]
    omega
  · omega

/-- The tail sum along the recursion. -/
def tailS (L : ℕ) : List ℕ → List (List ℤ) → List ℤ → List ℤ → ℤ
  | a :: as, col :: cols, c :: cs, y :: ys =>
      (a : ℤ) * ((L : ℤ) * y + c) * ((L : ℤ) * y + c) +
        tailS L as cols (List.zipWith (fun c' k => c' + k * y) cs col) ys
  | _, _, _, _ => 0

theorem tailS_nonneg (L : ℕ) : ∀ (as : List ℕ) (cols : List (List ℤ)) (cs ys : List ℤ),
    0 ≤ tailS L as cols cs ys
  | a :: as, col :: cols, c :: cs, y :: ys => by
    rw [tailS]
    have := tailS_nonneg L as cols (List.zipWith (fun c' k => c' + k * y) cs col) ys
    have h0 : (0 : ℤ) ≤ (a : ℤ) * (((L : ℤ) * y + c) * ((L : ℤ) * y + c)) :=
      mul_nonneg (by positivity) (mul_self_nonneg _)
    nlinarith
  | [], _, _, _ => by simp [tailS]
  | _ :: _, [], _, _ => by simp [tailS]
  | _ :: _, _ :: _, [], _ => by simp [tailS]
  | _ :: _, _ :: _, _ :: _, [] => by simp [tailS]

/-- The columns have the lengths of the later levels. -/
def WFC : List ℕ → List (List ℤ) → Prop
  | [], _ => True
  | _ :: as, col :: cols => col.length = as.length ∧ WFC as cols
  | _ :: _, [] => False

/-- **Completeness of the recursion.** -/
theorem mem_enumAux (L : ℕ) (hL : 0 < L) : ∀ (ys : List ℤ) (as : List ℕ) (cols : List (List ℤ))
    (cs : List ℤ) (R : ℤ) (pre : List ℤ), ys.length = as.length → cs.length = as.length →
    WFC as cols → (∀ a ∈ as, 0 < a) → tailS L as cols cs ys ≤ R →
    pre.reverse ++ ys ∈ enumAux L as cols cs R pre := by
  intro ys
  induction ys with
  | nil =>
    intro as cols cs R pre hy _ _ _ _
    have : as = [] := List.eq_nil_of_length_eq_zero (by simpa using hy.symm)
    subst this
    simp [enumAux]
  | cons y ys ih =>
    intro as cols cs R pre hy hc hw ha hR
    obtain ⟨a, as, rfl⟩ : ∃ a as', as = a :: as' := by
      cases as with
      | nil => simp at hy
      | cons a as' => exact ⟨a, as', rfl⟩
    obtain ⟨col, cols, rfl⟩ : ∃ col cols', cols = col :: cols' := by
      cases cols with
      | nil => simp [WFC] at hw
      | cons col cols' => exact ⟨col, cols', rfl⟩
    obtain ⟨c, cs, rfl⟩ : ∃ c cs', cs = c :: cs' := by
      cases cs with
      | nil => simp at hc
      | cons c cs' => exact ⟨c, cs', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hy hc
    obtain ⟨hcol, hw'⟩ := hw
    have ha0 : 0 < a := ha a (by simp)
    rw [tailS] at hR
    set u := (L : ℤ) * y + c with hu
    set cs' := List.zipWith (fun c' k => c' + k * y) cs col with hcs'
    have hT := tailS_nonneg L as cols cs' ys
    have hau : (a : ℤ) * u * u ≤ R := by linarith
    have hR0 : 0 ≤ R := by
      have h1 := mul_self_nonneg u
      have h2 : (0 : ℤ) ≤ a := by positivity
      nlinarith
    rw [enumAux, List.mem_flatMap]
    refine ⟨y, ?_, ?_⟩
    · apply mem_window c L _ hL y
      have h1 : u.natAbs * u.natAbs ≤ R.toNat / a := by
        rw [Nat.le_div_iff_mul_le ha0]
        have : ((u.natAbs * u.natAbs * a : ℕ) : ℤ) ≤ (R.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hR0]
          push_cast
          rw [abs_mul_abs_self]
          linarith [hau, show (a : ℤ) * u * u = u * u * a by ring]
        exact_mod_cast this
      have h2 := natAbs_le_isqrt u _ h1
      rw [← hu, abs_le]
      have h3 : (u.natAbs : ℤ) ≤ (isqrt (R.toNat / a) : ℤ) := by exact_mod_cast h2
      constructor <;> cases Int.natAbs_eq u <;> omega
    · rw [ite_eq_left hau]
      have h := ih as cols cs' (R - (a : ℤ) * u * u) (y :: pre) hy
        (by rw [hcs', List.length_zipWith, hc, hcol, min_self]) hw'
        (fun a' h' => ha a' (by simp [h'])) (by linarith)
      simpa using h

/-- **Completeness**: every `ys` of the right length with `tailS ≤ R` is listed. -/
theorem mem_enum (L : ℕ) (hL : 0 < L) (as : List ℕ) (cols : List (List ℤ)) (hw : WFC as cols)
    (ha : ∀ a ∈ as, 0 < a) (R : ℤ) (ys : List ℤ) (hy : ys.length = as.length)
    (h : tailS L as cols (as.map fun _ => 0) ys ≤ R) : ys ∈ enum L as cols R := by
  have := mem_enumAux L hL ys as cols (as.map fun _ => 0) R [] hy (by simp) hw ha h
  simpa [enum] using this

/-- The entry `K_kj` (`j < k`) of the triangular matrix with the columns `cols`. -/
def Kent (cols : List (List ℤ)) (k j : ℕ) : ℤ := (cols.getD j []).getD (k - j - 1) 0

/-- The closed form of the tail sum: `Σ_k a_k (L y_k + c_k + Σ_{j<k} K_kj y_j)²`. -/
def closedS (L : ℕ) (as : List ℕ) (cols : List (List ℤ)) (cs ys : List ℤ) (m : ℕ) : ℤ :=
  ∑ k : Fin m, (as.getD k 0 : ℤ) * ((L : ℤ) * ys.getD k 0 + cs.getD k 0 +
    ∑ j : Fin m, if (j : ℕ) < k then Kent cols k j * ys.getD j 0 else 0) *
    ((L : ℤ) * ys.getD k 0 + cs.getD k 0 +
    ∑ j : Fin m, if (j : ℕ) < k then Kent cols k j * ys.getD j 0 else 0)

theorem getD_zipWith_upd (cs col : List ℤ) (y : ℤ) (k : ℕ) (hk : k < cs.length)
    (hk' : k < col.length) :
    (List.zipWith (fun c' k => c' + k * y) cs col).getD k 0 = cs.getD k 0 + col.getD k 0 * y := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk']
  rfl

/-- **The tail sum in closed form.** -/
theorem tailS_closed (L : ℕ) : ∀ (ys : List ℤ) (as : List ℕ) (cols : List (List ℤ)) (cs : List ℤ),
    ys.length = as.length → cs.length = as.length → WFC as cols →
    tailS L as cols cs ys = closedS L as cols cs ys ys.length := by
  intro ys
  induction ys with
  | nil => intro as cols cs _ _ _; simp [tailS, closedS]
  | cons y ys ih =>
    intro as cols cs hy hc hw
    obtain ⟨a, as, rfl⟩ : ∃ a as', as = a :: as' := by
      cases as with
      | nil => simp at hy
      | cons a as' => exact ⟨a, as', rfl⟩
    obtain ⟨col, cols, rfl⟩ : ∃ col cols', cols = col :: cols' := by
      cases cols with
      | nil => simp [WFC] at hw
      | cons col cols' => exact ⟨col, cols', rfl⟩
    obtain ⟨c, cs, rfl⟩ : ∃ c cs', cs = c :: cs' := by
      cases cs with
      | nil => simp at hc
      | cons c cs' => exact ⟨c, cs', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hy hc
    obtain ⟨hcol, hw'⟩ := hw
    rw [tailS, ih as cols _ hy (by rw [List.length_zipWith, hc, hcol, min_self]) hw']
    unfold closedS
    rw [List.length_cons, Fin.sum_univ_succ]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk1 : (k : ℕ) < cs.length := by rw [hc, ← hy]; exact k.2
      have hk2 : (k : ℕ) < col.length := by rw [hcol, ← hy]; exact k.2
      rw [getD_zipWith_upd cs col y k hk1 hk2]
      simp only [Fin.val_succ, List.getD_cons_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ite_true, Nat.succ_lt_succ_iff,
        List.getD_cons_succ, List.getD_cons_zero]
      have hK0 : Kent (col :: cols) (k + 1) 0 = col.getD k 0 := by simp [Kent]
      have hKs : ∀ j : Fin ys.length, Kent (col :: cols) (k + 1) (j + 1) = Kent cols k j := by
        intro j; simp [Kent, Nat.add_sub_add_right]
      simp only [hK0, hKs]
      ring

/-- The unitriangular-scaled matrix `Ũ`: `L` on the diagonal, `K_kj` below. -/
def Ut (L : ℕ) (cols : List (List ℤ)) (k j : ℕ) : ℤ :=
  if j = k then (L : ℤ) else if j < k then Kent cols k j else 0

theorem closedS_zero (L : ℕ) (as : List ℕ) (cols : List (List ℤ)) (m : ℕ) (ys : List ℤ) :
    closedS L as cols (as.map fun _ => 0) ys m =
      ∑ k : Fin m, (as.getD k 0 : ℤ) * (∑ j : Fin m, Ut L cols k j * ys.getD j 0) *
        (∑ j : Fin m, Ut L cols k j * ys.getD j 0) := by
  unfold closedS
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcs : (as.map fun _ => (0 : ℤ)).getD k 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases as[(k : ℕ)]? <;> rfl
  have hsum : (L : ℤ) * ys.getD k 0 + ∑ j : Fin m, (if (j : ℕ) < k then Kent cols k j * ys.getD j 0 else 0) =
      ∑ j : Fin m, Ut L cols k j * ys.getD j 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [Ut, lt_irrefl, ite_false, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : (j : ℕ) ≠ k := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
    rw [ite_eq_right hjk]
    split_ifs <;> ring
  rw [hcs, add_zero, hsum]

/-- **The Gram link**: if `Ũᵀ diag(a) Ũ = S G`, the tail sum is `S` times the form. -/
theorem tailS_gram (L : ℕ) (as : List ℕ) (cols : List (List ℤ)) (m : ℕ) (hm : as.length = m)
    (hw : WFC as cols) (S : ℤ) (G : Fin m → Fin m → ℤ)
    (hU : ∀ j l : Fin m, ∑ k : Fin m, (as.getD k 0 : ℤ) * Ut L cols k j * Ut L cols k l = S * G j l)
    (ys : List ℤ) (hy : ys.length = m) :
    tailS L as cols (as.map fun _ => 0) ys = S * ∑ j : Fin m, ∑ l : Fin m, G j l * ys.getD j 0 * ys.getD l 0 := by
  rw [tailS_closed L ys as cols _ (by rw [hy, hm]) (by simp) hw, hy, closedS_zero]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc _ = (∑ k : Fin m, (as.getD k 0 : ℤ) * Ut L cols k j * Ut L cols k l) * ys.getD j 0 *
        ys.getD l 0 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = _ := by rw [hU j l]; ring

end SRG88O5O11.FPI
