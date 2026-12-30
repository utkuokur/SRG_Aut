import KovalSRG69.Catalogue.EnumDefs
import Mathlib.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# The scans of the enumeration

`scanDown` and `scanUp` visit the values of one coordinate from the centre outwards and stop at the first value which
is not admissible.  Two facts about them:

* (`scanDown_inv`, `scanUp_inv`) every record they produce comes from `acc`, is `bad`, or comes from `f v uu` for an
  admissible value `0 < v < TOP` with `uu = u²` (stated for an arbitrary invariant of records);
* (`scanDown_good`, `scanUp_good`) if all values between the start and a target `t` are admissible, the output is
  as good as the output of `f t` (for a property `Good` which holds when `bad` is present and passes to supersets):
  either the scan reaches `t`, or it meets an admissible value outside `(0, TOP)` first and records `bad`.
-/

namespace KovalSRG69.Catalogue

variable (D P B R lo TOP : ℕ) (f : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ))

/-- The square `u²` for the value `v`. -/
def uSq (v : ℕ) : ℕ := absU D P B v * absU D P B v

theorem absU_eq (v : ℕ) : absU D P B v = D * v + P - B + (B - (D * v + P)) := by
  unfold absU; simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; omega

theorem ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem kind_eq (v uu : ℕ) :
    kind TOP R v uu = if uu ≤ R then (if TOP ≤ v ∨ v = 0 then 1 else 2) else 0 := by
  unfold kind
  by_cases h1 : uu ≤ R <;> by_cases h2 : TOP ≤ v <;> by_cases h3 : v = 0 <;> simp [h1, h2, h3]

theorem scanDown_zero (v : ℕ) (acc : List (ℕ × ℕ)) : scanDown D P B R lo TOP f 0 v acc = bad :: acc := rfl

theorem scanDown_succ (m v : ℕ) (acc : List (ℕ × ℕ)) :
    scanDown D P B R lo TOP f (m + 1) v acc =
      if uSq D P B v ≤ R then
        (if TOP ≤ v ∨ v = 0 then bad :: acc
         else if v ≤ lo then f v (uSq D P B v) acc
         else scanDown D P B R lo TOP f m (v - 1) (f v (uSq D P B v) acc))
      else acc := by
  show downStep lo f (scanDown D P B R lo TOP f m) v (uSq D P B v) (kind TOP R v (uSq D P B v)) acc = _
  rw [kind_eq]
  by_cases h1 : uSq D P B v ≤ R
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : TOP ≤ v ∨ v = 0
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      show cond (Nat.ble v lo) _ _ = _
      by_cases h3 : v ≤ lo
      · rw [ble_true h3, ite_eq_left h3]; rfl
      · rw [ble_false h3, ite_eq_right h3]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]; rfl

theorem scanUp_zero (v : ℕ) (acc : List (ℕ × ℕ)) : scanUp D P B R TOP f 0 v acc = bad :: acc := rfl

theorem scanUp_succ (m v : ℕ) (acc : List (ℕ × ℕ)) :
    scanUp D P B R TOP f (m + 1) v acc =
      if uSq D P B v ≤ R then
        (if TOP ≤ v ∨ v = 0 then bad :: acc else f v (uSq D P B v) (scanUp D P B R TOP f m (v + 1) acc))
      else acc := by
  show upStep f (scanUp D P B R TOP f m) v (uSq D P B v) (kind TOP R v (uSq D P B v)) acc = _
  rw [kind_eq]
  by_cases h1 : uSq D P B v ≤ R
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : TOP ≤ v ∨ v = 0
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    · rw [ite_eq_right h2, ite_eq_right h2]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]; rfl

/-! ### Records kept from the accumulator -/

theorem scanDown_keeps (hf : ∀ v uu acc, ∀ r ∈ acc, r ∈ f v uu acc) (fuel v : ℕ) (acc : List (ℕ × ℕ)) :
    ∀ r ∈ acc, r ∈ scanDown D P B R lo TOP f fuel v acc := by
  induction fuel generalizing v acc with
  | zero => intro r hr; rw [scanDown_zero]; exact List.mem_cons_of_mem _ hr
  | succ m ih =>
    intro r hr
    rw [scanDown_succ]
    split_ifs
    · exact List.mem_cons_of_mem _ hr
    · exact hf _ _ _ r hr
    · exact ih _ _ r (hf _ _ _ r hr)
    · exact hr

theorem scanUp_keeps (hf : ∀ v uu acc, ∀ r ∈ acc, r ∈ f v uu acc) (fuel v : ℕ) (acc : List (ℕ × ℕ)) :
    ∀ r ∈ acc, r ∈ scanUp D P B R TOP f fuel v acc := by
  induction fuel generalizing v acc with
  | zero => intro r hr; rw [scanUp_zero]; exact List.mem_cons_of_mem _ hr
  | succ m ih =>
    intro r hr
    rw [scanUp_succ]
    split_ifs
    · exact List.mem_cons_of_mem _ hr
    · exact hf _ _ _ r (ih _ _ r hr)
    · exact hr

/-! ### Invariants of the records -/

/-- Every record of a downward scan is `bad`, from `acc`, or from `f v (u²)` with `v` admissible, `lo ≤ v` and
`0 < v < TOP`. -/
theorem scanDown_inv (Inv : ℕ × ℕ → Prop) (hbad : Inv bad)
    (hf : ∀ v acc, uSq D P B v ≤ R → 0 < v → v < TOP → lo ≤ v → (∀ r ∈ acc, Inv r) →
      ∀ r ∈ f v (uSq D P B v) acc, Inv r)
    (fuel v : ℕ) (hv : lo ≤ v) (acc : List (ℕ × ℕ)) (hacc : ∀ r ∈ acc, Inv r) :
    ∀ r ∈ scanDown D P B R lo TOP f fuel v acc, Inv r := by
  induction fuel generalizing v acc with
  | zero =>
    intro r hr; rw [scanDown_zero] at hr
    rcases List.mem_cons.1 hr with h | h
    · exact h ▸ hbad
    · exact hacc r h
  | succ m ih =>
    intro r hr
    rw [scanDown_succ] at hr
    split_ifs at hr with h1 h2 h3
    · rcases List.mem_cons.1 hr with h | h
      · exact h ▸ hbad
      · exact hacc r h
    · push Not at h2; exact hf v acc h1 (by omega) h2.1 hv hacc r hr
    · push Not at h2
      exact ih (v - 1) (by omega) _ (hf v acc h1 (by omega) h2.1 hv hacc) r hr
    · exact hacc r hr

/-- Every record of an upward scan is `bad`, from `acc`, or from `f v (u²)` with `v` admissible, `start ≤ v` and
`0 < v < TOP`. -/
theorem scanUp_inv (Inv : ℕ × ℕ → Prop) (hbad : Inv bad) (start : ℕ)
    (hf : ∀ v acc, uSq D P B v ≤ R → 0 < v → v < TOP → start ≤ v → (∀ r ∈ acc, Inv r) →
      ∀ r ∈ f v (uSq D P B v) acc, Inv r)
    (fuel v : ℕ) (hv : start ≤ v) (acc : List (ℕ × ℕ)) (hacc : ∀ r ∈ acc, Inv r) :
    ∀ r ∈ scanUp D P B R TOP f fuel v acc, Inv r := by
  induction fuel generalizing v acc with
  | zero =>
    intro r hr; rw [scanUp_zero] at hr
    rcases List.mem_cons.1 hr with h | h
    · exact h ▸ hbad
    · exact hacc r h
  | succ m ih =>
    intro r hr
    rw [scanUp_succ] at hr
    split_ifs at hr with h1 h2
    · rcases List.mem_cons.1 hr with h | h
      · exact h ▸ hbad
      · exact hacc r h
    · push Not at h2
      exact hf v _ h1 (by omega) h2.1 hv (ih (v + 1) (by omega) acc hacc) r hr
    · exact hacc r hr

/-! ### Reaching a target -/

/-- A property of outputs which holds when `bad` is present and passes to supersets. -/
def GoodClosed (Good : List (ℕ × ℕ) → Prop) : Prop :=
  (∀ L, bad ∈ L → Good L) ∧ ∀ L L', Good L → (∀ r ∈ L, r ∈ L') → Good L'

/-- A downward scan from `s` reaches the target `t` (all values in `[t, s]` admissible, `lo ≤ t`), unless it records
`bad`. -/
theorem scanDown_good (Good : List (ℕ × ℕ) → Prop) (hG : GoodClosed Good)
    (hf : ∀ v uu acc, ∀ r ∈ acc, r ∈ f v uu acc) (t : ℕ) (hlo : lo ≤ t)
    (ht : 0 < t → t < TOP → ∀ acc, Good (f t (uSq D P B t) acc)) :
    ∀ fuel s acc, t ≤ s → (∀ v, t ≤ v → v ≤ s → uSq D P B v ≤ R) → (s < TOP → s - t < fuel) → 0 < fuel →
      Good (scanDown D P B R lo TOP f fuel s acc) := by
  intro fuel
  induction fuel with
  | zero => intro s acc _ _ _ h0; omega
  | succ m ih =>
    intro s acc hts hadm hfuel _
    rw [scanDown_succ, ite_eq_left (hadm s hts le_rfl)]
    by_cases h2 : TOP ≤ s ∨ s = 0
    · rw [ite_eq_left h2]; exact hG.1 _ (List.mem_cons_self ..)
    · rw [ite_eq_right h2]
      push Not at h2
      by_cases h3 : s ≤ lo
      · rw [ite_eq_left h3]
        have : s = t := by omega
        subst this
        exact ht (by omega) h2.1 acc
      · rw [ite_eq_right h3]
        by_cases hst : s = t
        · subst hst
          exact hG.2 _ _ (ht (by omega) h2.1 acc)
            (scanDown_keeps D P B R lo TOP f hf m (s - 1) _)
        · exact ih (s - 1) _ (by omega) (fun v h1 h2 => hadm v h1 (by omega)) (fun _ => by omega) (by omega)

/-- An upward scan from `s` reaches the target `t` (all values in `[s, t]` admissible), unless it records `bad`. -/
theorem scanUp_good (Good : List (ℕ × ℕ) → Prop) (hG : GoodClosed Good)
    (hf : ∀ v uu acc, ∀ r ∈ acc, r ∈ f v uu acc) (t : ℕ)
    (ht : 0 < t → t < TOP → ∀ acc, Good (f t (uSq D P B t) acc)) :
    ∀ fuel s acc, s ≤ t → (∀ v, s ≤ v → v ≤ t → uSq D P B v ≤ R) → TOP < fuel + s →
      Good (scanUp D P B R TOP f fuel s acc) := by
  intro fuel
  induction fuel with
  | zero => intro s acc hst hadm hfuel
            -- `s > TOP`, so `t > TOP` and the first step would record `bad`; but there is no step: fuel is `0`.
            rw [scanUp_zero]; exact hG.1 _ (List.mem_cons_self ..)
  | succ m ih =>
    intro s acc hst hadm hfuel
    rw [scanUp_succ, ite_eq_left (hadm s le_rfl hst)]
    by_cases h2 : TOP ≤ s ∨ s = 0
    · rw [ite_eq_left h2]; exact hG.1 _ (List.mem_cons_self ..)
    · rw [ite_eq_right h2]
      push Not at h2
      by_cases hst' : s = t
      · subst hst'
        exact ht (by omega) h2.1 _
      · exact hG.2 _ _ (ih (s + 1) acc (by omega) (fun v h1 h2 => hadm v (by omega) h2) (by omega))
          (hf s _ _)

end KovalSRG69.Catalogue
