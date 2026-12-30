import KovalSRG69.Det8.PoolCNF
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# The solver stage: soundness of the formula of a pool

`Spec.Holds S X`: the set `X` of pool vectors has the properties of a configuration which the formula `S.cnf`
(`PoolCNF.lean`) encodes: `|X| = N`, inner products in `X` in `{1, 2}`, degree `K`, the moment sums of the test
vectors, the excluded vectors outside `X`, the pinned vector inside with `λ`, `μ` around it.

**`Spec.not_holds_of_unsat`**: if the formula is unsatisfiable, no such `X` exists.  The proof assigns every
variable its meaning: the pool variables by `X`, the registers of a counter by "at least `j + 1` of the first
`i + 1` inputs", the selector of a profile by "the counts of `X` are this profile"; the actual counts of `X` are one
of the enumerated profiles (`mem_enumProfiles`: the enumeration is complete).
-/

namespace KovalSRG69.Det8.PoolCNF

open GraphCert GraphCert.Sat

/-! ### Clauses as DIMACS literals -/

/-- The value of a DIMACS literal: `v > 0` is the variable `v`, `-v` its negation. -/
def litSat (a : ℕ → Bool) (l : ℤ) : Bool := if l < 0 then !a l.natAbs else a l.natAbs

/-- The value of a clause: some literal is true. -/
def clauseSat (a : ℕ → Bool) (c : List ℤ) : Bool := c.any (litSat a)

theorem litSat_natCast (a : ℕ → Bool) (v : ℕ) : litSat a (v : ℤ) = a v := by
  simp [litSat]

theorem litSat_neg_natCast (a : ℕ → Bool) {v : ℕ} (hv : 0 < v) : litSat a (-(v : ℤ)) = !a v := by
  simp [litSat]
  omega

theorem litSat_poolLit (a : ℕ → Bool) (k : ℕ) : litSat a (poolLit k) = a (k + 1) := by
  rw [poolLit, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, litSat_natCast]

theorem litSat_neg_poolLit (a : ℕ → Bool) (k : ℕ) : litSat a (-poolLit k) = !a (k + 1) := by
  rw [poolLit, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, litSat_neg_natCast a (by omega)]

theorem litSat_reg (a : ℕ → Bool) (t B i j : ℕ) : litSat a (reg t B i j) = a (t + 1 + i * B + j) :=
  litSat_natCast a _

theorem litSat_neg_reg (a : ℕ → Bool) (t B i j : ℕ) : litSat a (-reg t B i j) = !a (t + 1 + i * B + j) :=
  litSat_neg_natCast a (by omega)

theorem litSat_neg (a : ℕ → Bool) {l : ℤ} (hl : l ≠ 0) : litSat a (-l) = !litSat a l := by
  unfold litSat
  rcases lt_trichotomy l 0 with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_left h, Int.natAbs_neg, Bool.not_not]
  · exact absurd h hl
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), Int.natAbs_neg]

theorem clauseSat_iff {a : ℕ → Bool} {c : List ℤ} : clauseSat a c = true ↔ ∃ l ∈ c, litSat a l = true := by
  simp [clauseSat]

theorem clauseSat_congr {a b : ℕ → Bool} {c : List ℤ} (h : ∀ l ∈ c, a l.natAbs = b l.natAbs) :
    clauseSat a c = clauseSat b c := by
  unfold clauseSat
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [List.any_cons]
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    unfold litSat
    rw [h l List.mem_cons_self]

theorem clauseSat_eq_eval (a : ℕ → Bool) (c : List ℤ) (h0 : ∀ l ∈ c, l ≠ 0) :
    clauseSat a c = CNF.Clause.eval (fun v => a (v + 1)) (c.map Dimacs.litOfInt) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have hl : l ≠ 0 := h0 l List.mem_cons_self
    have habs : l.natAbs - 1 + 1 = l.natAbs := by
      have : l.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hl
      omega
    have ih' := ih fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    simp only [clauseSat, List.any_cons, List.map_cons, CNF.Clause.eval_cons] at ih' ⊢
    rw [← ih']
    congr 1
    unfold litSat Dimacs.litOfInt
    split <;> simp [habs]

/-- Clauses without the literal 0 which an assignment satisfies give a satisfying assignment of the formula. -/
theorem sat_toCnf {a : ℕ → Bool} {cs : List (List ℤ)} (h0 : ∀ c ∈ cs, ∀ l ∈ c, l ≠ 0)
    (h : ∀ c ∈ cs, clauseSat a c = true) : CNF.Sat (fun v => a (v + 1)) (toCnf cs) := by
  unfold CNF.Sat CNF.eval toCnf
  simp only [List.all_toArray, List.all_map, List.all_eq_true, Function.comp_apply]
  intro c hc
  rw [← clauseSat_eq_eval a c (h0 c hc)]
  exact h c hc

/-- A literal which is not 0 and whose variable is at most `top`. -/
structure LitOK (top : ℕ) (l : ℤ) : Prop where
  ne : l ≠ 0
  le : l.natAbs ≤ top

theorem LitOK.neg {top : ℕ} {l : ℤ} (h : LitOK top l) : LitOK top (-l) :=
  ⟨neg_ne_zero.mpr h.ne, by rw [Int.natAbs_neg]; exact h.le⟩

theorem LitOK.mono {top top' : ℕ} {l : ℤ} (h : LitOK top l) (h' : top ≤ top') : LitOK top' l :=
  ⟨h.ne, h.le.trans h'⟩

theorem litOK_poolLit {top k : ℕ} (h : k < top) : LitOK top (poolLit k) :=
  ⟨by unfold poolLit; omega, by unfold poolLit; omega⟩

/-! ### Gadgets placed one after the other -/

/-- The assignment `a` up to `t` and `f` above. -/
def over (a : ℕ → Bool) (t : ℕ) (f : ℕ → Bool) : ℕ → Bool := fun v => if v ≤ t then a v else f v

theorem over_le {a f : ℕ → Bool} {t v : ℕ} (h : v ≤ t) : over a t f v = a v := by simp [over, h]

theorem over_gt {a f : ℕ → Bool} {t v : ℕ} (h : t < v) : over a t f v = f v := by
  simp [over]
  omega

/-- A gadget is **sound** above `n` for the property `P` of assignments: its literals are not 0 and lie below
`t + size`, and for every assignment with `P` its fresh variables can be chosen to satisfy its clauses. -/
structure Gadget.Sound (g : Gadget) (n : ℕ) (P : (ℕ → Bool) → Prop) : Prop where
  range : ∀ t, n ≤ t → ∀ c ∈ g.cls t, ∀ l ∈ c, LitOK (t + g.size) l
  sat : ∀ t, n ≤ t → ∀ a, P a → ∃ f : ℕ → Bool, ∀ c ∈ g.cls t, clauseSat (over a t f) c = true

/-- **Gadgets placed one after the other**: if each is sound for a property of the variables up to `n`, an
assignment with the property extends to one satisfying all clauses. -/
theorem place_sat {n : ℕ} {P : (ℕ → Bool) → Prop} (hP : ∀ a b, P a → (∀ v ≤ n, b v = a v) → P b) :
    ∀ gs : List Gadget, (∀ g ∈ gs, g.Sound n P) → ∀ t, n ≤ t → ∀ a, P a →
      ∃ b, (∀ v ≤ t, b v = a v) ∧ ∀ c ∈ placeClauses t gs, clauseSat b c = true := by
  intro gs
  induction gs with
  | nil => exact fun _ t _ a _ => ⟨a, fun _ _ => rfl, by simp [placeClauses]⟩
  | cons g gs ih =>
    intro hg t ht a ha
    have hg0 := hg g List.mem_cons_self
    obtain ⟨f, hf⟩ := hg0.sat t ht a ha
    have ha1 : P (over a t f) := hP a _ ha fun v hv => over_le (by omega)
    obtain ⟨b, hb, hbs⟩ := ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) (t + g.size) (by omega)
      (over a t f) ha1
    refine ⟨b, fun v hv => (hb v (by omega)).trans (over_le hv), fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · rw [clauseSat_congr (b := over a t f) fun l hl => hb _ (hg0.range t ht c hc l hl).le]
      exact hf c hc
    · exact hbs c hc

theorem place_ne_zero {n : ℕ} {P : (ℕ → Bool) → Prop} :
    ∀ gs : List Gadget, (∀ g ∈ gs, g.Sound n P) → ∀ t, n ≤ t → ∀ c ∈ placeClauses t gs, ∀ l ∈ c, l ≠ 0 := by
  intro gs
  induction gs with
  | nil => simp [placeClauses]
  | cons g gs ih =>
    intro hg t ht c hc l hl
    rcases List.mem_append.mp hc with hc | hc
    · exact ((hg g List.mem_cons_self).range t ht c hc l hl).ne
    · exact ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) (t + g.size) (by omega) c hc l hl

/-! ### The sequential counter -/

variable (X : Finset ℕ)

/-- The number of the first `k` inputs which lie in `X`. -/
def cnt (idx : Array ℕ) (k : ℕ) : ℕ := ((idx.toList.take k).filter fun i => decide (i ∈ X)).length

theorem cnt_zero (idx : Array ℕ) : cnt X idx 0 = 0 := by simp [cnt]

theorem cnt_succ (idx : Array ℕ) {k : ℕ} (hk : k < idx.size) :
    cnt X idx (k + 1) = cnt X idx k + if idx[k]! ∈ X then 1 else 0 := by
  have e : idx[k]! = idx[k] := getElem!_pos idx k hk
  have h1 : idx.toList.take (k + 1) = idx.toList.take k ++ [idx[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
    simp
  rw [cnt, cnt, h1, List.filter_append, List.length_append, e]
  by_cases hm : idx[k] ∈ X <;> simp [hm]

theorem cnt_le_size (idx : Array ℕ) (k : ℕ) : cnt X idx k ≤ idx.size :=
  (List.length_filter_le _ _).trans (by simp)

/-- The intended value of the register at position `r = i * B + j` of a counter: at least `j + 1` of the first
`i + 1` inputs lie in `X`. -/
def cntVal (idx : Array ℕ) (B r : ℕ) : Bool := decide (r % B + 1 ≤ cnt X idx (r / B + 1))

theorem cntVal_reg (idx : Array ℕ) {B i j : ℕ} (hj : j < B) :
    cntVal X idx B (i * B + j) = decide (j + 1 ≤ cnt X idx (i + 1)) := by
  have hB : 0 < B := by omega
  have h1 : (i * B + j) / B = i := by
    rw [show i * B + j = j + B * i by ring, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hj, zero_add]
  have h2 : (i * B + j) % B = j := by
    rw [show i * B + j = j + B * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  rw [cntVal, h1, h2]

theorem reg_le {t B i j m : ℕ} (hi : i < m) (hj : j < B) : t + 1 + i * B + j ≤ t + m * B := by
  have : (i + 1) * B ≤ m * B := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at this
  omega

variable {X}

/-- **The counter clauses hold** for an assignment which gives the inputs their membership in `X` and the
registers their intended values. -/
theorem counter_sat {idx : Array ℕ} {B t : ℕ} {b : ℕ → Bool}
    (hp : ∀ k < idx.size, b (idx[k]! + 1) = decide (idx[k]! ∈ X))
    (hr : ∀ i < idx.size, ∀ j < B, b (t + 1 + i * B + j) = decide (j + 1 ≤ cnt X idx (i + 1))) :
    ∀ c ∈ counterClauses idx B t, clauseSat b c = true := by
  intro c hc
  simp only [counterClauses, counterRow, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨i, hi, j, hj, hc⟩ := hc
  have hv := hp i hi
  have hc1 := cnt_succ X idx hi
  have hr1 := hr i hi j hj
  by_cases hi0 : i = 0
  · subst hi0
    rw [cnt_zero] at hc1
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [clauseSat, List.any_cons, List.any_nil, litSat_neg_poolLit, litSat_poolLit,
          litSat_neg_reg, litSat_reg, hr1, hv, hc1, Bool.or_false] <;> grind
    · simp only [ite_true, hj0, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [clauseSat, List.any_cons, List.any_nil, litSat_neg_reg, hr1, hc1, Bool.or_false]
      grind
  · have hi1 : i - 1 + 1 = i := by omega
    have hr0 := hr (i - 1) (by omega) j hj
    rw [hi1] at hr0
    simp only [hi0, ite_false] at hc
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp only [clauseSat, List.any_cons, List.any_nil, litSat_neg_poolLit, litSat_poolLit,
          litSat_neg_reg, litSat_reg, hr0, hr1, hv, hc1, Bool.or_false] <;> grind
    · have hr2 := hr (i - 1) (by omega) (j - 1) (by omega)
      rw [hi1, show j - 1 + 1 = j by omega] at hr2
      simp only [hj0, ite_false, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl | rfl) | rfl <;>
        simp only [clauseSat, List.any_cons, List.any_nil, litSat_neg_poolLit, litSat_poolLit,
          litSat_neg_reg, litSat_reg, hr0, hr1, hr2, hv, hc1, Bool.or_false] <;> grind

theorem litOK_reg {t B i j m : ℕ} (hi : i < m) (hj : j < B) : LitOK (t + m * B) (reg t B i j) := by
  have := reg_le (t := t) hi hj
  exact ⟨by unfold reg; omega, by unfold reg; omega⟩

theorem counter_range {idx : Array ℕ} {B t n : ℕ} (hn : n ≤ t) (hidx : ∀ k < idx.size, idx[k]! < n) :
    ∀ c ∈ counterClauses idx B t, ∀ l ∈ c, LitOK (t + idx.size * B) l := by
  have hp : ∀ k < idx.size, LitOK (t + idx.size * B) (poolLit idx[k]!) := fun k hk =>
    litOK_poolLit (by have := hidx k hk; omega)
  have hreg : ∀ i < idx.size, ∀ j < B, LitOK (t + idx.size * B) (reg t B i j) := fun i hi j hj =>
    litOK_reg hi hj
  intro c hc l hl
  simp only [counterClauses, counterRow, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨i, hi, j, hj, hc⟩ := hc
  split_ifs at hc with h1 h2 h2 <;>
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;>
    first
    | exact hp _ (by omega)
    | exact (hp _ (by omega)).neg
    | exact hreg _ (by omega) _ (by omega)
    | exact (hreg _ (by omega) _ (by omega)).neg

/-! ### Exactly `k` -/

/-- The guard holds: there is none, or the guard vector lies in `X`. -/
def GuardOn (X : Finset ℕ) (g : Option ℕ) : Prop := ∀ q, g = some q → q ∈ X

/-- The intended values of the registers of a counter with `B` columns placed after `t`. -/
theorem counter_vals {a : ℕ → Bool} {n t B : ℕ} {idx : Array ℕ} (ht : n ≤ t)
    (hidx : ∀ j < idx.size, idx[j]! < n) (hpool : ∀ j < n, a (j + 1) = decide (j ∈ X)) :
    (∀ j < idx.size, over a t (fun v => cntVal X idx B (v - t - 1)) (idx[j]! + 1) = decide (idx[j]! ∈ X)) ∧
    ∀ i < idx.size, ∀ j < B,
      over a t (fun v => cntVal X idx B (v - t - 1)) (t + 1 + i * B + j) = decide (j + 1 ≤ cnt X idx (i + 1)) := by
  refine ⟨fun j hj => ?_, fun i _ j hj => ?_⟩
  · rw [over_le (by have := hidx j hj; omega)]
    exact hpool _ (hidx j hj)
  · rw [over_gt (by omega), show t + 1 + i * B + j - t - 1 = i * B + j by omega]
    exact cntVal_reg X idx hj

theorem exact_sound {n : ℕ} {P : (ℕ → Bool) → Prop} {g : Option ℕ} {idx : Array ℕ} {k : ℕ}
    (hidx : ∀ j < idx.size, idx[j]! < n) (hgn : ∀ q, g = some q → q < n)
    (hpool : ∀ a, P a → ∀ j < n, a (j + 1) = decide (j ∈ X))
    (hcount : GuardOn X g → cnt X idx idx.size = k) :
    (exactGadget g idx k).Sound n P where
  range := by
    intro t ht c hc l hl
    simp only [exactGadget] at hc ⊢
    rcases List.mem_append.mp hc with hc | hc
    · exact counter_range ht hidx c hc l hl
    · have hg : ∀ q, g = some q → LitOK (t + idx.size * min (k + 1) idx.size) (-poolLit q) :=
        fun q hq => (litOK_poolLit (by have := hgn q hq; omega)).neg
      simp only [exactExtra, List.mem_append] at hc
      split_ifs at hc with h1 h2 h3 h3 h3 <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at hc <;>
        rcases hc with rfl | rfl <;>
        cases g <;> simp only [guardC, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
        rcases hl with rfl | rfl <;>
        first
        | exact hg _ rfl
        | exact litOK_reg (by omega) (by omega)
        | exact (litOK_reg (by omega) (by omega)).neg
  sat := by
    intro t ht a ha
    obtain ⟨hp, hr⟩ := counter_vals (X := X) (B := min (k + 1) idx.size) ht hidx (hpool a ha)
    refine ⟨fun v => cntVal X idx (min (k + 1) idx.size) (v - t - 1), fun c hc => ?_⟩
    simp only [exactGadget] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact counter_sat hp hr c hc
    · set b := over a t fun v => cntVal X idx (min (k + 1) idx.size) (v - t - 1) with hb
      have hle := cnt_le_size X idx idx.size
      have hge : ∀ v, 1 ≤ v → v ≤ min (k + 1) idx.size →
          litSat b (geVar idx.size (min (k + 1) idx.size) t v) = decide (v ≤ cnt X idx idx.size) := by
        intro v hv1 hv2
        rw [geVar, litSat_reg, hr _ (by omega) _ (by omega), show v - 1 + 1 = v by omega,
          show idx.size - 1 + 1 = idx.size by omega]
      have hge' : ∀ v, 1 ≤ v → v ≤ min (k + 1) idx.size →
          litSat b (-geVar idx.size (min (k + 1) idx.size) t v) = !decide (v ≤ cnt X idx idx.size) := by
        intro v hv1 hv2
        rw [geVar, litSat_neg_reg, hr _ (by omega) _ (by omega), show v - 1 + 1 = v by omega,
          show idx.size - 1 + 1 = idx.size by omega]
      have hguard : ∀ c', (GuardOn X g → clauseSat b c' = true) → clauseSat b (guardC g c') = true := by
        intro c' h
        cases g with
        | none => exact h fun q hq => by cases hq
        | some q =>
          by_cases hqX : q ∈ X
          · have h' := h fun q' hq' => by cases hq'; exact hqX
            simp only [guardC, clauseSat, List.any_cons] at h' ⊢
            rw [h', Bool.or_true]
          · have hq : litSat b (-poolLit q) = true := by
              rw [litSat_neg_poolLit, hb, over_le (by have := hgn q rfl; omega), hpool a ha q (hgn q rfl)]
              simp [hqX]
            simp only [guardC, clauseSat, List.any_cons] at hq ⊢
            rw [hq, Bool.true_or]
      simp only [exactExtra, List.mem_append] at hc
      split_ifs at hc with h1 h2 h3 h3 h3 <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at hc <;>
        rcases hc with rfl | rfl <;>
        refine hguard _ fun hG => ?_ <;>
        have hc := hcount hG
      · simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false]
        rw [hge' _ (by omega) (by omega)]
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        omega
      · simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false]
        rw [hge _ (by omega) (by omega)]
        simp only [decide_eq_true_eq]
        omega
      · simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false]
        rw [hge' _ (by omega) (by omega)]
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        omega
      · simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false]
        rw [hge _ (by omega) (by omega)]
        simp only [decide_eq_true_eq]
        omega
      · exfalso
        omega
      · omega
      · exfalso
        omega

/-! ### The enumeration of count profiles is complete -/

/-- The counts `ks` solve the equations of the classes `cs`: `k ≤ s_c`, `Σ k = N`, `Σ c k = F1`, `Σ c² k = F2`. -/
def Fits : List (ℤ × ℕ) → List ℕ → ℤ → ℤ → ℤ → Prop
  | [], [], N, F1, F2 => N = 0 ∧ F1 = 0 ∧ F2 = 0
  | (c, s) :: cs, k :: ks, N, F1, F2 => k ≤ s ∧ Fits cs ks (N - k) (F1 - c * k) (F2 - c * c * k)
  | _, _, _, _, _ => False

theorem fits_nonneg : ∀ {cs : List (ℤ × ℕ)} {ks : List ℕ} {N F1 F2 : ℤ}, Fits cs ks N F1 F2 → 0 ≤ N ∧ 0 ≤ F2
  | [], [], _, _, _, h => ⟨h.1.symm.le, h.2.2.symm.le⟩
  | (c, _) :: _, k :: _, _, _, _, h => by
    have := fits_nonneg h.2
    have hck : 0 ≤ c * c * (k : ℤ) := mul_nonneg (mul_self_nonneg c) (Int.natCast_nonneg k)
    refine ⟨by omega, ?_⟩
    have h2 := add_nonneg this.2 hck
    rwa [sub_add_cancel] at h2
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim

/-- **The enumeration is complete**: every solution is listed. -/
theorem mem_enumProfiles : ∀ {cs : List (ℤ × ℕ)} {ks : List ℕ} {N F1 F2 : ℤ},
    Fits cs ks N F1 F2 → ks ∈ enumProfiles cs N F1 F2
  | [], [], _, _, _, h => by simp [enumProfiles, h.1, h.2.1, h.2.2]
  | (c, s) :: cs, k :: ks, N, F1, F2, h => by
    obtain ⟨hks, hrest⟩ := h
    have hnn := fits_nonneg hrest
    rw [enumProfiles, List.mem_flatMap]
    refine ⟨k, ?_, ?_⟩
    · unfold enumCandidates
      split
      · next he =>
        have hcs : cs = [] := List.isEmpty_iff.mp he
        subst hcs
        cases ks with
        | nil =>
          have : N - k = 0 := hrest.1
          simp only [List.mem_singleton]
          omega
        | cons _ _ => exact hrest.elim
      · exact List.mem_range.mpr (by omega)
    · have hcond : k ≤ s ∧ (k : ℤ) ≤ N ∧ c * c * k ≤ F2 := ⟨hks, by omega, sub_nonneg.mp hnn.2⟩
      rw [ite_eq_left hcond]
      exact List.mem_map.mpr ⟨ks, mem_enumProfiles hrest, rfl⟩
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim

/-- Shifting all values by `t` keeps the solutions. -/
theorem fits_shift (t : ℤ) : ∀ {cs : List (ℤ × ℕ)} {ks : List ℕ} {N F1 F2 : ℤ}, Fits cs ks N F1 F2 →
    Fits (cs.map fun p => (p.1 - t, p.2)) ks N (F1 - t * N) (F2 - 2 * t * F1 + t * t * N)
  | [], [], _, _, _, h => by
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, by rw [h1, h2]; ring, by rw [h1, h2, h3]; ring⟩
  | (c, s) :: cs, k :: ks, N, F1, F2, h => by
    refine ⟨h.1, ?_⟩
    have := fits_shift t h.2
    have e1 : F1 - c * k - t * (N - k) = F1 - t * N - (c - t) * k := by ring
    have e2 : F2 - c * c * k - 2 * t * (F1 - c * k) + t * t * (N - k) =
        F2 - 2 * t * F1 + t * t * N - (c - t) * (c - t) * k := by ring
    rw [e1, e2] at this
    exact this
  | [], _ :: _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, h => h.elim

/-- **The counts of a set in classes of equal values fit**: for distinct values `vals` containing the value of
every element of `X`, the numbers `|X ∩ {val = v}|` solve the equations with `N = |X|` and the two sums. -/
theorem fits_partition (val : ℕ → ℤ) (sz : ℤ → ℕ) : ∀ (vals : List ℤ), vals.Nodup → ∀ (Y : Finset ℕ),
    (∀ i ∈ Y, val i ∈ vals) → (∀ v, (Y.filter fun i => val i = v).card ≤ sz v) →
    Fits (vals.map fun v => (v, sz v)) (vals.map fun v => (Y.filter fun i => val i = v).card) Y.card
      (∑ i ∈ Y, val i) (∑ i ∈ Y, val i * val i)
  | [], _, Y, hY, _ => by
    have : Y = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by simpa using hY i hi
    subst this
    simp [Fits]
  | v :: vs, hnd, Y, hY, hsz => by
    simp only [List.map_cons, Fits]
    refine ⟨hsz v, ?_⟩
    set Y' := Y.filter fun i => ¬ val i = v with hY'
    have hcard : (Y.card : ℤ) - (Y.filter fun i => val i = v).card = Y'.card := by
      have := Finset.card_filter_add_card_filter_not (s := Y) (p := fun i => val i = v)
      rw [← hY'] at this
      omega
    have hsum : ∀ f : ℤ → ℤ, ∑ i ∈ Y, f (val i) - f v * (Y.filter fun i => val i = v).card =
        ∑ i ∈ Y', f (val i) := by
      intro f
      rw [← Finset.sum_filter_add_sum_filter_not Y (fun i => val i = v)]
      have : ∑ i ∈ Y.filter (fun i => val i = v), f (val i) = f v * (Y.filter fun i => val i = v).card := by
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
          nsmul_eq_mul, mul_comm]
      rw [this]
      ring
    have hrec := fits_partition val sz vs (List.nodup_cons.mp hnd).2 Y'
      (fun i hi => by
        obtain ⟨hiY, hiv⟩ := Finset.mem_filter.mp hi
        rcases List.mem_cons.mp (hY i hiY) with h | h
        · exact absurd h hiv
        · exact h)
      (fun w => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ Y))).trans (hsz w))
    have hmap : (vs.map fun w => (Y.filter fun i => val i = w).card) =
        vs.map fun w => (Y'.filter fun i => val i = w).card := by
      refine List.map_congr_left fun w hw => ?_
      have hwv : w ≠ v := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hw)
      congr 1
      ext i
      simp only [Y', Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 ▸ hwv⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [hmap]
    have e1 := hsum id
    have e2 := hsum fun x => x * x
    simp only [id] at e1 e2
    convert hrec using 1

/-! ### Counts as cardinalities -/

theorem cnt_full (idx : Array ℕ) : cnt X idx idx.size = (idx.toList.filter fun i => decide (i ∈ X)).length := by
  rw [cnt, List.take_of_length_le (by simp)]

/-- The counter over the pool vectors of `al` with property `q` counts `|X ∩ {q}|`, if `X ⊆ al`. -/
theorem cnt_filter_eq_card {al : Array ℕ} (hL : al.toList.Nodup) (hX : ∀ i ∈ X, i ∈ al.toList) (q : ℕ → Bool) :
    cnt X (al.filter q) (al.filter q).size = (X.filter fun i => q i = true).card := by
  rw [cnt_full]
  have hnd : ((al.toList.filter q).filter fun i => decide (i ∈ X)).Nodup := (hL.filter _).filter _
  have e : (al.filter q).toList = al.toList.filter q := by simp
  rw [e, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hX i h.1, h.2⟩, h.1⟩⟩

/-- The counter over all pool vectors of `al` counts `|X|`, if `X ⊆ al`. -/
theorem cnt_eq_card {al : Array ℕ} (hL : al.toList.Nodup) (hX : ∀ i ∈ X, i ∈ al.toList) :
    cnt X al al.size = X.card := by
  rw [cnt_full, ← List.toFinset_card_of_nodup (hL.filter _)]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hX i h, h⟩⟩

/-! ### The profile gadget -/

theorem getD_map_range {α : Type*} {f : ℕ → α} {K k : ℕ} (hk : k < K) (d : α) :
    ((List.range K).map f).getD k d = f k := by
  simp [hk]

theorem dedupInts_spec : ∀ (l acc : List ℤ), acc.Nodup →
    (l.foldl (fun acc x => if acc.contains x then acc else x :: acc) acc).Nodup ∧
      ∀ x, x ∈ l.foldl (fun acc x => if acc.contains x then acc else x :: acc) acc ↔ x ∈ l ∨ x ∈ acc
  | [], acc, h => ⟨h, fun x => by simp⟩
  | y :: l, acc, h => by
    simp only [List.foldl_cons]
    by_cases hy : acc.contains y = true
    · rw [ite_eq_left hy]
      obtain ⟨h1, h2⟩ := dedupInts_spec l acc h
      refine ⟨h1, fun x => ?_⟩
      rw [h2]
      have : y ∈ acc := by simpa using hy
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr this
        · exact Or.inl h
        · exact Or.inr h
    · rw [ite_eq_right hy]
      have hy' : y ∉ acc := by simpa using hy
      obtain ⟨h1, h2⟩ := dedupInts_spec l (y :: acc) (List.nodup_cons.mpr ⟨hy', h⟩)
      refine ⟨h1, fun x => ?_⟩
      rw [h2]
      simp only [List.mem_cons]
      tauto

theorem profVals_spec (al : Array ℕ) (N : ℕ) (τ : Test) :
    (profVals al N τ).Nodup ∧ ∀ i ∈ al.toList, τ.val i ∈ profVals al N τ := by
  obtain ⟨h1, h2⟩ := dedupInts_spec (al.toList.map τ.val) [] List.nodup_nil
  have hp := List.mergeSort_perm (dedupInts (al.toList.map τ.val)) fun a b =>
    (b - profShift N τ).natAbs ≤ (a - profShift N τ).natAbs
  refine ⟨hp.nodup_iff.mpr h1, fun i hi => ?_⟩
  rw [profVals, hp.mem_iff, dedupInts, h2]
  exact Or.inl (List.mem_map_of_mem hi)

theorem le_foldl_max (k : ℕ) : ∀ (l : List (List ℕ)) (b : ℕ),
    b ≤ l.foldl (fun b p => max b (p.getD k 0)) b ∧ ∀ p ∈ l, p.getD k 0 ≤ l.foldl (fun b p => max b (p.getD k 0)) b
  | [], b => ⟨le_rfl, by simp⟩
  | p :: l, b => by
    obtain ⟨h1, h2⟩ := le_foldl_max k l (max b (p.getD k 0))
    refine ⟨(le_max_left _ _).trans h1, fun p' hp' => ?_⟩
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (le_max_right _ _).trans h1
    · exact h2 p' hp'

section Prof

variable {al : Array ℕ} {N : ℕ} {τ : Test}

theorem mkProf_pairs : (mkProf al N τ).pairs = profPairs al N τ := rfl

theorem mkProf_cbs {k : ℕ} (hk : k < (profPairs al N τ).length) :
    (mkProf al N τ).cbs.getD k 0 = 0 ∨ (mkProf al N τ).cbs.getD k 0 =
      min ((mkProf al N τ).profs.foldl (fun b p => max b (p.getD k 0)) 0 + 1) ((mkProf al N τ).mem k).size := by
  simp only [mkProf]
  rw [getD_map_range hk]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mkProf_mem_sub (k : ℕ) : ∀ x ∈ ((mkProf al N τ).mem k).toList, x ∈ al.toList := by
  intro x hx
  simp only [ProfData.mem, mkProf_pairs, profPairs] at hx
  by_cases hk : k < (profVals al N τ).length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      Option.getD_some, Array.toList_filter, List.mem_filter] at hx
    exact hx.1
  · have hn : (profVals al N τ)[k]? = none := List.getElem?_eq_none (by omega)
    simp [hn] at hx

theorem mkProf_cb_le {k : ℕ} (hk : k < (profPairs al N τ).length) :
    (mkProf al N τ).cbs.getD k 0 ≤ ((mkProf al N τ).mem k).size := by
  rcases mkProf_cbs hk with h | h <;> rw [h]
  · exact Nat.zero_le _
  · exact min_le_right _ _

theorem sizes_length (D : ProfData) : D.sizes.length = D.pairs.length := by simp [ProfData.sizes]

theorem sizes_getElem (D : ProfData) {k : ℕ} (hk : k < D.sizes.length) :
    D.sizes[k] = (D.mem k).size * D.cbs.getD k 0 := by
  simp [ProfData.sizes]

theorem off_add_size_le (D : ProfData) {k : ℕ} (hk : k < D.sizes.length) :
    (D.sizes.take k).sum + (D.mem k).size * D.cbs.getD k 0 ≤ D.total := by
  rw [← sizes_getElem D hk, ← List.sum_take_succ _ _ hk, ProfData.total,
    ← List.sum_take_add_sum_drop D.sizes (k + 1)]
  exact Nat.le_add_right _ _

theorem mem_cls {D : ProfData} {c : Cls} (hc : c ∈ D.cls) :
    ∃ k < D.pairs.length, c = ⟨(D.pairs.getD k (0, #[])).1, D.mem k, D.cbs.getD k 0, (D.sizes.take k).sum⟩ := by
  simp only [ProfData.cls, List.mem_map, List.mem_range] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  exact ⟨k, hk, rfl⟩

theorem mem_cls_zipIdx {D : ProfData} {c : Cls} {k : ℕ} (hc : (c, k) ∈ D.cls.zipIdx) :
    k < D.pairs.length ∧
      c = ⟨(D.pairs.getD k (0, #[])).1, D.mem k, D.cbs.getD k 0, (D.sizes.take k).sum⟩ := by
  obtain ⟨hk, hck⟩ := List.mem_zipIdx' hc
  simp only [ProfData.cls, List.length_map, List.length_range] at hk
  exact ⟨hk, by rw [hck]; simp [ProfData.cls]⟩

/-- The block of the position `w` among consecutive blocks of the given sizes, and the position inside it. -/
def blockOf : List ℕ → ℕ → ℕ × ℕ
  | [], w => (0, w)
  | s :: ss, w => if w < s then (0, w) else ((blockOf ss (w - s)).1 + 1, (blockOf ss (w - s)).2)

theorem blockOf_take : ∀ (sizes : List ℕ) (k r : ℕ) (hk : k < sizes.length), r < sizes[k] →
    blockOf sizes ((sizes.take k).sum + r) = (k, r)
  | [], _, _, hk, _ => absurd hk (by simp)
  | s :: ss, 0, r, _, hr => by
    simp only [List.getElem_cons_zero] at hr
    simp [blockOf, hr]
  | s :: ss, k + 1, r, hk, hr => by
    have ih := blockOf_take ss k r (by simpa using hk) (by simpa using hr)
    rw [show ((s :: ss).take (k + 1)).sum + r = s + ((ss.take k).sum + r) by simp; omega, blockOf]
    split
    · omega
    · rw [show s + ((ss.take k).sum + r) - s = (ss.take k).sum + r by omega, ih]

variable (X) in
/-- The intended values of the fresh variables of a profile gadget placed after `t`: the registers of the counters,
then the selectors ("the counts of `X` are profile `q`", on the classes with a counter). -/
def profVal (D : ProfData) (t v : ℕ) : Bool :=
  if v ≤ t + D.total then
    cntVal X (D.mem (blockOf D.sizes (v - t - 1)).1) (D.cbs.getD (blockOf D.sizes (v - t - 1)).1 0)
      (blockOf D.sizes (v - t - 1)).2
  else
    decide (∀ k < D.pairs.length, D.cbs.getD k 0 ≠ 0 →
      (D.profs.getD (v - t - D.total - 1) []).getD k 0 = cnt X (D.mem k) (D.mem k).size)

theorem profVal_reg (D : ProfData) {t k i j : ℕ} (hk : k < D.pairs.length) (hi : i < (D.mem k).size)
    (hj : j < D.cbs.getD k 0) :
    profVal X D t (t + (D.sizes.take k).sum + 1 + i * D.cbs.getD k 0 + j) =
      decide (j + 1 ≤ cnt X (D.mem k) (i + 1)) := by
  have hk' : k < D.sizes.length := by rw [sizes_length]; exact hk
  have hle := reg_le (t := 0) hi hj
  have htot := off_add_size_le D hk'
  have hpos : i * D.cbs.getD k 0 + j < D.sizes[k] := by rw [sizes_getElem]; omega
  rw [profVal, ite_eq_left (by omega),
    show t + (D.sizes.take k).sum + 1 + i * D.cbs.getD k 0 + j - t - 1 =
      (D.sizes.take k).sum + (i * D.cbs.getD k 0 + j) by omega, blockOf_take _ _ _ hk' hpos]
  exact cntVal_reg X _ hj

theorem profVal_sel (D : ProfData) {t q : ℕ} :
    profVal X D t (t + D.total + 1 + q) = decide (∀ k < D.pairs.length, D.cbs.getD k 0 ≠ 0 →
      (D.profs.getD q []).getD k 0 = cnt X (D.mem k) (D.mem k).size) := by
  rw [profVal, ite_eq_right (by omega), show t + D.total + 1 + q - t - D.total - 1 = q by omega]

end Prof

/-- The clauses "selector implies count `v`" hold if the selector is false, or the class has `cv = v` vectors in `X`
and `v` is within the counter. -/
theorem eqClauses_sat {c : Cls} {t : ℕ} {sel : ℤ} {v cv : ℕ} {b : ℕ → Bool}
    (hge : ∀ w, 1 ≤ w → w ≤ c.cb → litSat b (c.ge t w) = decide (w ≤ cv))
    (hgeneg : ∀ w, 1 ≤ w → w ≤ c.cb → litSat b (-c.ge t w) = !decide (w ≤ cv))
    (hS : litSat b (-sel) = false → c.cb ≠ 0 → v = cv ∧ v ≤ c.cb) :
    ∀ cl ∈ c.eqClauses t sel v, clauseSat b cl = true := by
  intro cl hcl
  cases hs : litSat b (-sel) with
  | true =>
    rw [clauseSat_iff]
    refine ⟨-sel, ?_, hs⟩
    simp only [Cls.eqClauses] at hcl
    split_ifs at hcl <;> simp at hcl <;> rcases hcl with rfl | rfl <;> simp
  | false =>
    by_cases h0 : c.cb = 0
    · simp [Cls.eqClauses, h0] at hcl
    · obtain ⟨hv, hvle⟩ := hS hs h0
      rw [Cls.eqClauses, ite_eq_right h0, ite_eq_left hvle] at hcl
      rcases List.mem_append.mp hcl with hcl | hcl
      · by_cases hv0 : v = 0
        · simp [hv0] at hcl
        · rw [ite_eq_right hv0, List.mem_singleton] at hcl
          subst hcl
          rw [clauseSat_iff]
          refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [hge _ (by omega) hvle]
          simp only [decide_eq_true_eq]
          omega
      · by_cases hv1 : v + 1 ≤ c.cb
        · rw [ite_eq_left hv1, List.mem_singleton] at hcl
          subst hcl
          rw [clauseSat_iff]
          refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [hgeneg _ (by omega) hv1]
          simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
          omega
        · simp [hv1] at hcl

section ProfSound

variable {al : Array ℕ} {N : ℕ} {τ : Test}

/-- The counts of `X` in the classes. -/
def actual (X : Finset ℕ) (D : ProfData) : List ℕ := D.pairs.map fun vm => cnt X vm.2 vm.2.size

theorem actual_getD (D : ProfData) {k : ℕ} (hk : k < D.pairs.length) :
    (actual X D).getD k 0 = cnt X (D.mem k) (D.mem k).size := by
  simp [actual, ProfData.mem, hk]

/-- **The counts of `X` are an enumerated profile.** -/
theorem actual_mem_profs (hal : al.toList.Nodup) (hX : ∀ i ∈ X, i ∈ al.toList) (hN : X.card = N)
    (h1 : ∑ i ∈ X, τ.val i = τ.F1) (h2 : ∑ i ∈ X, τ.val i * τ.val i = τ.F2) :
    actual X (mkProf al N τ) ∈ (mkProf al N τ).profs := by
  obtain ⟨hnd, hcov⟩ := profVals_spec al N τ
  have hcnt : ∀ v, cnt X (al.filter fun i => τ.val i == v) (al.filter fun i => τ.val i == v).size =
      (X.filter fun i => τ.val i = v).card := by
    intro v
    simp [cnt_filter_eq_card hal hX]
  have hfit := fits_partition τ.val (fun v => (al.filter fun i => τ.val i == v).size) (profVals al N τ) hnd X
    (fun i hi => hcov i (hX i hi)) (fun v => by rw [← hcnt]; exact cnt_le_size X _ _)
  have hsh := fits_shift (profShift N τ) hfit
  rw [hN, h1, h2] at hsh
  have hm := mem_enumProfiles hsh
  rw [List.map_map] at hm
  have hact : actual X (mkProf al N τ) =
      (profVals al N τ).map fun v => (X.filter fun i => τ.val i = v).card := by
    simp only [actual, mkProf_pairs, profPairs, List.map_map]
    exact List.map_congr_left fun v _ => hcnt v
  rw [hact]
  show _ ∈ enumProfiles ((profPairs al N τ).map fun vm => (vm.1 - profShift N τ, vm.2.size)) N
    (τ.F1 - profShift N τ * N) (τ.F2 - 2 * profShift N τ * τ.F1 + profShift N τ * profShift N τ * N)
  rw [profPairs, List.map_map]
  exact hm

theorem profile_sound {n : ℕ} {P : (ℕ → Bool) → Prop}
    (hal : al.toList.Nodup) (hlt : ∀ i ∈ al.toList, i < n)
    (hpool : ∀ a, P a → ∀ j < n, a (j + 1) = decide (j ∈ X))
    (hX : ∀ i ∈ X, i ∈ al.toList) (hN : X.card = N)
    (h1 : ∑ i ∈ X, τ.val i = τ.F1) (h2 : ∑ i ∈ X, τ.val i * τ.val i = τ.F2) :
    (profileGadget al N τ).Sound n P := by
  have hact := actual_mem_profs hal hX hN h1 h2
  set D := mkProf al N τ with hD
  have hmem : ∀ k, ∀ j < (D.mem k).size, (D.mem k)[j]! < n := fun k j hj =>
    hlt _ (mkProf_mem_sub (al := al) (N := N) (τ := τ) k _ (by
      show (D.mem k)[j]! ∈ (D.mem k).toList
      rw [getElem!_pos (D.mem k) j hj]
      simp))
  have hne : D.profs.isEmpty = false := by
    cases h : D.profs with
    | nil => rw [h] at hact; simp at hact
    | cons _ _ => rfl
  have hsize : (profileGadget al N τ).size = D.total + D.profs.length := rfl
  have hcls : ∀ t, (profileGadget al N τ).cls t =
      D.cls.flatMap (fun c => counterClauses c.mem c.cb (t + c.off)) ++
        (D.profs.zipIdx.flatMap fun (p, q) =>
          D.cls.zipIdx.flatMap fun (c, k) => c.eqClauses t (selVar D.total t q) (p.getD k 0)) ++
        [(List.range D.profs.length).map (selVar D.total t)] := by
    intro t
    show profClauses D t = _
    rw [profClauses, hne]
    rfl
  -- every clause of `eqClauses` contains `-sel`
  have hsel_mem : ∀ (c : Cls) t (sel : ℤ) v, ∀ c' ∈ c.eqClauses t sel v, -sel ∈ c' := by
    intro c t sel v c' hc'
    simp only [Cls.eqClauses] at hc'
    split_ifs at hc' <;> simp at hc' <;> rcases hc' with rfl | rfl <;> simp
  constructor
  · intro t ht c hc l hl
    rw [hsize]
    rw [hcls] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨c', hc', hcc⟩ := List.mem_flatMap.mp hc
        obtain ⟨k, hk, rfl⟩ := mem_cls hc'
        have h := counter_range (n := n) (by omega : n ≤ t + (D.sizes.take k).sum) (hmem k) c hcc l hl
        have hoff := off_add_size_le D (k := k) (by rw [sizes_length]; exact hk)
        dsimp only at h
        exact h.mono (by omega)
      · obtain ⟨⟨p, q⟩, hpq, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨⟨c', k⟩, hck, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨hk, rfl⟩ := mem_cls_zipIdx hck
        have hq : q < D.profs.length := (List.mem_zipIdx' hpq).1
        have hsel : LitOK (t + (D.total + D.profs.length)) (-(selVar D.total t q)) :=
          LitOK.neg ⟨by unfold selVar; omega, by unfold selVar; omega⟩
        have hoff := off_add_size_le D (k := k) (by rw [sizes_length]; exact hk)
        have hcbm : D.cbs.getD k 0 ≤ (D.mem k).size := mkProf_cb_le hk
        have hge : ∀ v, 1 ≤ v → v ≤ D.cbs.getD k 0 →
            LitOK (t + (D.total + D.profs.length))
              (Cls.ge ⟨(D.pairs.getD k (0, #[])).1, D.mem k, D.cbs.getD k 0, (D.sizes.take k).sum⟩ t v) := by
          intro v hv1 hv2
          have h := litOK_reg (t := t + (D.sizes.take k).sum) (i := (D.mem k).size - 1) (j := v - 1)
            (m := (D.mem k).size) (B := D.cbs.getD k 0) (by omega) (by omega)
          exact h.mono (by omega)
        simp only [Cls.eqClauses] at hc
        split_ifs at hc with h0 hv hv0 hv1 <;>
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hc <;>
          rcases hc with rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          rcases hl with rfl | rfl <;>
          first
          | exact hsel
          | exact hge _ (by omega) (by omega)
          | exact (hge _ (by omega) (by omega)).neg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨q, hq, rfl⟩ := hl
      exact ⟨by unfold selVar; omega, by unfold selVar; omega⟩
  · intro t ht a ha
    refine ⟨profVal X D t, fun c hc => ?_⟩
    set b := over a t (profVal X D t) with hb
    have hvp : ∀ j < n, b (j + 1) = decide (j ∈ X) := fun j hj => by
      rw [hb, over_le (by omega)]
      exact hpool a ha j hj
    have hvr : ∀ k < D.pairs.length, ∀ i < (D.mem k).size, ∀ j < D.cbs.getD k 0,
        b (t + (D.sizes.take k).sum + 1 + i * D.cbs.getD k 0 + j) = decide (j + 1 ≤ cnt X (D.mem k) (i + 1)) := by
      intro k hk i hi j hj
      rw [hb, over_gt (by omega)]
      exact profVal_reg D hk hi hj
    have hvs : ∀ q, b (t + D.total + 1 + q) = decide (∀ k < D.pairs.length, D.cbs.getD k 0 ≠ 0 →
        (D.profs.getD q []).getD k 0 = cnt X (D.mem k) (D.mem k).size) := fun q => by
      rw [hb, over_gt (by omega)]
      exact profVal_sel D
    rw [hcls] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨c', hc', hcc⟩ := List.mem_flatMap.mp hc
        obtain ⟨k, hk, rfl⟩ := mem_cls hc'
        exact counter_sat (fun j hj => hvp _ (hmem k j hj)) (hvr k hk) c hcc
      · obtain ⟨⟨p, q⟩, hpq, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨⟨c', k⟩, hck, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨hk, rfl⟩ := mem_cls_zipIdx hck
        obtain ⟨hq, hpq'⟩ := List.mem_zipIdx' hpq
        have hpd : D.profs.getD q [] = p := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
          exact hpq'.symm
        by_cases hS : ∀ k' < D.pairs.length, D.cbs.getD k' 0 ≠ 0 →
            (D.profs.getD q []).getD k' 0 = cnt X (D.mem k') (D.mem k').size
        · rw [hpd] at hS
          have hcbm : D.cbs.getD k 0 ≤ (D.mem k).size := mkProf_cb_le hk
          have hle := cnt_le_size X (D.mem k) (D.mem k).size
          have hval : ∀ v, 1 ≤ v → v ≤ D.cbs.getD k 0 →
              litSat b (Cls.ge ⟨(D.pairs.getD k (0, #[])).1, D.mem k, D.cbs.getD k 0, (D.sizes.take k).sum⟩ t v) =
                decide (v ≤ cnt X (D.mem k) (D.mem k).size) := by
            intro v hv1 hv2
            rw [Cls.ge, geVar, litSat_reg, show t + (D.sizes.take k).sum + 1 + ((D.mem k).size - 1) * D.cbs.getD k 0 +
              (v - 1) = t + (D.sizes.take k).sum + 1 + ((D.mem k).size - 1) * D.cbs.getD k 0 + (v - 1) from rfl,
              hvr k hk _ (by omega) _ (by omega), show v - 1 + 1 = v by omega,
              show (D.mem k).size - 1 + 1 = (D.mem k).size by omega]
          have hvalneg : ∀ v, 1 ≤ v → v ≤ D.cbs.getD k 0 →
              litSat b (-Cls.ge ⟨(D.pairs.getD k (0, #[])).1, D.mem k, D.cbs.getD k 0, (D.sizes.take k).sum⟩ t v) =
                !decide (v ≤ cnt X (D.mem k) (D.mem k).size) := by
            intro v hv1 hv2
            rw [litSat_neg _ (by unfold Cls.ge geVar reg; omega), hval v hv1 hv2]
          have hcbs : D.cbs.getD k 0 = 0 ∨
              D.cbs.getD k 0 = min (D.profs.foldl (fun b p => max b (p.getD k 0)) 0 + 1) (D.mem k).size :=
            mkProf_cbs hk
          refine eqClauses_sat hval hvalneg (fun _ h0 => ⟨hS k hk h0, ?_⟩) c hc
          have hbnd := (le_foldl_max k D.profs 0).2 _ hact
          rw [actual_getD (X := X) D hk] at hbnd
          rcases hcbs with hc0 | hc0
          · exact absurd hc0 h0
          · rw [hc0, hS k hk h0]
            exact le_min (by omega) hle
        · rw [clauseSat_iff]
          refine ⟨_, hsel_mem _ t _ _ c hc, ?_⟩
          rw [selVar, litSat_neg_natCast _ (by omega), hvs q]
          simpa using hS
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      obtain ⟨q, hq, hq'⟩ := List.mem_iff_getElem.mp hact
      rw [clauseSat_iff]
      refine ⟨selVar D.total t q, List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩, ?_⟩
      rw [selVar, litSat_natCast, hvs q]
      have hpd : D.profs.getD q [] = actual X D := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        exact hq'
      simp only [hpd, decide_eq_true_eq]
      exact fun k hk _ => actual_getD (X := X) D hk

end ProfSound

/-! ### Pairs and units -/

theorem pair_sound {n : ℕ} {P : (ℕ → Bool) → Prop} {al : Array ℕ} {ip : ℕ → ℕ → ℤ}
    (hal : al.toList.Nodup) (hlt : ∀ j < al.size, al[j]! < n)
    (hpool : ∀ a, P a → ∀ j < n, a (j + 1) = decide (j ∈ X))
    (hpair : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ip i j = 1 ∨ ip i j = 2) :
    (plainGadget (pairClauses al ip)).Sound n P where
  range := by
    intro t ht c hc l hl
    simp only [plainGadget, pairClauses, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hc
    obtain ⟨a', ha', b', hb', hc⟩ := hc
    split_ifs at hc
    simp only [Option.some.injEq] at hc
    subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    have hb'' : b' < al.size := by omega
    rcases hl with rfl | rfl
    · exact ((litOK_poolLit (top := n) (hlt b' hb'')).neg).mono (by omega)
    · exact ((litOK_poolLit (top := n) (hlt a' ha')).neg).mono (by omega)
  sat := by
    intro t ht a ha
    refine ⟨fun _ => false, fun c hc => ?_⟩
    simp only [plainGadget, pairClauses, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hc
    obtain ⟨a', ha', b', hb', hc⟩ := hc
    split_ifs at hc with hip
    simp only [Option.some.injEq] at hc
    subst hc
    have hb'' : b' < al.size := by omega
    have va := hpool a ha _ (hlt a' ha')
    have vb := hpool a ha _ (hlt b' hb'')
    simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false, litSat_neg_poolLit]
    rw [over_le (v := al[a']! + 1) (by have := hlt a' ha'; omega),
      over_le (v := al[b']! + 1) (by have := hlt b' hb''; omega), va, vb]
    by_cases hbX : al[b']! ∈ X
    · by_cases haX : al[a']! ∈ X
      · exfalso
        have hne : al[b']! ≠ al[a']! := by
          rw [getElem!_pos al b' hb'', getElem!_pos al a' ha']
          intro h
          have := (hal.getElem_inj_iff (i := b') (j := a') (hi := by simpa using hb'')
            (hj := by simpa using ha')).mp (by simpa using h)
          omega
        exact hip (hpair _ hbX _ haX hne)
      · simp [haX]
    · simp [hbX]

theorem units_sound {S : Spec} {P : (ℕ → Bool) → Prop}
    (hpool : ∀ a, P a → ∀ j < S.n, a (j + 1) = decide (j ∈ X))
    (hzero : ∀ i ∈ X, i ∉ S.zero) (hpin : ∀ p, S.pin = some p → p ∈ X) (hsub : ∀ i ∈ X, i < S.n) :
    (plainGadget S.units).Sound S.n P where
  range := by
    intro t ht c hc l hl
    simp only [plainGadget, Spec.units, List.mem_append, List.mem_map, List.mem_filter] at hc
    rcases hc with ⟨q, ⟨_, hq⟩, rfl⟩ | hc
    · simp only [List.mem_singleton] at hl
      subst hl
      exact ((litOK_poolLit (by simp at hq; omega)).neg).mono (by omega)
    · split at hc
      · split_ifs at hc with hp
        · simp only [List.mem_singleton] at hc
          subst hc
          simp only [List.mem_singleton] at hl
          subst hl
          exact (litOK_poolLit (by omega)).mono (by omega)
        · simp only [List.mem_singleton] at hc
          subst hc
          simp at hl
      · simp at hc
  sat := by
    intro t ht a ha
    refine ⟨fun _ => false, fun c hc => ?_⟩
    simp only [plainGadget, Spec.units, List.mem_append, List.mem_map, List.mem_filter] at hc
    rcases hc with ⟨q, ⟨hqz, hq⟩, rfl⟩ | hc
    · have hq' : q < S.n := by simpa using hq
      simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false, litSat_neg_poolLit]
      rw [over_le (by omega), hpool a ha q hq']
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      exact fun h => hzero q h hqz
    · split at hc
      · next p hp =>
        have hpX := hpin p hp
        split_ifs at hc with hpn
        · simp only [List.mem_singleton] at hc
          subst hc
          simp only [clauseSat, List.any_cons, List.any_nil, Bool.or_false, litSat_poolLit]
          rw [over_le (by omega), hpool a ha p hpn]
          simpa using hpX
        · exact absurd (hsub p hpX) hpn
      · simp at hc

/-! ### The formula of a pool -/

/-- **The properties of a configuration** which the formula `S.cnf` encodes, for a set `X` of pool vectors. -/
structure Spec.Holds (S : Spec) (X : Finset ℕ) : Prop where
  sub : ∀ i ∈ X, i < S.n
  zero : ∀ i ∈ X, i ∉ S.zero
  card : X.card = S.N
  pair : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → S.ip i j = 1 ∨ S.ip i j = 2
  deg : ∀ i ∈ X, (X.filter fun j => S.nbr i j = true).card = S.K
  pin : ∀ p, S.pin = some p → p ∈ X ∧
    ∀ q ∈ X, S.around p q = true → (X.filter fun j => S.common p q j = true).card = S.lmTarget p q
  mom : ∀ τ ∈ S.tests, ∑ i ∈ X, τ.val i = τ.F1 ∧ ∑ i ∈ X, τ.val i * τ.val i = τ.F2

theorem alive_nodup (S : Spec) : S.alive.Nodup := (List.nodup_range).filter _

theorem mem_alive {S : Spec} {i : ℕ} : i ∈ S.alive ↔ i < S.n ∧ i ∉ S.zero := by
  simp [Spec.alive]

theorem alive_getElem_lt (S : Spec) {j : ℕ} (hj : j < S.alive.toArray.size) : S.alive.toArray[j]! < S.n := by
  rw [getElem!_pos S.alive.toArray j hj]
  exact (mem_alive.mp (by simp)).1

theorem filter_alive_lt (S : Spec) (q : ℕ → Bool) {j : ℕ} (hj : j < (S.alive.toArray.filter q).size) :
    (S.alive.toArray.filter q)[j]! < S.n := by
  rw [getElem!_pos (S.alive.toArray.filter q) j hj]
  have : (S.alive.toArray.filter q)[j] ∈ (S.alive.toArray.filter q).toList := by simp
  simp only [Array.toList_filter, List.mem_filter] at this
  exact (mem_alive.mp this.1).1

/-- **Soundness**: a set with the properties of a configuration gives a satisfying assignment. -/
theorem Spec.sat_of_holds {S : Spec} {X : Finset ℕ} (h : S.Holds X) : ∃ a, CNF.Sat a S.cnf := by
  let P : (ℕ → Bool) → Prop := fun a => ∀ j < S.n, a (j + 1) = decide (j ∈ X)
  have hP : ∀ a b, P a → (∀ v ≤ S.n, b v = a v) → P b := fun a b ha hb j hj => (hb _ (by omega)).trans (ha j hj)
  have hXal : ∀ i ∈ X, i ∈ S.alive.toArray.toList := fun i hi => by
    simpa using mem_alive.mpr ⟨h.sub i hi, h.zero i hi⟩
  have hnd : S.alive.toArray.toList.Nodup := by simpa using alive_nodup S
  have hcount : ∀ q : ℕ → Bool, cnt X (S.alive.toArray.filter q) (S.alive.toArray.filter q).size =
      (X.filter fun i => q i = true).card := cnt_filter_eq_card hnd hXal
  have hgs : ∀ g ∈ S.gadgets, g.Sound S.n P := by
    intro g hg
    simp only [Spec.gadgets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
    rcases hg with (((rfl | rfl | rfl) | hg) | hg) | ⟨τ, hτ, rfl⟩
    · exact units_sound (fun a ha => ha) h.zero (fun p hp => (h.pin p hp).1) h.sub
    · exact pair_sound hnd (fun j hj => alive_getElem_lt S hj) (fun a ha => ha) h.pair
    · refine exact_sound (fun j hj => alive_getElem_lt S hj) (fun q hq => by cases hq) (fun a ha => ha) ?_
      intro _
      rw [cnt_eq_card hnd hXal, h.card]
    · split_ifs at hg
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        refine exact_sound (fun j hj => filter_alive_lt S _ hj) (fun q hq => by cases hq; exact (mem_alive.mp hi).1)
          (fun a ha => ha) ?_
        intro hG
        rw [hcount, h.deg i (hG i rfl)]
      · simp at hg
    · split at hg
      · next p hp =>
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
        obtain ⟨hqa, hqp⟩ := List.mem_filter.mp hq
        refine exact_sound (fun j hj => filter_alive_lt S _ hj) (fun q' hq' => by cases hq'; exact (mem_alive.mp hqa).1)
          (fun a ha => ha) ?_
        intro hG
        rw [hcount, (h.pin p hp).2 q (hG q rfl) hqp]
      · simp at hg
    · exact profile_sound hnd (fun i hi => (mem_alive.mp (by simpa using hi)).1) (fun a ha => ha) hXal h.card
        (h.mom τ hτ).1 (h.mom τ hτ).2
  obtain ⟨b, -, hb⟩ := place_sat hP S.gadgets hgs S.n le_rfl (fun v => if v = 0 then false else decide (v - 1 ∈ X))
    (fun j _ => by simp)
  exact ⟨_, sat_toCnf (place_ne_zero S.gadgets hgs S.n le_rfl) hb⟩

/-- **If the formula is unsatisfiable, no set of pool vectors has the properties of a configuration.** -/
theorem Spec.not_holds_of_unsat {S : Spec} (h : CNF.Unsat S.cnf) (X : Finset ℕ) : ¬ S.Holds X := by
  intro hX
  obtain ⟨a, ha⟩ := S.sat_of_holds hX
  have := h a
  rw [CNF.Sat] at ha
  rw [ha] at this
  exact Bool.noConfusion this

end KovalSRG69.Det8.PoolCNF
