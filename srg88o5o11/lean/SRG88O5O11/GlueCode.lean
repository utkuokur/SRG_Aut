import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# Lagrangians of `F₅⁶` up to signed permutations

`V6 = (ZMod 5)⁶` with `x · y = Σ xᵢ yᵢ`.  A *Lagrangian* `C` is totally isotropic and contains every vector
orthogonal to it.  `classify`: there are a signed permutation `x ↦ (εᵢ x_{π i})ᵢ` and `X ∈ {A, E}` with

  `x ∈ C ↔ (εᵢ x_{π i})ᵢ` lies in the graph of `AX` (or of `AE`),

where the graph of a `3 × 3` matrix `A` is `{x : (x₃, x₄, x₅) = (x₀, x₁, x₂) A}`, `AX` is the matrix of the
self-dual `[6, 3, 4]` code (glue of the Niemeier lattice `A₄⁶`) and `AE = 2·I` (three copies of the glue of
`A₄ ⊕ A₄ ⊂ E₈`).

Proof.
1. (`good_perm`) Codewords of weight 2 have pairwise disjoint or equal supports (isotropy); a finite check on
   the 76 matchings of six points (`comb6`) gives a relabelling after which no codeword of weight 2 lies
   inside `{0, 1, 2}` or `{3, 4, 5}`.  A non-zero isotropic vector supported on three coordinates has weight 2
   (`weight_two`), so then no non-zero codeword vanishes on `{3, 4, 5}` or on `{0, 1, 2}`.
2. (`graph_form`) Then the projection to the first three coordinates is injective, and surjective by duality,
   so `C` is the graph of a matrix `A` with `A Aᵀ = −1`.
3. (`rows_ok`) The 240 such matrices, each with a block-preserving signed permutation to `AX` or `AE`, by a
   kernel computation (table `wtab`, computed by `tools/srg88/lattice5/glue_table.py`).
-/

namespace SRG88O5O11.GlueCode

abbrev V6 := Fin 6 → ZMod 5

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The standard form on `F₅⁶`. -/
def dot6 (x y : V6) : ZMod 5 := ∑ i, x i * y i

/-- Totally isotropic and self-dual. -/
structure Lagr (C : AddSubgroup V6) : Prop where
  iso : ∀ x ∈ C, ∀ y ∈ C, dot6 x y = 0
  dual : ∀ x, (∀ y ∈ C, dot6 x y = 0) → x ∈ C

/-- Signs. -/
def Sign {n : ℕ} (ε : Fin n → ZMod 5) : Prop := ∀ i, ε i = 1 ∨ ε i = -1

/-- The relabelling `x ↦ (εᵢ x_{π i})ᵢ`. -/
def rl (π : Fin 6 → Fin 6) (ε : Fin 6 → ZMod 5) : V6 →+ V6 where
  toFun x i := ε i * x (π i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

theorem rl_apply (π : Fin 6 → Fin 6) (ε : Fin 6 → ZMod 5) (x : V6) (i : Fin 6) :
    rl π ε x i = ε i * x (π i) := rfl

theorem sign_sq {n : ℕ} {ε : Fin n → ZMod 5} (hε : Sign ε) (i : Fin n) : ε i * ε i = 1 := by
  rcases hε i with h | h <;> rw [h] <;> decide

theorem dot6_rl {π : Fin 6 → Fin 6} (hπ : Function.Injective π) {ε : Fin 6 → ZMod 5} (hε : Sign ε)
    (x y : V6) : dot6 (rl π ε x) (rl π ε y) = dot6 x y := by
  unfold dot6
  have h : ∀ i, rl π ε x i * rl π ε y i = x (π i) * y (π i) := fun i => by
    rw [rl_apply, rl_apply, show ε i * x (π i) * (ε i * y (π i)) = (ε i * ε i) * (x (π i) * y (π i))
      by ring, sign_sq hε, one_mul]
  simp only [h]
  exact (Finite.injective_iff_bijective.1 hπ).sum_comp (fun j => x j * y j)

theorem rl_injective {π : Fin 6 → Fin 6} (hπ : Function.Injective π) {ε : Fin 6 → ZMod 5}
    (hε : Sign ε) : Function.Injective (rl π ε) := by
  intro x y hxy
  funext j
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hπ) j
  have h := congrFun hxy i
  rw [rl_apply, rl_apply] at h
  have := congrArg (ε i * ·) h
  simp only [← mul_assoc, sign_sq hε, one_mul] at this
  exact this

theorem rl_surjective {π : Fin 6 → Fin 6} (hπ : Function.Injective π) {ε : Fin 6 → ZMod 5}
    (hε : Sign ε) : Function.Surjective (rl π ε) :=
  Finite.injective_iff_surjective.1 (rl_injective hπ hε)

theorem rl_rl (π σ : Fin 6 → Fin 6) (ε δ : Fin 6 → ZMod 5) (x : V6) :
    rl σ δ (rl π ε x) = rl (π ∘ σ) (fun i => δ i * ε (σ i)) x := by
  funext i; simp only [rl_apply, Function.comp]; ring

/-- The image of a Lagrangian under a signed permutation is a Lagrangian. -/
theorem Lagr.map {C : AddSubgroup V6} (hC : Lagr C) {π : Fin 6 → Fin 6} (hπ : Function.Injective π)
    {ε : Fin 6 → ZMod 5} (hε : Sign ε) : Lagr (C.map (rl π ε)) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dot6_rl hπ hε]; exact hC.iso x hx y hy
  · intro y hy
    obtain ⟨x, rfl⟩ := rl_surjective hπ hε y
    refine ⟨x, hC.dual x fun z hz => ?_, rfl⟩
    rw [← dot6_rl hπ hε]
    exact hy _ ⟨z, hz, rfl⟩

/-! ### Step 1: a relabelling without weight-2 words inside the halves -/

set_option maxRecDepth 100000 in
/-- A non-zero isotropic vector on three coordinates has exactly two non-zero entries. -/
theorem weight_two : ∀ a b c : ZMod 5, a * a + b * b + c * c = 0 →
    (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨ (a ≠ 0 ∧ b = 0 ∧ c ≠ 0) ∨
      (a ≠ 0 ∧ b ≠ 0 ∧ c = 0) := by
  decide +kernel

/-- A list of six numbers as a map `Fin 6 → Fin 6`. -/
def toF (l : List ℕ) (i : Fin 6) : Fin 6 := ⟨l.getD i 0 % 6, Nat.mod_lt _ (by decide)⟩

/-- Ten relabellings: `π` sends a triple containing `0` to `{0, 1, 2}`. -/
def perm10 : List (List ℕ) := [[0, 1, 2, 3, 4, 5], [0, 1, 3, 2, 4, 5], [0, 1, 3, 4, 2, 5],
  [0, 1, 3, 4, 5, 2], [0, 3, 1, 2, 4, 5], [0, 3, 1, 4, 2, 5], [0, 3, 1, 4, 5, 2], [0, 3, 4, 1, 2, 5],
  [0, 3, 4, 1, 5, 2], [0, 3, 4, 5, 1, 2]]

theorem perm10_inj' : ∀ l ∈ perm10, ∀ a b : Fin 6, toF l a = toF l b → a = b := by decide +kernel

theorem perm10_inj : ∀ l ∈ perm10, Function.Injective (toF l) := fun l hl a b h => perm10_inj' l hl a b h

/-- Some relabelling of the list separates every pair `{i, q i}`. -/
def goodQ (q : Fin 6 → Fin 7) : Bool :=
  perm10.any fun l => decide (∀ i j : Fin 6, q i = j.castSucc →
    ((toF l i : ℕ) < 3 ↔ 3 ≤ (toF l j : ℕ)))

set_option maxSynthPendingDepth 4 in
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Matchings of six points.**  `q i = j` (`j < 6`) is the partner of `i`, `q i = 6`: none. -/
theorem comb6 :
    ∀ q0 : Fin 7, (q0 ≠ 0) →
    ∀ q1 : Fin 7, (q1 ≠ 1 ∧ (q0 = 1 → q1 = 0) ∧ (q1 = 0 → q0 = 1)) →
    ∀ q2 : Fin 7, (q2 ≠ 2 ∧ (q0 = 2 → q2 = 0) ∧ (q2 = 0 → q0 = 2) ∧ (q1 = 2 → q2 = 1) ∧ (q2 = 1 → q1 = 2)) →
    ∀ q3 : Fin 7, (q3 ≠ 3 ∧ (q0 = 3 → q3 = 0) ∧ (q3 = 0 → q0 = 3) ∧ (q1 = 3 → q3 = 1) ∧ (q3 = 1 → q1 = 3) ∧ (q2 = 3 → q3 = 2) ∧ (q3 = 2 → q2 = 3)) →
    ∀ q4 : Fin 7, (q4 ≠ 4 ∧ (q0 = 4 → q4 = 0) ∧ (q4 = 0 → q0 = 4) ∧ (q1 = 4 → q4 = 1) ∧ (q4 = 1 → q1 = 4) ∧ (q2 = 4 → q4 = 2) ∧ (q4 = 2 → q2 = 4) ∧ (q3 = 4 → q4 = 3) ∧ (q4 = 3 → q3 = 4)) →
    ∀ q5 : Fin 7, (q5 ≠ 5 ∧ (q0 = 5 → q5 = 0) ∧ (q5 = 0 → q0 = 5) ∧ (q1 = 5 → q5 = 1) ∧ (q5 = 1 → q1 = 5) ∧ (q2 = 5 → q5 = 2) ∧ (q5 = 2 → q2 = 5) ∧ (q3 = 5 → q5 = 3) ∧ (q5 = 3 → q3 = 5) ∧ (q4 = 5 → q5 = 4) ∧ (q5 = 4 → q4 = 5)) →
    goodQ ![q0, q1, q2, q3, q4, q5] = true := by
  decide +kernel

/-- A codeword with support exactly `{i, j}`. -/
def W2 (C : AddSubgroup V6) (i j : Fin 6) : Prop :=
  i ≠ j ∧ ∃ x ∈ C, x i ≠ 0 ∧ x j ≠ 0 ∧ ∀ l, l ≠ i → l ≠ j → x l = 0

theorem W2.symm {C : AddSubgroup V6} {i j : Fin 6} (h : W2 C i j) : W2 C j i := by
  obtain ⟨hij, x, hx, h1, h2, h3⟩ := h
  exact ⟨hij.symm, x, hx, h2, h1, fun l hl1 hl2 => h3 l hl2 hl1⟩

/-- Weight-2 supports meeting in one point are impossible. -/
theorem W2.unique {C : AddSubgroup V6} (hC : Lagr C) {i j k : Fin 6} (h1 : W2 C i j)
    (h2 : W2 C i k) : j = k := by
  by_contra hjk
  obtain ⟨hij, x, hx, xi, xj, xo⟩ := h1
  obtain ⟨hik, y, hy, yi, yk, yo⟩ := h2
  have hd := hC.iso x hx y hy
  have hterm : ∀ l, x l * y l = if l = i then x i * y i else 0 := by
    intro l
    split_ifs with hl
    · rw [hl]
    · by_cases hlj : l = j
      · rw [hlj, yo j (Ne.symm hij) hjk, mul_zero]
      · rw [xo l hl hlj, zero_mul]
  unfold dot6 at hd
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [hterm l, ite_eq_right hl]) (by simp)] at hd
  exact mul_ne_zero xi yi hd

open Classical in
/-- The partner function of the weight-2 words (`6`: none). -/
noncomputable def partner (C : AddSubgroup V6) (i : Fin 6) : Fin 7 :=
  if h : ∃ j, W2 C i j then (Classical.choose h).castSucc else Fin.last 6

theorem partner_spec {C : AddSubgroup V6} (_hC : Lagr C) {i j : Fin 6}
    (h : partner C i = j.castSucc) : W2 C i j := by
  unfold partner at h
  split_ifs at h with hex
  · rw [Fin.castSucc_inj] at h; rw [← h]; exact Classical.choose_spec hex
  · exact absurd h (Fin.castSucc_ne_last j).symm

theorem partner_of_W2 {C : AddSubgroup V6} (hC : Lagr C) {i j : Fin 6} (h : W2 C i j) :
    partner C i = j.castSucc := by
  have hex : ∃ j, W2 C i j := ⟨j, h⟩
  unfold partner
  rw [dite_eq_left hex, Fin.castSucc_inj]
  exact W2.unique hC (Classical.choose_spec hex) h

theorem partner_ne {C : AddSubgroup V6} (hC : Lagr C) (i : Fin 6) : partner C i ≠ i.castSucc := by
  intro h; exact (partner_spec hC h).1 rfl

/-- **The good relabelling.** -/
theorem good_perm {C : AddSubgroup V6} (hC : Lagr C) :
    ∃ l ∈ perm10, ∀ i j : Fin 6, W2 C i j → ((toF l i : ℕ) < 3 ↔ 3 ≤ (toF l j : ℕ)) := by
  have hc := comb6
  have key : ∀ a b : Fin 6, (partner C a = b.castSucc → partner C b = a.castSucc) := fun a b h =>
    partner_of_W2 hC (partner_spec hC h).symm
  have hne : ∀ a : Fin 6, partner C a ≠ a.castSucc := partner_ne hC
  have hg := hc (partner C 0) (hne 0) (partner C 1) ⟨hne 1, key 0 1, key 1 0⟩
    (partner C 2) ⟨hne 2, key 0 2, key 2 0, key 1 2, key 2 1⟩
    (partner C 3) ⟨hne 3, key 0 3, key 3 0, key 1 3, key 3 1, key 2 3, key 3 2⟩
    (partner C 4) ⟨hne 4, key 0 4, key 4 0, key 1 4, key 4 1, key 2 4, key 4 2, key 3 4, key 4 3⟩
    (partner C 5) ⟨hne 5, key 0 5, key 5 0, key 1 5, key 5 1, key 2 5, key 5 2, key 3 5, key 5 3,
      key 4 5, key 5 4⟩
  unfold goodQ at hg
  rw [List.any_eq_true] at hg
  obtain ⟨l, hl, hgood⟩ := hg
  rw [decide_eq_true_eq] at hgood
  refine ⟨l, hl, fun i j hij => hgood i j ?_⟩
  have h := partner_of_W2 hC hij
  fin_cases i <;> exact h

/-! ### Step 2: the graph form -/

/-- The first and the last three coordinates. -/
def lo (i : Fin 3) : Fin 6 := ⟨i, by omega⟩
def hi (k : Fin 3) : Fin 6 := ⟨k + 3, by omega⟩

/-- The graph of `A`: `x_{3+k} = Σᵢ xᵢ A i k`. -/
def InGraph (A : Fin 3 → Fin 3 → ZMod 5) (x : V6) : Prop := ∀ k, x (hi k) = ∑ i, x (lo i) * A i k

theorem dot6_split (x y : V6) :
    dot6 x y = ∑ i, x (lo i) * y (lo i) + ∑ k, x (hi k) * y (hi k) := by
  have e0 : lo 0 = 0 := rfl
  have e1 : lo 1 = 1 := rfl
  have e2 : lo 2 = 2 := rfl
  have e3 : hi 0 = 3 := rfl
  have e4 : hi 1 = 4 := rfl
  have e5 : hi 2 = 5 := rfl
  simp only [dot6, Fin.sum_univ_six, Fin.sum_univ_three, e0, e1, e2, e3, e4, e5]
  ring

/-- The relabelled code. -/
theorem Lagr.comap {C : AddSubgroup V6} (hC : Lagr C) {π : Fin 6 → Fin 6} (hπ : Function.Injective π)
    {ε : Fin 6 → ZMod 5} (hε : Sign ε) : Lagr (C.comap (rl π ε)) := by
  constructor
  · intro x hx y hy
    rw [← dot6_rl hπ hε]; exact hC.iso _ hx _ hy
  · intro y hy
    show rl π ε y ∈ C
    refine hC.dual _ fun z hz => ?_
    obtain ⟨w, rfl⟩ := rl_surjective hπ hε z
    rw [dot6_rl hπ hε]
    exact hy w hz

/-- A codeword of the relabelled code with support exactly `{u, v}` joins the two halves. -/
theorem pair_cross {C : AddSubgroup V6} {π : Fin 6 → Fin 6} (hπ : Function.Injective π)
    (hgood : ∀ i j : Fin 6, W2 C i j → ((π i : ℕ) < 3 ↔ 3 ≤ (π j : ℕ))) {y : V6}
    (hy : rl π (fun _ => 1) y ∈ C) {u v : Fin 6} (huv : u ≠ v) (hu : y u ≠ 0) (hv : y v ≠ 0)
    (ho : ∀ l, l ≠ u → l ≠ v → y l = 0) : ((u : ℕ) < 3 ↔ 3 ≤ (v : ℕ)) := by
  have hs := Finite.injective_iff_surjective.1 hπ
  obtain ⟨i, rfl⟩ := hs u
  obtain ⟨j, rfl⟩ := hs v
  refine hgood i j ⟨fun h => huv (by rw [h]), _, hy, ?_, ?_, fun l hli hlj => ?_⟩
  · rw [rl_apply, one_mul]; exact hu
  · rw [rl_apply, one_mul]; exact hv
  · rw [rl_apply, one_mul]
    exact ho _ (fun h => hli (hπ h)) (fun h => hlj (hπ h))

theorem half_lo {C : AddSubgroup V6} (hC : Lagr C) {π : Fin 6 → Fin 6} (hπ : Function.Injective π)
    (hgood : ∀ i j : Fin 6, W2 C i j → ((π i : ℕ) < 3 ↔ 3 ≤ (π j : ℕ))) {y : V6}
    (hy : rl π (fun _ => 1) y ∈ C) (h0 : ∀ k, y (hi k) = 0) : y = 0 := by
  have hL := hC.comap hπ (ε := fun _ => 1) (fun _ => Or.inl rfl)
  have hd := hL.iso y hy y hy
  rw [dot6_split] at hd
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_three] at hd
  have hc : ∀ u v : Fin 6, u ≠ v → y u ≠ 0 → y v ≠ 0 → (∀ l, l ≠ u → l ≠ v → y l = 0) →
      ((u : ℕ) < 3 ↔ 3 ≤ (v : ℕ)) := fun u v => pair_cross hπ hgood hy
  have e3 : ∀ k : Fin 3, y (hi k) = 0 := h0
  have z3 : y 3 = 0 := e3 0
  have z4 : y 4 = 0 := e3 1
  have z5 : y 5 = 0 := e3 2
  change y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 0 at hd
  rcases weight_two _ _ _ hd with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · funext l; fin_cases l <;> simp_all
  · exact absurd (hc 1 2 (by decide) b c (fun l h1 h2 => by fin_cases l <;> first | exact absurd rfl h1 | exact absurd rfl h2 | assumption))
      (by decide)
  · exact absurd (hc 0 2 (by decide) a c (fun l h1 h2 => by fin_cases l <;> first | exact absurd rfl h1 | exact absurd rfl h2 | assumption))
      (by decide)
  · exact absurd (hc 0 1 (by decide) a b (fun l h1 h2 => by fin_cases l <;> first | exact absurd rfl h1 | exact absurd rfl h2 | assumption))
      (by decide)

theorem half_hi {C : AddSubgroup V6} (hC : Lagr C) {π : Fin 6 → Fin 6} (hπ : Function.Injective π)
    (hgood : ∀ i j : Fin 6, W2 C i j → ((π i : ℕ) < 3 ↔ 3 ≤ (π j : ℕ))) {y : V6}
    (hy : rl π (fun _ => 1) y ∈ C) (h0 : ∀ i, y (lo i) = 0) : y = 0 := by
  have hL := hC.comap hπ (ε := fun _ => 1) (fun _ => Or.inl rfl)
  have hd := hL.iso y hy y hy
  rw [dot6_split] at hd
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, Fin.sum_univ_three] at hd
  have hc : ∀ u v : Fin 6, u ≠ v → y u ≠ 0 → y v ≠ 0 → (∀ l, l ≠ u → l ≠ v → y l = 0) →
      ((u : ℕ) < 3 ↔ 3 ≤ (v : ℕ)) := fun u v => pair_cross hπ hgood hy
  have e3 : ∀ i : Fin 3, y (lo i) = 0 := h0
  have z0 : y 0 = 0 := e3 0
  have z1 : y 1 = 0 := e3 1
  have z2 : y 2 = 0 := e3 2
  change y 3 * y 3 + y 4 * y 4 + y 5 * y 5 = 0 at hd
  rcases weight_two _ _ _ hd with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · funext l; fin_cases l <;> simp_all
  · exact absurd (hc 4 5 (by decide) b c (fun l h1 h2 => by fin_cases l <;> first | exact absurd rfl h1 | exact absurd rfl h2 | assumption))
      (by decide)
  · exact absurd (hc 3 5 (by decide) a c (fun l h1 h2 => by fin_cases l <;> first | exact absurd rfl h1 | exact absurd rfl h2 | assumption))
      (by decide)
  · exact absurd (hc 3 4 (by decide) a b (fun l h1 h2 => by fin_cases l <;> first | exact absurd rfl h1 | exact absurd rfl h2 | assumption))
      (by decide)

/-! ### Step 2: the graph form -/

/-- `Σᵢ (yᵢ).val • cᵢ` evaluated at a coordinate. -/
theorem comb_apply (c : Fin 3 → V6) (u : Fin 3 → ZMod 5) (l : Fin 6) :
    (∑ i, (u i).val • c i) l = ∑ i, u i * c i l := by
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- **Graph form.** -/
theorem graph_form {C : AddSubgroup V6} (hC : Lagr C)
    (hK1 : ∀ y ∈ C, (∀ k, y (hi k) = 0) → y = 0) (hK2 : ∀ y ∈ C, (∀ i, y (lo i) = 0) → y = 0) :
    ∃ A : Fin 3 → Fin 3 → ZMod 5, (∀ i j, ∑ k, A i k * A j k = if i = j then -1 else 0) ∧
      ∀ y, y ∈ C ↔ InGraph A y := by
  classical
  let f : V6 →ₗ[ZMod 5] (Fin 3 → ZMod 5) :=
    { toFun := fun y i => y (lo i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hsurj : ∀ u : Fin 3 → ZMod 5, ∃ y ∈ C, ∀ i, y (lo i) = u i := by
    let U : Submodule (ZMod 5) (Fin 3 → ZMod 5) := (AddSubgroup.toZModSubmodule 5 C).map f
    have hU : U = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top U (lt_top_iff_ne_top.2 hne)
      let v : V6 := fun l => if h : (l : ℕ) < 3 then φ (Pi.single ⟨l, h⟩ 1) else 0
      have hvlo : ∀ i, v (lo i) = φ (Pi.single i 1) := fun i => by
        simp only [v, lo, dite_eq_left i.2]
      have hvhi : ∀ k, v (hi k) = 0 := fun k => by
        simp only [v, hi]; rw [dite_eq_right (by omega)]
      have hvC : v ∈ C := hC.dual v fun y hy => by
        have h1 : f y ∈ U := Submodule.mem_map_of_mem (p := AddSubgroup.toZModSubmodule 5 C) hy
        have h2 : φ (f y) = 0 := hφ h1
        have h3 : f y = ∑ i, y (lo i) • Pi.single i (1 : ZMod 5) := by
          funext j
          simp [f, Finset.sum_apply, Pi.single_apply]
        rw [h3, map_sum] at h2
        simp only [map_smul, smul_eq_mul] at h2
        rw [dot6_split]
        simp only [hvlo, hvhi, zero_mul, Finset.sum_const_zero, add_zero]
        rw [← h2]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hv0 := hK1 v hvC hvhi
      apply hφ0
      refine LinearMap.pi_ext fun i x => ?_
      have : φ (Pi.single i 1) = 0 := by rw [← hvlo, hv0]; rfl
      rw [show (Pi.single i x : Fin 3 → ZMod 5) = x • Pi.single i 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, this, smul_zero]
      rfl
    intro u
    have hu : u ∈ U := hU ▸ Submodule.mem_top
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
    exact ⟨y, hy, fun i => rfl⟩
  choose c hcC hclo using fun i : Fin 3 => hsurj (Pi.single i 1)
  refine ⟨fun i k => c i (hi k), fun i j => ?_, fun y => ⟨fun hy k => ?_, fun hy => ?_⟩⟩
  · have hd := hC.iso _ (hcC i) _ (hcC j)
    rw [dot6_split] at hd
    simp only [hclo, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hd
    split_ifs with hij
    · subst hij
      rw [ite_eq_left rfl, add_comm] at hd
      exact eq_neg_of_add_eq_zero_left hd
    · rw [ite_eq_right (Ne.symm hij), zero_add] at hd
      exact hd
  · set w : V6 := ∑ i, (y (lo i)).val • c i
    have hwC : w ∈ C := AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ (hcC i) _
    have hz := hK2 (y - w) (C.sub_mem hy hwC) fun m => by
      simp only [Pi.sub_apply, w, comb_apply, hclo, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]
    have := congrFun hz (hi k)
    rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    rw [this]
    exact comb_apply c _ _
  · have hyw : y = ∑ i, (y (lo i)).val • c i := by
      funext l
      rw [comb_apply]
      by_cases hl : (l : ℕ) < 3
      · have hl' : l = lo ⟨l, hl⟩ := rfl
        rw [hl']
        simp only [hclo, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      · have hl' : l = hi ⟨l - 3, by omega⟩ := by ext; simp [hi]; omega
        rw [hl', hy]
    rw [hyw]
    exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ (hcC i) _

/-! ### Step 3: the 240 matrices -/

/-- The matrices as lists (natural numbers keep the kernel computation cheap). -/
def mX : List (List ℕ) := [[2, 3, 1], [2, 1, 3], [1, 2, 2]]
def mE : List (List ℕ) := [[2, 0, 0], [0, 2, 0], [0, 0, 2]]
def toM (m : List (List ℕ)) (i k : Fin 3) : ZMod 5 := (((m.getD i []).getD k 0 : ℕ) : ZMod 5)
def toF3 (l : List ℕ) (i : Fin 3) : Fin 3 := ⟨l.getD i 0 % 3, Nat.mod_lt _ (by decide)⟩
def toE (l : List ℕ) (i : Fin 3) : ZMod 5 := ((l.getD i 0 : ℕ) : ZMod 5)

/-- The glue code of `A₄⁶` (the self-dual `[6, 3, 4]` code). -/
def AX : Fin 3 → Fin 3 → ZMod 5 := toM mX
/-- Three copies of the glue of `A₄ ⊕ A₄ ⊂ E₈`. -/
def AE : Fin 3 → Fin 3 → ZMod 5 := toM mE

/-- A block-preserving signed permutation, and the type. -/
structure Wit where
  isA : Bool
  p1 : List ℕ
  p2 : List ℕ
  e1 : List ℕ
  e2 : List ℕ

def Wit.M (w : Wit) : Fin 3 → Fin 3 → ZMod 5 := if w.isA then AX else AE

-- BEGIN wtab
def wtab : List (ℕ × Wit) := [
  (32550, ⟨false, [0, 1, 2], [2, 1, 0], [1, 1, 1], [1, 1, 1]⟩),
  (32575, ⟨false, [0, 1, 2], [2, 1, 0], [1, 1, 1], [1, 1, 4]⟩),
  (33175, ⟨false, [0, 1, 2], [2, 1, 0], [1, 1, 1], [1, 4, 1]⟩),
  (33200, ⟨false, [0, 1, 2], [2, 1, 0], [1, 1, 1], [1, 4, 4]⟩),
  (37510, ⟨false, [0, 1, 2], [2, 0, 1], [1, 1, 1], [1, 1, 1]⟩),
  (37515, ⟨false, [0, 1, 2], [2, 0, 1], [1, 1, 1], [1, 4, 1]⟩),
  (40635, ⟨false, [0, 1, 2], [2, 0, 1], [1, 1, 1], [1, 1, 4]⟩),
  (40640, ⟨false, [0, 1, 2], [2, 0, 1], [1, 1, 1], [1, 4, 4]⟩),
  (48175, ⟨false, [0, 1, 2], [2, 1, 0], [1, 1, 1], [4, 1, 1]⟩),
  (48200, ⟨false, [0, 1, 2], [2, 1, 0], [1, 1, 1], [4, 1, 4]⟩),
  (48800, ⟨false, [0, 1, 2], [2, 1, 0], [1, 1, 1], [4, 4, 1]⟩),
  (48825, ⟨false, [0, 1, 2], [2, 1, 0], [1, 1, 1], [4, 4, 4]⟩),
  (53135, ⟨false, [0, 1, 2], [2, 0, 1], [1, 1, 1], [4, 1, 1]⟩),
  (53140, ⟨false, [0, 1, 2], [2, 0, 1], [1, 1, 1], [4, 4, 1]⟩),
  (56260, ⟨false, [0, 1, 2], [2, 0, 1], [1, 1, 1], [4, 1, 4]⟩),
  (56265, ⟨false, [0, 1, 2], [2, 0, 1], [1, 1, 1], [4, 4, 4]⟩),
  (156550, ⟨false, [0, 1, 2], [1, 2, 0], [1, 1, 1], [1, 1, 1]⟩),
  (156575, ⟨false, [0, 1, 2], [1, 2, 0], [1, 1, 1], [1, 1, 4]⟩),
  (156675, ⟨false, [0, 1, 2], [1, 2, 0], [1, 1, 1], [4, 1, 1]⟩),
  (156700, ⟨false, [0, 1, 2], [1, 2, 0], [1, 1, 1], [4, 1, 4]⟩),
  (162502, ⟨false, [0, 1, 2], [0, 2, 1], [1, 1, 1], [1, 1, 1]⟩),
  (162503, ⟨false, [0, 1, 2], [0, 2, 1], [1, 1, 1], [4, 1, 1]⟩),
  (165627, ⟨false, [0, 1, 2], [0, 2, 1], [1, 1, 1], [1, 1, 4]⟩),
  (165628, ⟨false, [0, 1, 2], [0, 2, 1], [1, 1, 1], [4, 1, 4]⟩),
  (234675, ⟨false, [0, 1, 2], [1, 2, 0], [1, 1, 1], [1, 4, 1]⟩),
  (234700, ⟨false, [0, 1, 2], [1, 2, 0], [1, 1, 1], [1, 4, 4]⟩),
  (234800, ⟨false, [0, 1, 2], [1, 2, 0], [1, 1, 1], [4, 4, 1]⟩),
  (234825, ⟨false, [0, 1, 2], [1, 2, 0], [1, 1, 1], [4, 4, 4]⟩),
  (240627, ⟨false, [0, 1, 2], [0, 2, 1], [1, 1, 1], [1, 4, 1]⟩),
  (240628, ⟨false, [0, 1, 2], [0, 2, 1], [1, 1, 1], [4, 4, 1]⟩),
  (243752, ⟨false, [0, 1, 2], [0, 2, 1], [1, 1, 1], [1, 4, 4]⟩),
  (243753, ⟨false, [0, 1, 2], [0, 2, 1], [1, 1, 1], [4, 4, 4]⟩),
  (585441, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 1], [1, 1, 1]⟩),
  (585464, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 4], [4, 4, 4]⟩),
  (586433, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 1], [1, 1, 1]⟩),
  (586472, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 4], [4, 4, 4]⟩),
  (589308, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 1], [1, 1, 1]⟩),
  (589347, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 4], [4, 4, 4]⟩),
  (590316, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 1], [1, 1, 1]⟩),
  (590339, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 4], [4, 4, 4]⟩),
  (600944, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 1], [4, 1, 1]⟩),
  (600961, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 4], [1, 4, 4]⟩),
  (602432, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 1], [4, 1, 1]⟩),
  (602473, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 4], [1, 4, 4]⟩),
  (604557, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 1], [4, 1, 1]⟩),
  (604598, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 4], [1, 4, 4]⟩),
  (606069, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 1], [4, 1, 1]⟩),
  (606086, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 4], [1, 4, 4]⟩),
  (663948, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 1], [1, 4, 1]⟩),
  (663957, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 4], [4, 1, 4]⟩),
  (665436, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 1], [1, 4, 1]⟩),
  (665469, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 4], [4, 1, 4]⟩),
  (666561, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 1], [1, 4, 1]⟩),
  (666594, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 4], [4, 1, 4]⟩),
  (668073, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 1], [1, 4, 1]⟩),
  (668082, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 4], [4, 1, 4]⟩),
  (679947, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 1], [4, 4, 1]⟩),
  (679958, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 4], [1, 1, 4]⟩),
  (680939, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 1], [4, 4, 1]⟩),
  (680966, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 4], [1, 1, 4]⟩),
  (682314, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 1], [4, 4, 1]⟩),
  (682341, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 4], [1, 1, 4]⟩),
  (683322, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 1], [4, 4, 1]⟩),
  (683333, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 4], [1, 1, 4]⟩),
  (781510, ⟨false, [0, 1, 2], [1, 0, 2], [1, 1, 1], [1, 1, 1]⟩),
  (781515, ⟨false, [0, 1, 2], [1, 0, 2], [1, 1, 1], [1, 4, 1]⟩),
  (781635, ⟨false, [0, 1, 2], [1, 0, 2], [1, 1, 1], [4, 1, 1]⟩),
  (781640, ⟨false, [0, 1, 2], [1, 0, 2], [1, 1, 1], [4, 4, 1]⟩),
  (782502, ⟨false, [0, 1, 2], [0, 1, 2], [1, 1, 1], [1, 1, 1]⟩),
  (782503, ⟨false, [0, 1, 2], [0, 1, 2], [1, 1, 1], [4, 1, 1]⟩),
  (783127, ⟨false, [0, 1, 2], [0, 1, 2], [1, 1, 1], [1, 4, 1]⟩),
  (783128, ⟨false, [0, 1, 2], [0, 1, 2], [1, 1, 1], [4, 4, 1]⟩),
  (895444, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 4], [4, 4, 4]⟩),
  (895461, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 1], [1, 1, 1]⟩),
  (899288, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 1], [1, 1, 1]⟩),
  (899367, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 4], [4, 4, 4]⟩),
  (901413, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 1], [1, 1, 1]⟩),
  (901492, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 4], [4, 4, 4]⟩),
  (905319, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 4], [4, 4, 4]⟩),
  (905336, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 1], [1, 1, 1]⟩),
  (910941, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 4], [1, 4, 4]⟩),
  (910964, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 1], [4, 1, 1]⟩),
  (914537, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 1], [4, 1, 1]⟩),
  (914618, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 4], [1, 4, 4]⟩),
  (917412, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 1], [4, 1, 1]⟩),
  (917493, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 4], [1, 4, 4]⟩),
  (921066, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 4], [1, 4, 4]⟩),
  (921089, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 1], [4, 1, 1]⟩),
  (958448, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 4], [4, 4, 4]⟩),
  (958457, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 1], [1, 1, 1]⟩),
  (962292, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 1], [1, 1, 1]⟩),
  (962363, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 4], [4, 4, 4]⟩),
  (963417, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 1], [1, 1, 1]⟩),
  (963488, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 4], [4, 4, 4]⟩),
  (967323, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 4], [4, 4, 4]⟩),
  (967332, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 1], [1, 1, 1]⟩),
  (1005447, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 4], [1, 4, 4]⟩),
  (1005458, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 1], [4, 1, 1]⟩),
  (1009043, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 1], [4, 1, 1]⟩),
  (1009112, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 4], [1, 4, 4]⟩),
  (1010418, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 1], [4, 1, 1]⟩),
  (1010487, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 4], [1, 4, 4]⟩),
  (1014072, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 4], [1, 4, 4]⟩),
  (1014083, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 1], [4, 1, 1]⟩),
  (1035933, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 4], [4, 1, 4]⟩),
  (1035972, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 1], [1, 4, 1]⟩),
  (1038537, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 1], [1, 4, 1]⟩),
  (1038618, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 4], [4, 1, 4]⟩),
  (1043412, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 1], [1, 4, 1]⟩),
  (1043493, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 4], [4, 1, 4]⟩),
  (1046058, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 4], [4, 1, 4]⟩),
  (1046097, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 1], [1, 4, 1]⟩),
  (1082932, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 4], [1, 1, 4]⟩),
  (1082973, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 1], [4, 4, 1]⟩),
  (1085288, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 1], [4, 4, 1]⟩),
  (1085367, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 4], [1, 1, 4]⟩),
  (1090413, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 1], [4, 4, 1]⟩),
  (1090492, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 4], [1, 1, 4]⟩),
  (1092807, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 4], [1, 1, 4]⟩),
  (1092848, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 1], [4, 4, 1]⟩),
  (1130439, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 4], [4, 1, 4]⟩),
  (1130466, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 1], [1, 4, 1]⟩),
  (1133043, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 1], [1, 4, 1]⟩),
  (1133112, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 4], [4, 1, 4]⟩),
  (1136418, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 1], [1, 4, 1]⟩),
  (1136487, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 4], [4, 1, 4]⟩),
  (1139064, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 4], [4, 1, 4]⟩),
  (1139091, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 1], [1, 4, 1]⟩),
  (1145936, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 4], [1, 1, 4]⟩),
  (1145969, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 1], [4, 4, 1]⟩),
  (1148292, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 1], [4, 4, 1]⟩),
  (1148363, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 4], [1, 1, 4]⟩),
  (1152417, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 1], [4, 4, 1]⟩),
  (1152488, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 4], [1, 1, 4]⟩),
  (1154811, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 4], [1, 1, 4]⟩),
  (1154844, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 1], [4, 4, 1]⟩),
  (1172135, ⟨false, [0, 1, 2], [1, 0, 2], [1, 1, 1], [1, 1, 4]⟩),
  (1172140, ⟨false, [0, 1, 2], [1, 0, 2], [1, 1, 1], [1, 4, 4]⟩),
  (1172260, ⟨false, [0, 1, 2], [1, 0, 2], [1, 1, 1], [4, 1, 4]⟩),
  (1172265, ⟨false, [0, 1, 2], [1, 0, 2], [1, 1, 1], [4, 4, 4]⟩),
  (1173127, ⟨false, [0, 1, 2], [0, 1, 2], [1, 1, 1], [1, 1, 4]⟩),
  (1173128, ⟨false, [0, 1, 2], [0, 1, 2], [1, 1, 1], [4, 1, 4]⟩),
  (1173752, ⟨false, [0, 1, 2], [0, 1, 2], [1, 1, 1], [1, 4, 4]⟩),
  (1173753, ⟨false, [0, 1, 2], [0, 1, 2], [1, 1, 1], [4, 4, 4]⟩),
  (1286561, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 1], [1, 1, 4]⟩),
  (1286594, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 4], [4, 4, 1]⟩),
  (1288917, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 4], [4, 4, 1]⟩),
  (1288988, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 1], [1, 1, 4]⟩),
  (1293042, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 4], [4, 4, 1]⟩),
  (1293113, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 1], [1, 1, 4]⟩),
  (1295436, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 1], [1, 1, 4]⟩),
  (1295469, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 4], [4, 4, 1]⟩),
  (1302314, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 1], [4, 1, 4]⟩),
  (1302341, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 4], [1, 4, 1]⟩),
  (1304918, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 4], [1, 4, 1]⟩),
  (1304987, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 1], [4, 1, 4]⟩),
  (1308293, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 4], [1, 4, 1]⟩),
  (1308362, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 1], [4, 1, 4]⟩),
  (1310939, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 1], [4, 1, 4]⟩),
  (1310966, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 4], [1, 4, 1]⟩),
  (1348557, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 1], [1, 1, 4]⟩),
  (1348598, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 4], [4, 4, 1]⟩),
  (1350913, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 4], [4, 4, 1]⟩),
  (1350992, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 1], [1, 1, 4]⟩),
  (1356038, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 4], [4, 4, 1]⟩),
  (1356117, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 1], [1, 1, 4]⟩),
  (1358432, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 1], [1, 1, 4]⟩),
  (1358473, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 4], [4, 4, 1]⟩),
  (1395308, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 1], [4, 1, 4]⟩),
  (1395347, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 4], [1, 4, 1]⟩),
  (1397912, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 4], [1, 4, 1]⟩),
  (1397993, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 1], [4, 1, 4]⟩),
  (1402787, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 4], [1, 4, 1]⟩),
  (1402868, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 1], [4, 1, 4]⟩),
  (1405433, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 1], [4, 1, 4]⟩),
  (1405472, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 4], [1, 4, 1]⟩),
  (1427322, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 1], [1, 4, 4]⟩),
  (1427333, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 4], [4, 1, 1]⟩),
  (1430918, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 4], [4, 1, 1]⟩),
  (1430987, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 1], [1, 4, 4]⟩),
  (1432293, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 4], [4, 1, 1]⟩),
  (1432362, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 1], [1, 4, 4]⟩),
  (1435947, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 1], [1, 4, 4]⟩),
  (1435958, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 4], [4, 1, 1]⟩),
  (1474073, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 1], [4, 4, 4]⟩),
  (1474082, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 4], [1, 1, 1]⟩),
  (1477917, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 4], [1, 1, 1]⟩),
  (1477988, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 1], [4, 4, 4]⟩),
  (1479042, ⟨true, [0, 1, 2], [0, 1, 2], [1, 1, 4], [1, 1, 1]⟩),
  (1479113, ⟨true, [0, 1, 2], [0, 1, 2], [1, 4, 1], [4, 4, 4]⟩),
  (1482948, ⟨true, [0, 1, 2], [0, 2, 1], [1, 1, 1], [4, 4, 4]⟩),
  (1482957, ⟨true, [0, 1, 2], [0, 2, 1], [1, 4, 4], [1, 1, 1]⟩),
  (1520316, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 1], [1, 4, 4]⟩),
  (1520339, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 4], [4, 1, 1]⟩),
  (1523912, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 4], [4, 1, 1]⟩),
  (1523993, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 1], [1, 4, 4]⟩),
  (1526787, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 4], [4, 1, 1]⟩),
  (1526868, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 1], [1, 4, 4]⟩),
  (1530441, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 1], [1, 4, 4]⟩),
  (1530464, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 4], [4, 1, 1]⟩),
  (1536069, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 1], [4, 4, 4]⟩),
  (1536086, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 4], [1, 1, 1]⟩),
  (1539913, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 4], [1, 1, 1]⟩),
  (1539992, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 1], [4, 4, 4]⟩),
  (1542038, ⟨true, [0, 1, 2], [1, 0, 2], [1, 1, 4], [1, 1, 1]⟩),
  (1542117, ⟨true, [0, 1, 2], [1, 0, 2], [1, 4, 1], [4, 4, 4]⟩),
  (1545944, ⟨true, [0, 1, 2], [2, 0, 1], [1, 1, 1], [4, 4, 4]⟩),
  (1545961, ⟨true, [0, 1, 2], [2, 0, 1], [1, 4, 4], [1, 1, 1]⟩),
  (1758072, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 4], [4, 4, 1]⟩),
  (1758083, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 1], [1, 1, 4]⟩),
  (1759064, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 4], [4, 4, 1]⟩),
  (1759091, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 1], [1, 1, 4]⟩),
  (1760439, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 4], [4, 4, 1]⟩),
  (1760466, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 1], [1, 1, 4]⟩),
  (1761447, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 4], [4, 4, 1]⟩),
  (1761458, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 1], [1, 1, 4]⟩),
  (1773323, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 4], [1, 4, 1]⟩),
  (1773332, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 1], [4, 1, 4]⟩),
  (1774811, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 4], [1, 4, 1]⟩),
  (1774844, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 1], [4, 1, 4]⟩),
  (1775936, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 4], [1, 4, 1]⟩),
  (1775969, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 1], [4, 1, 4]⟩),
  (1777448, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 4], [1, 4, 1]⟩),
  (1777457, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 1], [4, 1, 4]⟩),
  (1835319, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 4], [4, 1, 1]⟩),
  (1835336, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 1], [1, 4, 4]⟩),
  (1836807, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 4], [4, 1, 1]⟩),
  (1836848, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 1], [1, 4, 4]⟩),
  (1838932, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 4], [4, 1, 1]⟩),
  (1838973, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 1], [1, 4, 4]⟩),
  (1840444, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 4], [4, 1, 1]⟩),
  (1840461, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 1], [1, 4, 4]⟩),
  (1851066, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 4], [1, 1, 1]⟩),
  (1851089, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 1], [4, 4, 4]⟩),
  (1852058, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 4], [1, 1, 1]⟩),
  (1852097, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 1], [4, 4, 4]⟩),
  (1854933, ⟨true, [0, 1, 2], [1, 2, 0], [1, 4, 4], [1, 1, 1]⟩),
  (1854972, ⟨true, [0, 1, 2], [1, 2, 0], [1, 1, 1], [4, 4, 4]⟩),
  (1855941, ⟨true, [0, 1, 2], [2, 1, 0], [1, 4, 4], [1, 1, 1]⟩),
  (1855964, ⟨true, [0, 1, 2], [2, 1, 0], [1, 1, 1], [4, 4, 4]⟩)]
-- END wtab

def key (A : Fin 3 → Fin 3 → ZMod 5) : ℕ :=
  ∑ i : Fin 3, ∑ k : Fin 3, (A i k).val * 5 ^ (3 * (i : ℕ) + k)

def checkW (A : Fin 3 → Fin 3 → ZMod 5) (w : Wit) : Bool :=
  decide (∀ i k : Fin 3, A i k = toE w.e1 i * toE w.e2 k * w.M (toF3 w.p1 i) (toF3 w.p2 k)) &&
  decide (∀ i : Fin 3, (toE w.e1 i = 1 ∨ toE w.e1 i = -1) ∧ (toE w.e2 i = 1 ∨ toE w.e2 i = -1)) &&
  decide (∀ a b : Fin 3, toF3 w.p1 a = toF3 w.p1 b → a = b) &&
  decide (∀ a b : Fin 3, toF3 w.p2 a = toF3 w.p2 b → a = b)

def leafOK (A : Fin 3 → Fin 3 → ZMod 5) : Bool :=
  match wtab.lookup (key A) with
  | some w => checkW A w
  | none => false

set_option maxRecDepth 100000 in
/-- **The 240 matrices with `A Aᵀ = −1`**, each with its witness (kernel computation). -/
theorem rows_ok : ∀ a0 a1 a2 : ZMod 5, a0 * a0 + a1 * a1 + a2 * a2 = -1 →
    ∀ b0 b1 b2 : ZMod 5, b0 * b0 + b1 * b1 + b2 * b2 = -1 → a0 * b0 + a1 * b1 + a2 * b2 = 0 →
    ∀ c0 c1 c2 : ZMod 5, c0 * c0 + c1 * c1 + c2 * c2 = -1 → a0 * c0 + a1 * c1 + a2 * c2 = 0 →
      b0 * c0 + b1 * c1 + b2 * c2 = 0 →
      leafOK ![![a0, a1, a2], ![b0, b1, b2], ![c0, c1, c2]] = true := by
  decide +kernel

/-! ### The witness as a relabelling of `F₅⁶` -/

def sig6 (w : Wit) (l : Fin 6) : Fin 6 :=
  if h : (l : ℕ) < 3 then lo (toF3 w.p1 ⟨l, h⟩) else hi (toF3 w.p2 ⟨l - 3, by omega⟩)

def eps6 (w : Wit) (l : Fin 6) : ZMod 5 :=
  if h : (l : ℕ) < 3 then toE w.e1 ⟨l, h⟩ else toE w.e2 ⟨l - 3, by omega⟩

theorem sig6_lo (w : Wit) (i : Fin 3) : sig6 w (lo i) = lo (toF3 w.p1 i) := by
  have h : ((lo i : Fin 6) : ℕ) < 3 := i.2
  rw [sig6, dite_eq_left h]
  rfl

theorem sig6_hi (w : Wit) (k : Fin 3) : sig6 w (hi k) = hi (toF3 w.p2 k) := by
  have h : ¬ ((hi k : Fin 6) : ℕ) < 3 := by simp [hi]
  rw [sig6, dite_eq_right h]
  congr 2

theorem eps6_lo (w : Wit) (i : Fin 3) : eps6 w (lo i) = toE w.e1 i := by
  have h : ((lo i : Fin 6) : ℕ) < 3 := i.2
  rw [eps6, dite_eq_left h]
  rfl

theorem eps6_hi (w : Wit) (k : Fin 3) : eps6 w (hi k) = toE w.e2 k := by
  have h : ¬ ((hi k : Fin 6) : ℕ) < 3 := by simp [hi]
  rw [eps6, dite_eq_right h]
  congr 1

theorem checkW_spec {A : Fin 3 → Fin 3 → ZMod 5} {w : Wit} (h : checkW A w = true) :
    (∀ i k : Fin 3, A i k = toE w.e1 i * toE w.e2 k * w.M (toF3 w.p1 i) (toF3 w.p2 k)) ∧
    (∀ i : Fin 3, (toE w.e1 i = 1 ∨ toE w.e1 i = -1) ∧ (toE w.e2 i = 1 ∨ toE w.e2 i = -1)) ∧
    Function.Injective (toF3 w.p1) ∧ Function.Injective (toF3 w.p2) := by
  simp only [checkW, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, fun a b e => h.1.2 a b e, fun a b e => h.2 a b e⟩

theorem lo_inj : Function.Injective lo := fun a b h => by
  ext; have := congrArg Fin.val h; simpa [lo] using this

theorem hi_inj : Function.Injective hi := fun a b h => by
  ext; have := congrArg Fin.val h; simp [hi] at this; omega

theorem sig6_inj {w : Wit} (h1 : Function.Injective (toF3 w.p1))
    (h2 : Function.Injective (toF3 w.p2)) : Function.Injective (sig6 w) := by
  intro a b hab
  have ha : (∃ i, a = lo i) ∨ (∃ k, a = hi k) := by
    by_cases h : (a : ℕ) < 3
    · exact Or.inl ⟨⟨a, h⟩, rfl⟩
    · exact Or.inr ⟨⟨a - 3, by omega⟩, by ext; simp [hi]; omega⟩
  have hb : (∃ i, b = lo i) ∨ (∃ k, b = hi k) := by
    by_cases h : (b : ℕ) < 3
    · exact Or.inl ⟨⟨b, h⟩, rfl⟩
    · exact Or.inr ⟨⟨b - 3, by omega⟩, by ext; simp [hi]; omega⟩
  rcases ha with ⟨i, rfl⟩ | ⟨k, rfl⟩ <;> rcases hb with ⟨j, rfl⟩ | ⟨m, rfl⟩ <;>
    simp only [sig6_lo, sig6_hi] at hab
  · rw [h1 (lo_inj hab)]
  · exact absurd (congrArg Fin.val hab) (by simp [lo, hi]; omega)
  · exact absurd (congrArg Fin.val hab) (by simp [lo, hi]; omega)
  · rw [h2 (hi_inj hab)]

theorem eps6_sign {w : Wit}
    (h : ∀ i : Fin 3, (toE w.e1 i = 1 ∨ toE w.e1 i = -1) ∧ (toE w.e2 i = 1 ∨ toE w.e2 i = -1)) :
    Sign (eps6 w) := by
  intro l
  by_cases hl : (l : ℕ) < 3
  · have : l = lo ⟨l, hl⟩ := rfl
    rw [this, eps6_lo]; exact (h _).1
  · have : l = hi ⟨l - 3, by omega⟩ := by ext; simp [hi]; omega
    rw [this, eps6_hi]; exact (h _).2

/-- **The witness maps the graph of `M` onto the graph of `A`.** -/
theorem witness_graph {A : Fin 3 → Fin 3 → ZMod 5} {w : Wit} (hw : checkW A w = true) (y : V6) :
    InGraph w.M y ↔ InGraph A (rl (sig6 w) (eps6 w) y) := by
  obtain ⟨hrel, hsg, hp1, hp2⟩ := checkW_spec hw
  have he1 : Sign (toE w.e1) := fun i => (hsg i).1
  have he2 : Sign (toE w.e2) := fun i => (hsg i).2
  have hb1 := Finite.injective_iff_bijective.1 hp1
  have hb2 := Finite.injective_iff_bijective.1 hp2
  -- the common sum
  have hsum : ∀ k, ∑ i, rl (sig6 w) (eps6 w) y (lo i) * A i k =
      toE w.e2 k * ∑ j, y (lo j) * w.M j (toF3 w.p2 k) := by
    intro k
    have : ∀ i, rl (sig6 w) (eps6 w) y (lo i) * A i k =
        toE w.e2 k * (y (lo (toF3 w.p1 i)) * w.M (toF3 w.p1 i) (toF3 w.p2 k)) := fun i => by
      rw [rl_apply, eps6_lo, sig6_lo, hrel]
      have := sign_sq he1 i
      linear_combination (y (lo (toF3 w.p1 i)) * toE w.e2 k * w.M (toF3 w.p1 i) (toF3 w.p2 k)) * this
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum]
    congr 1
    exact hb1.sum_comp (fun j => y (lo j) * w.M j (toF3 w.p2 k))
  constructor
  · intro hM k
    rw [hsum, rl_apply, eps6_hi, sig6_hi, hM]
  · intro hA k'
    obtain ⟨k, rfl⟩ := hb2.2 k'
    have h := hA k
    rw [hsum, rl_apply, eps6_hi, sig6_hi] at h
    have := congrArg (toE w.e2 k * ·) h
    simp only [← mul_assoc, sign_sq he2, one_mul] at this
    exact this

/-! ### The classification -/

/-- **Every Lagrangian of `F₅⁶` is, after a signed permutation, the graph of `AX` or of `AE`.** -/
theorem classify {C : AddSubgroup V6} (hC : Lagr C) :
    ∃ (π : Fin 6 → Fin 6) (ε : Fin 6 → ZMod 5), Function.Injective π ∧ Sign ε ∧
      ((∀ y, rl π ε y ∈ C ↔ InGraph AX y) ∨ (∀ y, rl π ε y ∈ C ↔ InGraph AE y)) := by
  obtain ⟨l, hl, hgood⟩ := good_perm hC
  have hπ := perm10_inj l hl
  have h1 : Sign (fun _ : Fin 6 => (1 : ZMod 5)) := fun _ => Or.inl rfl
  have hL := hC.comap hπ h1
  obtain ⟨A, hrow, hA⟩ := graph_form hL (fun y hy h0 => half_lo hC hπ hgood hy h0)
    (fun y hy h0 => half_hi hC hπ hgood hy h0)
  have hleaf : leafOK A = true := by
    have e : A = ![![A 0 0, A 0 1, A 0 2], ![A 1 0, A 1 1, A 1 2], ![A 2 0, A 2 1, A 2 2]] := by
      funext i k; fin_cases i <;> fin_cases k <;> rfl
    have r : ∀ i j, A i 0 * A j 0 + A i 1 * A j 1 + A i 2 * A j 2 = if i = j then -1 else 0 :=
      fun i j => by rw [← hrow i j, Fin.sum_univ_three]
    rw [e]
    exact rows_ok _ _ _ (by simpa using r 0 0) _ _ _ (by simpa using r 1 1) (by simpa using r 0 1)
      _ _ _ (by simpa using r 2 2) (by simpa using r 0 2) (by simpa using r 1 2)
  obtain ⟨w, hw⟩ : ∃ w, checkW A w = true := by
    unfold leafOK at hleaf
    cases h : wtab.lookup (key A) with
    | none => rw [h] at hleaf; exact absurd hleaf Bool.false_ne_true
    | some w => rw [h] at hleaf; exact ⟨w, hleaf⟩
  obtain ⟨_, hsg, hp1, hp2⟩ := checkW_spec hw
  have hkey : ∀ z, rl (sig6 w ∘ toF l) (fun i => 1 * eps6 w (toF l i)) z ∈ C ↔ InGraph w.M z := by
    intro z
    rw [← rl_rl, ← AddSubgroup.mem_comap, hA]
    exact (witness_graph hw z).symm
  refine ⟨sig6 w ∘ toF l, fun i => 1 * eps6 w (toF l i), (sig6_inj hp1 hp2).comp hπ,
    fun i => by simp only [one_mul]; exact eps6_sign hsg _, ?_⟩
  cases hX : w.isA
  · right; intro z; rw [hkey]; simp only [Wit.M, hX]; rfl
  · left; intro z; rw [hkey]; simp only [Wit.M, hX]; rfl

end SRG88O5O11.GlueCode
