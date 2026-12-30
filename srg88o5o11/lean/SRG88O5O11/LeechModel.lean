import SRG88O5O11.LeechRelabel
import Mathlib.Tactic.LinearCombination

/-!
# The Leech lattice with `ζ`: the explicit model

Part A (this section): the table of the 40 words of full weight of `graph AX` (each with a code-preserving signed
permutation sending it to `λ · α_rep`, `α_rep = (1, 1, 2, 1, 3, 3)`), checked by the kernel
(`table_ok`; data from `tools/srg88/leech/blocks/alpha_table.py`), and the code preservation lemma.
-/

namespace SRG88O5O11.LeechStruct

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.GlueCode SRG88O5O11.BlockGlue

/-- A list of six numbers as a vector of `F₅⁶`. -/
def toZ6 (l : List ℕ) (i : Fin 6) : ZMod 5 := ((l.getD i 0 : ℕ) : ZMod 5)

/-- `α_rep`. -/
def alphaRep : V6 := toZ6 [1, 1, 2, 1, 3, 3]

/-- The graph word with first coordinates `a`. -/
def word (a0 a1 a2 : ZMod 5) : V6 :=
  fun b => if (b : ℕ) = 0 then a0 else if (b : ℕ) = 1 then a1 else if (b : ℕ) = 2 then a2
    else a0 * AX 0 ⟨b - 3, by omega⟩ + a1 * AX 1 ⟨b - 3, by omega⟩ + a2 * AX 2 ⟨b - 3, by omega⟩

structure AEntry where
  pi : List ℕ
  eps : List ℕ
  pinv : List ℕ
  einv : List ℕ
  lam : ℕ

/-- The table (`alpha_table.py`). -/
def atable : List AEntry := [⟨[0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], 1⟩,
  ⟨[0, 1, 3, 2, 5, 4], [1, 1, 4, 4, 4, 4], [0, 1, 3, 2, 5, 4], [1, 1, 4, 4, 4, 4], 1⟩,
  ⟨[0, 2, 3, 5, 4, 1], [1, 1, 1, 4, 4, 4], [0, 5, 1, 2, 4, 3], [1, 4, 1, 1, 4, 4], 1⟩,
  ⟨[0, 4, 2, 5, 1, 3], [1, 4, 1, 1, 4, 1], [0, 4, 2, 5, 1, 3], [1, 4, 1, 1, 4, 1], 1⟩,
  ⟨[0, 3, 2, 4, 5, 1], [1, 4, 4, 1, 1, 4], [0, 5, 2, 1, 3, 4], [1, 4, 4, 4, 1, 1], 1⟩,
  ⟨[0, 2, 5, 3, 1, 4], [1, 1, 1, 4, 1, 1], [0, 4, 1, 3, 5, 2], [1, 1, 1, 4, 1, 1], 1⟩,
  ⟨[0, 3, 1, 5, 2, 4], [1, 1, 4, 1, 1, 4], [0, 2, 4, 1, 5, 3], [1, 4, 1, 1, 4, 1], 1⟩,
  ⟨[0, 2, 1, 4, 3, 5], [1, 4, 4, 4, 4, 1], [0, 2, 1, 4, 3, 5], [1, 4, 4, 4, 4, 1], 1⟩,
  ⟨[0, 1, 5, 4, 2, 3], [1, 4, 1, 1, 4, 4], [0, 1, 4, 5, 3, 2], [1, 4, 4, 4, 1, 1], 1⟩,
  ⟨[0, 1, 4, 5, 3, 2], [1, 4, 4, 4, 1, 1], [0, 1, 5, 4, 2, 3], [1, 4, 1, 1, 4, 4], 1⟩,
  ⟨[0, 3, 1, 5, 2, 4], [1, 1, 4, 1, 1, 4], [0, 2, 4, 1, 5, 3], [1, 4, 1, 1, 4, 1], 2⟩,
  ⟨[0, 2, 5, 3, 1, 4], [1, 1, 1, 4, 1, 1], [0, 4, 1, 3, 5, 2], [1, 1, 1, 4, 1, 1], 2⟩,
  ⟨[0, 2, 1, 4, 3, 5], [1, 4, 4, 4, 4, 1], [0, 2, 1, 4, 3, 5], [1, 4, 4, 4, 4, 1], 2⟩,
  ⟨[0, 1, 3, 2, 5, 4], [1, 1, 4, 4, 4, 4], [0, 1, 3, 2, 5, 4], [1, 1, 4, 4, 4, 4], 2⟩,
  ⟨[0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], 2⟩,
  ⟨[0, 1, 4, 5, 3, 2], [1, 4, 4, 4, 1, 1], [0, 1, 5, 4, 2, 3], [1, 4, 1, 1, 4, 4], 2⟩,
  ⟨[0, 1, 5, 4, 2, 3], [1, 4, 1, 1, 4, 4], [0, 1, 4, 5, 3, 2], [1, 4, 4, 4, 1, 1], 2⟩,
  ⟨[0, 3, 2, 4, 5, 1], [1, 4, 4, 1, 1, 4], [0, 5, 2, 1, 3, 4], [1, 4, 4, 4, 1, 1], 2⟩,
  ⟨[0, 2, 3, 5, 4, 1], [1, 1, 1, 4, 4, 4], [0, 5, 1, 2, 4, 3], [1, 4, 1, 1, 4, 4], 2⟩,
  ⟨[0, 4, 2, 5, 1, 3], [1, 4, 1, 1, 4, 1], [0, 4, 2, 5, 1, 3], [1, 4, 1, 1, 4, 1], 2⟩,
  ⟨[0, 4, 2, 5, 1, 3], [1, 4, 1, 1, 4, 1], [0, 4, 2, 5, 1, 3], [1, 4, 1, 1, 4, 1], 3⟩,
  ⟨[0, 2, 3, 5, 4, 1], [1, 1, 1, 4, 4, 4], [0, 5, 1, 2, 4, 3], [1, 4, 1, 1, 4, 4], 3⟩,
  ⟨[0, 3, 2, 4, 5, 1], [1, 4, 4, 1, 1, 4], [0, 5, 2, 1, 3, 4], [1, 4, 4, 4, 1, 1], 3⟩,
  ⟨[0, 1, 5, 4, 2, 3], [1, 4, 1, 1, 4, 4], [0, 1, 4, 5, 3, 2], [1, 4, 4, 4, 1, 1], 3⟩,
  ⟨[0, 1, 4, 5, 3, 2], [1, 4, 4, 4, 1, 1], [0, 1, 5, 4, 2, 3], [1, 4, 1, 1, 4, 4], 3⟩,
  ⟨[0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], 3⟩,
  ⟨[0, 1, 3, 2, 5, 4], [1, 1, 4, 4, 4, 4], [0, 1, 3, 2, 5, 4], [1, 1, 4, 4, 4, 4], 3⟩,
  ⟨[0, 2, 1, 4, 3, 5], [1, 4, 4, 4, 4, 1], [0, 2, 1, 4, 3, 5], [1, 4, 4, 4, 4, 1], 3⟩,
  ⟨[0, 2, 5, 3, 1, 4], [1, 1, 1, 4, 1, 1], [0, 4, 1, 3, 5, 2], [1, 1, 1, 4, 1, 1], 3⟩,
  ⟨[0, 3, 1, 5, 2, 4], [1, 1, 4, 1, 1, 4], [0, 2, 4, 1, 5, 3], [1, 4, 1, 1, 4, 1], 3⟩,
  ⟨[0, 1, 4, 5, 3, 2], [1, 4, 4, 4, 1, 1], [0, 1, 5, 4, 2, 3], [1, 4, 1, 1, 4, 4], 4⟩,
  ⟨[0, 1, 5, 4, 2, 3], [1, 4, 1, 1, 4, 4], [0, 1, 4, 5, 3, 2], [1, 4, 4, 4, 1, 1], 4⟩,
  ⟨[0, 2, 1, 4, 3, 5], [1, 4, 4, 4, 4, 1], [0, 2, 1, 4, 3, 5], [1, 4, 4, 4, 4, 1], 4⟩,
  ⟨[0, 3, 1, 5, 2, 4], [1, 1, 4, 1, 1, 4], [0, 2, 4, 1, 5, 3], [1, 4, 1, 1, 4, 1], 4⟩,
  ⟨[0, 2, 5, 3, 1, 4], [1, 1, 1, 4, 1, 1], [0, 4, 1, 3, 5, 2], [1, 1, 1, 4, 1, 1], 4⟩,
  ⟨[0, 3, 2, 4, 5, 1], [1, 4, 4, 1, 1, 4], [0, 5, 2, 1, 3, 4], [1, 4, 4, 4, 1, 1], 4⟩,
  ⟨[0, 4, 2, 5, 1, 3], [1, 4, 1, 1, 4, 1], [0, 4, 2, 5, 1, 3], [1, 4, 1, 1, 4, 1], 4⟩,
  ⟨[0, 2, 3, 5, 4, 1], [1, 1, 1, 4, 4, 4], [0, 5, 1, 2, 4, 3], [1, 4, 1, 1, 4, 4], 4⟩,
  ⟨[0, 1, 3, 2, 5, 4], [1, 1, 4, 4, 4, 4], [0, 1, 3, 2, 5, 4], [1, 1, 4, 4, 4, 4], 4⟩,
  ⟨[0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5], [1, 1, 1, 1, 1, 1], 4⟩]

instance decInGraph (M : Fin 3 → Fin 3 → ZMod 5) (x : V6) : Decidable (InGraph M x) :=
  inferInstanceAs (Decidable (∀ k, x (hi k) = ∑ i, x (lo i) * M i k))

/-- The checks of one entry for the word `x`. -/
def entryOK (x : V6) (e : AEntry) : Bool :=
  decide (∀ b : Fin 6, rl (toF e.pi) (toZ6 e.eps) x b = (e.lam : ZMod 5) * alphaRep b) &&
  decide ((e.lam : ZMod 5) ≠ 0) &&
  decide (∀ b : Fin 6, toF e.pi (toF e.pinv b) = b) &&
  decide (∀ b : Fin 6, toZ6 e.einv b * toZ6 e.eps (toF e.pinv b) = 1) &&
  decide (∀ b : Fin 6, (toZ6 e.eps b = 1 ∨ toZ6 e.eps b = -1) ∧ (toZ6 e.einv b = 1 ∨ toZ6 e.einv b = -1)) &&
  decide (∀ i : Fin 3, InGraph AX (rl (toF e.pi) (toZ6 e.eps) (gen AX i))) &&
  decide (∀ i : Fin 3, InGraph AX (rl (toF e.pinv) (toZ6 e.einv) (gen AX i)))

set_option maxRecDepth 100000 in
/-- **Every word of full weight has an entry.** -/
theorem table_ok : ∀ a0 a1 a2 : ZMod 5, (∀ b : Fin 6, word a0 a1 a2 b ≠ 0) →
    atable.any (entryOK (word a0 a1 a2)) = true := by
  decide +kernel

/-! ### Code preservation -/

theorem graph_add {M : Fin 3 → Fin 3 → ZMod 5} {x y : V6} (hx : InGraph M x) (hy : InGraph M y) :
    InGraph M (x + y) := by
  intro k; simp only [Pi.add_apply, hx k, hy k, add_mul, Finset.sum_add_distrib]

theorem graph_smul {M : Fin 3 → Fin 3 → ZMod 5} (c : ZMod 5) {x : V6} (hx : InGraph M x) :
    InGraph M (c • x) := by
  intro k; simp only [Pi.smul_apply, smul_eq_mul, hx k, Finset.mul_sum, mul_assoc]

theorem graph_sum {M : Fin 3 → Fin 3 → ZMod 5} (c : Fin 3 → ZMod 5) {x : Fin 3 → V6}
    (hx : ∀ i, InGraph M (x i)) : InGraph M (∑ i, c i • x i) := by
  rw [Fin.sum_univ_three]
  exact graph_add (graph_add (graph_smul _ (hx 0)) (graph_smul _ (hx 1))) (graph_smul _ (hx 2))

theorem rl_smul (π : Fin 6 → Fin 6) (ε : Fin 6 → ZMod 5) (c : ZMod 5) (x : V6) :
    rl π ε (c • x) = c • rl π ε x := by
  funext b; simp only [rl_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem code_fwd {M : Fin 3 → Fin 3 → ZMod 5} {π : Fin 6 → Fin 6} {ε : Fin 6 → ZMod 5}
    (hg : ∀ i, InGraph M (rl π ε (gen M i))) {y : V6} (hy : InGraph M y) : InGraph M (rl π ε y) := by
  rw [graph_eq hy, map_sum]
  simp only [rl_smul]
  exact graph_sum _ hg

theorem code_pres {M : Fin 3 → Fin 3 → ZMod 5} {π π' : Fin 6 → Fin 6} {ε ε' : Fin 6 → ZMod 5}
    (hg : ∀ i, InGraph M (rl π ε (gen M i))) (hg' : ∀ i, InGraph M (rl π' ε' (gen M i)))
    (hinv : ∀ y, rl π' ε' (rl π ε y) = y) : ∀ y, InGraph M y ↔ InGraph M (rl π ε y) := by
  intro y
  exact ⟨code_fwd hg, fun h => by rw [← hinv y]; exact code_fwd hg' h⟩

/-- The relations `x ⊥ gen i` force `x ∈ graph AX` (self-duality of the `[6, 3, 4]` code). -/
theorem selfdual_AX_core : ∀ x3 x4 x5 : ZMod 5,
    InGraph AX (fun b => if (b : ℕ) = 0 then -(AX 0 0 * x3 + AX 0 1 * x4 + AX 0 2 * x5)
      else if (b : ℕ) = 1 then -(AX 1 0 * x3 + AX 1 1 * x4 + AX 1 2 * x5)
      else if (b : ℕ) = 2 then -(AX 2 0 * x3 + AX 2 1 * x4 + AX 2 2 * x5)
      else if (b : ℕ) = 3 then x3 else if (b : ℕ) = 4 then x4 else x5) := by
  decide

theorem selfdual_AX (x : V6) (hx : ∀ i : Fin 3, ∑ b, gen AX i b * x b = 0) : InGraph AX x := by
  have e0 : x 0 = -(AX 0 0 * x 3 + AX 0 1 * x 4 + AX 0 2 * x 5) := by
    have := hx 0; rw [Fin.sum_univ_six] at this
    simp [gen, AX, toM, mX] at this ⊢; linear_combination this
  have e1 : x 1 = -(AX 1 0 * x 3 + AX 1 1 * x 4 + AX 1 2 * x 5) := by
    have := hx 1; rw [Fin.sum_univ_six] at this
    simp [gen, AX, toM, mX] at this ⊢; linear_combination this
  have e2 : x 2 = -(AX 2 0 * x 3 + AX 2 1 * x 4 + AX 2 2 * x 5) := by
    have := hx 2; rw [Fin.sum_univ_six] at this
    simp [gen, AX, toM, mX] at this ⊢; linear_combination this
  have hx' : x = fun b : Fin 6 => if (b : ℕ) = 0 then -(AX 0 0 * x 3 + AX 0 1 * x 4 + AX 0 2 * x 5)
      else if (b : ℕ) = 1 then -(AX 1 0 * x 3 + AX 1 1 * x 4 + AX 1 2 * x 5)
      else if (b : ℕ) = 2 then -(AX 2 0 * x 3 + AX 2 1 * x 4 + AX 2 2 * x 5)
      else if (b : ℕ) = 3 then x 3 else if (b : ℕ) = 4 then x 4 else x 5 := by
    funext b
    fin_cases b
    · exact e0
    · exact e1
    · exact e2
    · rfl
    · rfl
    · rfl
  rw [hx']
  exact selfdual_AX_core _ _ _

/-! ### The Leech setting: common facts -/

section Setting

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {ζ : E ≃ₗ[ℚ] E}
  {L N Λ : Submodule ℤ E} {v u : E}
  (hroot : ∀ x ∈ L, B x x ≠ 2) (P : SRG88O5O11.NeighborPair.Pair B N L Λ v u) (hzN : IsZeta B N ζ)
  (hu1 : ∀ g ∈ N, ∃ n : ℤ, B u (ζ g - g) = n) (hinL : ∀ g ∈ N, (∃ n : ℤ, B u g = n) → g ∈ L)
  {r : Fin 6 → E} (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)

include P in
theorem fiveB {g : E} (hg : g ∈ N) : ∃ n : ℤ, 5 * B u g = n := by
  have h5 : (5 : ℤ) • u ∈ N := P.lamN P.w5
  obtain ⟨n, hn⟩ := P.hN.int_of_mem h5 hg
  exact ⟨n, by rw [← hn, IntegralLattices.EvenExtension.bilin_zsmul_left]; push_cast; ring⟩

include hroot hinL hr in
/-- `αₐ = 5 B(u, rₐ)` is not divisible by 5 (else `rₐ ∈ L` would be a root). -/
theorem alpha_nz (a : Fin 6) {n : ℤ} (hn : 5 * B u (r a) = n) : ¬ (5 : ℤ) ∣ n := by
  rintro ⟨q, rfl⟩
  apply hroot (r a) (hinL _ (hr a).mem ⟨q, by push_cast at hn; linarith⟩) (hr a).norm

include P hzN hu1 hr ho in
/-- The relations `Σ_a gen(i)_a αₐ ≡ 0`. -/
theorem alpha_rel {M : Fin 3 → Fin 3 → ZMod 5}
    (hM : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph M (kap B ζ r g)) (i : Fin 3) (α : Fin 6 → ℤ)
    (hα : ∀ a, 5 * B u (r a) = α a) : (5 : ℤ) ∣ ∑ a, ((gen M i a).val : ℤ) * α a := by
  have homN : om ζ r M i ∈ N := (hM _).2 ⟨om_int P.hN hzN hr ho M i, by
    rw [om_kap P.hN hzN hr ho]; exact gen_graph M i⟩
  obtain ⟨n, hn⟩ := hu1 _ homN
  have e := om_sub_zeta P.hN hzN hr ho M i
  refine ⟨-n, ?_⟩
  have h1 : B u (om ζ r M i - ζ (om ζ r M i)) = -n := by
    rw [show om ζ r M i - ζ (om ζ r M i) = -(ζ (om ζ r M i) - om ζ r M i) by abel, map_neg, hn]
  rw [e, map_sum] at h1
  simp only [IntegralLattices.EvenExtension.bilin_zsmul_right] at h1
  have : ((∑ a, ((gen M i a).val : ℤ) * α a : ℤ) : ℚ) = ((5 * -n : ℤ) : ℚ) := by
    push_cast; simp only [← hα]
    rw [show (5 : ℚ) * -(n : ℚ) = 5 * ∑ a, ((gen M i a).val : ℚ) * B u (r a) by rw [← h1]; push_cast; ring]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; ring
  exact_mod_cast this

end Setting

/-! ### No `E₈³` -/

/-- Block 3 of the five glue roots. -/
def c3E (t : Fin 5) : List ℤ :=
  [[-2, -1, 0, 0], [-2, -2, -1, 0], [-2, -2, -2, -1], [-2, -1, -1, 0], [-2, -2, -1, -1]].getD t []

/-- The coefficients of the glue root `ω₀ + Σ c ζʲ r_a` (blocks 0 and 3). -/
def ctE (t : Fin 5) (p : Fin 6 × Fin 4) : ℤ :=
  if (p.1 : ℕ) = 0 then -1 else if (p.1 : ℕ) = 3 then (c3E t).getD p.2 0 else 0

/-- Its coordinates. -/
def psiE (t : Fin 5) (p : Fin 6 × Fin 4) : ℤ :=
  (if p.2 = 0 then ((gen AE 0 p.1).val : ℤ) else 0) + ∑ j : Fin 4, ctE t (p.1, j) * cart j p.2

theorem psiE_norm : ∀ t : Fin 5,
    ∑ a : Fin 6, ∑ j : Fin 4, (∑ i : Fin 4, adjM j i * psiE t (a, i)) * psiE t (a, j) = 10 := by
  decide +kernel

theorem ctE_sums : ∀ t : Fin 5, (∑ j : Fin 4, ctE t (0, j) = -4) ∧
    (∀ a : Fin 6, (a : ℕ) ≠ 0 → (a : ℕ) ≠ 3 → ∑ j : Fin 4, ctE t (a, j) = 0) ∧
    ((-4 + 2 * ∑ j : Fin 4, ctE t (3, j)) - (t : ℤ)) % 5 = 0 := by
  decide +kernel

theorem gen_AE0 : ∀ a : Fin 6, ((gen AE 0 a).val : ℤ) =
    if (a : ℕ) = 0 then 1 else if (a : ℕ) = 3 then 2 else 0 := by decide

theorem exists_t : ∀ a w : ZMod 5, a ≠ 0 → ∃ t : Fin 5, w + ((t : ℕ) : ZMod 5) * a = 0 := by decide

section NoE

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {ζ : E ≃ₗ[ℚ] E}
  {L N Λ : Submodule ℤ E} {v u : E}
  (hroot : ∀ x ∈ L, B x x ≠ 2) (P : SRG88O5O11.NeighborPair.Pair B N L Λ v u) (hzN : IsZeta B N ζ)
  (hu1 : ∀ g ∈ N, ∃ n : ℤ, B u (ζ g - g) = n) (hinL : ∀ g ∈ N, (∃ n : ℤ, B u g = n) → g ∈ L)
  {r : Fin 6 → E} (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)
include hroot P hzN hu1 hinL hr ho

/-- **The neighbour of the Leech lattice is not of type `E₈³`.** -/
theorem no_E (hM : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph AE (kap B ζ r g)) : False := by
  classical
  choose α hα using fun a => fiveB P (hr a).mem
  have hnz := fun a => alpha_nz hroot hinL hr a (hα a)
  have hrel := alpha_rel P hzN hu1 hr ho hM 0 α hα
  simp only [Fin.sum_univ_six, gen_AE0] at hrel
  norm_num at hrel
  -- `α₀ + 2 α₃ ≡ 0`
  have homN : om ζ r AE 0 ∈ N := (hM _).2 ⟨om_int P.hN hzN hr ho AE 0, by
    rw [om_kap P.hN hzN hr ho]; exact gen_graph AE 0⟩
  obtain ⟨w, hw⟩ := fiveB P homN
  have ha0 : ((α 0 : ℤ) : ZMod 5) ≠ 0 := fun e =>
    hnz 0 (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 e)
  obtain ⟨t, ht⟩ := exists_t _ (w : ZMod 5) ha0
  set ρ := om ζ r AE 0 + comb ζ r (fun p => (ctE t p : ℚ)) with hρ
  have hρN : ρ ∈ N := N.add_mem homN (comb_mem hzN hr _)
  -- `5 B(u, ρ) ≡ w + t α₀ ≡ 0`
  obtain ⟨t', ht'⟩ := B_comb_mod hzN hr hu1 (fun p => ctE t p)
  obtain ⟨s0, s1, s2⟩ := ctE_sums t
  have h5 : ∃ n : ℤ, B u ρ = n := by
    have z1 := s1 1 (by decide) (by decide); have z2 := s1 2 (by decide) (by decide)
    have z4 := s1 4 (by decide) (by decide); have z5 := s1 5 (by decide) (by decide)
    obtain ⟨s3, hs3⟩ : ∃ s3, ∑ j : Fin 4, ctE t (3, j) = s3 := ⟨_, rfl⟩
    rw [hs3] at s2
    have e : 5 * B u ρ = w + (-4) * α 0 + s3 * α 3 + 5 * t' := by
      have h1 : B u ρ = B u (om ζ r AE 0) + B u (comb ζ r (fun p => (ctE t p : ℚ))) := by
        rw [hρ, map_add]
      rw [h1, ht', Fin.sum_univ_six, s0, z1, z2, z4, z5, hs3]
      have a0 := hα 0; have a3 := hα 3
      simp only [Int.cast_zero, zero_mul, add_zero]
      push_cast
      linear_combination hw + (-4 : ℚ) * a0 + (s3 : ℚ) * a3
    have hdiv : (5 : ℤ) ∣ w + (-4) * α 0 + s3 * α 3 := by
      have h1 : ((w + (-4) * α 0 + s3 * α 3 : ℤ) : ZMod 5) = 0 := by
        obtain ⟨q, hq⟩ := hrel
        have hq' : ((α 0 + 2 * α 3 : ℤ) : ZMod 5) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨q, by rw [hq]; norm_num⟩
        have hs : (((-4 + 2 * s3) - ((t : ℕ) : ℤ) : ℤ) : ZMod 5) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.dvd_of_emod_eq_zero s2
        have h5 : (5 : ZMod 5) = 0 := by decide
        push_cast at hq' hs ⊢
        linear_combination ht + (α 0 : ZMod 5) * hs + 3 * (s3 : ZMod 5) * hq' -
          (s3 : ZMod 5) * ((α 0 : ZMod 5) + (α 3 : ZMod 5)) * h5
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 h1
    obtain ⟨q, hq⟩ := hdiv
    refine ⟨q + t', ?_⟩
    have : (w : ℚ) + (-4) * α 0 + s3 * α 3 = 5 * q := by exact_mod_cast hq
    push_cast
    linarith
  have hρL := hinL ρ hρN h5
  -- `B(ρ, ρ) = 2`
  have hpsi : ∀ p, psi B ζ r ρ p = (psiE t p : ℚ) := by
    intro p
    simp only [hρ, psi, map_add, LinearMap.add_apply]
    have e1 := congrFun (om_psi P.hN hzN hr ho AE 0) p
    have e2 := B_comb_vv hzN P.hN.2.1 hr ho (fun p => (ctE t p : ℚ)) p
    simp only [psi] at e1
    rw [e1, e2]
    simp only [psiE, omPsi]
    push_cast
    rfl
  have hnorm := form P.hN hzN hr ho ρ ρ
  simp only [hpsi] at hnorm
  have h10 := psiE_norm t
  have : (5 : ℚ) * B ρ ρ = 10 := by
    rw [hnorm]; exact_mod_cast h10
  exact hroot ρ hρL (by linarith)

end NoE

/-! ### Iterated shifts -/

section Shift

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {ζ : E ≃ₗ[ℚ] E}
  {N : Submodule ℤ E} {u : E} (hN : PositiveEvenUnimodular B N 24) (hzN : IsZeta B N ζ)
  (hu1 : ∀ g ∈ N, ∃ n : ℤ, B u (ζ g - g) = n)
include hN hzN hu1

/-- **`k` shifts of block `a`.** -/
theorem shift_iter {M : Fin 3 → Fin 3 → ZMod 5} (a : Fin 6) (k : ℕ) {r : Fin 6 → E}
    (hr : ∀ b, IsBlock B N ζ (r b)) (ho : Orth B ζ r)
    (hM : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph M (kap B ζ r g)) :
    let r' := (shRel ζ · a)^[k] r
    (∀ b, IsBlock B N ζ (r' b)) ∧ Orth B ζ r' ∧
      (∀ g, g ∈ N ↔ IntPsi B ζ r' g ∧ InGraph M (kap B ζ r' g)) ∧
      (∀ b, ∃ n : ℤ, B u (r' b) = B u (r b) + n) ∧
      (∀ i, ∃ n : ℤ, B u (om ζ r' M i) =
        B u (om ζ r M i) - (k * (gen M i a).val : ℕ) * B u (r a) + n) := by
  induction k with
  | zero => exact ⟨hr, ho, hM, fun b => ⟨0, by simp⟩, fun i => ⟨0, by simp⟩⟩
  | succ k ih =>
    obtain ⟨hr', ho', hM', hb', hom'⟩ := ih
    simp only [Function.iterate_succ_apply']
    set r' := (shRel ζ · a)^[k] r with hr'def
    refine ⟨shRel_block hzN hr' a, shRel_orth hN hzN ho' a, shRel_model hzN a hM', ?_, ?_⟩
    · intro b
      obtain ⟨n, hn⟩ := hb' b
      by_cases hba : b = a
      · subst hba
        simp only [shRel, Function.update_self]
        obtain ⟨m, hm⟩ := hu1 _ (hr' b).mem
        refine ⟨n + m, ?_⟩
        have : B u (ζ (r' b)) = B u (r' b) + m := by rw [← hm, map_sub]; ring
        rw [this, hn]; push_cast; ring
      · simp only [shRel, Function.update_of_ne hba]; exact ⟨n, hn⟩
    · intro i
      obtain ⟨n, hn⟩ := hom' i
      obtain ⟨m, hm⟩ := hb' a
      rw [shRel_om hN hzN hr' ho' a M i, map_sub, IntegralLattices.EvenExtension.bilin_zsmul_right, hn, hm]
      refine ⟨n - ((gen M i a).val : ℤ) * m, ?_⟩
      push_cast; ring

end Shift

/-! ### The representative vector -/

/-- `5 ψ(ρ_rep)` (`tools/srg88/leech/blocks/struct_data.py`). -/
def psi5L : List ℤ := [-9, 1, 1, 1, -4, 1, 1, 1, -3, 2, -3, 2, 1, 1, 1, 1, 3, -2, -2, 3, -2, 3, -2, -2]

def psi5 (p : Fin 6 × Fin 4) : ℤ := psi5L.getD (4 * (p.1 : ℕ) + p.2) 0

/-- `ψ(ρ_rep)`. -/
def psiRep (p : Fin 6 × Fin 4) : ℚ := (psi5 p : ℚ) / 5

def alphaRepZ (a : Fin 6) : ℤ := [1, 1, 2, 1, 3, 3].getD a 0

def omPsiZ (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) (p : Fin 6 × Fin 4) : ℤ :=
  if p.2 = 0 then ((gen M i p.1).val : ℤ) else 0

theorem psi5_norm :
    ∑ a : Fin 6, ∑ j : Fin 4, (∑ k : Fin 4, adjM j k * psi5 (a, k)) * psi5 (a, j) = 500 := by
  decide +kernel

theorem psi5_om : ∀ i : Fin 3,
    (∑ a : Fin 6, ∑ j : Fin 4, (∑ k : Fin 4, adjM j k * psi5 (a, k)) * omPsiZ AX i (a, j)) % 25 = 0 := by
  decide +kernel

theorem psi5_mod : ∀ p : Fin 6 × Fin 4, (psi5 p - alphaRepZ p.1) % 5 = 0 := by decide +kernel

theorem psi5_00 : psi5 (0, 0) = -9 := by decide

theorem alphaRep_cast : ∀ a : Fin 6, ((alphaRepZ a : ℤ) : ZMod 5) = alphaRep a := by decide

/-! ### The `A₄⁶` case: normalisation -/

section ACase

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {ζ : E ≃ₗ[ℚ] E}
  {L N Λ : Submodule ℤ E} {v u : E}
  (hroot : ∀ x ∈ L, B x x ≠ 2) (P : SRG88O5O11.NeighborPair.Pair B N L Λ v u) (hzN : IsZeta B N ζ)
  (hu1 : ∀ g ∈ N, ∃ n : ℤ, B u (ζ g - g) = n) (hinL : ∀ g ∈ N, (∃ n : ℤ, B u g = n) → g ∈ L)
  {r : Fin 6 → E} (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)
include hroot P hzN hu1 hinL hr ho

/-- **Normal form**: a frame in which `5 B(u, r_b) ≡ λ α_rep,b` and `5 B(u, ωᵢ) ≡ 0` (mod 5). -/
theorem normal_frame (hM : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph AX (kap B ζ r g)) :
    ∃ r2 : Fin 6 → E, (∀ a, IsBlock B N ζ (r2 a)) ∧ Orth B ζ r2 ∧
      (∀ g, g ∈ N ↔ IntPsi B ζ r2 g ∧ InGraph AX (kap B ζ r2 g)) ∧
      ∃ lam : ZMod 5, lam ≠ 0 ∧
        (∀ b, ∃ n : ℤ, 5 * B u (r2 b) = n ∧ (n : ZMod 5) = lam * alphaRep b) ∧
        (∀ i, ∃ n : ℤ, 5 * B u (om ζ r2 AX i) = n ∧ (n : ZMod 5) = 0) := by
  classical
  choose α hα using fun a => fiveB P (hr a).mem
  have hnz := fun a => alpha_nz hroot hinL hr a (hα a)
  set ab : V6 := fun a => ((α a : ℤ) : ZMod 5) with hab
  have hrel : ∀ i : Fin 3, ∑ b, gen AX i b * ab b = 0 := by
    intro i
    have h := alpha_rel P hzN hu1 hr ho hM i α hα
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 (by simpa using h)
    push_cast at h0
    simpa [hab, ZMod.natCast_zmod_val] using h0
  have hgr : InGraph AX ab := selfdual_AX ab hrel
  have hfull : ∀ b, ab b ≠ 0 := fun b e =>
    hnz b (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 e)
  have hw : word (ab 0) (ab 1) (ab 2) = ab := by
    funext b
    fin_cases b
    · rfl
    · rfl
    · rfl
    · have := hgr 0; simp only [word, Fin.sum_univ_three] at this ⊢; exact this.symm
    · have := hgr 1; simp only [word, Fin.sum_univ_three] at this ⊢; exact this.symm
    · have := hgr 2; simp only [word, Fin.sum_univ_three] at this ⊢; exact this.symm
  have hany := table_ok (ab 0) (ab 1) (ab 2) (by rw [hw]; exact hfull)
  rw [hw, List.any_eq_true] at hany
  obtain ⟨e, -, hok⟩ := hany
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hval, hlam⟩, hpp⟩, hee⟩, hsg⟩, hg⟩, hg'⟩ := hok
  set π := toF e.pi
  set ε := toZ6 e.eps
  set π' := toF e.pinv
  set ε' := toZ6 e.einv
  have hπs : Function.Surjective π := fun b => ⟨π' b, hpp b⟩
  have hπ : Function.Injective π := Finite.injective_iff_surjective.2 hπs
  have hε : Sign ε := fun b => (hsg b).1
  have hinv : ∀ y, rl π' ε' (rl π ε y) = y := by
    intro y
    rw [rl_rl]; funext b
    simp only [rl_apply, Function.comp, hpp, hee, one_mul]
  have hcode := code_pres hg hg' hinv
  -- the signed permutation
  set r1 := spRel r π ε
  have hr1 : ∀ b, IsBlock B N ζ (r1 b) := spRel_block (π := π) hr hε
  have ho1 := spRel_orth ho hπ (ε := ε)
  have hM1 := spRel_model hπ hε hM hcode
  have hα1 : ∀ b, ∃ n : ℤ, 5 * B u (r1 b) = n ∧ (n : ZMod 5) = e.lam * alphaRep b := by
    intro b
    have hb := hval b
    rw [rl_apply] at hb
    rcases hε b with h1 | h1
    · refine ⟨α (π b), ?_, ?_⟩
      · simp only [r1, spRel, sgnQ, h1, ite_true, one_smul]; exact hα _
      · rw [← hb, h1, one_mul]
    · refine ⟨-α (π b), ?_, ?_⟩
      · simp only [r1, spRel, sgnQ, h1, show (-1 : ZMod 5) ≠ 1 by decide, ite_false, neg_smul,
          one_smul, map_neg]
        rw [mul_neg, hα]; push_cast; ring
      · rw [← hb, h1]; push_cast; ring
  -- the shifts: blocks 0, 1, 2 by `s₀, s₁, s₂`
  choose φ hφ using fun i => fiveB P ((hM1 _).2 ⟨om_int P.hN hzN hr1 ho1 AX i, by
    rw [om_kap P.hN hzN hr1 ho1]; exact gen_graph AX i⟩)
  have hαn : ∀ i : Fin 3, ((e.lam : ℕ) : ZMod 5) * alphaRep (lo i) ≠ 0 := by
    intro i; refine mul_ne_zero hlam ?_; fin_cases i <;> decide
  set s : Fin 3 → ℕ := fun i => (((φ i : ℤ) : ZMod 5) * (((e.lam : ℕ) : ZMod 5) * alphaRep (lo i))⁻¹).val
  have hs : ∀ i, ((s i : ℕ) : ZMod 5) * (((e.lam : ℕ) : ZMod 5) * alphaRep (lo i)) = ((φ i : ℤ) : ZMod 5) := by
    intro i
    simp only [s, ZMod.natCast_zmod_val]
    rw [mul_assoc, inv_mul_cancel₀ (hαn i), mul_one]
  obtain ⟨hrA, hoA, hMA, hbA, homA⟩ := shift_iter P.hN hzN hu1 (M := AX) 0 (s 0) hr1 ho1 hM1
  obtain ⟨hrB, hoB, hMB, hbB, homB⟩ := shift_iter P.hN hzN hu1 (M := AX) 1 (s 1) hrA hoA hMA
  obtain ⟨hrC, hoC, hMC, hbC, homC⟩ := shift_iter P.hN hzN hu1 (M := AX) 2 (s 2) hrB hoB hMB
  refine ⟨_, hrC, hoC, hMC, (e.lam : ZMod 5), hlam, ?_, ?_⟩
  · intro b
    obtain ⟨n, hn, hn'⟩ := hα1 b
    obtain ⟨m1, hm1⟩ := hbA b; obtain ⟨m2, hm2⟩ := hbB b; obtain ⟨m3, hm3⟩ := hbC b
    refine ⟨n + 5 * (m1 + m2 + m3), ?_, ?_⟩
    · rw [hm3, hm2, hm1]; push_cast; linarith
    · push_cast; rw [hn', show (5 : ZMod 5) = 0 by rfl]; ring
  · intro i
    obtain ⟨n1, hn1⟩ := homA i; obtain ⟨n2, hn2⟩ := homB i; obtain ⟨n3, hn3⟩ := homC i
    obtain ⟨m1, hm1⟩ := hbA 1; obtain ⟨m2, hm2⟩ := hbA 2; obtain ⟨m2', hm2'⟩ := hbB 2
    obtain ⟨N0, hN0, hN0'⟩ := hα1 0; obtain ⟨N1, hN1, hN1'⟩ := hα1 1
    obtain ⟨N2, hN2, hN2'⟩ := hα1 2
    refine ⟨φ i - (s 0 * (gen AX i 0).val : ℕ) * N0 - (s 1 * (gen AX i 1).val : ℕ) * (N1 + 5 * m1) -
      (s 2 * (gen AX i 2).val : ℕ) * (N2 + 5 * m2 + 5 * m2') + 5 * (n1 + n2 + n3), ?_, ?_⟩
    · rw [hn3, hn2, hn1, hm2', hm2, hm1]
      push_cast
      have := hφ i
      linear_combination this - ((s 0 : ℕ) : ℚ) * ((gen AX i 0).val : ℚ) * hN0 -
        ((s 1 : ℕ) : ℚ) * ((gen AX i 1).val : ℚ) * hN1 -
        ((s 2 : ℕ) : ℚ) * ((gen AX i 2).val : ℚ) * hN2
    · have h5 : (5 : ZMod 5) = 0 := by decide
      push_cast
      rw [hN0', hN1', hN2', h5]
      have hsi := hs i
      fin_cases i <;> simp [gen, alphaRep, toZ6, lo] at hsi ⊢ <;> linear_combination -hsi

end ACase

/-! ### The model of the Leech lattice -/

/-- `L = Λ + ℤw'` read through `N`: `g ∈ L` iff `g − k w' ∈ N` with `B(w', g − k w') ∈ ℤ`. -/
theorem pair_mem_iff {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E}
    {L N Λ : Submodule ℤ E} {v u w' : E} (P : SRG88O5O11.NeighborPair.Pair B N L Λ v u)
    (hw' : w' ∈ L) (hw'Λ : w' ∉ Λ) (g : E) :
    g ∈ L ↔ ∃ k : ℤ, g - k • w' ∈ N ∧ ∃ m : ℤ, B w' (g - k • w') = m := by
  have hsym := P.hN.2.1
  constructor
  · intro hg
    obtain ⟨k, hk⟩ := P.gen_any hw' hw'Λ g hg
    exact ⟨k, P.lamN hk, P.hL.int_of_mem hw' (P.lamL hk)⟩
  · rintro ⟨k, hkN, m, hm⟩
    -- `h = g − k w' ∈ N` with `B(w', h) ∈ ℤ` lies in `Λ`
    set h := g - k • w'
    obtain ⟨j, hj⟩ := P.genN h hkN
    obtain ⟨k', hk'⟩ := P.genL w' hw'
    obtain ⟨t, m0, ht, htm⟩ := P.vw
    have hk'5 : ¬ (5 : ℤ) ∣ k' := by
      rintro ⟨c, rfl⟩
      apply hw'Λ
      have : w' = (w' - (5 * c) • u) + c • ((5 : ℤ) • u) := by rw [mul_comm, mul_smul]; abel
      rw [this]; exact Λ.add_mem hk' (Λ.smul_mem _ P.w5)
    obtain ⟨a1, ha1⟩ := P.hL.int_of_mem hw' (P.lamL hj)
    obtain ⟨a2, ha2⟩ := P.hN.int_of_mem P.vN (P.lamN hk')
    -- `B(w', h) = B(w', h − j v) + j B(v, w')`, `B(v, w') = B(v, w' − k' u) + k' B(v, u)`
    have e1 : B w' h = a1 + j * (a2 + k' * (t / 5 + m0)) := by
      have : h = (h - j • v) + j • v := by abel
      rw [this, map_add, ha1, IntegralLattices.EvenExtension.bilin_zsmul_right, hsym.eq w' v]
      have : w' = (w' - k' • u) + k' • u := by abel
      rw [this, map_add, ha2, IntegralLattices.EvenExtension.bilin_zsmul_right, htm]
    have hdiv : (5 : ℤ) ∣ j * (k' * t) := by
      have : (j * (k' * t) : ℚ) = 5 * (m - a1 - j * a2 - j * k' * m0) := by
        rw [hm] at e1; linarith
      exact ⟨m - a1 - j * a2 - j * k' * m0, by exact_mod_cast this⟩
    have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
    have h5j : (5 : ℤ) ∣ j := by
      rcases hp.dvd_or_dvd hdiv with h | h
      · exact h
      · rcases hp.dvd_or_dvd h with h' | h'
        · exact absurd h' hk'5
        · exact absurd h' ht
    obtain ⟨c, rfl⟩ := h5j
    have hhΛ : h ∈ Λ := by
      have : h = (h - (5 * c) • v) + c • ((5 : ℤ) • v) := by rw [mul_comm, mul_smul]; abel
      rw [this]; exact Λ.add_mem hj (Λ.smul_mem _ P.v5)
    have : g = h + k • w' := by simp [h]
    rw [this]
    exact L.add_mem (P.lamL hhΛ) (L.smul_mem _ hw')

section Final

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {ζ : E ≃ₗ[ℚ] E}
  {L N Λ : Submodule ℤ E} {v u : E}
  (hroot : ∀ x ∈ L, B x x ≠ 2) (P : SRG88O5O11.NeighborPair.Pair B N L Λ v u) (hzN : IsZeta B N ζ)
  (hu1 : ∀ g ∈ N, ∃ n : ℤ, B u (ζ g - g) = n) (hinL : ∀ g ∈ N, (∃ n : ℤ, B u g = n) → g ∈ L)
include hroot P hzN hu1 hinL

/-- **In the normal frame, `L = Λ + ℤ ρ_rep`.** -/
theorem leech_rep {r : Fin 6 → E} (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)
    (hM : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph AX (kap B ζ r g)) :
    ∃ r2 : Fin 6 → E, (∀ a, IsBlock B N ζ (r2 a)) ∧ Orth B ζ r2 ∧
      (∀ g, g ∈ N ↔ IntPsi B ζ r2 g ∧ InGraph AX (kap B ζ r2 g)) ∧
      ∀ g, g ∈ L ↔ ∃ k : ℤ, g - k • vecOf ζ r2 psiRep ∈ N ∧
        ∃ m : ℤ, B (vecOf ζ r2 psiRep) (g - k • vecOf ζ r2 psiRep) = m := by
  classical
  obtain ⟨r2, hr2, ho2, hM2, lam, hlam, hα2, hω2⟩ := normal_frame hroot P hzN hu1 hinL hr ho hM
  refine ⟨r2, hr2, ho2, hM2, ?_⟩
  set ρ := vecOf ζ r2 psiRep with hρ
  have hpsi : psi B ζ r2 ρ = psiRep := psi_vecOf P.hN hzN hr2 ho2 psiRep
  -- `B(ρ, ρ) = 4`
  have hnorm : B ρ ρ = 4 := by
    have := form P.hN hzN hr2 ho2 ρ ρ
    rw [hpsi] at this
    simp only [psiRep] at this
    have h500 := psi5_norm
    have : (5 : ℚ) * B ρ ρ = (∑ a : Fin 6, ∑ j : Fin 4,
        (∑ k : Fin 4, (adjM j k : ℚ) * (psi5 (a, k) : ℚ)) * (psi5 (a, j) : ℚ)) / 25 := by
      rw [this, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hc : ((∑ a : Fin 6, ∑ j : Fin 4, (∑ k : Fin 4, adjM j k * psi5 (a, k)) * psi5 (a, j) : ℤ) : ℚ)
        = 500 := by exact_mod_cast h500
    push_cast at hc
    rw [hc] at this
    linarith
  -- `ρ ∉ N`
  have hρN : ρ ∉ N := by
    intro h
    obtain ⟨n, hn⟩ := ((hM2 ρ).1 h).1 (0, 0)
    rw [hpsi] at hn
    simp only [psiRep, psi5_00] at hn
    have : ((-9 : ℤ) : ℚ) = 5 * n := by push_cast; linarith
    have : (-9 : ℤ) = 5 * n := by exact_mod_cast this
    omega
  -- `B(ρ, Λ) ⊆ ℤ`
  have hρΛ : ∀ y ∈ Λ, ∃ n : ℤ, B ρ y = n := by
    intro y hy
    obtain ⟨c, hc⟩ := decomp P.hN hzN hr2 ho2 hM2 (P.lamN hy)
    -- `Σ_a x_a α_rep,a ≡ 0`
    obtain ⟨nu, hnu⟩ := P.hL.int_of_mem P.wL (P.lamL hy)
    obtain ⟨t, ht⟩ := B_comb_mod hzN hr2 hu1 c
    choose Nω hNω hNω' using hω2
    choose Nα hNα hNα' using hα2
    have hsum : (5 : ℤ) ∣ ∑ a, (∑ j, c (a, j)) * alphaRepZ a := by
      have hBy : B u y = ∑ i, (((kap B ζ r2 y (lo i)).val : ℤ) : ℚ) * B u (om ζ r2 AX i) +
          (∑ a, ((∑ j, c (a, j) : ℤ) : ℚ) * B u (r2 a) + t) := by
        conv_lhs => rw [hc]
        rw [map_add, map_sum, ht]
        simp only [IntegralLattices.EvenExtension.bilin_zsmul_right]
      have e : ((5 * nu : ℤ) : ℚ) = ((∑ i, ((kap B ζ r2 y (lo i)).val : ℤ) * Nω i +
          ∑ a, (∑ j, c (a, j)) * Nα a + 5 * t : ℤ) : ℚ) := by
        have h1 : ∑ i, (((kap B ζ r2 y (lo i)).val : ℤ) : ℚ) * (Nω i : ℚ) =
            5 * ∑ i, (((kap B ζ r2 y (lo i)).val : ℤ) : ℚ) * B u (om ζ r2 AX i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← hNω i]; ring
        have h2 : ∑ a, ((∑ j, c (a, j) : ℤ) : ℚ) * (Nα a : ℚ) =
            5 * ∑ a, ((∑ j, c (a, j) : ℤ) : ℚ) * B u (r2 a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [← hNα a]; ring
        push_cast at h1 h2 hBy hnu ⊢
        linear_combination (-5 : ℚ) * hnu + 5 * hBy - h1 - h2
      have e' : 5 * nu = ∑ i, ((kap B ζ r2 y (lo i)).val : ℤ) * Nω i +
          ∑ a, (∑ j, c (a, j)) * Nα a + 5 * t := by exact_mod_cast e
      have hz5 := congrArg (fun z : ℤ => (z : ZMod 5)) e'
      push_cast at hz5
      simp only [hNω', hNα', mul_zero, Finset.sum_const_zero, zero_add,
        show (5 : ZMod 5) = 0 by rfl, zero_mul, add_zero] at hz5
      have : lam * ((∑ a, (∑ j, c (a, j)) * alphaRepZ a : ℤ) : ZMod 5) = 0 := by
        push_cast
        rw [Finset.mul_sum]
        simp only [alphaRep_cast]
        rw [hz5]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      have h0 := (mul_eq_zero.1 this).resolve_left hlam
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 h0
    -- `B(ρ, ωᵢ) ∈ ℤ`
    have hom : ∀ i, ∃ n : ℤ, B ρ (om ζ r2 AX i) = n := by
      intro i
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (psi5_om i)
      refine ⟨q, ?_⟩
      have hf := form P.hN hzN hr2 ho2 ρ (om ζ r2 AX i)
      rw [hpsi, om_psi P.hN hzN hr2 ho2] at hf
      have hS : ((∑ a : Fin 6, ∑ j : Fin 4, (∑ k : Fin 4, adjM j k * psi5 (a, k)) *
          omPsiZ AX i (a, j) : ℤ) : ℚ) = 25 * q := by exact_mod_cast hq
      have e : (5 : ℚ) * B ρ (om ζ r2 AX i) = ((∑ a : Fin 6, ∑ j : Fin 4,
          (∑ k : Fin 4, adjM j k * psi5 (a, k)) * omPsiZ AX i (a, j) : ℤ) : ℚ) / 5 := by
        rw [hf]; push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [psiRep, omPsi, omPsiZ, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> push_cast <;> ring
      rw [hS] at e
      linarith
    -- `B(ρ, Σ c ζʲ r_a) ∈ ℤ`
    have hcb : ∃ n : ℤ, B ρ (comb ζ r2 (fun p => (c p : ℚ))) = n := by
      choose q hq using fun p : Fin 6 × Fin 4 => Int.dvd_of_emod_eq_zero (psi5_mod p)
      obtain ⟨w, hw⟩ := hsum
      refine ⟨w + ∑ p, c p * q p, ?_⟩
      rw [B_x_comb]
      have : ∀ p, (c p : ℚ) * B ρ (vv ζ r2 p) = ((c p * alphaRepZ p.1 : ℤ) : ℚ) / 5 + c p * q p := by
        intro p
        have := congrFun hpsi p
        simp only [psi] at this
        rw [this]; simp only [psiRep]
        have h := hq p
        have : (psi5 p : ℚ) = alphaRepZ p.1 + 5 * q p := by
          have := congrArg (fun z : ℤ => (z : ℚ)) h; push_cast at this; linarith
        rw [this]; push_cast; ring
      simp only [this, Finset.sum_add_distrib]
      have hw' : ((∑ a, (∑ j, c (a, j)) * alphaRepZ a : ℤ) : ℚ) = 5 * w := by exact_mod_cast hw
      have e : ∑ p : Fin 6 × Fin 4, ((c p * alphaRepZ p.1 : ℤ) : ℚ) / 5 =
          ((∑ a, (∑ j, c (a, j)) * alphaRepZ a : ℤ) : ℚ) / 5 := by
        rw [← Finset.sum_div]; congr 1
        push_cast
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
      rw [e, hw']; push_cast; ring
    -- together
    choose nω hnω using hom
    obtain ⟨nc, hnc⟩ := hcb
    refine ⟨∑ i, ((kap B ζ r2 y (lo i)).val : ℤ) * nω i + nc, ?_⟩
    conv_lhs => rw [hc]
    rw [map_add, map_sum, hnc]
    simp only [IntegralLattices.EvenExtension.bilin_zsmul_right, hnω]
    push_cast; ring
  -- `ρ ∈ L`, and `L = Λ + ℤ ρ`
  have hρL : ρ ∈ L := (P.even_mem ρ hρΛ ⟨2, by rw [hnorm]; norm_num⟩).resolve_left hρN
  have hρΛ' : ρ ∉ Λ := fun h => hρN (P.lamN h)
  exact fun g => pair_mem_iff P hρL hρΛ' g

end Final

/-! ### The theorem -/

/-- **The Leech lattice with an automorphism of order 5 without fixed vectors, explicitly.**  There are a
neighbour `N` (even unimodular, `ζ`-stable) with six orthogonal blocks `r` such that `N` is the model of `A₄⁶`
(`g ∈ N ↔ ψ(g) ∈ ℤ²⁴ ∧ κ(g) ∈ graph AX`), and `L = Λ + ℤ ρ` with `ψ(ρ) = ψ_rep`:
`g ∈ L ↔ ∃ k, g − k ρ ∈ N ∧ B(ρ, g − k ρ) ∈ ℤ`. -/
theorem leech_model {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {ζ : E ≃ₗ[ℚ] E}
    {L : Submodule ℤ E} (h : PositiveEvenUnimodular B L 24) (hz : IsZeta B L ζ)
    (hroot : ∀ x ∈ L, B x x ≠ 2) :
    ∃ (N : Submodule ℤ E) (r : Fin 6 → E), PositiveEvenUnimodular B N 24 ∧ IsZeta B N ζ ∧
      (∀ a, IsBlock B N ζ (r a)) ∧ Orth B ζ r ∧
      (∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph AX (kap B ζ r g)) ∧
      ∀ g, g ∈ L ↔ ∃ k : ℤ, g - k • vecOf ζ r psiRep ∈ N ∧
        ∃ m : ℤ, B (vecOf ζ r psiRep) (g - k • vecOf ζ r psiRep) = m := by
  classical
  obtain ⟨x, hxL, hx4, hxA⟩ := SRG88O5O11.LeechTypeA.exists_typeA h hz hroot
  obtain ⟨hN, hzN, hvN, hv2⟩ := SRG88O5O11.LeechNeighbor.nb_spec h hz hroot hxL hx4 hxA
  obtain ⟨u, P, hu1, hinL⟩ := SRG88O5O11.LeechNeighbor.pair_spec h hz hroot hxL hx4 hxA
  have hne : Nonempty (Root B (SRG88O5O11.LeechNeighbor.nb B L (SRG88O5O11.LeechNeighbor.vA ζ x))) :=
    ⟨⟨_, hvN, hv2⟩⟩
  obtain ⟨r, hr, ho, hM⟩ := roots_model_canon hN hne hzN
  rcases hM with hMA | hME
  · obtain ⟨r2, hr2, ho2, hM2, hL⟩ := leech_rep hroot P hzN hu1 hinL hr ho hMA
    exact ⟨_, r2, hN, hzN, hr2, ho2, hM2, hL⟩
  · exact (no_E hroot P hzN hu1 hinL hr ho hME).elim

end SRG88O5O11.LeechStruct
