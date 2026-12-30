import SRG88O5O11.CensusConfigE8
import SRG88O5O11.E8Lists
import Mathlib.Tactic.NormNum.Prime

/-!
# The census modulo 5: the orbit vectors span a totally isotropic subspace

Vectors of `E₈ × E₈` are written in doubled integer coordinates (`vec16 P`, `P : Z16`), and reduced
modulo 5 (`red P ∈ V5 = F₅⁸ × F₅⁸`, with the dot product `dot5`; the form of `E₈ × E₈` is a quarter
of the integer dot product, and 4 is a unit modulo 5).

For a census configuration (`IsConfig second m a u`) all inner products of the orbit vectors `u t`
with each other, with the fixed-vertex vectors `a i` and with the seven standard roots are
divisible by 5.  So modulo 5 the `u t` span a totally isotropic subspace `U` (`u_u5`), orthogonal to
the span `A` of the generators `gens`, the `a i` and the standard roots (`gens_u`); the Gram matrix of
the generators is invertible modulo 5 (`coef_zero`), so `A` has dimension 10 and is nondegenerate.
The vector `p = m − a₀ − a₁ − a₂` has norm 10 (`p_norm`); modulo 5 it is not zero (`p_ne5`),
isotropic (`p_p5`), and orthogonal to the generators and to the `u t` (`gens_p`, `p_u5`).

These are the facts which `CensusRuling` and `CensusLines` use to split the search for the `u t`
.
-/

namespace SRG88O5O11.Census

open Module
open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ### Doubled integer coordinates -/

/-- Doubled integer coordinates of a vector of `E₈ × E₈`. -/
abbrev Z16 := (Fin 8 → ℤ) × (Fin 8 → ℤ)

theorem vec2_toL_add (F G : Fin 8 → ℤ) : vec2 (toL (F + G)) = vec2 (toL F) + vec2 (toL G) := by
  funext i
  simp only [Pi.add_apply, vec2_toL]
  push_cast
  ring

theorem vec2_toL_smul (c : ℤ) (F : Fin 8 → ℤ) : vec2 (toL (c • F)) = c • vec2 (toL F) := by
  funext i
  rw [vec2_toL]
  change ((c * F i : ℤ) : ℚ) / 2 = c • vec2 (toL F) i
  rw [vec2_toL, zsmul_eq_mul]
  push_cast
  ring

/-- The vector with doubled coordinates `P`. -/
def vec16 : Z16 →ₗ[ℤ] E 8 × E 8 where
  toFun P := (vec2 (toL P.1), vec2 (toL P.2))
  map_add' P Q := Prod.ext (vec2_toL_add P.1 Q.1) (vec2_toL_add P.2 Q.2)
  map_smul' c P := Prod.ext (vec2_toL_smul c P.1) (vec2_toL_smul c P.2)

theorem vec16_apply (P : Z16) : vec16 P = (vec2 (toL P.1), vec2 (toL P.2)) := rfl

/-- The integer dot product. -/
def dotZ : BilinForm ℤ Z16 :=
  LinearMap.mk₂ ℤ (fun P Q => ∑ i, P.1 i * Q.1 i + ∑ i, P.2 i * Q.2 i)
    (fun P P' Q => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c P Q => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring)
    (fun P Q Q' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c P Q => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        ← Finset.mul_sum]
      ring)

theorem dotZ_apply (P Q : Z16) : dotZ P Q = ∑ i, P.1 i * Q.1 i + ∑ i, P.2 i * Q.2 i := rfl

theorem dotZ_comm (P Q : Z16) : dotZ P Q = dotZ Q P := by
  simp only [dotZ_apply, mul_comm]

/-- The form of `E₈ × E₈` is a quarter of the integer dot product of the doubled coordinates. -/
theorem e8e8Form_vec16 (P Q : Z16) : e8e8Form (vec16 P) (vec16 Q) = (dotZ P Q : ℚ) / 4 := by
  rw [e8e8Form_apply, vec16_apply, vec16_apply, dotForm_vec2, dotForm_vec2, dotI_toL, dotI_toL,
    dotZ_apply]
  push_cast
  ring

/-! ### Reduction modulo 5 -/

/-- `F₅⁸ × F₅⁸`. -/
abbrev V5 := (Fin 8 → ZMod 5) × (Fin 8 → ZMod 5)

/-- The reduction modulo 5 of the doubled coordinates. -/
def red (P : Z16) : V5 := (fun i => (P.1 i : ZMod 5), fun i => (P.2 i : ZMod 5))

/-- The dot product of `F₅⁸ × F₅⁸`. -/
def dot5 : BilinForm (ZMod 5) V5 :=
  LinearMap.mk₂ (ZMod 5) (fun x y => ∑ i, x.1 i * y.1 i + ∑ i, x.2 i * y.2 i)
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]
      ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        ← Finset.mul_sum]
      ring)

theorem dot5_apply (x y : V5) : dot5 x y = ∑ i, x.1 i * y.1 i + ∑ i, x.2 i * y.2 i := rfl

theorem dot5_comm (x y : V5) : dot5 x y = dot5 y x := by
  simp only [dot5_apply, mul_comm]

theorem dot5_red (P Q : Z16) : dot5 (red P) (red Q) = ((dotZ P Q : ℤ) : ZMod 5) := by
  rw [dot5_apply, dotZ_apply]
  simp only [red]
  push_cast
  rfl

theorem dot5_nondegenerate : dot5.Nondegenerate := by
  have hleft : ∀ x : V5, (∀ y, dot5 x y = 0) → x = 0 := by
    intro x hx
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h := hx (Pi.single i 1, 0)
      simpa [dot5_apply, Pi.single_apply] using h
    · have h := hx (0, Pi.single i 1)
      simpa [dot5_apply, Pi.single_apply] using h
  refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
  rw [dot5_comm]
  exact hy x

theorem finrank_V5 : finrank (ZMod 5) V5 = 16 := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]

theorem red_add (P Q : Z16) : red (P + Q) = red P + red Q := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [red]

theorem red_smul (c : ℤ) (P : Z16) : red (c • P) = (c : ZMod 5) • red P := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [red]

theorem red_sub (P Q : Z16) : red (P - Q) = red P - red Q := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [red]

theorem red_sum {ι : Type*} (s : Finset ι) (f : ι → Z16) :
    red (∑ j ∈ s, f j) = ∑ j ∈ s, red (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Prod.ext (funext fun i => by simp [red]) (funext fun i => by simp [red])
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, red_add, ih]

/-- An inner product divisible by 5 vanishes modulo 5. -/
theorem dot5_red_eq_zero (P Q : Z16) (n : ℤ) (h : e8e8Form (vec16 P) (vec16 Q) = 5 * n) :
    dot5 (red P) (red Q) = 0 := by
  rw [e8e8Form_vec16] at h
  have h2 : (dotZ P Q : ℚ) = ((20 * n : ℤ) : ℚ) := by
    push_cast
    linarith
  have h3 : dotZ P Q = 20 * n := by exact_mod_cast h2
  rw [dot5_red, h3]
  push_cast
  rw [show (20 : ZMod 5) = 0 from rfl, zero_mul]

/-! ### The standard roots in doubled coordinates -/

/-- The standard roots in doubled coordinates. -/
def PR : Bool → Fin 7 → Z16
  | false => ![(![-1, -1, -1, -1, 1, 1, 1, 1], 0), (![0, 0, 0, 2, -2, 0, 0, 0], 0),
      (![0, 0, 2, -2, 0, 0, 0, 0], 0), (![0, 2, -2, 0, 0, 0, 0, 0], 0),
      (![2, -2, 0, 0, 0, 0, 0, 0], 0), (![0, 0, 0, 2, 2, 0, 0, 0], 0),
      (![0, 0, 0, 0, 0, 2, -2, 0], 0)]
  | true => ![(![-1, -1, -1, -1, 1, 1, 1, 1], 0), (![0, 0, 0, 2, -2, 0, 0, 0], 0),
      (![0, 0, 2, -2, 0, 0, 0, 0], 0), (![0, 2, -2, 0, 0, 0, 0, 0], 0),
      (![2, -2, 0, 0, 0, 0, 0, 0], 0), (![0, 0, 0, 2, 2, 0, 0, 0], 0),
      (0, ![2, 2, 0, 0, 0, 0, 0, 0])]

/-- The Cartan matrix of `E₆ ⊕ A₁`. -/
def gramZ : Fin 7 → Fin 7 → ℤ :=
  ![![2, -1, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0], ![0, -1, 2, -1, 0, -1, 0],
    ![0, 0, -1, 2, -1, 0, 0], ![0, 0, 0, -1, 2, 0, 0], ![0, 0, -1, 0, 0, 2, 0],
    ![0, 0, 0, 0, 0, 0, 2]]

/-- Six times the inverse of the Cartan matrix. -/
def adjZ : Fin 7 → Fin 7 → ℤ :=
  ![![8, 10, 12, 8, 4, 6, 0], ![10, 20, 24, 16, 8, 12, 0], ![12, 24, 36, 24, 12, 18, 0],
    ![8, 16, 24, 20, 10, 12, 0], ![4, 8, 12, 10, 8, 6, 0], ![6, 12, 18, 12, 6, 12, 0],
    ![0, 0, 0, 0, 0, 0, 3]]

theorem vec2_eq_of (F : Fin 8 → ℤ) (x : E 8) (h : ∀ i, 2 * x i = (F i : ℚ)) :
    x = vec2 (toL F) := by
  funext i
  rw [vec2_toL, ← h i]
  ring

theorem vec2_toL_zero : vec2 (toL 0) = 0 := by
  funext i
  simp [vec2_toL]

/-- The first six standard roots in doubled coordinates. -/
def PE6 : Fin 6 → Fin 8 → ℤ :=
  ![![-1, -1, -1, -1, 1, 1, 1, 1], ![0, 0, 0, 2, -2, 0, 0, 0], ![0, 0, 2, -2, 0, 0, 0, 0],
    ![0, 2, -2, 0, 0, 0, 0, 0], ![2, -2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 2, 0, 0, 0]]

theorem PR_castSucc (second : Bool) (k : Fin 6) : PR second k.castSucc = (PE6 k, 0) := by
  cases second <;> fin_cases k <;> rfl

theorem PR_last_false : PR false (Fin.last 6) = (![0, 0, 0, 0, 0, 2, -2, 0], 0) := rfl

theorem PR_last_true : PR true (Fin.last 6) = (0, ![2, 2, 0, 0, 0, 0, 0, 0]) := rfl

theorem stdE6_eq (k : Fin 6) : stdE6 k = vec2 (toL (PE6 k)) := by
  apply vec2_eq_of
  intro i
  fin_cases k <;> fin_cases i <;>
    simp [stdE6, PE6, e_apply, z0_0, z0_1, z0_2, z0_3, z0_4, z0_5, z0_6, z0_7] <;> norm_num

theorem e56_eq : e 5 - e 6 = vec2 (toL ![0, 0, 0, 0, 0, 2, -2, 0]) := by
  apply vec2_eq_of
  intro i
  fin_cases i <;> simp [e_apply]

theorem e01_eq : e 0 + e 1 = vec2 (toL ![2, 2, 0, 0, 0, 0, 0, 0]) := by
  apply vec2_eq_of
  intro i
  fin_cases i <;> simp [e_apply]

theorem stdRoot_eq (second : Bool) (j : Fin 7) : stdRoot second j = vec16 (PR second j) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [stdRoot, Fin.lastCases_last]
    cases second
    · rw [PR_last_false, vec16_apply, vec2_toL_zero, ← e56_eq]
      rfl
    · rw [PR_last_true, vec16_apply, vec2_toL_zero, ← e01_eq]
      rfl
  · rw [stdRoot, Fin.lastCases_castSucc, PR_castSucc, vec16_apply, vec2_toL_zero, ← stdE6_eq]

theorem dotZ_eq (P Q : Z16) :
    dotZ P Q = dotI (toL P.1) (toL Q.1) + dotI (toL P.2) (toL Q.2) := by
  rw [dotI_toL, dotI_toL, dotZ_apply]

theorem PR_gram (second : Bool) (j k : Fin 7) :
    dotZ (PR second j) (PR second k) = 4 * gramZ j k := by
  rw [dotZ_eq]
  revert second j k
  decide +kernel

theorem adj_gram (l k : Fin 7) : ∑ j, adjZ j l * gramZ k j = if l = k then 6 else 0 := by
  rw [Fin.sum_univ_seven]
  revert l k
  decide +kernel

/-! ### The Lagrangian subspace -/

section Config

variable {second : Bool} {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}

/-- The reductions of the fixed-vertex vectors and of the standard roots. -/
def gens (second : Bool) (PA : Fin 3 → Z16) : Fin 3 ⊕ Fin 7 → V5 :=
  Sum.elim (fun i => red (PA i)) (fun j => red (PR second j))

theorem gram_aa (h : IsConfig second m a u) (PA : Fin 3 → Z16) (hPA : ∀ i, a i = vec16 (PA i))
    (i i' : Fin 3) : dot5 (red (PA i)) (red (PA i')) = if i = i' then 1 else 0 := by
  have h1 := h.a_a i i'
  rw [hPA i, hPA i', e8e8Form_vec16] at h1
  rw [dot5_red]
  split_ifs with hii
  · rw [ite_eq_left hii] at h1
    have h2 : (dotZ (PA i) (PA i') : ℚ) = ((16 : ℤ) : ℚ) := by
      push_cast
      linarith
    have h3 : dotZ (PA i) (PA i') = 16 := by exact_mod_cast h2
    rw [h3]
    rfl
  · rw [ite_eq_right hii] at h1
    have h2 : (dotZ (PA i) (PA i') : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      linarith
    have h3 : dotZ (PA i) (PA i') = 0 := by exact_mod_cast h2
    rw [h3]
    rfl

theorem gram_ar (h : IsConfig second m a u) (PA : Fin 3 → Z16) (hPA : ∀ i, a i = vec16 (PA i))
    (i : Fin 3) (j : Fin 7) : dot5 (red (PA i)) (red (PR second j)) = 0 := by
  apply dot5_red_eq_zero _ _ 0
  rw [← hPA i, ← stdRoot_eq, h.a_orth i j]
  norm_num

theorem gram_rr (second : Bool) (j k : Fin 7) :
    dot5 (red (PR second j)) (red (PR second k)) = 4 * (gramZ j k : ZMod 5) := by
  rw [dot5_red, PR_gram]
  push_cast
  rfl

theorem adj_gram5 (l k : Fin 7) :
    ∑ j, (adjZ j l : ZMod 5) * (gramZ k j : ZMod 5) = if l = k then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ZMod 5) (adj_gram l k)
  push_cast at h
  rw [h]
  split_ifs <;> rfl

/-- The Gram matrix of the generators is invertible modulo 5. -/
theorem coef_zero (h : IsConfig second m a u) (PA : Fin 3 → Z16) (hPA : ∀ i, a i = vec16 (PA i))
    (c : Fin 3 ⊕ Fin 7 → ZMod 5)
    (hc : ∀ y, dot5 (gens second PA y) (∑ x, c x • gens second PA x) = 0) : c = 0 := by
  have hexp : ∀ y, dot5 (gens second PA y) (∑ x, c x • gens second PA x) =
      ∑ i, c (Sum.inl i) * dot5 (gens second PA y) (red (PA i)) +
        ∑ j, c (Sum.inr j) * dot5 (gens second PA y) (red (PR second j)) := by
    intro y
    rw [map_sum, Fintype.sum_sum_type]
    simp only [map_smul, smul_eq_mul, gens, Sum.elim_inl, Sum.elim_inr]
  have hl : ∀ i, c (Sum.inl i) = 0 := by
    intro i
    have h1 := hc (Sum.inl i)
    rw [hexp] at h1
    simp only [gens, Sum.elim_inl, gram_aa h PA hPA, gram_ar h PA hPA, mul_zero,
      Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at h1
    exact h1
  have hr : ∀ j, ∑ k, c (Sum.inr k) * (gramZ j k : ZMod 5) = 0 := by
    intro j
    have h1 := hc (Sum.inr j)
    rw [hexp] at h1
    have h0 : ∀ i, dot5 (red (PR second j)) (red (PA i)) = 0 := fun i => by
      rw [dot5_comm]
      exact gram_ar h PA hPA i j
    simp only [gens, Sum.elim_inr, gram_rr] at h1
    simp only [h0, mul_zero, Finset.sum_const_zero, zero_add] at h1
    have h2 : ∑ k, c (Sum.inr k) * (gramZ j k : ZMod 5) =
        4 * ∑ k, c (Sum.inr k) * (4 * (gramZ j k : ZMod 5)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h16 : (4 : ZMod 5) * 4 = 1 := rfl
      linear_combination (-(c (Sum.inr k) * (gramZ j k : ZMod 5))) * h16
    rw [h2, h1, mul_zero]
  funext x
  rcases x with i | l
  · exact hl i
  · have h1 : c (Sum.inr l) =
        ∑ j, (adjZ j l : ZMod 5) * ∑ k, c (Sum.inr k) * (gramZ j k : ZMod 5) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∀ k, ∑ j, (adjZ j l : ZMod 5) * (c (Sum.inr k) * (gramZ j k : ZMod 5)) =
          c (Sum.inr k) * (if l = k then 1 else 0) := by
        intro k
        rw [← adj_gram5 l k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsym : gramZ j k = gramZ k j := by
          revert j k
          decide
        rw [hsym]
        ring
      simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h1]
    simp only [hr, mul_zero, Finset.sum_const_zero]
    rfl

/-- The orbit vectors are orthogonal to the generators modulo 5. -/
theorem gens_u (h : IsConfig second m a u) (PA : Fin 3 → Z16) (hPA : ∀ i, a i = vec16 (PA i))
    (PU : Fin 17 → Z16) (hPU : ∀ t, u t = vec16 (PU t)) (x : Fin 3 ⊕ Fin 7) (t : Fin 17) :
    dot5 (gens second PA x) (red (PU t)) = 0 := by
  rcases x with i | j
  · rcases h.a_u i t with h0 | h5
    · apply dot5_red_eq_zero _ _ 0
      rw [← hPA i, ← hPU t, h0]
      norm_num
    · apply dot5_red_eq_zero _ _ 1
      rw [← hPA i, ← hPU t, h5]
      norm_num
  · change dot5 (red (PR second j)) (red (PU t)) = 0
    rw [dot5_comm]
    apply dot5_red_eq_zero _ _ 0
    rw [← hPU t, ← stdRoot_eq, h.u_orth t j]
    norm_num

/-- The orbit vectors are pairwise orthogonal and isotropic modulo 5. -/
theorem u_u5 (h : IsConfig second m a u) (PU : Fin 17 → Z16) (hPU : ∀ t, u t = vec16 (PU t))
    (s t : Fin 17) : dot5 (red (PU s)) (red (PU t)) = 0 := by
  by_cases hst : s = t
  · subst hst
    rcases h.u_self s with h40 | h30
    · apply dot5_red_eq_zero _ _ 8
      rw [← hPU s, h40]
      norm_num
    · apply dot5_red_eq_zero _ _ 6
      rw [← hPU s, h30]
      norm_num
  · obtain ⟨k, -, hk⟩ := h.u_u s t hst
    apply dot5_red_eq_zero _ _ k
    rw [← hPU s, ← hPU t, hk]
    push_cast
    ring

theorem vec16_injective : Function.Injective vec16 := by
  intro P Q hPQ
  have h1 : ∀ (F G : Fin 8 → ℤ), vec2 (toL F) = vec2 (toL G) → F = G := by
    intro F G hFG
    funext i
    have h2 := congrFun hFG i
    rw [vec2_toL, vec2_toL] at h2
    have h3 : (F i : ℚ) = (G i : ℚ) := by linarith
    exact_mod_cast h3
  exact Prod.ext (h1 _ _ (congrArg Prod.fst hPQ)) (h1 _ _ (congrArg Prod.snd hPQ))

/-- The sum of the orbit vectors in doubled coordinates. -/
theorem sum_PU (h : IsConfig second m a u) (PM : Z16) (hPM : m = vec16 PM) (PA : Fin 3 → Z16)
    (hPA : ∀ i, a i = vec16 (PA i)) (PU : Fin 17 → Z16) (hPU : ∀ t, u t = vec16 (PU t)) :
    ∑ t, PU t = (16 : ℤ) • PM - ∑ i, PA i := by
  have h1 := h.sum
  simp only [hPA, hPU, hPM] at h1
  have h2 : (16 : ℚ) • vec16 PM = vec16 ((16 : ℤ) • PM) := by
    rw [map_smul, ← Int.cast_smul_eq_zsmul ℚ (16 : ℤ)]
    norm_num
  rw [h2, ← map_sum, ← map_sum, ← map_add] at h1
  have h3 := vec16_injective h1
  rw [← h3]
  abel

/-- The vector `p = m − a₀ − a₁ − a₂` is the sum of the orbit vectors modulo 5. -/
theorem red_p (h : IsConfig second m a u) (PM : Z16) (hPM : m = vec16 PM) (PA : Fin 3 → Z16)
    (hPA : ∀ i, a i = vec16 (PA i)) (PU : Fin 17 → Z16) (hPU : ∀ t, u t = vec16 (PU t)) :
    red (PM - ∑ i, PA i) = ∑ t, red (PU t) := by
  rw [← red_sum, sum_PU h PM hPM PA hPA PU hPU, red_sub, red_sub, red_smul]
  have h16 : ((16 : ℤ) : ZMod 5) = 1 := rfl
  rw [h16, one_smul]

theorem vec16_p (PM : Z16) (hPM : m = vec16 PM) (PA : Fin 3 → Z16)
    (hPA : ∀ i, a i = vec16 (PA i)) : vec16 (PM - ∑ i, PA i) = m - ∑ i, a i := by
  rw [map_sub, map_sum, ← hPM]
  simp only [hPA]

/-- `p = m − a₀ − a₁ − a₂` is orthogonal to the generators modulo 5. -/
theorem gens_p (h : IsConfig second m a u) (PM : Z16) (hPM : m = vec16 PM) (PA : Fin 3 → Z16)
    (hPA : ∀ i, a i = vec16 (PA i)) (x : Fin 3 ⊕ Fin 7) :
    dot5 (gens second PA x) (red (PM - ∑ i, PA i)) = 0 := by
  rcases x with i | j
  · apply dot5_red_eq_zero _ _ 0
    rw [vec16_p PM hPM PA hPA, ← hPA i, map_sub, map_sum, e8e8Form_comm (a i) m, h.m_a i]
    simp only [h.a_a, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    norm_num
  · change dot5 (red (PR second j)) (red (PM - ∑ i, PA i)) = 0
    apply dot5_red_eq_zero _ _ 0
    rw [vec16_p PM hPM PA hPA, ← stdRoot_eq, map_sub, map_sum, e8e8Form_comm _ m, h.m_orth j]
    have h0 : ∀ i, e8e8Form (stdRoot second j) (a i) = 0 := fun i => by
      rw [e8e8Form_comm]
      exact h.a_orth i j
    simp only [h0, Finset.sum_const_zero]
    norm_num

/-- `⟨p, p⟩ = 10`. -/
theorem p_norm (h : IsConfig second m a u) :
    e8e8Form (m - ∑ i, a i) (m - ∑ i, a i) = 10 := by
  have h1 : e8e8Form m (∑ i, a i) = 12 := by
    rw [map_sum]
    simp only [h.m_a, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have h2 : e8e8Form (∑ i, a i) (∑ i, a i) = 12 := by
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_sum, h.a_a]
    norm_num
  simp only [map_sub, LinearMap.sub_apply]
  rw [h.m_m, e8e8Form_comm (∑ i, a i) m, h1, h2]
  norm_num

theorem p_p5 (h : IsConfig second m a u) (PM : Z16) (hPM : m = vec16 PM) (PA : Fin 3 → Z16)
    (hPA : ∀ i, a i = vec16 (PA i)) :
    dot5 (red (PM - ∑ i, PA i)) (red (PM - ∑ i, PA i)) = 0 := by
  apply dot5_red_eq_zero _ _ 2
  rw [vec16_p PM hPM PA hPA, p_norm h]
  norm_num

/-- `p` does not vanish modulo 5 (its norm 10 is not divisible by 25). -/
theorem p_ne5 (h : IsConfig second m a u) (PM : Z16) (hPM : m = vec16 PM) (PA : Fin 3 → Z16)
    (hPA : ∀ i, a i = vec16 (PA i)) : red (PM - ∑ i, PA i) ≠ 0 := by
  intro h0
  set P := PM - ∑ i, PA i with hP
  have hn : dotZ P P = 40 := by
    have h1 := p_norm h
    rw [← vec16_p PM hPM PA hPA, e8e8Form_vec16] at h1
    have h2 : (dotZ P P : ℚ) = ((40 : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2
  have hd1 : ∀ i, (5 : ℤ) ∣ P.1 i := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (congrFun (congrArg Prod.fst h0) i)
  have hd2 : ∀ i, (5 : ℤ) ∣ P.2 i := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (congrFun (congrArg Prod.snd h0) i)
  have h25 : (25 : ℤ) ∣ dotZ P P := by
    rw [dotZ_apply]
    exact dvd_add (Finset.dvd_sum fun i _ => mul_dvd_mul (hd1 i) (hd1 i))
      (Finset.dvd_sum fun i _ => mul_dvd_mul (hd2 i) (hd2 i))
  rw [hn] at h25
  omega

/-- The orbit vectors are orthogonal to `p` modulo 5. -/
theorem p_u5 (h : IsConfig second m a u) (PM : Z16) (hPM : m = vec16 PM) (PA : Fin 3 → Z16)
    (hPA : ∀ i, a i = vec16 (PA i)) (PU : Fin 17 → Z16) (hPU : ∀ t, u t = vec16 (PU t))
    (t : Fin 17) : dot5 (red (PM - ∑ i, PA i)) (red (PU t)) = 0 := by
  rw [red_p h PM hPM PA hPA PU hPU, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun s _ => u_u5 h PU hPU s t

end Config

end SRG88O5O11.Census
