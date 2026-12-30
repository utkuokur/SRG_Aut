import SRG88O5O11.CensusConfig
import SRG88O5O11.IdempotentDet
import SRG88O5O11.LatticeIndex

/-!
# The 5-part of the discriminant group of the census lattice has even rank

Let `σ` be an automorphism of order 5 with a labelling `L` (three
fixed vertices, seventeen orbits), `W = T/9 − 5J/72` the projection onto the range of `T`.

*The matrix of `W` on the invariant vectors.*  With `ι` the indicator columns of the fixed vertices
and the orbits and `pick` the evaluation at the representatives `fx i`, `pt t 0`,
`P = pick · W · ι` (indices `Fin 3 ⊕ Fin 17`) is idempotent, and
`det (1 − 2P) = det (1 − 2 avg W) = (−1)⁹ = −1` (Sylvester's identity, `avg = ι · pick · avg`,
`rank_invariant_range`).  The integer matrix `N = 72 P` reduced modulo 5 is block triangular:
`N (fx, orbit) ≡ 0` (five equal entries) and `N (fx, fx) ≡ 2` (the fixed vertices form a triangle).
So `R = 3 N_oo` (the orbit block) is an idempotent `17 × 17` matrix over `ZMod 5` with
`det (1 − 2R) = 1`: **`rankR_even`: the rank of `R` is even** (`IdempotentDet`).
-/

namespace SRG88O5O11.Census

open Finset Matrix
open LinearMap (BilinForm)
open SRG88O5O11.IdempotentDet

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

namespace Labelling

variable {σ : G ≃g G} (L : Labelling σ)

/-! ### Fixed vertices and orbits as one index type -/

/-- The representative vertex of an index. -/
def rep : Fin 3 ⊕ Fin 17 → Fin 88
  | Sum.inl i => L.fx i
  | Sum.inr t => L.pt t 0

/-- The vertices of an index: a fixed vertex or an orbit. -/
def cell : Fin 3 ⊕ Fin 17 → Finset (Fin 88)
  | Sum.inl i => {L.fx i}
  | Sum.inr t => L.orbS t

omit [DecidableRel G.Adj] in
theorem cell_inv (r : Fin 3 ⊕ Fin 17) (y : Fin 88) : σ y ∈ L.cell r ↔ y ∈ L.cell r := by
  cases r with
  | inl i => exact L.single_inv i y
  | inr t => exact L.orbS_inv t y

omit [DecidableRel G.Adj] in
theorem mem_cell_e (z : Fin 3 ⊕ (Fin 17 × ZMod 5)) (r : Fin 3 ⊕ Fin 17) :
    L.e z ∈ L.cell r ↔ r = Sum.map id Prod.fst z := by
  cases r with
  | inl i =>
    cases z with
    | inl j =>
      simp only [cell, Finset.mem_singleton, fx, Sum.map_inl, id]
      constructor
      · intro h; rw [Sum.inl.inj (L.e.injective h)]
      · intro h; rw [Sum.inl.inj h]
    | inr p =>
      simp only [cell, Finset.mem_singleton, fx, Sum.map_inr, reduceCtorEq, iff_false]
      intro h; exact absurd (L.e.injective h) (by simp)
  | inr t =>
    cases z with
    | inl j =>
      simp only [Sum.map_inl, id, reduceCtorEq, iff_false]
      exact L.fx_notMem_orbS j t
    | inr p =>
      simp only [cell, Sum.map_inr, Sum.inr.injEq]
      constructor
      · intro h
        obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
        have := L.e.injective ha
        simp only [Sum.inr.injEq] at this
        rw [← this]
      · intro h
        rw [h]
        exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩

/-- The indicator columns of the cells. -/
def iota : Matrix (Fin 88) (Fin 3 ⊕ Fin 17) ℚ := Matrix.of fun y r => if y ∈ L.cell r then 1 else 0

/-- Evaluation at the representatives. -/
def pick : Matrix (Fin 3 ⊕ Fin 17) (Fin 88) ℚ := Matrix.of fun r y => if y = L.rep r then 1 else 0

omit [DecidableRel G.Adj] in
theorem pick_mulVec (v : Fin 88 → ℚ) (r : Fin 3 ⊕ Fin 17) : (L.pick *ᵥ v) r = v (L.rep r) := by
  simp [pick, Matrix.mulVec, dotProduct]

omit [DecidableRel G.Adj] in
theorem iota_mulVec_mem (c : Fin 3 ⊕ Fin 17 → ℚ) : L.iota *ᵥ c ∈ invQ σ := by
  intro x
  simp only [iota, Matrix.mulVec, dotProduct, Matrix.of_apply, L.cell_inv]

omit [DecidableRel G.Adj] in
/-- An invariant function is constant on the cells. -/
theorem inv_rep (v : Fin 88 → ℚ) (hv : v ∈ invQ σ) (r : Fin 3 ⊕ Fin 17) (y : Fin 88)
    (hy : y ∈ L.cell r) : v y = v (L.rep r) := by
  have hpow : ∀ (k : ℕ) (z : Fin 88), v ((σ ^ k) z) = v z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ']
      change v (σ ((σ ^ k) z)) = _
      rw [hv, ih]
  cases r with
  | inl i => rw [Finset.mem_singleton.mp hy]; rfl
  | inr t =>
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    have h := hpow a.val (L.pt t 0)
    rw [L.pow_apply_pt, zero_add, ZMod.natCast_zmod_val] at h
    exact h

omit [DecidableRel G.Adj] in
/-- `ι · pick` fixes the invariant functions. -/
theorem iota_pick_mulVec (v : Fin 88 → ℚ) (hv : v ∈ invQ σ) : L.iota *ᵥ (L.pick *ᵥ v) = v := by
  funext x
  obtain ⟨z, rfl⟩ := L.e.surjective x
  simp only [iota, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    L.mem_cell_e]
  rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
  have h := L.pick_mulVec v (Sum.map id Prod.fst z)
  simp only [Matrix.mulVec, dotProduct] at h
  rw [h]
  exact (L.inv_rep v hv _ (L.e z) ((L.mem_cell_e z _).mpr rfl)).symm

omit [DecidableRel G.Adj] in
theorem avg_mul_iota (σ : G ≃g G) (L : Labelling σ) : avg σ * L.iota = L.iota := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun c => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  exact avg_mulVec_of_inv σ _ (L.iota_mulVec_mem c)

omit [DecidableRel G.Adj] in
theorem iota_pick_avg (hσ5 : σ ^ 5 = 1) : L.iota * L.pick * avg σ = avg σ := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact L.iota_pick_mulVec _ (avg_mulVec_mem σ hσ5 v)

/-! ### The matrix of `W` on the invariant functions -/

/-- `P = pick · W · ι`. -/
noncomputable def projP : Matrix (Fin 3 ⊕ Fin 17) (Fin 3 ⊕ Fin 17) ℚ := L.pick * projW ℚ G * L.iota

theorem projP_apply (r c : Fin 3 ⊕ Fin 17) :
    L.projP r c = ∑ y ∈ L.cell c, projW ℚ G (L.rep r) y := by
  simp only [projP, pick, iota, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem projP_mul_self (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) : L.projP * L.projP = L.projP := by
  have hWi : L.iota * L.pick * (projW ℚ G * L.iota) = projW ℚ G * L.iota := by
    calc L.iota * L.pick * (projW ℚ G * L.iota)
        = L.iota * L.pick * (projW ℚ G * (avg σ * L.iota)) := by rw [avg_mul_iota]
      _ = L.iota * L.pick * avg σ * projW ℚ G * L.iota := by
          rw [← Matrix.mul_assoc (projW ℚ G), ← avg_mul_projW]; simp only [Matrix.mul_assoc]
      _ = projW ℚ G * L.iota := by
          rw [L.iota_pick_avg hσ5, avg_mul_projW, Matrix.mul_assoc, avg_mul_iota]
  calc L.projP * L.projP = L.pick * projW ℚ G * (L.iota * L.pick * (projW ℚ G * L.iota)) := by
        simp only [projP, Matrix.mul_assoc]
    _ = L.projP := by
        rw [hWi, ← Matrix.mul_assoc, Matrix.mul_assoc L.pick, projW_mul_self ℚ hG]; rfl

/-- **`det (1 − 2P) = −1`**: the invariant part of the range of `T` has dimension 9. -/
theorem det_projP (hG : IsSRG88 G) (hord : orderOf σ = 5) :
    (1 - (2 : ℚ) • L.projP).det = -1 := by
  have hσ5 : σ ^ 5 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  have hP5 : pm ℚ σ ^ 5 = 1 := by rw [pm_pow, hσ5, pm_one]
  have havg : avg σ * avg σ = avg σ := geom_idempotent (pm ℚ σ) hP5
  have hE : avg σ * projW ℚ G * (avg σ * projW ℚ G) = avg σ * projW ℚ G := by
    calc avg σ * projW ℚ G * (avg σ * projW ℚ G) = avg σ * (projW ℚ G * avg σ) * projW ℚ G := by
          simp only [Matrix.mul_assoc]
      _ = avg σ * projW ℚ G := by
          rw [← avg_mul_projW, ← Matrix.mul_assoc, havg, Matrix.mul_assoc, projW_mul_self ℚ hG]
  have hdet := det_one_sub_two_smul_of_idem _ hE
  rw [rank_invariant_range hG σ hord] at hdet
  have hfac : avg σ * projW ℚ G = L.iota * (L.pick * avg σ * projW ℚ G) := by
    conv_lhs => rw [← L.iota_pick_avg hσ5]
    simp only [Matrix.mul_assoc]
  have hcomm : L.pick * avg σ * projW ℚ G * L.iota = L.projP := by
    rw [Matrix.mul_assoc L.pick, avg_mul_projW, Matrix.mul_assoc, Matrix.mul_assoc, avg_mul_iota,
      projP, Matrix.mul_assoc]
  calc (1 - (2 : ℚ) • L.projP).det = (1 + (L.pick * avg σ * projW ℚ G) * ((-2 : ℚ) • L.iota)).det := by
        rw [Matrix.mul_smul, hcomm, sub_eq_add_neg, neg_smul]
    _ = (1 + ((-2 : ℚ) • L.iota) * (L.pick * avg σ * projW ℚ G)).det :=
        (Matrix.det_one_add_mul_comm _ _).symm
    _ = (1 - (2 : ℚ) • (avg σ * projW ℚ G)).det := by
        rw [Matrix.smul_mul, ← hfac, sub_eq_add_neg, neg_smul]
    _ = -1 := by rw [hdet]; norm_num

/-! ### The integer matrix `N = 72 P` and its reduction modulo 5 -/

/-- `N = 72 P`: `N r c = Σ_{y ∈ cell c} (8 T (rep r) y − 5)`. -/
def matN : Matrix (Fin 3 ⊕ Fin 17) (Fin 3 ⊕ Fin 17) ℤ :=
  Matrix.of fun r c => ∑ y ∈ L.cell c, (8 * censusForm G (L.rep r) y - 5)

theorem matN_cast (r c : Fin 3 ⊕ Fin 17) : ((L.matN r c : ℤ) : ℚ) = 72 * L.projP r c := by
  simp only [L.projP_apply, matN, Matrix.of_apply, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [projW_apply]
  ring

theorem matN_mul_self (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) : L.matN * L.matN = (72 : ℤ) • L.matN := by
  ext r c
  have h := congrFun (congrFun (L.projP_mul_self hG hσ5) r) c
  simp only [Matrix.mul_apply] at h ⊢
  rw [Matrix.smul_apply, smul_eq_mul]
  have hq : ((∑ k, L.matN r k * L.matN k c : ℤ) : ℚ) = ((72 * L.matN r c : ℤ) : ℚ) := by
    push_cast
    simp only [L.matN_cast]
    rw [← h, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  exact_mod_cast hq

/-- `det (72 − 2N) = −72²⁰`. -/
theorem det_matN (hG : IsSRG88 G) (hord : orderOf σ = 5) :
    ((72 : ℤ) • (1 : Matrix (Fin 3 ⊕ Fin 17) (Fin 3 ⊕ Fin 17) ℤ) - (2 : ℤ) • L.matN).det =
      -72 ^ 20 := by
  have hq : (((72 : ℤ) • (1 : Matrix (Fin 3 ⊕ Fin 17) (Fin 3 ⊕ Fin 17) ℤ) - (2 : ℤ) • L.matN).map
      fun x => (x : ℚ)) = (72 : ℚ) • (1 - (2 : ℚ) • L.projP) := by
    ext r c
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    push_cast
    rw [L.matN_cast]
    split_ifs <;> ring
  have h := Int.cast_det (R := ℚ) ((72 : ℤ) • (1 : Matrix (Fin 3 ⊕ Fin 17) (Fin 3 ⊕ Fin 17) ℤ) -
    (2 : ℤ) • L.matN)
  rw [hq, Matrix.det_smul, L.det_projP hG hord] at h
  have hc : Fintype.card (Fin 3 ⊕ Fin 17) = 20 := by simp
  rw [hc] at h
  exact_mod_cast h

omit [DecidableRel G.Adj] in
/-- A sum over an orbit of a function invariant under `σ`. -/
theorem sum_orbS_of_inv (g : Fin 88 → ℤ) (hg : ∀ y, g (σ y) = g y) (t : Fin 17) :
    ∑ y ∈ L.orbS t, g y = 5 * g (L.pt t 0) := by
  have hpow : ∀ (k : ℕ) (z : Fin 88), g ((σ ^ k) z) = g z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ']
      change g (σ ((σ ^ k) z)) = _
      rw [hg, ih]
  have hconst : ∀ a : ZMod 5, g (L.pt t a) = g (L.pt t 0) := by
    intro a
    have h := hpow a.val (L.pt t 0)
    rw [L.pow_apply_pt, zero_add, ZMod.natCast_zmod_val] at h
    exact h
  rw [orbS, Finset.sum_image fun a _ b _ h => L.pt_injective t h]
  simp only [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- `N (fx, orbit) = 5 (8 T (fx i) (pt t 0) − 5)`. -/
theorem matN_inl_inr (i : Fin 3) (t : Fin 17) :
    L.matN (Sum.inl i) (Sum.inr t) = 5 * (8 * censusForm G (L.fx i) (L.pt t 0) - 5) := by
  rw [matN, Matrix.of_apply]
  exact L.sum_orbS_of_inv (fun y => 8 * censusForm G (L.fx i) y - 5) (fun y => by
    have h := censusForm_map σ (L.fx i) y
    rw [L.apply_fx] at h
    simp only [h]) t

/-- `N (fx i, fx j) = 27 [i = j] − 5 [i ≠ j]`: the fixed vertices form a triangle. -/
theorem matN_inl_inl (hG : IsSRG88 G) (i j : Fin 3) :
    L.matN (Sum.inl i) (Sum.inl j) = if i = j then 27 else -5 := by
  have h := L.form_avec_avec hG i j
  rw [L.form_avec_avec_eq hG] at h
  have hT : censusForm G (L.fx i) (L.fx j) = if i = j then 4 else 0 := by
    split_ifs at h ⊢ <;> exact_mod_cast h.symm
  rw [matN, Matrix.of_apply]
  simp only [cell, rep, Finset.sum_singleton, hT]
  split_ifs <;> norm_num

/-! ### The orbit block modulo 5 -/

/-- The orbit block of `N` modulo 5. -/
def matNoo : Matrix (Fin 17) (Fin 17) (ZMod 5) :=
  Matrix.of fun s t => ((L.matN (Sum.inr s) (Sum.inr t) : ℤ) : ZMod 5)

/-- `R = 3 N_oo` (`3 = 72⁻¹` modulo 5): the matrix of `W` on the orbit coordinates modulo 5. -/
def matR : Matrix (Fin 17) (Fin 17) (ZMod 5) := (3 : ZMod 5) • L.matNoo

theorem matR_mul_self (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) : L.matR * L.matR = L.matR := by
  have hN := L.matN_mul_self hG hσ5
  have hoo : L.matNoo * L.matNoo = (2 : ZMod 5) • L.matNoo := by
    ext s t
    have h := congrFun (congrFun hN (Sum.inr s)) (Sum.inr t)
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, smul_eq_mul] at h
    simp only [L.matN_inl_inr] at h
    have h5 := congrArg (Int.cast : ℤ → ZMod 5) h
    push_cast at h5
    rw [show (5 : ZMod 5) = 0 from by decide] at h5
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add] at h5
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [matNoo, Matrix.of_apply]
    rw [h5, show (72 : ZMod 5) = 2 from by decide]
  rw [matR, Matrix.smul_mul, Matrix.mul_smul, hoo, smul_smul, smul_smul]
  congr 1

/-- `det (1 − 2R) = 1`. -/
theorem det_one_sub_two_matR (hG : IsSRG88 G) (hord : orderOf σ = 5) :
    (1 - (2 : ZMod 5) • L.matR).det = 1 := by
  set D := ((72 : ℤ) • (1 : Matrix (Fin 3 ⊕ Fin 17) (Fin 3 ⊕ Fin 17) ℤ) - (2 : ℤ) • L.matN).map
    fun x => (x : ZMod 5) with hD
  have hdet : D.det = -1 := by
    rw [hD, ← Int.cast_det, L.det_matN hG hord]
    decide
  have h12 : D.toBlocks₁₂ = 0 := by
    ext i t
    simp only [hD, Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, L.matN_inl_inr, Matrix.zero_apply]
    simp only [reduceCtorEq, ite_false, smul_eq_mul]
    push_cast
    rw [show (5 : ZMod 5) = 0 from by decide]
    ring
  have h11 : D.toBlocks₁₁ = (3 : ZMod 5) • (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) := by
    ext i j
    simp only [hD, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, L.matN_inl_inl hG, Sum.inl.injEq]
    split_ifs <;> decide
  have h22 : D.toBlocks₂₂ = (2 : ZMod 5) • (1 - (2 : ZMod 5) • L.matR) := by
    ext s t
    simp only [hD, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq, matR, matNoo, smul_eq_mul]
    push_cast
    have h72 : (72 : ZMod 5) = 2 := by decide
    have h12' : (12 : ZMod 5) = 2 := by decide
    split_ifs
    · rw [h72]; linear_combination (L.matN (Sum.inr s) (Sum.inr t) : ZMod 5) * h12'
    · rw [h72]; linear_combination (L.matN (Sum.inr s) (Sum.inr t) : ZMod 5) * h12'
  rw [← Matrix.fromBlocks_toBlocks D, h12, Matrix.det_fromBlocks_zero₁₂, h11, h22,
    Matrix.det_smul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, Fintype.card_fin] at hdet
  have key : ∀ x : ZMod 5, 3 ^ 3 * 1 * (2 ^ 17 * x) = -1 → x = 1 := by decide
  exact key _ hdet

/-- **The rank of `R` is even.** -/
theorem rankR_even (hG : IsSRG88 G) (hord : orderOf σ = 5) : Even L.matR.rank := by
  have hσ5 : σ ^ 5 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  have hne : (1 : ZMod 5) ≠ -1 := by decide
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := det_one_sub_two_smul_of_idem L.matR (L.matR_mul_self hG hσ5)
  rw [L.det_one_sub_two_matR hG hord] at h
  rcases Nat.even_or_odd L.matR.rank with he | ho
  · exact he
  · rw [ho.neg_one_pow] at h
    exact absurd h hne

/-! ### The 5-part of the discriminant group of the census lattice: the map `ψ` -/

omit [DecidableRel G.Adj] in
/-- A function invariant under `σ` is constant on each orbit. -/
theorem const_orbS {β : Type*} (g : Fin 88 → β) (hg : ∀ y, g (σ y) = g y) (t : Fin 17) (a : ZMod 5) :
    g (L.pt t a) = g (L.pt t 0) := by
  have hpow : ∀ (k : ℕ) (z : Fin 88), g ((σ ^ k) z) = g z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ']
      change g (σ ((σ ^ k) z)) = _
      rw [hg, ih]
  have h := hpow a.val (L.pt t 0)
  rw [L.pow_apply_pt, zero_add, ZMod.natCast_zmod_val] at h
  exact h

omit [DecidableRel G.Adj] in
/-- A sum over the vertices, split into the fixed vertices and the orbits (any coefficients). -/
theorem sum_split' {β : Type*} [AddCommMonoid β] (g : Fin 88 → β) :
    ∑ y, g y = ∑ i, g (L.fx i) + ∑ t, ∑ a : ZMod 5, g (L.pt t a) := by
  rw [← Equiv.sum_comp L.e g, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem censusRoot_mulVec_mulVec (hG : IsSRG88 G) (c : Fin 88 → ℚ) :
    (censusRoot G) *ᵥ ((censusRoot G) *ᵥ c) = formVec G c := by
  funext y
  rw [Matrix.mulVec_mulVec, formVec_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, censusRoot_mul_self hG]

/-- The data of a vector of the dual lattice: `x = S c`, `5 T c` integral, `T c` integral at the fixed
vertices. -/
theorem dual_data (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) (x : Space σ)
    (hx : x ∈ (form σ).dualSubmodule (lattice σ)) :
    ∃ (c : Fin 88 → ℚ) (τ : Fin 88 → ℤ), c ∈ invQ σ ∧ x.val = (censusRoot G) *ᵥ c ∧
      (∀ y, 5 * formVec G c y = τ y) ∧ ∀ i, ∃ n : ℤ, formVec G c (L.fx i) = n := by
  obtain ⟨c, τ, -, hc, hxc, hτ, -⟩ := dual_integrality hG σ hσ5 (L.fx 0) (L.apply_fx 0) x hx
  refine ⟨c, τ, hc, hxc, hτ, fun i => ?_⟩
  obtain ⟨c', -, ta', -, hxc', -, hta'⟩ :=
    dual_integrality hG σ hσ5 (L.fx i) (L.apply_fx i) x hx
  have h : formVec G c = formVec G c' := by
    rw [← censusRoot_mulVec_mulVec hG, ← censusRoot_mulVec_mulVec hG, ← hxc, ← hxc']
  exact ⟨ta', by rw [h]; exact hta'⟩

include L in
/-- `5 S x` is an integer function for `x` in the dual lattice. -/
theorem five_int (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) (x : Space σ)
    (hx : x ∈ (form σ).dualSubmodule (lattice σ)) (y : Fin 88) :
    ∃ n : ℤ, 5 * ((censusRoot G) *ᵥ x.val) y = n := by
  obtain ⟨c, τ, -, hxc, hτ, -⟩ := L.dual_data hG hσ5 x hx
  exact ⟨τ y, by rw [hxc, censusRoot_mulVec_mulVec hG, hτ]⟩

/-- `ψ x = 5 (S x)` at the orbit representatives, modulo 5. -/
noncomputable def psiFun (x : Space σ) : Fin 17 → ZMod 5 :=
  fun s => ((⌊5 * ((censusRoot G) *ᵥ x.val) (L.pt s 0)⌋ : ℤ) : ZMod 5)

theorem psiFun_eq (x : Space σ) (s : Fin 17) (n : ℤ)
    (hn : 5 * ((censusRoot G) *ᵥ x.val) (L.pt s 0) = n) : L.psiFun x s = (n : ZMod 5) := by
  rw [psiFun, hn, Int.floor_intCast]

/-- `ψ` as a `ℤ`-linear map on the dual lattice. -/
noncomputable def psi (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) :
    (form σ).dualSubmodule (lattice σ) →ₗ[ℤ] (Fin 17 → ZMod 5) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x => L.psiFun x.val
      map_zero' := by
        funext s
        rw [L.psiFun_eq _ s 0 (by simp)]
        simp
      map_add' := fun x y => by
        funext s
        obtain ⟨n, hn⟩ := L.five_int hG hσ5 x.val x.2 (L.pt s 0)
        obtain ⟨m, hm⟩ := L.five_int hG hσ5 y.val y.2 (L.pt s 0)
        have hxy : 5 * ((censusRoot G) *ᵥ (x + y).val.val) (L.pt s 0) = ((n + m : ℤ) : ℚ) := by
          rw [Submodule.coe_add, Submodule.coe_add, Matrix.mulVec_add, Pi.add_apply, mul_add, hn, hm]
          push_cast
          ring
        rw [Pi.add_apply, L.psiFun_eq _ s _ hxy, L.psiFun_eq _ s _ hn, L.psiFun_eq _ s _ hm]
        push_cast
        ring }

theorem psi_apply (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) (x : (form σ).dualSubmodule (lattice σ)) :
    L.psi hG hσ5 x = L.psiFun x.val := rfl

/-- `ψ` vanishes on the lattice. -/
theorem psiFun_of_mem_lattice (hG : IsSRG88 G) (x : Space σ) (hx : x ∈ lattice σ) :
    L.psiFun x = 0 := by
  obtain ⟨u, -, hxu⟩ := (mem_lattice σ x).mp hx
  funext s
  have h : 5 * ((censusRoot G) *ᵥ x.val) (L.pt s 0) =
      ((5 * ∑ z, censusForm G (L.pt s 0) z * u z : ℤ) : ℚ) := by
    rw [hxu, censusRoot_mulVec_mulVec hG, formVec_apply]
    push_cast
    rfl
  rw [L.psiFun_eq x s _ h, Pi.zero_apply]
  push_cast
  rw [show (5 : ZMod 5) = 0 from by decide, zero_mul]

/-- **`72 · ker ψ ⊆ Φ`.** -/
theorem seventytwo_mem (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) (x : Space σ)
    (hx : x ∈ (form σ).dualSubmodule (lattice σ)) (h0 : L.psiFun x = 0) :
    (72 : ℤ) • x ∈ lattice σ := by
  obtain ⟨c, τ, hc, hxc, hτ, hfx⟩ := L.dual_data hG hσ5 x hx
  have ht_inv : ∀ z, formVec G c (σ z) = formVec G c z := formVec_map σ c hc
  have hτinv : ∀ y, τ (σ y) = τ y := by
    intro y
    have h1 := hτ (σ y)
    rw [ht_inv, hτ y] at h1
    exact_mod_cast h1.symm
  -- `T c` is an integer function
  have hint : ∀ y, ∃ n : ℤ, formVec G c y = n := by
    intro y
    obtain ⟨z, rfl⟩ := L.e.surjective y
    cases z with
    | inl i => exact hfx i
    | inr p =>
      obtain ⟨t, a⟩ := p
      have hconst : L.e (Sum.inr (t, a)) = L.pt t a := rfl
      have hs := congrFun h0 t
      have hn : 5 * ((censusRoot G) *ᵥ x.val) (L.pt t 0) = τ (L.pt t 0) := by
        rw [hxc, censusRoot_mulVec_mulVec hG, hτ]
      rw [L.psiFun_eq x t _ hn, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hs
      obtain ⟨k, hk⟩ := hs
      refine ⟨k, ?_⟩
      rw [hconst, L.const_orbS (formVec G c) ht_inv t a]
      have := hτ (L.pt t 0)
      rw [hk] at this
      push_cast at this
      linarith
  choose n hn using hint
  have hninv : ∀ y, n (σ y) = n y := by
    intro y
    have h1 := hn (σ y)
    rw [ht_inv, hn y] at h1
    exact_mod_cast h1.symm
  set a := L.fx 0
  have ha : σ a = a := L.apply_fx 0
  have hE : ((∑ z, censusForm G a z * n z - 9 * n a : ℤ) : ℚ) = 40 * ∑ y, c y := by
    push_cast
    have h1 : ∑ z, (censusForm G a z : ℚ) * (n z : ℚ) = formVec G (formVec G c) a := by
      rw [formVec_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← hn z]
    rw [h1, formVec_formVec hG, ← hn a]
    ring
  set E : ℤ := ∑ z, censusForm G a z * n z - 9 * n a with hEdef
  have huinv : ∀ y, 8 * n (σ y) - E * unitVec G a (σ y) = 8 * n y - E * unitVec G a y := by
    intro y
    rw [hninv, unitVec_map σ a ha]
  refine (mem_lattice σ _).mpr ⟨fun y => 8 * n y - E * unitVec G a y, huinv, ?_⟩
  have hval : ((72 : ℤ) • x).val = (72 : ℚ) • (censusRoot G).mulVec c := by
    have h1 : ((72 : ℤ) • x).val = (72 : ℤ) • x.val := map_zsmul (Space σ).subtype 72 x
    rw [h1, hxc]
    funext w
    simp
  rw [hval]
  symm
  apply censusRoot_mulVec_eq_of
  · intro w
    have e : ∀ y, (censusForm G w y : ℚ) * ((8 * n y - E * unitVec G a y : ℤ) : ℚ) =
        8 * ((censusForm G w y : ℚ) * formVec G c y) -
          (E : ℚ) * ((censusForm G w y : ℚ) * ((unitVec G a y : ℤ) : ℚ)) := by
      intro y
      push_cast
      rw [← hn y]
      ring
    have h1 : ∑ y, (censusForm G w y : ℚ) * formVec G c y = formVec G (formVec G c) w := rfl
    have h2 : ∑ y, (censusForm G w y : ℚ) * ((unitVec G a y : ℤ) : ℚ) = 8 := formVec_unitVec hG a w
    rw [formVec_apply]
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, formVec_formVec hG, hE]
    ring
  · have e : ∀ y, ((8 * n y - E * unitVec G a y : ℤ) : ℚ) =
        8 * formVec G c y - (E : ℚ) * ((unitVec G a y : ℤ) : ℚ) := by
      intro y
      push_cast
      rw [← hn y]
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_formVec hG, sum_unitVec hG, hE]
    ring

/-- `(R ū)(s) = 4 Σ_z T (pt s 0) z · u z` modulo 5, for an invariant integer function `u` that vanishes
modulo 5 at the fixed vertices. -/
theorem matR_mulVec (u : Fin 88 → ℤ) (hu : ∀ y, u (σ y) = u y)
    (hfx : ∀ i, (u (L.fx i) : ZMod 5) = 0) (s : Fin 17) :
    (L.matR *ᵥ fun t => (u (L.pt t 0) : ZMod 5)) s =
      4 * ((∑ z, censusForm G (L.pt s 0) z * u z : ℤ) : ZMod 5) := by
  push_cast
  rw [L.sum_split' (fun z => (censusForm G (L.pt s 0) z : ZMod 5) * (u z : ZMod 5))]
  simp only [hfx, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hN : ((L.matN (Sum.inr s) (Sum.inr t) : ℤ) : ZMod 5) =
      ∑ a : ZMod 5, (8 * (censusForm G (L.pt s 0) (L.pt t a) : ZMod 5) - 5) := by
    rw [matN, Matrix.of_apply]
    simp only [rep, cell]
    rw [orbS, Finset.sum_image fun a _ b _ h => L.pt_injective t h]
    push_cast
    rfl
  have hR : L.matR s t = 3 * ((L.matN (Sum.inr s) (Sum.inr t) : ℤ) : ZMod 5) := rfl
  rw [hR, hN, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [L.const_orbS u hu t a]
  have key : ∀ T w : ZMod 5, 3 * (8 * T - 5) * w = 4 * (T * w) := by decide
  exact key _ _

/-- A vector `S c` with `c` invariant, `5 T c` integral and `T c` integral at the fixed vertices lies
in the dual lattice. -/
theorem mem_dual_of (hG : IsSRG88 G) (x : Space σ) (c : Fin 88 → ℚ) (hc : c ∈ invQ σ)
    (hxc : x.val = (censusRoot G) *ᵥ c) (h5 : ∀ y, ∃ n : ℤ, 5 * formVec G c y = n)
    (hfx : ∀ i, ∃ n : ℤ, formVec G c (L.fx i) = n) :
    x ∈ (form σ).dualSubmodule (lattice σ) := by
  intro φ hφ
  obtain ⟨u, hu, hφu⟩ := (mem_lattice σ φ).mp hφ
  have ht_inv : ∀ z, formVec G c (σ z) = formVec G c z := formVec_map σ c hc
  choose m hm using h5
  choose n hn using hfx
  have horb : ∀ t, ∑ a : ZMod 5, formVec G c (L.pt t a) * (u (L.pt t a) : ℚ) =
      ((m (L.pt t 0) * u (L.pt t 0) : ℤ) : ℚ) := by
    intro t
    have e : ∀ a, formVec G c (L.pt t a) * (u (L.pt t a) : ℚ) =
        formVec G c (L.pt t 0) * (u (L.pt t 0) : ℚ) := fun a => by
      rw [L.const_orbS _ ht_inv t a, L.const_orbS u hu t a]
    simp only [e, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    rw [← hm]
    ring
  have hval : form σ x φ = ((∑ i, n i * u (L.fx i) + ∑ t, m (L.pt t 0) * u (L.pt t 0) : ℤ) : ℚ) := by
    rw [form_apply, hxc, hφu, censusRoot_dot' hG,
      L.sum_split' (fun y => formVec G c y * ((u y : ℤ) : ℚ))]
    simp only [hn, horb]
    push_cast
    rfl
  rw [hval]
  exact Submodule.mem_one.mpr ⟨_, rfl⟩

/-- **The image of `ψ` is contained in the fixed space of `R`.** -/
theorem matR_mulVec_psiFun (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) (x : Space σ)
    (hx : x ∈ (form σ).dualSubmodule (lattice σ)) : L.matR *ᵥ L.psiFun x = L.psiFun x := by
  obtain ⟨c, τ, hc, hxc, hτ, hfx⟩ := L.dual_data hG hσ5 x hx
  have ht_inv : ∀ z, formVec G c (σ z) = formVec G c z := formVec_map σ c hc
  have hτinv : ∀ y, τ (σ y) = τ y := by
    intro y
    have h1 := hτ (σ y)
    rw [ht_inv, hτ y] at h1
    exact_mod_cast h1.symm
  have hpsi : L.psiFun x = fun s => (τ (L.pt s 0) : ZMod 5) := by
    funext s
    exact L.psiFun_eq x s _ (by rw [hxc, censusRoot_mulVec_mulVec hG, hτ])
  have hτfx : ∀ i, (τ (L.fx i) : ZMod 5) = 0 := by
    intro i
    obtain ⟨n, hn⟩ := hfx i
    have h1 := hτ (L.fx i)
    rw [hn] at h1
    have h' : τ (L.fx i) = 5 * n := by exact_mod_cast h1.symm
    rw [h']
    push_cast
    rw [show (5 : ZMod 5) = 0 from by decide, zero_mul]
  have hid : ∀ y, 72 * τ y = 8 * ∑ z, censusForm G y z * τ z - 5 * ∑ z, τ z := by
    intro y
    have hq : ((72 * τ y : ℤ) : ℚ) = ((8 * ∑ z, censusForm G y z * τ z - 5 * ∑ z, τ z : ℤ) : ℚ) := by
      push_cast
      simp only [← hτ]
      have h1 : ∑ z, (censusForm G y z : ℚ) * (5 * formVec G c z) = 5 * formVec G (formVec G c) y := by
        rw [formVec_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
      have h2 : ∑ z, 5 * formVec G c z = 5 * (64 * ∑ y, c y) := by
        rw [← Finset.mul_sum, sum_formVec hG]
      rw [h1, h2, formVec_formVec hG]
      ring
    exact_mod_cast hq
  rw [hpsi]
  funext s
  rw [L.matR_mulVec τ hτinv hτfx s]
  have h := congrArg (Int.cast : ℤ → ZMod 5) (hid (L.pt s 0))
  push_cast at h ⊢
  have key : ∀ X Y t : ZMod 5, 72 * t = 8 * X - 5 * Y → 4 * X = t := by decide
  exact key _ _ _ h

/-- **Every vector `R v` is in the image of `ψ`.** -/
theorem exists_psiFun (hG : IsSRG88 G) (v : Fin 17 → ZMod 5) :
    ∃ x ∈ (form σ).dualSubmodule (lattice σ), L.psiFun x = L.matR *ᵥ v := by
  let u : Fin 88 → ℤ := fun y => Sum.elim (fun _ => 0) (fun p => ((v p.1).val : ℤ)) (L.e.symm y)
  have hu_fx : ∀ i, u (L.fx i) = 0 := by intro i; simp [u, fx]
  have hu_pt : ∀ t a, u (L.pt t a) = (v t).val := by intro t a; simp [u, pt]
  have hu : ∀ y, u (σ y) = u y := by
    intro y
    obtain ⟨z, rfl⟩ := L.e.surjective y
    cases z with
    | inl i =>
      change u (σ (L.fx i)) = u (L.fx i)
      rw [L.apply_fx]
    | inr p =>
      obtain ⟨t, a⟩ := p
      change u (σ (L.pt t a)) = u (L.pt t a)
      rw [L.apply_pt, hu_pt, hu_pt]
  let c : Fin 88 → ℚ := fun y => 144 / 5 * (u y : ℚ) - 45 / 32 * ∑ z, (u z : ℚ)
  have hc : c ∈ invQ σ := fun y => by simp only [c, hu]
  let x : Space σ := ⟨(censusRoot G) *ᵥ c, Submodule.mem_map.mpr ⟨c, hc, rfl⟩⟩
  have hrow : ∀ y, ∑ z, (censusForm G y z : ℚ) = 64 := fun y => by
    exact_mod_cast sum_censusForm_row hG y
  have htc : ∀ y, formVec G c y =
      144 / 5 * ((∑ z, censusForm G y z * u z : ℤ) : ℚ) - 90 * ((∑ z, u z : ℤ) : ℚ) := by
    intro y
    simp only [formVec_apply, c, mul_sub, Finset.sum_sub_distrib]
    push_cast
    have e1 : ∑ z, (censusForm G y z : ℚ) * (144 / 5 * (u z : ℚ)) =
        144 / 5 * ∑ z, (censusForm G y z : ℚ) * (u z : ℚ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    have e2 : ∑ z, (censusForm G y z : ℚ) * (45 / 32 * ∑ w, (u w : ℚ)) =
        (∑ z, (censusForm G y z : ℚ)) * (45 / 32 * ∑ w, (u w : ℚ)) := by rw [Finset.sum_mul]
    rw [e1, e2, hrow]
    ring
  -- `T u` at a fixed vertex is divisible by 5
  have hTfx : ∀ i, ∑ z, censusForm G (L.fx i) z * u z =
      5 * ∑ t, censusForm G (L.fx i) (L.pt t 0) * u (L.pt t 0) := by
    intro i
    have hginv : ∀ y, censusForm G (L.fx i) (σ y) * u (σ y) = censusForm G (L.fx i) y * u y := by
      intro y
      have h := censusForm_map σ (L.fx i) y
      rw [L.apply_fx] at h
      rw [h, hu]
    rw [L.sum_split' (fun z => censusForm G (L.fx i) z * u z)]
    simp only [hu_fx, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [L.const_orbS (fun z => censusForm G (L.fx i) z * u z) hginv t, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨x, L.mem_dual_of hG x c hc rfl (fun y => ⟨144 * ∑ z, censusForm G y z * u z - 450 * ∑ z, u z,
    by rw [htc]; push_cast; ring⟩) (fun i => ⟨144 * ∑ t, censusForm G (L.fx i) (L.pt t 0) * u (L.pt t 0)
      - 90 * ∑ z, u z, by rw [htc, hTfx]; push_cast; ring⟩), ?_⟩
  funext s
  have hx5 : 5 * ((censusRoot G) *ᵥ x.val) (L.pt s 0) =
      ((144 * ∑ z, censusForm G (L.pt s 0) z * u z - 450 * ∑ z, u z : ℤ) : ℚ) := by
    change 5 * ((censusRoot G) *ᵥ ((censusRoot G) *ᵥ c)) (L.pt s 0) = _
    rw [censusRoot_mulVec_mulVec hG, htc]
    push_cast
    ring
  rw [L.psiFun_eq x s _ hx5]
  have hv : v = fun t => (u (L.pt t 0) : ZMod 5) := by
    funext t
    rw [hu_pt]
    simp
  rw [hv, L.matR_mulVec u hu (fun i => by rw [hu_fx]; rfl) s]
  push_cast
  have key : ∀ X Y : ZMod 5, 144 * X - 450 * Y = 4 * X := by decide
  exact key _ _

open IntegralLattices.DiscriminantGroup in
/-- **The 5-adic valuation of `|Φ# / Φ|` is the rank of `R`**: `ψ` induces a map from the discriminant
group onto the range of `R`, whose kernel is killed by 72. -/
theorem padicValNat_card_disc_lattice (hG : IsSRG88 G) (hord : orderOf σ = 5) :
    padicValNat 5 (Nat.card (Disc (form σ) (lattice σ))) = L.matR.rank := by
  classical
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hσ5 : σ ^ 5 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  have hdual : ∀ x ∈ (form σ).dualSubmodule (lattice σ), ((360 : ℕ) : ℤ) • x ∈ lattice σ := by
    exact_mod_cast lattice_dual hG σ hσ5 (L.fx 0) (L.apply_fx 0)
  have : Finite (Disc (form σ) (lattice σ)) :=
    IntegralLattices.MaximalEvenEnlargement.discriminant_finite (form σ) (lattice σ) 360 hdual (lattice_fg σ)
      (lattice σ) le_rfl
  have hker0 : latticeInDual (form σ) (lattice σ) ≤ LinearMap.ker (L.psi hG hσ5) := by
    intro x hx
    rw [LinearMap.mem_ker, psi_apply]
    exact L.psiFun_of_mem_lattice hG x.val hx
  set ψb := (latticeInDual (form σ) (lattice σ)).liftQ (L.psi hG hσ5) hker0 with hψb
  have hcard := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker ψb)
  have hq : Nat.card (Disc (form σ) (lattice σ) ⧸ LinearMap.ker ψb) = Nat.card (LinearMap.range ψb) :=
    Nat.card_congr ψb.quotKerEquivRange.toEquiv
  have hrange : (LinearMap.range ψb : Set (Fin 17 → ZMod 5)) =
      (LinearMap.range L.matR.mulVecLin : Set (Fin 17 → ZMod 5)) := by
    rw [hψb, Submodule.range_liftQ]
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨L.psiFun x.val, L.matR_mulVec_psiFun hG hσ5 x.val x.2⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨x, hx, hxv⟩ := L.exists_psiFun hG v
      exact ⟨⟨x, hx⟩, hxv⟩
  have hR : Nat.card (LinearMap.range ψb) = 5 ^ L.matR.rank := by
    have h1 : Nat.card (LinearMap.range ψb) = Nat.card (LinearMap.range L.matR.mulVecLin) :=
      Nat.card_congr (Set.equivOfEq hrange)
    rw [h1, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 5), ZMod.card]
    rfl
  have hker : ¬ 5 ∣ Nat.card (LinearMap.ker ψb) := by
    intro h5
    obtain ⟨q, hq5⟩ := exists_prime_addOrderOf_dvd_card' 5 h5
    have h72 : (72 : ℕ) • q = 0 := by
      obtain ⟨q, hqk⟩ := q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      apply Subtype.ext
      have hx0 : L.psiFun x.val = 0 := by
        have := LinearMap.mem_ker.mp hqk
        rwa [hψb, Submodule.mkQ_apply, Submodule.liftQ_apply, psi_apply] at this
      have hm := L.seventytwo_mem hG hσ5 x.val x.2 hx0
      change (72 : ℕ) • (latticeInDual (form σ) (lattice σ)).mkQ x = 0
      rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change ((72 : ℕ) • x).val ∈ lattice σ
      have : ((72 : ℕ) • x).val = (72 : ℤ) • x.val := by
        rw [Submodule.coe_smul_of_tower]
        exact (natCast_zsmul _ 72).symm
      rw [this]
      exact hm
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h72
    rw [hq5] at hdvd
    exact absurd hdvd (by decide)
  have hpos : Nat.card (LinearMap.ker ψb) ≠ 0 := Nat.card_pos.ne'
  rw [hcard, hq, hR, Nat.padicValNat_def, Nat.multiplicity_mul hpos (pow_ne_zero _ (by norm_num)),
    multiplicity_eq_zero_of_not_dvd hker, Nat.multiplicity_prime_pow, zero_add]

end Labelling

open IntegralLattices.DiscriminantGroup IntegralLattices.MaximalEvenEnlargement in
/-- **The 5-adic valuation of the order of the discriminant group of every even overlattice of the
census lattice is even**: `|Φ#/Φ| = |M#/M| [M : Φ]²` and the valuation for `Φ`
is the rank of the idempotent `R`, which is even.  So the genera of determinant 30 (21.7, item 5) do
not occur. -/
theorem even_padicValNat_five_disc (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M) :
    Even (padicValNat 5 (Nat.card (Disc (form σ) M))) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hσ5 : σ ^ 5 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  obtain ⟨L⟩ := exists_labelling σ hord (phi_eq_three_of_orderOf_eq_five σ hord hG)
  have hdual : ∀ x ∈ (form σ).dualSubmodule (lattice σ), ((360 : ℕ) : ℤ) • x ∈ lattice σ := by
    exact_mod_cast lattice_dual hG σ hσ5 (L.fx 0) (L.apply_fx 0)
  have : Submodule.IsFullLattice ℚ (lattice σ) :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ (lattice_fg σ),
      span_eq_top := lattice_spans σ }
  have : Submodule.IsFullLattice ℚ M :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ (overlattice_fg (form σ) (lattice σ) 360 hdual (lattice_fg σ) M
        hM.1 hM.2.1),
      span_eq_top := overlattice_span (lattice σ) (lattice_spans σ) M hM.1 }
  have : Finite (Disc (form σ) M) :=
    discriminant_finite (form σ) (lattice σ) 360 hdual (lattice_fg σ) M hM.1
  have : Finite (Disc (form σ) (lattice σ)) :=
    discriminant_finite (form σ) (lattice σ) 360 hdual (lattice_fg σ) (lattice σ) le_rfl
  have heq := LatticeIndex.card_disc_eq (form_nondegenerate σ) (lattice σ) M hM.1 hM.2.1
  have hΦ := L.padicValNat_card_disc_lattice hG hord
  have hM0 : Nat.card (Disc (form σ) M) ≠ 0 := Nat.card_pos.ne'
  have hΦ0 : Nat.card (Disc (form σ) (lattice σ)) ≠ 0 := Nat.card_pos.ne'
  have hidx : (lattice σ).toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 := by
    intro h0
    rw [h0] at heq
    simp at heq
    exact hΦ0 heq
  rw [heq, Nat.padicValNat_def, Nat.multiplicity_mul hM0 (pow_ne_zero _ hidx), Nat.multiplicity_pow,
    ← Nat.padicValNat_def] at hΦ
  have hR := L.rankR_even hG hord
  rw [← hΦ] at hR
  exact (Nat.even_add.mp hR).mpr (even_two_mul _)

open IntegralLattices.DiscriminantGroup IntegralLattices.MaximalEvenEnlargement in
/-- **If the discriminant group of an even overlattice `M` of the census lattice has an element of
order 5, its order is divisible by 25.**  With `disc_realizes_or_five`: the discriminant form is `x²/12`
on `ℤ/6`, or `|M#/M|` is divisible by 25 (the genus of determinant 150); determinant 30 is excluded. -/
theorem twentyfive_dvd_card_disc (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5)
    (M : Submodule ℤ (Space σ)) (hM : Admissible (form σ) (lattice σ) M)
    (q : Disc (form σ) M) (hq : q ≠ 0) (h5 : (5 : ℤ) • q = 0) :
    25 ∣ Nat.card (Disc (form σ) M) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hσ5 : σ ^ 5 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  obtain ⟨a, ha⟩ := exists_fixed hG σ hord
  have hdual : ∀ x ∈ (form σ).dualSubmodule (lattice σ), ((360 : ℕ) : ℤ) • x ∈ lattice σ := by
    exact_mod_cast lattice_dual hG σ hσ5 a ha
  have : Finite (Disc (form σ) M) :=
    discriminant_finite (form σ) (lattice σ) 360 hdual (lattice_fg σ) M hM.1
  have h0 : Nat.card (Disc (form σ) M) ≠ 0 := Nat.card_pos.ne'
  have h5n : (5 : ℕ) • q = 0 := by exact_mod_cast h5
  have hord5 : addOrderOf q = 5 := by
    rcases (Nat.dvd_prime Nat.prime_five).mp (addOrderOf_dvd_of_nsmul_eq_zero h5n) with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h) hq
    · exact h
  have hdvd : 5 ∣ Nat.card (Disc (form σ) M) := hord5 ▸ addOrderOf_dvd_natCard q
  have hv1 : 1 ≤ padicValNat 5 (Nat.card (Disc (form σ) M)) := by
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd h0 hdvd
  obtain ⟨k, hk⟩ := even_padicValNat_five_disc hG σ hord M hM
  have hv2 : 2 ≤ padicValNat 5 (Nat.card (Disc (form σ) M)) := by omega
  rw [Nat.padicValNat_def] at hv2
  exact (multiplicity_dvd_iff_le h0).mpr hv2

end SRG88O5O11.Census
