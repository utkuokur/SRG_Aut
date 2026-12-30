import KovalSRG69.Catalogue.Chain
import KovalSRG69.Catalogue.Checks
import KovalSRG69.Catalogue.TypeI
import SMSFormula.FinitenessBoundedGramCore
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.IntervalCases

/-!
# Lower bounds for `|Aut G|` by explicit automorphisms

For the rows of Borcherds' table which the isometry invariants (`Invariants.lean`, `InvRow.lean`) do not separate,
a lower bound `N ≤ |Aut G|` for one row of each pair, which separates it from a row with `|Aut| ≤ N' < N` (`sepB` of
`Det8/Assembly.lean`).  The bound comes from a *transversal certificate* (`Cert`, `card_ge`):

* base vectors `b_0, …, b_{K-1}`;
* generators `g_s` (`Gen`): an explicit integer matrix `M` with `Mᵀ G M = G` (`Gen.mat`, checked with the columns of `M`
  and of `G M`), or the reflection `x ↦ x - c ⟨x, r⟩ r` in a vector `r` with `c ⟨r, r⟩ = 2` (`Gen.refl`; it is an
  automorphism for every symmetric `G`, `refl_isom`); an `M` with `Mᵀ G M = G` is invertible since `det G ≠ 0`
  (`isUnit_of_isom`).  Each `g_s` has a level `ℓ_s` and fixes `b_0, …, b_{ℓ_s - 1}`;
* for each level `k` a Schreier tree (`entryOK`): vectors `o_0 = b_k, o_1, …`, pairwise distinct (`ndOK`), with
  `o_t = g_s o_p` for some `p < t` and some generator of level `ℓ_s ≥ k`.

Then every `o_t` lies in the orbit of `b_k` under the pointwise stabiliser `H_k` of `b_0, …, b_{k-1}` (induction on
`t`), so `|H_k b_k| ≥ #o`; and `|Aut G| = |H_K| ∏_k |H_k b_k|` (orbits and stabilisers along the chain,
`card_stabUpTo_succ` of `Chain.lean`) with `|H_K| ≥ 1`, as `Aut G` is finite for positive definite `G`
(`finite_autGroup_of_posDef`: the SMS library's `isometryGroup_finite`; `Completeness.lean` proves the same, but its
imports need about 2 GB more memory).  All checks are Boolean functions of lists, evaluated by the kernel.
-/

namespace KovalSRG69.Catalogue

open Finset Matrix

namespace AutLower

variable {n : ℕ}

/-! ### Vectors and matrices as lists -/

/-- The vector of a list (zero outside). -/
def toVec (n : ℕ) (v : List ℤ) : Fin n → ℤ := fun a => v.getD a 0

/-- The matrix of a list of rows (zero outside). -/
def toMat (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => lget M i j

/-- `M v` for a list `M` of rows. -/
def mvL (n : ℕ) (M : List (List ℤ)) (v : List ℤ) : List ℤ := M.map fun row => dotN n row v

theorem dotN_eq_sum (u v : List ℤ) : dotN n u v = ∑ a : Fin n, u.getD a 0 * v.getD a 0 := by
  rw [dotN_eq, lsum_eq, Fin.sum_univ_eq_sum_range (fun a => u.getD a 0 * v.getD a 0)]

theorem dotN_nil (v : List ℤ) : dotN n [] v = 0 := by
  simp [dotN_eq_sum]

theorem mvL_getD (M : List (List ℤ)) (v : List ℤ) (a : ℕ) :
    (mvL n M v).getD a 0 = dotN n (M.getD a []) v := by
  have h := List.getD_map (fun row => dotN n row v) (n := a) (l := M) (d := [])
  rw [dotN_nil] at h
  exact h

theorem toVec_mvL (M : List (List ℤ)) (v : List ℤ) : toVec n (mvL n M v) = toMat n M *ᵥ toVec n v := by
  funext a
  simp only [toVec, mvL_getD, dotN_eq_sum, mulVec, dotProduct, toMat, Matrix.of_apply, lget]

theorem toVec_inj {u v : List ℤ} (hu : u.length = n) (hv : v.length = n) (h : toVec n u = toVec n v) :
    u = v := by
  refine List.ext_getElem (hu.trans hv.symm) fun i h1 h2 => ?_
  have := congrFun h ⟨i, hu ▸ h1⟩
  simp only [toVec] at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-! ### Automorphisms -/

/-- An isometry `Mᵀ G M = G` of a Gram matrix with `det G ≠ 0` is invertible: `det M ^ 2 = 1`. -/
theorem isUnit_of_isom {G M : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0) (h : Mᵀ * G * M = G) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h1 := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose] at h1
  have h2 : (M.det * M.det - 1) * G.det = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact IsUnit.of_mul_eq_one _ (by linear_combination h3)
  · exact absurd h3 hdet

/-- The automorphism of an isometry. -/
noncomputable def autOf {G M : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0) (h : Mᵀ * G * M = G) : autGroup G :=
  ⟨(isUnit_of_isom hdet h).unit, by
    show (((isUnit_of_isom hdet h).unit : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)ᵀ * G *
      (((isUnit_of_isom hdet h).unit : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = G
    rw [IsUnit.unit_spec]
    exact h⟩

theorem autOf_smul {G M : Matrix (Fin n) (Fin n) ℤ} (hdet : G.det ≠ 0) (h : Mᵀ * G * M = G) (v : Fin n → ℤ) :
    autOf hdet h • v = M *ᵥ v := by
  rw [aut_smul_def]
  show (((isUnit_of_isom hdet h).unit : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ v = M *ᵥ v
  rw [IsUnit.unit_spec]

/-- The reflection `x ↦ x - c ⟨x, u⟩ u` (with `h = G u`, `c ⟨u, u⟩ = 2`) is an isometry of a symmetric `G`. -/
theorem refl_isom {G : Matrix (Fin n) (Fin n) ℤ} (hG : Gᵀ = G) (u h : Fin n → ℤ) (c : ℤ) (hh : G *ᵥ u = h)
    (hc : c * (u ⬝ᵥ h) = 2) :
    (1 - c • vecMulVec u h)ᵀ * G * (1 - c • vecMulVec u h) = G := by
  have h1 : G * vecMulVec u h = vecMulVec h h := by rw [mul_vecMulVec, hh]
  have h2 : vecMulVec h u * G = vecMulVec h h := by rw [vecMulVec_mul, ← mulVec_transpose, hG, hh]
  have h3 : vecMulVec h h * vecMulVec u h = (h ⬝ᵥ u) • vecMulVec h h := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hc' : c * c * (h ⬝ᵥ u) = 2 * c := by rw [dotProduct_comm]; linear_combination c * hc
  rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec, sub_mul, one_mul, Matrix.smul_mul, h2,
    sub_mul, mul_sub, mul_sub, Matrix.mul_one, Matrix.mul_one, Matrix.mul_smul, h1, Matrix.mul_smul,
    Matrix.smul_mul, h3]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (vecMulVec h h i j) * hc'

/-! ### Generators -/

/-- A generator of a transversal certificate. -/
inductive Gen
  /-- the matrix with the rows `M` and the columns `Mc`; `Pc` are the columns of `G M` -/
  | mat (M Mc Pc : List (List ℤ))
  /-- the reflection `x ↦ x - c ⟨x, r⟩ r`, with `h = G r` -/
  | refl (r h : List ℤ) (c : ℤ)

instance : Inhabited Gen := ⟨.refl [] [] 0⟩

/-- The action of a generator on a vector (a list of length `n`). -/
def Gen.act (n : ℕ) : Gen → List ℤ → List ℤ
  | .mat M _ _, x => mvL n M x
  | .refl r h c, x => List.zipWith (fun xa ra => xa - c * dotN n h x * ra) x r

/-- The checks of a generator: `Mc` holds the columns of `M`, `Pc` those of `G M`, and `Mᵀ (G M) = G`; or
`r` has length `n`, `h = G r` and `c ⟨r, h⟩ = 2`. -/
def Gen.ok (n : ℕ) (G : List (List ℤ)) : Gen → Bool
  | .mat M Mc Pc =>
    (List.range n).all (fun i => (List.range n).all fun j => decide (lget M i j = lget Mc j i)) &&
    (List.range n).all (fun j => (List.range n).all fun a =>
      decide (dotN n (G.getD a []) (Mc.getD j []) = lget Pc j a)) &&
    (List.range n).all (fun i => (List.range n).all fun j =>
      decide (dotN n (Mc.getD i []) (Pc.getD j []) = lget G i j))
  | .refl r h c =>
    decide (r.length = n) && (List.range n).all (fun a => decide (dotN n (G.getD a []) r = h.getD a 0)) &&
    decide (c * dotN n r h = 2)

theorem mat_isom {G M Mc Pc : List (List ℤ)} (hok : (Gen.mat M Mc Pc).ok n G = true) :
    (toMat n M)ᵀ * toMat n G * toMat n M = toMat n G := by
  simp only [Gen.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  obtain ⟨⟨hc, hp⟩, hg⟩ := hok
  ext i j
  have hp' : ∀ a : Fin n, lget Pc j a = ∑ b : Fin n, lget G a b * lget M b j := fun a => by
    rw [← hp j j.2 a a.2, dotN_eq_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hc b b.2 j j.2]; rfl
  show _ = lget G i j
  rw [← hg i i.2 j j.2, dotN_eq_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toMat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : (Mc.getD i []).getD a 0 = lget M a i := (hc a a.2 i i.2).symm
  have e2 : (Pc.getD j []).getD a 0 = lget Pc j a := rfl
  rw [e1, e2, hp' a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The semantics of a valid generator: an automorphism which acts on vectors of length `n` as `act`. -/
theorem Gen.ok_spec {G : List (List ℤ)} (hsymm : (toMat n G)ᵀ = toMat n G) (hdet : (toMat n G).det ≠ 0)
    {g : Gen} (hg : g.ok n G = true) :
    ∃ γ : autGroup (toMat n G), ∀ x : List ℤ, x.length = n → toVec n (g.act n x) = γ • toVec n x := by
  cases g with
  | mat M Mc Pc =>
    refine ⟨autOf hdet (mat_isom hg), fun x _ => ?_⟩
    rw [autOf_smul]
    exact toVec_mvL M x
  | refl r h c =>
    simp only [Gen.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hg
    obtain ⟨⟨hr, hh⟩, hc⟩ := hg
    have hh' : toMat n G *ᵥ toVec n r = toVec n h := by
      funext a
      rw [← toVec_mvL]
      simp only [toVec, mvL_getD, hh a a.2]
    have hc' : c * (toVec n r ⬝ᵥ toVec n h) = 2 := by rw [← hc, dotN_eq_sum]; rfl
    refine ⟨autOf hdet (refl_isom hsymm _ _ c hh' hc'), fun x hx => ?_⟩
    rw [autOf_smul]
    funext a
    have ha1 : (a : ℕ) < x.length := hx ▸ a.2
    have ha2 : (a : ℕ) < r.length := hr ▸ a.2
    have ha : (a : ℕ) < (List.zipWith (fun xa ra => xa - c * dotN n h x * ra) x r).length := by
      rw [List.length_zipWith]; omega
    have hz : (List.zipWith (fun xa ra => xa - c * dotN n h x * ra) x r).getD a 0 =
        x.getD a 0 - c * dotN n h x * r.getD a 0 := by
      rw [List.getD_eq_getElem _ _ ha, List.getElem_zipWith, List.getD_eq_getElem _ _ ha1,
        List.getD_eq_getElem _ _ ha2]
    have hS : ((1 - c • vecMulVec (toVec n r) (toVec n h)) *ᵥ toVec n x) a =
        toVec n x a - c * (toVec n r a * (toVec n h ⬝ᵥ toVec n x)) := by
      rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
    show (List.zipWith (fun xa ra => xa - c * dotN n h x * ra) x r).getD a 0 = _
    rw [hz, hS, dotN_eq_sum]
    simp only [toVec, dotProduct]
    ring

/-! ### Schreier trees -/

/-- An entry `(o_t, p_t, s_t)` of a Schreier tree: the vector `o_t`, its parent `p_t` and the generator `s_t` with
`o_t = g_{s_t} o_{p_t}`. -/
abbrev Entry := List ℤ × ℕ × ℕ

/-- The check of entry `t` of the tree `E` of level `k` (base vector `bk`): `o_t` has length `n`; `o_0 = b_k`; for
`t > 0`: `p_t < t`, the generator `s_t` exists, has level at least `k` and maps `o_{p_t}` to `o_t`. -/
def entryOK (n : ℕ) (gens : List Gen) (lvl : List ℕ) (k : ℕ) (bk : List ℤ) (E : List Entry) (t : ℕ) : Bool :=
  decide ((E.getD t default).1.length = n) &&
    if t = 0 then decide ((E.getD t default).1 = bk) else
      decide ((E.getD t default).2.1 < t) && decide ((E.getD t default).2.2 < gens.length) &&
      decide (k ≤ nget lvl (E.getD t default).2.2) &&
      decide ((gens.getD (E.getD t default).2.2 default).act n (E.getD (E.getD t default).2.1 default).1 =
        (E.getD t default).1)

/-- The vector `o_t` does not occur after position `t`. -/
def ndOK (E : List Entry) (t : ℕ) : Bool :=
  decide ((E.getD t default).1 ∉ (E.drop (t + 1)).map Prod.fst)

theorem nodup_of_ndOK : ∀ {E : List Entry}, (∀ t < E.length, ndOK E t = true) → (E.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | e :: E, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_of_ndOK fun t ht => ?_⟩
    · have := h 0 (by simp)
      simpa [ndOK] using this
    · have := h (t + 1) (by simp; omega)
      simpa [ndOK] using this

/-- The vectors of a valid Schreier tree of level `k` lie in the orbit of `b_k` under the pointwise stabiliser of
`b_0, …, b_{k-1}`. -/
theorem mem_orbit_of_entries {G : List (List ℤ)} {gens : List Gen} {lvl : List ℕ} {b : ℕ → Fin n → ℤ}
    (γ : ℕ → autGroup (toMat n G))
    (hγ : ∀ s < gens.length, γ s ∈ stabUpTo b (nget lvl s) ∧
      ∀ x : List ℤ, x.length = n → toVec n ((gens.getD s default).act n x) = γ s • toVec n x)
    {k : ℕ} {bk : List ℤ} (hbk : toVec n bk = b k) {E : List Entry}
    (hE : ∀ t < E.length, entryOK n gens lvl k bk E t = true) :
    ∀ t < E.length,
      toVec n (E.getD t default).1 ∈ MulAction.orbit (stabUpTo (G := autGroup (toMat n G)) b k) (b k) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have h := hE t ht
    unfold entryOK at h
    by_cases h0 : t = 0
    · subst h0
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.2, hbk]
      exact MulAction.mem_orbit_self _
    · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨-, ⟨⟨⟨hp, hs⟩, hk⟩, hact⟩⟩ := h
      set e := E.getD t default
      have hpl : e.2.1 < E.length := by omega
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (ih e.2.1 hp hpl)
      have hlen : (E.getD e.2.1 default).1.length = n := by
        have := hE e.2.1 hpl
        unfold entryOK at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      obtain ⟨hγs, hγa⟩ := hγ e.2.2 hs
      have hmem : γ e.2.2 ∈ stabUpTo (G := autGroup (toMat n G)) b k :=
        mem_stabUpTo.2 fun j hj => (mem_stabUpTo.1 hγs) j (lt_of_lt_of_le hj hk)
      refine MulAction.mem_orbit_iff.2 ⟨⟨γ e.2.2, hmem⟩ * g, ?_⟩
      rw [← hact, hγa _ hlen, ← hg, mul_smul]
      rfl

/-! ### Orbits and stabilisers along the chain -/

theorem card_eq_mul_prod_orbits {Γ V : Type*} [Group Γ] [MulAction Γ V] (b : ℕ → V) (K : ℕ) :
    Nat.card Γ = Nat.card (stabUpTo (G := Γ) b K) *
      ∏ k ∈ range K, (MulAction.orbit (stabUpTo (G := Γ) b k) (b k)).ncard := by
  induction K with
  | zero =>
    have htop : stabUpTo (G := Γ) b 0 = ⊤ := by ext g; simp [mem_stabUpTo]
    rw [htop, Subgroup.card_top, prod_range_zero, mul_one]
  | succ K ih =>
    rw [ih, card_stabUpTo_succ b K, prod_range_succ]
    ring

theorem prod_map_length (L : List (List Entry)) :
    (L.map List.length).prod = ∏ k ∈ range L.length, (L.getD k []).length := by
  induction L with
  | nil => rfl
  | cons E L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- Automorphism groups of positive definite Gram matrices are finite (the SMS library's `isometryGroup_finite`). -/
theorem finite_autGroup_of_posDef {G : Matrix (Fin n) (Fin n) ℤ} (hG : SMSFormula.Statements.IsPosDefGram G) :
    Finite (autGroup G) := by
  let L : PositiveDefiniteIntegralLattice n := ⟨G, hG.1, hG.2⟩
  have hL : Finite L.IsometryGroup := PositiveDefiniteIntegralLattice.isometryGroup_finite L
  exact @Finite.of_injective _ L.IsometryGroup hL
    (fun V => ⟨((V : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ), Units.isUnit _, V.2⟩)
    fun V W h => Subtype.ext (Units.ext (congrArg Subtype.val h))

/-! ### The lower bound -/

/-- A transversal certificate for a Gram matrix (a list of rows). -/
structure Cert where
  gram : List (List ℤ)
  /-- the base vectors `b_k` -/
  base : List (List ℤ)
  gens : List Gen
  /-- the levels of the generators: `g_s` fixes `b_0, …, b_{ℓ_s - 1}` -/
  lvl : List ℕ
  /-- the Schreier trees, one per level -/
  orbs : List (List Entry)

/-- The bound: the product of the sizes of the Schreier trees. -/
def Cert.prod (C : Cert) : ℕ := (C.orbs.map List.length).prod

/-- **The lower bound.**  A valid transversal certificate of a Gram matrix `G` with finite `Aut G`, `Gᵀ = G` and
`det G ≠ 0` gives `∏_k #(tree k) ≤ |Aut G|`. -/
theorem card_ge (n : ℕ) (C : Cert) (hfin : Finite (autGroup (toMat n C.gram)))
    (hsymm : (toMat n C.gram)ᵀ = toMat n C.gram) (hdet : (toMat n C.gram).det ≠ 0)
    (hbase : ∀ j < C.base.length, (C.base.getD j []).length = n)
    (hgen : ∀ s < C.gens.length, (C.gens.getD s default).ok n C.gram = true)
    (hlvl : ∀ s < C.gens.length, nget C.lvl s ≤ C.base.length)
    (hfix : ∀ s < C.gens.length, ∀ j < nget C.lvl s,
      (C.gens.getD s default).act n (C.base.getD j []) = C.base.getD j [])
    (hent : ∀ k < C.orbs.length, ∀ t < (C.orbs.getD k []).length,
      entryOK n C.gens C.lvl k (C.base.getD k []) (C.orbs.getD k []) t = true)
    (hnd : ∀ k < C.orbs.length, ∀ t < (C.orbs.getD k []).length, ndOK (C.orbs.getD k []) t = true) :
    C.prod ≤ Nat.card (autGroup (toMat n C.gram)) := by
  classical
  set Γ := autGroup (toMat n C.gram)
  let b : ℕ → Fin n → ℤ := fun j => toVec n (C.base.getD j [])
  have hex : ∀ s, ∃ γ : Γ, s < C.gens.length →
      ∀ x : List ℤ, x.length = n → toVec n ((C.gens.getD s default).act n x) = γ • toVec n x := fun s => by
    by_cases hs : s < C.gens.length
    · obtain ⟨γ, hγ⟩ := Gen.ok_spec hsymm hdet (hgen s hs)
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h => absurd h hs⟩
  choose γ hγ using hex
  have hγ' : ∀ s < C.gens.length, γ s ∈ stabUpTo b (nget C.lvl s) ∧
      ∀ x : List ℤ, x.length = n → toVec n ((C.gens.getD s default).act n x) = γ s • toVec n x := by
    intro s hs
    refine ⟨mem_stabUpTo.2 fun j hj => ?_, hγ s hs⟩
    have hjl : (C.base.getD j []).length = n := hbase j (lt_of_lt_of_le hj (hlvl s hs))
    show γ s • toVec n (C.base.getD j []) = toVec n (C.base.getD j [])
    rw [← hγ s hs _ hjl, hfix s hs j hj]
  -- the trees as sets in the orbits
  have horb : ∀ k < C.orbs.length, (C.orbs.getD k []).length ≤
      (MulAction.orbit (stabUpTo (G := Γ) b k) (b k)).ncard := by
    intro k hk
    set E := C.orbs.getD k []
    have hmem := mem_orbit_of_entries γ hγ' (k := k) (bk := C.base.getD k []) rfl (hent k hk)
    have hlen : ∀ t < E.length, (E.getD t default).1.length = n := fun t ht => by
      have := hent k hk t ht
      unfold entryOK at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    have hnd' : ((E.map Prod.fst).map (toVec n)).Nodup := by
      refine (nodup_of_ndOK (hnd k hk)).map_on fun x hx y hy hxy => ?_
      obtain ⟨tx, htx, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨ty, hty, rfl⟩ := List.getElem_of_mem hy
      rw [List.length_map] at htx hty
      simp only [List.getElem_map] at hxy ⊢
      have ex : E[tx] = E.getD tx default := (List.getD_eq_getElem _ _ htx).symm
      have ey : E[ty] = E.getD ty default := (List.getD_eq_getElem _ _ hty).symm
      rw [ex, ey] at hxy ⊢
      exact toVec_inj (hlen tx htx) (hlen ty hty) hxy
    have hsub : (((E.map Prod.fst).map (toVec n)).toFinset : Set (Fin n → ℤ)) ⊆
        MulAction.orbit (stabUpTo (G := Γ) b k) (b k) := by
      intro x hx
      rw [Finset.mem_coe, List.mem_toFinset] at hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_map, List.length_map] at ht
      simp only [List.getElem_map]
      rw [← List.getD_eq_getElem _ default ht]
      exact hmem t ht
    have hfinO : (MulAction.orbit (stabUpTo (G := Γ) b k) (b k)).Finite := Set.finite_range _
    calc E.length = ((E.map Prod.fst).map (toVec n)).toFinset.card := by
          rw [List.toFinset_card_of_nodup hnd', List.length_map, List.length_map]
      _ = (((E.map Prod.fst).map (toVec n)).toFinset : Set (Fin n → ℤ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ _ := Set.ncard_le_ncard hsub hfinO
  rw [card_eq_mul_prod_orbits b C.orbs.length, Cert.prod, prod_map_length]
  have hpos : 0 < Nat.card (stabUpTo (G := Γ) b C.orbs.length) := Nat.card_pos
  calc ∏ k ∈ range C.orbs.length, (C.orbs.getD k []).length
      ≤ ∏ k ∈ range C.orbs.length, (MulAction.orbit (stabUpTo (G := Γ) b k) (b k)).ncard :=
        Finset.prod_le_prod fun k hk => horb k (Finset.mem_range.1 hk)
    _ ≤ _ := Nat.le_mul_of_pos_left _ hpos

/-! ### The checks as Boolean functions, in blocks -/

/-- The base vectors have length `n`. -/
def Cert.baseOK (C : Cert) (n : ℕ) : Bool :=
  (List.range C.base.length).all fun j => decide ((C.base.getD j []).length = n)

/-- The checks of generator `s`: it is valid, its level is at most the number of base vectors, and it fixes the base
vectors below its level. -/
def Cert.genOK (C : Cert) (n s : ℕ) : Bool :=
  (C.gens.getD s default).ok n C.gram && decide (nget C.lvl s ≤ C.base.length) &&
    (List.range (nget C.lvl s)).all fun j =>
      decide ((C.gens.getD s default).act n (C.base.getD j []) = C.base.getD j [])

/-- The checks of entry `t` of the tree of level `k`. -/
def Cert.treeOK (C : Cert) (n k t : ℕ) : Bool :=
  entryOK n C.gens C.lvl k (C.base.getD k []) (C.orbs.getD k []) t && ndOK (C.orbs.getD k []) t

/-- `card_ge` from the Boolean checks. -/
theorem card_ge_of_checks (n : ℕ) (C : Cert) (hfin : Finite (autGroup (toMat n C.gram)))
    (hsymm : (toMat n C.gram)ᵀ = toMat n C.gram) (hdet : (toMat n C.gram).det ≠ 0) (hb : C.baseOK n = true)
    (hg : ∀ s < C.gens.length, C.genOK n s = true)
    (ht : ∀ k < C.orbs.length, ∀ t < (C.orbs.getD k []).length, C.treeOK n k t = true) :
    C.prod ≤ Nat.card (autGroup (toMat n C.gram)) := by
  simp only [Cert.baseOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hb
  simp only [Cert.genOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hg
  simp only [Cert.treeOK, Bool.and_eq_true] at ht
  exact card_ge n C hfin hsymm hdet hb (fun s hs => (hg s hs).1.1) (fun s hs => (hg s hs).1.2)
    (fun s hs => (hg s hs).2) (fun k hk t htk => (ht k hk t htk).1) (fun k hk t htk => (ht k hk t htk).2)

/-- The blocks `[a, a + m_0), [a + m_0, a + m_0 + m_1), …` of indices pass `f` (one declaration per block bounds the
work of the kernel per declaration). -/
def BlocksOK (f : ℕ → Bool) : ℕ → List ℕ → Prop
  | _, [] => True
  | a, m :: ms => (List.range' a m).all f = true ∧ BlocksOK f (a + m) ms

theorem forall_of_blocksOK (f : ℕ → Bool) :
    ∀ (a : ℕ) (ms : List ℕ), BlocksOK f a ms → ∀ t, a ≤ t → t < a + ms.sum → f t = true
  | _, [], _, t, h1, h2 => by simp only [List.sum_nil, Nat.add_zero] at h2; omega
  | a, m :: ms, ⟨h, hs⟩, t, h1, h2 => by
    by_cases ht : t < a + m
    · rw [List.all_eq_true] at h
      exact h t (List.mem_range'_1.2 ⟨h1, ht⟩)
    · rw [List.sum_cons] at h2
      exact forall_of_blocksOK f (a + m) ms hs t (by omega) (by omega)

theorem forall_lt_of_blocksOK (f : ℕ → Bool) (ms : List ℕ) (h : BlocksOK f 0 ms) (L : ℕ) (hL : L ≤ ms.sum) :
    ∀ t < L, f t = true :=
  fun t ht => forall_of_blocksOK f 0 ms h t (Nat.zero_le t) (by omega)

end AutLower

end KovalSRG69.Catalogue
