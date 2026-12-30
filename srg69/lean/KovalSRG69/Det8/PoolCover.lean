import KovalSRG69.Det8.HostCheck
import KovalSRG69.Det8.PoolData
import KovalSRG69.Det8.Pool

/-!
# From a surviving host to the formula of its Gram class

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 8.  The hosts of a row
(`HostsNNN.lean`, `hosts_ok`) leave hosts `(t, z)` with `u = 2z` at the survivors `(c, z)` of the row, `t` the
representative root `order[c]`.  This file turns such a host into a model of the formula of the Gram class of its
pool (`PoolData.lean`), in three steps whose data the kernel checks:

* **Orbits** (`Tree`, `Tree.root`): an integer matrix `M` with `Mᵀ G M = G` (checked with the columns of `M` and of
  `G M`, `isomB`) maps a host `(t, z)` to the host `(M t, M z)` (`HalfHost.matMap`; the configuration `−v` changes
  the sign of `z`, so `±` suffices, `HostAt.of_pm`).  A Schreier tree over the survivors moves every survivor to a
  root of the tree (in each of our rows: one root, the representative of the row).
* **Completeness of the pool** (`pool_complete`, Kovaľ: "every vertex has the form `v = w + z` with `w ∈ K`,
  `|w|² = 3`, `⟨w, z⟩ = −1`"): a record pass over the complete list of the vectors of norm `≤ 3` of the row
  (`Complete`, from the verified enumeration) with the check `poolRecB`: a record `x` of norm 3 with `⟨x, t⟩ = 0`
  and `⟨x, z⟩ = ∓1` gives the vector `z ± x`, which must be one of the listed pool vectors (found through keys).
  So every vector `p` with `|p|² = 4`, `⟨p, z⟩ = 2`, `⟨p, t⟩ = 0`, in particular every vertex, is listed.
* **The formula** (`holds_of_space`): a configuration in the space (`SpaceConfig`) whose vertices are listed pool
  vectors and whose `u` is the `u` of the pool satisfies the constraints of the formula of the pool, including the
  extra test vectors `y = b / E` of the host (`dualTest`, the dual vectors of norm `≤ 2`: Lemma 3.2 for `x = y`).
  The checks on the data are `dataB` (all pool vectors orthogonal to `t`, `a = G b`, `y ⊥ t`, the values integral,
  `E F1 = 23 ⟨a, u⟩`, `E² F2 = 8 ⟨b, a⟩ + 7 ⟨a, u⟩²`).  A rational isometry `L / m` from another host
  (`simB`: `Lᵀ G L = m² G'`) carries a configuration there to one in this space (`SpaceConfig.map`), which gives
  the members of a Gram class in other rows (row 77 in the class of row 72).
-/

namespace KovalSRG69.Det8.PoolCover

open Finset Matrix
open LinearMap (BilinForm)
open KovalSRG69.Catalogue (Q Bf dotN lget)
open KovalSRG69.Det8 KovalSRG69.Det8.Host KovalSRG69.Det8.PoolCNF

variable {n : ℕ}

/-! ### Integer matrices given by their rows -/

/-- The matrix with the rows `M` (zero outside). -/
def toMatL (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => lget M i j

theorem toVec_gmul (M : List (List ℤ)) (x : List ℤ) : toVec n (gmul n M x) = toMatL n M *ᵥ toVec n x := by
  funext i
  show (gmul n M x).getD i 0 = _
  rw [gmul, getD_range_map _ _ i.2, dotN_sum]
  rfl

/-- `Mᵀ G M = m² G'` for the rows `M`, with the columns `Mc` of `M` and the columns `Pc` of `G M`. -/
def simB (n : ℕ) (G G' M Mc Pc : List (List ℤ)) (m : ℤ) : Bool :=
  (List.range n).all (fun i => (List.range n).all fun j => decide (lget M i j = lget Mc j i)) &&
  (List.range n).all (fun j => (List.range n).all fun a =>
    decide (dotN n (G.getD a []) (Mc.getD j []) = lget Pc j a)) &&
  (List.range n).all (fun i => (List.range n).all fun j =>
    decide (dotN n (Mc.getD i []) (Pc.getD j []) = m * m * lget G' i j))

theorem sim_of_simB {G G' M Mc Pc : List (List ℤ)} {m : ℤ} (hok : simB n G G' M Mc Pc m = true) :
    (toMatL n M)ᵀ * toMatL n G * toMatL n M = (m * m) • toMatL n G' := by
  simp only [simB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  obtain ⟨⟨hc, hp⟩, hg⟩ := hok
  ext i j
  have hp' : ∀ a : Fin n, lget Pc j a = ∑ b : Fin n, lget G a b * lget M b j := fun a => by
    rw [← hp j j.2 a a.2, dotN_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hc b b.2 j j.2]; rfl
  show _ = (m * m) * lget G' i j
  rw [← hg i i.2 j j.2, dotN_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toMatL, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : (Mc.getD i []).getD a 0 = lget M a i := (hc a a.2 i i.2).symm
  have e2 : (Pc.getD j []).getD a 0 = lget Pc j a := rfl
  rw [e1, e2, hp' a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- An automorphism: `Mᵀ G M = G`. -/
def isomB (n : ℕ) (G M Mc Pc : List (List ℤ)) : Bool := simB n G G M Mc Pc 1

theorem isom_of_isomB {G M Mc Pc : List (List ℤ)} (hok : isomB n G M Mc Pc = true) :
    (toMatL n M)ᵀ * toMatL n G * toMatL n M = toMatL n G := by
  rw [sim_of_simB hok, mul_one, one_smul]

/-! ### Hosts along integer matrices -/

section Hosts

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- An integer matrix acting on `ℚⁿ`. -/
def ratM (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ)

theorem ratM_mulVec_ofInt (M : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    ratM M *ᵥ ofInt x = ofInt (M *ᵥ x) := by
  funext i
  simp [ratM, Matrix.mulVec, dotProduct, ofInt]

theorem mulVec_dot_mulVecQ (M G : Matrix (Fin n) (Fin n) ℚ) (x y : Fin n → ℚ) :
    (M *ᵥ x) ⬝ᵥ G *ᵥ (M *ᵥ y) = x ⬝ᵥ (M.transpose * G * M) *ᵥ y := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x M.transpose,
    Matrix.vecMul_transpose]

/-- `(r M)ᵀ G (r M) = G'` over `ℚ` from `Mᵀ G M = m² G'` and `r m = 1`. -/
theorem sim_ratM {G G' M : Matrix (Fin n) (Fin n) ℤ} {m : ℤ} (hM : Mᵀ * G * M = (m * m) • G') {r : ℚ}
    (hr : r * m = 1) :
    (r • ratM M)ᵀ * G.map (Int.cast : ℤ → ℚ) * (r • ratM M) = G'.map (Int.cast : ℤ → ℚ) := by
  have e : (ratM M)ᵀ * G.map (Int.cast : ℤ → ℚ) * ratM M = ((m : ℚ) * m) • G'.map (Int.cast : ℤ → ℚ) := by
    have e0 := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ => A.map (Int.castRingHom ℚ)) hM
    simp only [Matrix.map_mul, Matrix.transpose_map] at e0
    ext i j
    have e' := congrFun (congrFun e0 i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul] at e'
    simp only [ratM, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    rw [e']
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e, smul_smul, show r * r * ((m : ℚ) * m) = (r * m) * (r * m) by ring, hr, one_mul, one_smul]

theorem formG_mulVec {G G' M : Matrix (Fin n) (Fin n) ℤ} {m : ℤ} (hM : Mᵀ * G * M = (m * m) • G') {r : ℚ}
    (hr : r * m = 1) (x y : Fin n → ℚ) :
    formG G ((r • ratM M) *ᵥ x) ((r • ratM M) *ᵥ y) = formG G' x y := by
  rw [formG_apply, formG_apply, mulVec_dot_mulVecQ, sim_ratM hM hr]

theorem formG_mulVec_ratM {G M : Matrix (Fin n) (Fin n) ℤ} (hM : Mᵀ * G * M = G) (x y : Fin n → ℚ) :
    formG G (ratM M *ᵥ x) (ratM M *ᵥ y) = formG G x y := by
  have h := formG_mulVec (G' := G) (m := 1) (r := 1) (by rw [hM, mul_one, one_smul]) (by norm_num) x y
  simpa using h

/-- **A host with `u = 2z` along an automorphism `M`** of the lattice `ℤⁿ` (`Mᵀ G M = G`): the vertices `M v_k` and
`M z`. -/
theorem halfHost_matMap {G M : Matrix (Fin n) (Fin n) ℤ} (hM : Mᵀ * G * M = G) {v : V → Fin n → ℚ}
    {z : Fin n → ℚ} (H : HalfHost (formG G) Γ v (latZ n) z) :
    HalfHost (formG G) Γ (fun k => ratM M *ᵥ v k) (latZ n) (ratM M *ᵥ z) := by
  refine ⟨H.config.map (Matrix.mulVecLin (ratM M)) (formG_mulVec_ratM hM) H.config.symm H.config.pos,
    H.integral, fun k => ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := mem_latZ.1 (H.mem k)
    exact mem_latZ.2 ⟨M *ᵥ w, by rw [← hw, ratM_mulVec_ofInt]⟩
  · obtain ⟨w, hw⟩ := mem_latZ.1 H.z_mem
    exact mem_latZ.2 ⟨M *ᵥ w, by rw [← hw, ratM_mulVec_ofInt]⟩
  · have e := uOf_map (Matrix.mulVecLin (ratM M)) v
    simp only [Matrix.mulVecLin_apply] at e
    rw [e, H.u_eq, Matrix.mulVec_smul]

/-- A host with `u = 2z` (`z` given by a list) whose vertices are orthogonal to `t` (a list). -/
def HostAt (G : Matrix (Fin n) (Fin n) ℤ) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (tl zl : List ℤ) : Prop :=
  ∃ v : V → Fin n → ℚ, HalfHost (formG G) Γ v (latZ n) (ofInt (toVec n zl)) ∧
    ∀ k, formG G (v k) (ofInt (toVec n tl)) = 0

/-- `x = y` or `x = −y`. -/
def pmB (x y : List ℤ) : Bool := decide (x = y) || decide (x = negL y)

theorem toVec_pm {x y : List ℤ} (h : pmB x y = true) : toVec n x = toVec n y ∨ toVec n x = -toVec n y := by
  simp only [pmB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (toVec_neg y)

theorem HostAt.of_pm {G : Matrix (Fin n) (Fin n) ℤ} {tl zl tl' zl' : List ℤ} (h : HostAt G Γ tl zl)
    (ht : toVec n tl = toVec n tl' ∨ toVec n tl = -toVec n tl')
    (hz : toVec n zl = toVec n zl' ∨ toVec n zl = -toVec n zl') : HostAt G Γ tl' zl' := by
  obtain ⟨v, H, hv⟩ := h
  have hv' : ∀ k, formG G (v k) (ofInt (toVec n tl')) = 0 := fun k => by
    rcases ht with ht | ht
    · rw [← ht]; exact hv k
    · have := hv k
      rw [ht, ofInt_neg, map_neg, neg_eq_zero] at this
      exact this
  rcases hz with hz | hz
  · exact ⟨v, hz ▸ H, hv'⟩
  · refine ⟨fun k => -v k, ?_, fun k => ?_⟩
    · have := Host.HalfHost.neg H
      rwa [hz, ofInt_neg, neg_neg] at this
    · rw [map_neg, LinearMap.neg_apply, hv' k, neg_zero]

/-- A host along the automorphism with the rows `M`. -/
theorem HostAt.mat {gram : List (List ℤ)} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G = toMatL n gram)
    {g : List (List ℤ) × List (List ℤ) × List (List ℤ)} (hg : isomB n gram g.1 g.2.1 g.2.2 = true)
    {tl zl : List ℤ} (h : HostAt G Γ tl zl) : HostAt G Γ (gmul n g.1 tl) (gmul n g.1 zl) := by
  obtain ⟨v, H, hv⟩ := h
  have hM : (toMatL n g.1)ᵀ * G * toMatL n g.1 = G := by rw [hG]; exact isom_of_isomB hg
  refine ⟨fun k => ratM (toMatL n g.1) *ᵥ v k, ?_, fun k => ?_⟩
  · have H' := halfHost_matMap hM H
    rwa [ratM_mulVec_ofInt, ← toVec_gmul] at H'
  · rw [toVec_gmul, ← ratM_mulVec_ofInt, formG_mulVec_ratM hM, hv k]

/-! ### Schreier trees over the survivors -/

/-- A Schreier tree over a list `S` of survivors `(c, z)`: generators (the rows of an automorphism, its columns,
the columns of `G M`), and per survivor the generator `via`, the `parent` and the `level`. -/
structure Tree where
  gens : List (List (List ℤ) × List (List ℤ) × List (List ℤ))
  via : List ℕ
  parent : List ℕ
  level : List ℕ

/-- The check of survivor `s`: level 0 and `s` the root, or the generator `via s` maps `(order[c_s], z_s)` to
`±(order[c_p], ±z_p)` for the parent `p`, of smaller level. -/
def Tree.stepB (T : Tree) (n : ℕ) (order : List (List ℤ)) (S : List (ℕ × List ℤ)) (root s : ℕ) : Bool :=
  (decide (T.level.getD s 0 = 0) && decide (s = root)) ||
    (decide (T.via.getD s 0 < T.gens.length) && decide (T.parent.getD s 0 < S.length) &&
      decide (T.level.getD (T.parent.getD s 0) 0 < T.level.getD s 0) &&
      pmB (gmul n (T.gens.getD (T.via.getD s 0) ([], [], [])).1 (order.getD (S.getD s (0, [])).1 []))
        (order.getD (S.getD (T.parent.getD s 0) (0, [])).1 []) &&
      pmB (gmul n (T.gens.getD (T.via.getD s 0) ([], [], [])).1 (S.getD s (0, [])).2)
        (S.getD (T.parent.getD s 0) (0, [])).2)

/-- The host of survivor `s`. -/
def SurvHost (G : Matrix (Fin n) (Fin n) ℤ) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (order : List (List ℤ))
    (S : List (ℕ × List ℤ)) (s : ℕ) : Prop :=
  HostAt G Γ (order.getD (S.getD s (0, [])).1 []) (S.getD s (0, [])).2

/-- **Every survivor to the root of the tree.** -/
theorem Tree.root (T : Tree) {gram : List (List ℤ)} {G : Matrix (Fin n) (Fin n) ℤ} (hG : G = toMatL n gram)
    (hgens : ∀ g ∈ T.gens, isomB n gram g.1 g.2.1 g.2.2 = true) {order : List (List ℤ)}
    {S : List (ℕ × List ℤ)} {root : ℕ} (hsteps : ∀ s < S.length, T.stepB n order S root s = true) :
    ∀ s < S.length, SurvHost G Γ order S s → SurvHost G Γ order S root := by
  suffices H : ∀ L, ∀ s < S.length, T.level.getD s 0 ≤ L → SurvHost G Γ order S s → SurvHost G Γ order S root from
    fun s hs => H _ s hs le_rfl
  intro L
  induction L with
  | zero =>
    intro s hs hl h
    have hst := hsteps s hs
    simp only [Tree.stepB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
    rcases hst with ⟨-, rfl⟩ | ⟨⟨⟨-, hlev⟩, -⟩, -⟩
    · exact h
    · omega
  | succ L ih =>
    intro s hs hl h
    have hst := hsteps s hs
    simp only [Tree.stepB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
    rcases hst with ⟨-, rfl⟩ | ⟨⟨⟨⟨hv, hp⟩, hlev⟩, ht⟩, hz⟩
    · exact h
    have hgen : T.gens.getD (T.via.getD s 0) ([], [], []) ∈ T.gens := by
      rw [List.getD_eq_getElem _ _ hv]; exact List.getElem_mem _
    exact ih _ hp (by omega) ((h.mat hG (hgens _ hgen)).of_pm (toVec_pm ht) (toVec_pm hz))

end Hosts

/-! ### Completeness of a pool: the record pass -/

/-- `x + y` (the first `n` coordinates). -/
def addL (n : ℕ) (x y : List ℤ) : List ℤ := (List.range n).map fun i => x.getD i 0 + y.getD i 0

/-- `x − y` (the first `n` coordinates). -/
def subL (n : ℕ) (x y : List ℤ) : List ℤ := (List.range n).map fun i => x.getD i 0 - y.getD i 0

theorem toVec_addL (x y : List ℤ) : toVec n (addL n x y) = toVec n x + toVec n y := by
  funext i
  show (addL n x y).getD i 0 = _
  rw [addL, getD_range_map _ _ i.2]
  rfl

theorem toVec_subL (x y : List ℤ) : toVec n (subL n x y) = toVec n x - toVec n y := by
  funext i
  show (subL n x y).getD i 0 = _
  rw [subL, getD_range_map _ _ i.2]
  rfl

/-- **The pass of a record** `p = (norm, x)` (packed value `X`) for the pool `pool` of the host `(t, z)`
(`ht = G t`, `hz = G z`): if `|x|² = 3`, `⟨x, t⟩ = 0` and `⟨x, z⟩ = −1` (resp. `1`), the vector `x + z` (resp.
`z − x`) is a pool vector, found among the hits `hs` of the chunk of the record (pairs: key, position in `pool`). -/
def poolRecB (n : ℕ) (pool : List (List ℤ)) (zl ht hz : List ℤ) (hs : List (ℕ × ℕ)) (X : ℕ)
    (p : ℕ × List ℤ) : Bool :=
  decide (p.1 ≠ 3) || decide (dotN n p.2 ht ≠ 0) ||
    ((decide (dotN n p.2 hz ≠ -1) ||
        hs.any fun h => Nat.beq h.1 (Nat.mod X HostsData.keyP) && decide (pool.getD h.2 [] = addL n p.2 zl)) &&
      (decide (dotN n p.2 hz ≠ 1) ||
        hs.any fun h => Nat.beq h.1 (Nat.mod X HostsData.keyP) && decide (pool.getD h.2 [] = subL n zl p.2)))

theorem lt_length_of_getD {pool : List (List ℤ)} {i : ℕ} {l : List ℤ} (hl : l ≠ []) (h : pool.getD i [] = l) :
    i < pool.length := by
  by_contra hi
  rw [List.getD_eq_default _ _ (not_lt.1 hi)] at h
  exact hl h.symm

theorem addL_ne_nil (hn : 0 < n) (x y : List ℤ) : addL n x y ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [addL] at this
  omega

theorem subL_ne_nil (hn : 0 < n) (x y : List ℤ) : subL n x y ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [subL] at this
  omega

/-- **Completeness of a pool**: every `p` with `|p|² = 4`, `⟨p, z⟩ = 2`, `⟨p, t⟩ = 0` is listed, if the records of
a complete list of the vectors of norm `≤ 3` pass `poolRecB`. -/
theorem pool_complete (hn : 0 < n) {gram : List (List ℤ)} {G : Matrix (Fin n) (Fin n) ℤ}
    (hG : ∀ i j : Fin n, G i j = lget gram i j) (hsymm : ∀ x y : Fin n → ℤ, Bf G x y = Bf G y x)
    {vs : List (ℕ × List ℤ)} (hvs : Complete G 3 vs) {pool : List (List ℤ)} {zl tl ht hz : List ℤ}
    (hht : ht = gmul n gram tl) (hhz : hz = gmul n gram zl)
    (hpass : ∀ p ∈ vs, ∃ hs X, poolRecB n pool zl ht hz hs X p = true)
    (hz3 : Q G (toVec n zl) = 3) (hzt : Bf G (toVec n zl) (toVec n tl) = 0)
    (p : Fin n → ℤ) (hp4 : Q G p = 4) (hpz : Bf G p (toVec n zl) = 2) (hpt : Bf G p (toVec n tl) = 0) :
    ∃ i < pool.length, toVec n (pool.getD i []) = p := by
  have hdot := dotN_gmul gram G hG
  set z₀ := toVec n zl with hz₀
  have hw3 : Q G (p - z₀) = 3 := by
    rw [Q_eq_Bf] at hp4 hz3 ⊢
    rw [Bf_sub_left, Bf_sub_right, Bf_sub_right, hsymm z₀ p]
    omega
  have hwz : Bf G (p - z₀) z₀ = -1 := by
    rw [Bf_sub_left, hpz, ← Q_eq_Bf, hz3]; norm_num
  have hwt : Bf G (p - z₀) (toVec n tl) = 0 := by
    rw [Bf_sub_left, hpt, hzt]; norm_num
  obtain ⟨q, hq, hwq, hq1⟩ := mem_of_complete hvs hw3 (by norm_num) (by norm_num)
  obtain ⟨hs, X, h⟩ := hpass q hq
  have hqt : dotN n q.2 ht = Bf G (toVec n q.2) (toVec n tl) := by rw [hht, hdot]
  have hqz : dotN n q.2 hz = Bf G (toVec n q.2) z₀ := by rw [hhz, hdot]
  have hq3 : q.1 = 3 := by exact_mod_cast hq1
  simp only [poolRecB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  have hqt0 : Bf G (toVec n q.2) (toVec n tl) = 0 := (Bf_pm_zero hwq _).1 hwt
  rcases h with (h | h) | ⟨h1, h2⟩
  · exact absurd hq3 h
  · rw [hqt] at h; exact absurd hqt0 h
  rcases hwq with hwq | hwq
  · have hm : Bf G (toVec n q.2) z₀ = -1 := by rw [← hwq]; exact hwz
    rcases h1 with h1 | ⟨e, -, -, he⟩
    · rw [hqz] at h1; exact absurd hm h1
    · refine ⟨e.2, lt_length_of_getD (addL_ne_nil hn _ _) he, ?_⟩
      rw [he, toVec_addL, ← hwq]
      abel
  · have hm : Bf G (toVec n q.2) z₀ = 1 := by
      have := hwz
      rw [hwq, Bf_neg_left] at this
      omega
    rcases h2 with h2 | ⟨e, -, -, he⟩
    · rw [hqz] at h2; exact absurd hm h2
    · refine ⟨e.2, lt_length_of_getD (subL_ne_nil hn _ _) he, ?_⟩
      rw [he, toVec_subL]
      have : toVec n q.2 = -(p - z₀) := by rw [hwq, neg_neg]
      rw [this]
      abel

/-! ### Pools from lists -/

theorem getElem!_toArray_eq_getD (l : List ℤ) (c : ℕ) : l.toArray[c]! = l.getD c 0 := by
  rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

theorem getElem!_mapToArray (V : List (List ℤ)) (i : ℕ) :
    (V.map List.toArray).toArray[i]! = (V.getD i []).toArray := by
  rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases V[i]? <;> rfl

theorem ofLists_size (d : ℕ) (gram : List (List ℤ)) (u : List ℤ) (V : List (List ℤ)) :
    (PoolData.ofLists d gram u V).vecs.size = V.length := by
  simp [PoolData.ofLists]

theorem ofLists_vec (d : ℕ) (gram : List (List ℤ)) (u : List ℤ) (V : List (List ℤ)) (i : ℕ) :
    (PoolData.ofLists d gram u V).vec i = toVec d (V.getD i []) := by
  funext c
  show ((V.map List.toArray).toArray[i]!)[c.1]! = (V.getD i []).getD c.1 0
  rw [getElem!_mapToArray, getElem!_toArray_eq_getD]

theorem ofLists_uVec (d : ℕ) (gram : List (List ℤ)) (u : List ℤ) (V : List (List ℤ)) :
    (PoolData.ofLists d gram u V).uVec = toVec d u := by
  funext c
  show u.toArray[c.1]! = u.getD c.1 0
  rw [getElem!_toArray_eq_getD]

theorem ofLists_gramM (d : ℕ) (gram : List (List ℤ)) (u : List ℤ) (V : List (List ℤ)) :
    (PoolData.ofLists d gram u V).gramM = toMatL d gram := by
  ext a b
  show ((gram.map List.toArray).toArray[a.1]!)[b.1]! = (gram.getD a.1 []).getD b.1 0
  rw [getElem!_mapToArray, getElem!_toArray_eq_getD]

theorem ofLists_ip (d : ℕ) (gram : List (List ℤ)) (u : List ℤ) (V : List (List ℤ)) (i j : ℕ) :
    (PoolData.ofLists d gram u V).ip i j = Bf (toMatL d gram) (toVec d (V.getD i [])) (toVec d (V.getD j [])) := by
  rw [PoolData.ip, ofLists_vec, ofLists_vec, ofLists_gramM]
  rfl

theorem ofLists_h (d : ℕ) (gram : List (List ℤ)) (u : List ℤ) (V : List (List ℤ)) (i : ℕ) :
    (PoolData.ofLists d gram u V).h i = Bf (toMatL d gram) (toVec d (V.getD i [])) (toVec d u) := by
  rw [PoolData.h, ofLists_vec, ofLists_uVec, ofLists_gramM]
  rfl

/-- The sizes of a pool from lists (`PoolData.WF`), checked on the lists. -/
def wfL (d : ℕ) (gram : List (List ℤ)) (u : List ℤ) (V : List (List ℤ)) : Bool :=
  decide (gram.length = d) && gram.all (fun r => decide (r.length = d)) && decide (u.length = d) &&
    V.all fun p => decide (p.length = d)

theorem wf_of_wfL {d : ℕ} {gram : List (List ℤ)} {u : List ℤ} {V : List (List ℤ)} (h : wfL d gram u V = true) :
    (PoolData.ofLists d gram u V).WF := by
  simp only [wfL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hg, hr⟩, hu⟩, hv⟩ := h
  refine ⟨by simp [PoolData.ofLists, hg], fun a ha => ?_, by simp [PoolData.ofLists, hu], fun i hi => ?_⟩
  · have ha' : a < d := ha
    show ((gram.map List.toArray).toArray[a]!).size = d
    rw [getElem!_mapToArray, List.size_toArray, List.getD_eq_getElem _ _ (by omega)]
    exact hr _ (List.getElem_mem _)
  · have hi' : i < V.length := by simpa [PoolData.ofLists] using hi
    show ((V.map List.toArray).toArray[i]!).size = d
    rw [getElem!_mapToArray, List.size_toArray, List.getD_eq_getElem _ _ hi']
    exact hv _ (List.getElem_mem _)

theorem dotA_toArray {a p : List ℤ} (ha : a.length = n) : dotA a.toArray p.toArray = dotN n p a := by
  rw [dotA_eq (d := n) (by simpa using ha), dotN_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [getElem!_toArray_eq_getD, getElem!_toArray_eq_getD, mul_comm]

/-! ### The data checks and the formula -/

/-- The checks of a dual test vector `(b, a, E, F1, F2)` of a pool: `a` has length `n`, `a = G b`, `E ≠ 0`,
`⟨a, t⟩ = 0`, `E` divides the values `⟨a, p⟩`, `E F1 = 23 ⟨a, u⟩` and `E² F2 = 8 ⟨b, a⟩ + 7 ⟨a, u⟩²`. -/
def dataExtraB (n : ℕ) (gram pool : List (List ℤ)) (ul tl : List ℤ) (d : List ℤ × List ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide (d.2.1.length = n) && decide (d.2.1 = gmul n gram d.1) && decide (d.2.2.1 ≠ 0) &&
    decide (dotN n tl d.2.1 = 0) && pool.all (fun p => decide (d.2.2.1 ∣ dotN n p d.2.1)) &&
    decide (d.2.2.1 * d.2.2.2.1 = 23 * dotN n ul d.2.1) &&
    decide (d.2.2.1 * d.2.2.1 * d.2.2.2.2 = 8 * dotN n d.1 d.2.1 + 7 * dotN n ul d.2.1 * dotN n ul d.2.1)

/-- The checks of the data of a pool: `t ≠ 0`, the pool vectors are orthogonal to `t`, and the checks of the dual
test vectors (`dataExtraB`). -/
def dataB (n : ℕ) (gram pool : List (List ℤ)) (ul tl : List ℤ) (extra : List (List ℤ × List ℤ × ℤ × ℤ × ℤ)) :
    Bool :=
  nonzeroB n tl && pool.all (fun p => decide (dotN n p (gmul n gram tl) = 0)) &&
    extra.all (dataExtraB n gram pool ul tl)

/-- `l.all f` from the blocks `(l.drop (k b)).take b`, `k < m`, with `|l| ≤ m b` (one kernel check per block). -/
theorem all_of_blocks {α : Type*} (f : α → Bool) (b : ℕ) : ∀ (m : ℕ) (l : List α), l.length ≤ m * b →
    (∀ k < m, ((l.drop (k * b)).take b).all f = true) → l.all f = true
  | 0, l, hl, _ => by
    rw [Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hl
    subst hl; rfl
  | m + 1, l, hl, h => by
    rw [← List.take_append_drop b l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), all_of_blocks f b m (l.drop b) ?_ fun k hk => ?_⟩
    · rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega
    · have := h (k + 1) (by omega)
      rwa [List.drop_drop, show b + k * b = (k + 1) * b by ring]

section Formula

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

theorem mem_getD {pool : List (List ℤ)} {i : ℕ} (hi : i < pool.length) : pool.getD i [] ∈ pool := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _

/-- **A configuration in the space whose vertices are listed pool vectors satisfies the formula of the pool**
(with the extra dual test vectors). -/
theorem holds_of_space (hn : n = 25) {gram pool : List (List ℤ)} {ul tl : List ℤ}
    {extra : List (List ℤ × List ℤ × ℤ × ℤ × ℤ)}
    (hwf : wfL n gram ul pool = true) (hdata : dataB n gram pool ul tl extra = true)
    {w : V → Fin n → ℚ} (hw : SpaceConfig (formG (toMatL n gram)) Γ w)
    (hpool : ∀ k, ∃ i < pool.length, w k = ofInt (toVec n (pool.getD i [])))
    (hu : uOf w = ofInt (toVec n ul)) :
    ∃ X, (specOfPool srg69 (PoolData.ofLists n gram ul pool) (extraTests pool extra) none [] false).Holds X := by
  classical
  set G := toMatL n gram with hGdef
  set P := PoolData.ofLists n gram ul pool with hPdef
  have hG : ∀ i j : Fin n, G i j = lget gram i j := fun _ _ => rfl
  have hdot := dotN_gmul gram G hG
  simp only [dataB, dataExtraB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdata
  obtain ⟨⟨htnz, hperp⟩, hext⟩ := hdata
  have hE : Module.finrank ℚ (Fin n → ℚ) = 25 := by rw [Module.finrank_fin_fun, hn]
  have ht0 : ofInt (toVec n tl) ≠ 0 := fun h0 =>
    nonzeroB_spec htnz (ofInt_injective (by rw [h0, ofInt_zero]))
  have hBsymm : ∀ x y : Fin n → ℤ, Bf G x y = Bf G y x := fun x y => by
    have h := hw.comm (ofInt x) (ofInt y)
    rw [formG_ofInt, formG_ofInt] at h
    exact_mod_cast h
  have hperp' : ∀ i < pool.length, formG G (ofInt (toVec n (pool.getD i []))) (ofInt (toVec n tl)) = 0 := by
    intro i hi
    have := hperp _ (mem_getD hi)
    rw [hdot] at this
    rw [formG_ofInt, this]; simp
  choose idx hidx hwk using hpool
  have htv : ∀ k, formG G (w k) (ofInt (toVec n tl)) = 0 := fun k => by rw [hwk k]; exact hperp' _ (hidx k)
  have hspan : ∀ x : Fin n → ℚ, formG G x (ofInt (toVec n tl)) = 0 → x ∈ Submodule.span ℚ (Set.range w) :=
    fun x hx => hw.mem_span_of_orth hE ht0 htv hx
  -- inner products of the vertices
  have hipQ : ∀ k l, ((P.ip (idx k) (idx l) : ℤ) : ℚ) = formG G (w k) (w l) := by
    intro k l
    rw [hPdef, ofLists_ip, hwk k, hwk l, formG_ofInt]
  have hipkl : ∀ k l, P.ip (idx k) (idx l) = if k = l then 4 else if Γ.Adj k l then 2 else 1 := by
    intro k l
    have h1 := hipQ k l
    rw [hw.gramMatrix k l] at h1
    by_cases hkl : k = l
    · subst hkl; simp only [ite_true, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ite_false] at h1 ⊢
      exact_mod_cast (by linarith : ((P.ip (idx k) (idx k) : ℤ) : ℚ) = 4)
    · by_cases ha : Γ.Adj k l
      · simp only [hkl, ha, ite_false, ite_true, SimpleGraph.adjMatrix_apply] at h1 ⊢
        exact_mod_cast (by linarith : ((P.ip (idx k) (idx l) : ℤ) : ℚ) = 2)
      · simp only [hkl, ha, ite_false, SimpleGraph.adjMatrix_apply] at h1 ⊢
        exact_mod_cast (by linarith : ((P.ip (idx k) (idx l) : ℤ) : ℚ) = 1)
  have hinj : Function.Injective idx := by
    intro k l hkl
    by_contra hne
    have h1 := hipkl k l
    rw [hkl, hipkl l l] at h1
    simp only [ite_true, hne, ite_false] at h1
    split_ifs at h1 <;> omega
  have hsize : P.vecs.size = pool.length := ofLists_size _ _ _ _
  -- the pairing with a vector `x` of `ℚⁿ`, summed over the vertices
  have hsum1 : ∀ x, ∑ k, formG G x (w k) = 23 * formG G x (uOf w) := by
    intro x
    rw [← map_sum, sum_eq_uOf, map_smul, smul_eq_mul]
  set X := univ.image idx with hX
  have hsumX : ∀ f : ℕ → ℤ, ∑ i ∈ X, f i = ∑ k, f (idx k) := fun f => sum_image fun k _ l _ h => hinj h
  have hgc : GramConfig P srg69 X := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      rw [hsize]; exact hidx k
    · rw [card_image_of_injective _ hinj, card_univ, hw.srg.card]; rfl
    · intro i hi j hj hij
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      obtain ⟨l, -, rfl⟩ := mem_image.mp hj
      have hkl : k ≠ l := fun h => hij (h ▸ rfl)
      rw [hipkl, ite_eq_right hkl]
      split_ifs <;> simp
    · intro i hi
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      show _ = 20
      rw [← card_filter_adj hw.srg k, filter_image, card_image_of_injective _ hinj]
      congr 1
      refine Finset.filter_congr fun l _ => ?_
      rw [hipkl]
      by_cases hkl : k = l
      · subst hkl; simp
      · have : idx l ≠ idx k := fun h => hkl (hinj h).symm
        simp only [this, Ne, not_false_eq_true, true_and, ite_eq_right hkl]
        split_ifs with ha <;> simp [ha]
    · intro i hi j hj hij
      obtain ⟨k, -, rfl⟩ := mem_image.mp hi
      obtain ⟨l, -, rfl⟩ := mem_image.mp hj
      have hkl : k ≠ l := fun h => hij (h ▸ rfl)
      have hT : (if (if Γ.Adj k l then (2 : ℤ) else 1) = 2 then srg69.lam else srg69.mu) =
          if Γ.Adj k l then 7 else 5 := by
        by_cases ha : Γ.Adj k l <;> simp [ha, srg69]
      rw [hipkl k l, ite_eq_right hkl, hT, ← card_filter_common hw.srg hkl, filter_image,
        card_image_of_injective _ hinj]
      congr 1
      refine Finset.filter_congr fun m _ => ?_
      rw [hipkl, hipkl]
      by_cases hkm : k = m
      · subst hkm; simp
      · by_cases hlm : l = m
        · subst hlm; simp
        · have h1 : idx m ≠ idx k := fun h => hkm (hinj h).symm
          have h2 : idx m ≠ idx l := fun h => hlm (hinj h).symm
          simp only [h1, h2, Ne, not_false_eq_true, true_and, ite_eq_right hkm, ite_eq_right hlm]
          split_ifs <;> simp_all
    · intro i hi
      rw [hsumX]
      have h1 := hsum1 (ofInt (toVec n (pool.getD i [])))
      have e1 : ∀ k, formG G (ofInt (toVec n (pool.getD i []))) (w k) = ((P.ip i (idx k) : ℤ) : ℚ) := by
        intro k; rw [hPdef, ofLists_ip, hwk k, formG_ofInt]
      have e2 : formG G (ofInt (toVec n (pool.getD i []))) (uOf w) = ((P.h i : ℤ) : ℚ) := by
        rw [hu, hPdef, ofLists_h, formG_ofInt]
      simp only [e1, e2] at h1
      show _ = 23 * P.h i
      exact_mod_cast h1
    · intro i hi
      rw [hsumX]
      have hx := hspan (ofInt (toVec n (pool.getD i []))) (hperp' i (hsize ▸ hi))
      have h1 := hw.moment_of_mem (ofInt (toVec n (pool.getD i []))) hx
      have e1 : ∀ k, formG G (ofInt (toVec n (pool.getD i []))) (w k) = ((P.ip i (idx k) : ℤ) : ℚ) := by
        intro k; rw [hPdef, ofLists_ip, hwk k, formG_ofInt]
      have e2 : formG G (ofInt (toVec n (pool.getD i []))) (uOf w) = ((P.h i : ℤ) : ℚ) := by
        rw [hu, hPdef, ofLists_h, formG_ofInt]
      have e3 : formG G (ofInt (toVec n (pool.getD i []))) (ofInt (toVec n (pool.getD i []))) =
          ((P.ip i i : ℤ) : ℚ) := by
        rw [hPdef, ofLists_ip, formG_ofInt]
      simp only [e1, e2, e3] at h1
      show _ = 8 * P.ip i i + 7 * P.h i * P.h i
      exact_mod_cast h1
  -- the extra test vectors
  have hextra : ∀ τ ∈ extraTests pool extra, ∑ i ∈ X, τ.val i = τ.F1 ∧ ∑ i ∈ X, τ.val i * τ.val i = τ.F2 := by
    intro τ hτ
    simp only [extraTests, List.mem_map] at hτ
    obtain ⟨⟨b, a, E, F1, F2⟩, hd, rfl⟩ := hτ
    obtain ⟨⟨⟨⟨⟨⟨hal, hab⟩, hE0⟩, hat⟩, hdiv⟩, hF1⟩, hF2⟩ := hext _ hd
    simp only at hal hab hE0 hat hdiv hF1 hF2
    set Y : Fin n → ℚ := (1 / (E : ℚ)) • ofInt (toVec n b) with hY
    have hEq : (E : ℚ) ≠ 0 := by exact_mod_cast hE0
    -- the values
    have hval : ∀ p ∈ pool, (((dotA a.toArray p.toArray / E : ℤ)) : ℚ) = formG G (ofInt (toVec n p)) Y := by
      intro p hp
      rw [dotA_toArray hal, Int.cast_div (hdiv p hp) hEq, hY, map_smul, smul_eq_mul, formG_ofInt, hab, hdot]
      ring
    have hvalk : ∀ k, ((dualTest pool a E F1 F2).val (idx k) : ℚ) = formG G Y (w k) := by
      intro k
      show (((dotA a.toArray (pool.getD (idx k) []).toArray / E : ℤ)) : ℚ) = _
      rw [hval _ (mem_getD (hidx k)), hw.comm, hwk k]
    have hYt : formG G Y (ofInt (toVec n tl)) = 0 := by
      rw [hY, LinearMap.map_smul₂, smul_eq_mul, formG_ofInt, hBsymm, ← hdot, ← hab, hat]; simp
    have hYu : formG G Y (uOf w) * (E : ℚ) = (dotN n ul a : ℚ) := by
      rw [hY, hu, LinearMap.map_smul₂, smul_eq_mul, formG_ofInt, hBsymm, ← hdot, ← hab]
      field_simp
    have hYY : formG G Y Y * ((E : ℚ) * E) = (dotN n b a : ℚ) := by
      rw [hY, LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul, formG_ofInt, ← hdot, ← hab]
      field_simp
    have hF1' : (E : ℚ) * F1 = 23 * (dotN n ul a : ℚ) := by exact_mod_cast hF1
    have hF2' : (E : ℚ) * E * F2 = 8 * (dotN n b a : ℚ) + 7 * (dotN n ul a : ℚ) * (dotN n ul a : ℚ) := by
      exact_mod_cast hF2
    refine ⟨?_, ?_⟩
    · rw [hsumX]
      have h1 := hsum1 Y
      have : ((∑ k, (dualTest pool a E F1 F2).val (idx k) : ℤ) : ℚ) = (F1 : ℚ) := by
        push_cast
        simp only [hvalk]
        rw [h1]
        apply mul_right_cancel₀ hEq
        rw [mul_assoc, hYu, mul_comm (F1 : ℚ), hF1']
      exact_mod_cast this
    · rw [hsumX]
      have h1 := hw.moment_of_mem Y (hspan Y hYt)
      have : ((∑ k, (dualTest pool a E F1 F2).val (idx k) * (dualTest pool a E F1 F2).val (idx k) : ℤ) : ℚ) =
          (F2 : ℚ) := by
        push_cast
        simp only [hvalk]
        rw [h1]
        have hEE : (E : ℚ) * E ≠ 0 := mul_ne_zero hEq hEq
        apply mul_right_cancel₀ hEE
        rw [mul_comm (F2 : ℚ), hF2', ← hYY, ← hYu]
        ring
      exact_mod_cast this
  exact ⟨X, holds_of_gramConfig_extra (wf_of_wfL hwf) hgc hextra (by simp) (by simp) false⟩

end Formula

/-! ### Hosts to spaces -/

section Space

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- **The vertices of a host lie in its pool**: a host `(t, z)` of the lattice `ℤⁿ` whose pool is complete gives a
configuration in the space whose vertices are listed pool vectors, with `u = 2z`. -/
theorem space_of_host {G : Matrix (Fin n) (Fin n) ℤ} {pool : List (List ℤ)} {tl zl ul : List ℤ}
    (hul : toVec n ul = (2 : ℤ) • toVec n zl)
    (hcomp : ∀ p : Fin n → ℤ, Q G p = 4 → Bf G p (toVec n zl) = 2 → Bf G p (toVec n tl) = 0 →
      ∃ i < pool.length, toVec n (pool.getD i []) = p)
    {v : V → Fin n → ℚ} (H : HalfHost (formG G) Γ v (latZ n) (ofInt (toVec n zl)))
    (htv : ∀ k, formG G (v k) (ofInt (toVec n tl)) = 0) :
    (∀ k, ∃ i < pool.length, v k = ofInt (toVec n (pool.getD i []))) ∧ uOf v = ofInt (toVec n ul) := by
  obtain ⟨-, w, hw⟩ := HalfHostZ.exists_int H
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨i, hi, hp⟩ := hcomp (w k) (HalfHostZ.Q_w H hw k) (HalfHostZ.Bf_w_z H rfl hw k)
      (HalfHostZ.Bf_w_t hw htv k)
    exact ⟨i, hi, by rw [hp, hw k]⟩
  · rw [H.u_eq, hul, ofInt_zsmul]
    push_cast
    rfl

/-- `L x = m y` for the rows `L`, as lists. -/
def mulEqB (n : ℕ) (L : List (List ℤ)) (m : ℤ) (x y : List ℤ) : Bool :=
  decide (gmul n L x = (List.range n).map fun i => m * y.getD i 0)

theorem toVec_of_mulEqB {L : List (List ℤ)} {m : ℤ} {x y : List ℤ} (h : mulEqB n L m x y = true) :
    toMatL n L *ᵥ toVec n x = m • toVec n y := by
  simp only [mulEqB, decide_eq_true_eq] at h
  rw [← toVec_gmul, h]
  funext i
  show ((List.range n).map fun i => m * y.getD i 0).getD i 0 = _
  rw [getD_range_map _ _ i.2]
  rfl

/-- `L p'_i = m p_i` for all `i`: the two lists of pool vectors aligned (`p'_i` of the other host, `p_i` of this one). -/
def alignB (n : ℕ) (L : List (List ℤ)) (m : ℤ) (pool' pool : List (List ℤ)) : Bool :=
  decide (pool'.length = pool.length) && (pool'.zip pool).all fun q => mulEqB n L m q.1 q.2

theorem sigma_of_alignB {L : List (List ℤ)} {m : ℤ} {pool' pool : List (List ℤ)}
    (h : alignB n L m pool' pool = true) : ∀ i < pool'.length,
      (List.range pool'.length).getD i 0 < pool.length ∧
        mulEqB n L m (pool'.getD i []) (pool.getD ((List.range pool'.length).getD i 0) []) = true := by
  simp only [alignB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hl, hz⟩ := h
  intro i hi
  have hr : (List.range pool'.length).getD i 0 = i := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]
  rw [hr]
  refine ⟨hl ▸ hi, ?_⟩
  have hi' : i < (pool'.zip pool).length := by rw [List.length_zip, hl, Nat.min_self]; exact hl ▸ hi
  have hmem := hz _ (List.getElem_mem hi')
  rw [List.getElem_zip] at hmem
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hl ▸ hi)]

/-- **Along a rational isometry**: `A = L / m` with `Lᵀ G L = m² G'` maps a configuration in the space of `G'` whose
vertices are pool vectors `p'_i` to one in the space of `G` whose vertices are the pool vectors `p_{σ i}`
(`L p'_i = m p_{σ i}`), with `u` going to `u` (`L u' = m u`). -/
theorem space_map {gram gram' : List (List ℤ)} {pool pool' : List (List ℤ)} {ul ul' : List ℤ}
    {L Lc Pc : List (List ℤ)} {m : ℤ} (hm : m ≠ 0) (hL : simB n gram gram' L Lc Pc m = true)
    {σ : List ℕ} (hσ : ∀ i < pool'.length, σ.getD i 0 < pool.length ∧
      mulEqB n L m (pool'.getD i []) (pool.getD (σ.getD i 0) []) = true)
    (hLu : mulEqB n L m ul' ul = true)
    {w : V → Fin n → ℚ} (hw : SpaceConfig (formG (toMatL n gram')) Γ w)
    (hpool : ∀ k, ∃ i < pool'.length, w k = ofInt (toVec n (pool'.getD i [])))
    (hu : uOf w = ofInt (toVec n ul')) :
    ∃ w' : V → Fin n → ℚ, SpaceConfig (formG (toMatL n gram)) Γ w' ∧
      (∀ k, ∃ i < pool.length, w' k = ofInt (toVec n (pool.getD i []))) ∧ uOf w' = ofInt (toVec n ul) := by
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  set A : Matrix (Fin n) (Fin n) ℚ := (1 / (m : ℚ)) • ratM (toMatL n L) with hA
  have hr : (1 / (m : ℚ)) * m = 1 := by field_simp
  have hform : ∀ x y, formG (toMatL n gram) (A *ᵥ x) (A *ᵥ y) = formG (toMatL n gram') x y :=
    formG_mulVec (sim_of_simB hL) hr
  have hAp : ∀ x y : List ℤ, mulEqB n L m x y = true → A *ᵥ ofInt (toVec n x) = ofInt (toVec n y) := by
    intro x y h
    rw [hA, Matrix.smul_mulVec, ratM_mulVec_ofInt, toVec_of_mulEqB h, ofInt_zsmul, smul_smul, hr, one_smul]
  -- `A` is invertible, so the form of `G` is symmetric and positive definite as that of `G'` is
  have hq := sim_ratM (sim_of_simB hL) hr
  have hdet' : ((toMatL n gram').map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hGx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hw.pos x hx
    rw [formG_apply, hGx, dotProduct_zero] at this
    exact lt_irrefl _ this
  have hdetA : A.det ≠ 0 := by
    intro h0
    apply hdet'
    rw [← hq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
    ring
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdetA)
  have hsurj : ∀ y, A *ᵥ (A⁻¹ *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
  have hpos : ∀ x, x ≠ 0 → 0 < formG (toMatL n gram) x x := by
    intro y hy
    have hx : A⁻¹ *ᵥ y ≠ 0 := fun h0 => hy (by rw [← hsurj y, h0, Matrix.mulVec_zero])
    rw [← hsurj y, hform]
    exact hw.pos _ hx
  have hsymm : (formG (toMatL n gram)).IsSymm := ⟨fun y y' => by
    rw [← hsurj y, ← hsurj y', hform, hform, hw.symm.eq]⟩
  refine ⟨fun k => A *ᵥ w k, ⟨hw.srg, hsymm, hpos, fun k l => ?_⟩, fun k => ?_, ?_⟩
  · rw [hform, hw.gramMatrix]
  · obtain ⟨i, hi, hwi⟩ := hpool k
    obtain ⟨hs, hmul⟩ := hσ i hi
    exact ⟨σ.getD i 0, hs, by show A *ᵥ w k = _; rw [hwi, hAp _ _ hmul]⟩
  · have e := uOf_map (Matrix.mulVecLin A) w
    simp only [Matrix.mulVecLin_apply] at e
    rw [e, hu, hAp _ _ hLu]

end Space

end KovalSRG69.Det8.PoolCover
