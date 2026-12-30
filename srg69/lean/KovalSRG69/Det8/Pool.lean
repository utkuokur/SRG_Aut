import KovalSRG69.Det8.PoolSound
import KovalSRG69.Reduction

/-!
# Configurations in a pool

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 8.  A pool is given in
coordinates (`PoolData`): the integer Gram matrix `G` of a basis of the host, the coordinates of `u` and of the pool
vectors `p_i`; the inner products are `ip i j = p_iᵀ G p_j` and `h i = p_iᵀ G u`.

* `GramConfig P sh X`: the properties of a configuration, as a set `X` of indices of pool vectors, which the formula
  uses: `|X| = 69`, inner products `1` or `2` between distinct members, exactly 20 others at inner product 2 for each
  member, the parameters `λ = 7`, `μ = 5`, and for every pool vector `p_i` the sums
  `Σ_{j ∈ X} ⟨p_i, p_j⟩ = 23 ⟨p_i, u⟩` and `Σ_{j ∈ X} ⟨p_i, p_j⟩² = 8 |p_i|² + 7 ⟨p_i, u⟩²` (Lemma 3.2 for `x = p_i`),
  for the shape `sh = srg69`.
* `holds_of_gramConfig_extra`: such a set satisfies the constraints of the formula (`Spec.Holds`).
* `card_filter_adj`, `card_filter_common`: the numbers of neighbours and of common neighbours in the graph.

`PoolCover.lean` gets such a set from a configuration in a host.
-/

namespace KovalSRG69.Det8.PoolCNF

open Finset Matrix
open LinearMap (BilinForm)

variable (P : PoolData)

/-- The coordinates of the pool vector `i`. -/
def PoolData.vec (i : ℕ) : Fin P.d → ℤ := fun c => (P.vecs[i]!)[c.1]!

/-- The coordinates of `u`. -/
def PoolData.uVec : Fin P.d → ℤ := fun c => P.u[c.1]!

/-- The Gram matrix of the basis of the host. -/
def PoolData.gramM : Matrix (Fin P.d) (Fin P.d) ℤ := Matrix.of fun a b => (P.gram[a.1]!)[b.1]!

/-- The inner product of the pool vectors `i` and `j`. -/
def PoolData.ip (i j : ℕ) : ℤ := P.vec i ⬝ᵥ P.gramM *ᵥ P.vec j

/-- The inner product of the pool vector `i` with `u`. -/
def PoolData.h (i : ℕ) : ℤ := P.vec i ⬝ᵥ P.gramM *ᵥ P.uVec

/-- The arrays have the sizes `d × d`, `d` and `n × d` (decidable). -/
def PoolData.WF : Prop :=
  P.gram.size = P.d ∧ (∀ a < P.d, (P.gram[a]!).size = P.d) ∧ P.u.size = P.d ∧
    ∀ i < P.vecs.size, (P.vecs[i]!).size = P.d

instance : Decidable P.WF := by unfold PoolData.WF; infer_instance

theorem foldl_add_range (f : ℕ → ℤ) (a : ℤ) : ∀ m : ℕ,
    (List.range m).foldl (fun s i => s + f i) a = a + ∑ i ∈ Finset.range m, f i
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_add_range f a m, Finset.sum_range_succ]
    simp [add_assoc]

theorem dotA_eq {d : ℕ} {x : Array ℤ} (hx : x.size = d) (y : Array ℤ) :
    dotA x y = ∑ c : Fin d, x[c.1]! * y[c.1]! := by
  rw [dotA, foldl_add_range, zero_add, hx, Fin.sum_univ_eq_sum_range (fun c => x[c]! * y[c]!)]

theorem mulVecA_getElem {G : Array (Array ℤ)} {x : Array ℤ} {a : ℕ} (ha : a < G.size) :
    (mulVecA G x)[a]! = dotA G[a]! x := by
  rw [mulVecA, getElem!_pos _ a (by simpa using ha), Array.getElem_map, getElem!_pos G a ha]

variable {P}

theorem ipTable_eq (hP : P.WF) {i j : ℕ} (hi : i < P.vecs.size) (hj : j < P.vecs.size) :
    (P.ipTable[i]!)[j]! = P.ip i j := by
  obtain ⟨hg, hgr, -, hv⟩ := hP
  rw [PoolData.ipTable, getElem!_pos _ i (by simpa using hi), Array.getElem_map,
    getElem!_pos _ j (by simpa using hj), Array.getElem_map, Array.getElem_map, ← getElem!_pos P.vecs i hi,
    ← getElem!_pos P.vecs j hj, dotA_eq (hv i hi), PoolData.ip, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mulVecA_getElem (by omega), dotA_eq (hgr c c.2), Matrix.mulVec, dotProduct]
  rfl

theorem hTable_eq (hP : P.WF) {i : ℕ} (hi : i < P.vecs.size) : P.hTable[i]! = P.h i := by
  obtain ⟨hg, hgr, -, hv⟩ := hP
  rw [PoolData.hTable, getElem!_pos _ i (by simpa using hi), Array.getElem_map, ← getElem!_pos P.vecs i hi,
    dotA_eq (hv i hi), PoolData.h, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mulVecA_getElem (by omega), dotA_eq (hgr c c.2), Matrix.mulVec, dotProduct]
  rfl

variable (P) in
/-- **A configuration at the level of inner products**: the properties of `X` which the formula uses, all in terms
of the inner products `ip` and `h` of the pool. -/
structure GramConfig (sh : Shape) (X : Finset ℕ) : Prop where
  sub : ∀ i ∈ X, i < P.vecs.size
  card : X.card = sh.N
  pair : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → P.ip i j = 1 ∨ P.ip i j = 2
  deg : ∀ i ∈ X, (X.filter fun j => j ≠ i ∧ P.ip i j = 2).card = sh.K
  lam : ∀ i ∈ X, ∀ j ∈ X, i ≠ j →
    (X.filter fun k => k ≠ i ∧ k ≠ j ∧ P.ip i k = 2 ∧ P.ip j k = 2).card = if P.ip i j = 2 then sh.lam else sh.mu
  mom1 : ∀ i < P.vecs.size, ∑ j ∈ X, P.ip i j = sh.J * P.h i
  mom2 : ∀ i < P.vecs.size, ∑ j ∈ X, P.ip i j * P.ip i j = sh.th2 * P.ip i i + sh.CQ * P.h i * P.h i

/-- **The bridge to the formula**: a configuration at the level of inner products satisfies the constraints of
`specOfPool`, for a pinned vector in `X`, excluded vectors outside `X`, and extra test vectors whose moment sums
over `X` are the given ones (for example dual vectors of the host). -/
theorem holds_of_gramConfig_extra (hP : P.WF) {sh : Shape} {X : Finset ℕ} (hc : GramConfig P sh X)
    {extra : List Test} (hextra : ∀ τ ∈ extra, ∑ i ∈ X, τ.val i = τ.F1 ∧ ∑ i ∈ X, τ.val i * τ.val i = τ.F2)
    {pin : Option ℕ} {zero : List ℕ} (hpin : ∀ p, pin = some p → p ∈ X)
    (hzero : ∀ i ∈ X, i ∉ zero) (deg : Bool) : (specOfPool sh P extra pin zero deg).Holds X := by
  have hsz : P.ipTable.size = P.vecs.size := by simp [PoolData.ipTable]
  have hip : ∀ i ∈ X, ∀ j ∈ X, (specOfPool sh P extra pin zero deg).ip i j = P.ip i j :=
    fun i hi j hj => ipTable_eq hP (hc.sub i hi) (hc.sub j hj)
  refine ⟨fun i hi => by simpa [specOfPool, specOfTables, hsz] using hc.sub i hi, hzero, hc.card,
    fun i hi j hj hij => by rw [hip i hi j hj]; exact hc.pair i hi j hj hij, fun i hi => ?_, fun p hp => ?_, ?_⟩
  · show _ = sh.K
    rw [← hc.deg i hi]
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    simp [Spec.nbr, hip i hi j hj]
  · have hpX := hpin p hp
    refine ⟨hpX, fun q hq hpq => ?_⟩
    have hpq' : q ≠ p := by
      simp only [Spec.around, Bool.and_eq_true, bne_iff_ne] at hpq
      exact hpq.1
    have hl := hc.lam p hpX q hq hpq'.symm
    simp only [Spec.lmTarget, hip p hpX q hq]
    show _ = if P.ip p q = 2 then sh.lam else sh.mu
    rw [← hl]
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    simp [Spec.common, hip p hpX j hj, hip q hq j hj, and_assoc]
  · intro τ hτ
    simp only [specOfPool, specOfTables, List.mem_append, List.mem_map, List.mem_range, hsz] at hτ
    rcases hτ with ⟨i, hi, rfl⟩ | hτ
    swap
    · exact hextra τ hτ
    have hh : P.hTable[i]! = P.h i := hTable_eq hP hi
    have hii : (P.ipTable[i]!)[i]! = P.ip i i := ipTable_eq hP hi hi
    have hij : ∀ j ∈ X, (P.ipTable[i]!)[j]! = P.ip i j := fun j hj => ipTable_eq hP hi (hc.sub j hj)
    simp only [poolTest, hh, hii]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_congr rfl hij]
      exact hc.mom1 i hi
    · rw [Finset.sum_congr rfl fun j hj => by rw [hij j hj]]
      exact hc.mom2 i hi

/-! ### Counts in the graph -/

section Counts

variable {V : Type*} [Fintype V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

theorem card_filter_adj (h : Γ.IsSRGWith 69 20 7 5) (k : V) : (univ.filter (Γ.Adj k)).card = 20 := by
  rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree, h.regular k]

theorem card_filter_common (h : Γ.IsSRGWith 69 20 7 5) {k l : V} (hkl : k ≠ l) :
    (univ.filter fun m => Γ.Adj k m ∧ Γ.Adj l m).card = if Γ.Adj k l then 7 else 5 := by
  have e : (univ.filter fun m => Γ.Adj k m ∧ Γ.Adj l m).card = Fintype.card (Γ.commonNeighbors k l) := by
    rw [← Set.toFinset_card]
    congr 1
    ext m
    simp [SimpleGraph.mem_commonNeighbors]
  rw [e]
  split_ifs with ha
  · exact h.of_adj k l ha
  · exact h.of_not_adj hkl ha

end Counts

end KovalSRG69.Det8.PoolCNF
