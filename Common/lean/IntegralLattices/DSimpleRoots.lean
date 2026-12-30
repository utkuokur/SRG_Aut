import IntegralLattices.DRootCount
import IntegralLattices.PathRootCountBridge
import IntegralLattices.RootLatticeFinite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Simple roots of the even-sum integer lattice `D_n`. The explicit
Cartan matrix has its branch vertex at index `n-3`, the long arm
`0, …, n-3` continuing to `n-2`, and the second short arm `n-1`. The
simple roots are `e_i - e_{i+1}` for `i ≤ n-2` and `e_{n-2} + e_{n-1}`;
their Gram matrix is the Cartan matrix, their integer span is the whole
lattice, and they are rationally independent. This yields an exact
integral Gram model of `D_n`, so the norm-two integer coordinate vectors
of the Cartan matrix number `2n(n-1)`. -/

namespace IntegralLattices.DSimpleRoots

open LinearMap (BilinForm)
open RootLatticeD RootLatticeFinite IntegralGramCoordinates
open scoped BigOperators

/-! ### The Cartan matrix -/

/-- Adjacency in the `D_n` diagram on `Fin n`: consecutive indices along
`0, …, n-2`, and the vertex `n-1` attached to the branch vertex `n-3`. -/
def dAdj (n : ℕ) (i j : Fin n) : Prop :=
  (i.val + 1 = j.val ∧ j.val + 1 < n) ∨ (j.val + 1 = i.val ∧ i.val + 1 < n) ∨
    (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)

instance dAdjDecidable (n : ℕ) : DecidableRel (dAdj n) := fun i j =>
  inferInstanceAs (Decidable ((i.val + 1 = j.val ∧ j.val + 1 < n) ∨
    (j.val + 1 = i.val ∧ i.val + 1 < n) ∨
    (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)))

/-- The `D_n` Cartan matrix. -/
def dCartan (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if i = j then 2 else if dAdj n i j then -1 else 0

/-! ### The simple roots -/

/-- The simple roots: `e_i - e_{i+1}` for `i + 1 < n`, and
`e_{n-2} + e_{n-1}` for the last index. -/
def dSimple (n : ℕ) (i : Fin n) : E n :=
  if h : i.val + 1 < n then Pi.single i 1 - Pi.single ⟨i.val + 1, h⟩ 1
  else Pi.single ⟨n - 2, by have := i.isLt; omega⟩ 1 +
    Pi.single ⟨n - 1, by have := i.isLt; omega⟩ 1

theorem dSimple_of_lt (n : ℕ) (i : Fin n) (h : i.val + 1 < n) :
    dSimple n i = Pi.single i 1 - Pi.single ⟨i.val + 1, h⟩ 1 := by
  unfold dSimple
  rw [dite_eq_left h]

theorem dSimple_of_not_lt (n : ℕ) (i : Fin n) (h : ¬ i.val + 1 < n) :
    dSimple n i = Pi.single ⟨n - 2, by have := i.isLt; omega⟩ 1 +
      Pi.single ⟨n - 1, by have := i.isLt; omega⟩ 1 := by
  unfold dSimple
  rw [dite_eq_right h]

theorem singleAdd_mem_dLattice (n : ℕ) (i j : Fin n) :
    (Pi.single i (1 : ℚ) + Pi.single j 1 : E n) ∈ dLattice n := by
  refine ⟨fun l => ⟨(if l = i then 1 else 0) + (if l = j then 1 else 0), ?_⟩, 1, ?_⟩
  · rw [Pi.add_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  · norm_num [Finset.sum_add_distrib, Finset.sum_pi_single']

theorem dSimple_mem (n : ℕ) (i : Fin n) : dSimple n i ∈ dLattice n := by
  by_cases h : i.val + 1 < n
  · rw [dSimple_of_lt n i h]
    exact singleSub_mem_dLattice n _ _
  · rw [dSimple_of_not_lt n i h]
    exact singleAdd_mem_dLattice n _ _

/-! ### The Gram matrix -/

theorem dotForm_single (n : ℕ) (a b : Fin n) :
    dotForm n (Pi.single a 1) (Pi.single b 1) = if a = b then 1 else 0 :=
  dotForm_e_e a b

theorem dSimple_gram (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) :
    dotForm n (dSimple n i) (dSimple n j) = dCartan n i j := by
  unfold dCartan dAdj
  by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n
  · rw [dSimple_of_lt n i hi, dSimple_of_lt n j hj]
    simp only [map_sub, LinearMap.sub_apply, dotForm_single, Fin.ext_iff]
    split_ifs <;> first | omega | (norm_num; done) | simp_all
  · rw [dSimple_of_lt n i hi, dSimple_of_not_lt n j hj]
    simp only [map_sub, map_add, LinearMap.sub_apply, dotForm_single, Fin.ext_iff]
    split_ifs <;> first | omega | (norm_num; done) | simp_all
  · rw [dSimple_of_not_lt n i hi, dSimple_of_lt n j hj]
    simp only [map_sub, map_add, LinearMap.add_apply, dotForm_single, Fin.ext_iff]
    split_ifs <;> first | omega | (norm_num; done) | simp_all
  · rw [dSimple_of_not_lt n i hi, dSimple_of_not_lt n j hj]
    simp only [map_add, LinearMap.add_apply, dotForm_single, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num

/-! ### Integer span -/

theorem dSimple_mem_span (n : ℕ) (i : Fin n) :
    dSimple n i ∈ Submodule.span ℤ (Set.range (dSimple n)) :=
  Submodule.subset_span (Set.mem_range_self i)

/-- `e_a - e_b` lies in the span when `b = a + d`: telescope along the arm. -/
theorem single_sub_mem_span_of_le (n : ℕ) (d : ℕ) :
    ∀ a b : Fin n, b.val = a.val + d →
      (Pi.single a (1 : ℚ) - Pi.single b 1 : E n) ∈
        Submodule.span ℤ (Set.range (dSimple n)) := by
  induction d with
  | zero =>
    intro a b hab
    have hba : b = a := Fin.ext (by omega)
    subst hba
    rw [sub_self]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro a b hab
    have ha : a.val + 1 < n := by have := b.isLt; omega
    rw [← sub_add_sub_cancel _ (Pi.single (⟨a.val + 1, ha⟩ : Fin n) (1 : ℚ)) _]
    refine Submodule.add_mem _ ?_ (ih _ _ (show b.val = a.val + 1 + d by omega))
    rw [← dSimple_of_lt n a ha]
    exact dSimple_mem_span n a

theorem single_sub_mem_span (n : ℕ) (a b : Fin n) :
    (Pi.single a (1 : ℚ) - Pi.single b 1 : E n) ∈
      Submodule.span ℤ (Set.range (dSimple n)) := by
  by_cases h : a.val ≤ b.val
  · exact single_sub_mem_span_of_le n (b.val - a.val) a b (by omega)
  · rw [← neg_sub]
    exact Submodule.neg_mem _ (single_sub_mem_span_of_le n (a.val - b.val) b a (by omega))

theorem single_add_last_mem_span (n : ℕ) (hn : 2 ≤ n) :
    (Pi.single (⟨n - 2, by omega⟩ : Fin n) (1 : ℚ) + Pi.single ⟨n - 1, by omega⟩ 1 : E n) ∈
      Submodule.span ℤ (Set.range (dSimple n)) := by
  rw [← dSimple_of_not_lt n ⟨n - 1, by omega⟩ (show ¬ (n - 1 + 1 < n) by omega)]
  exact dSimple_mem_span n _

theorem two_single_mem_span (n : ℕ) (hn : 2 ≤ n) (z : Fin n) :
    ((2 : ℤ) • Pi.single z (1 : ℚ) : E n) ∈ Submodule.span ℤ (Set.range (dSimple n)) := by
  have h : ((2 : ℤ) • Pi.single z (1 : ℚ) : E n) =
      (Pi.single z 1 - Pi.single ⟨n - 2, by omega⟩ 1) +
        (Pi.single z 1 - Pi.single ⟨n - 1, by omega⟩ 1) +
        (Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1) := by
    rw [two_smul]
    abel
  rw [h]
  exact Submodule.add_mem _ (Submodule.add_mem _ (single_sub_mem_span n _ _)
    (single_sub_mem_span n _ _)) (single_add_last_mem_span n hn)

/-- Every lattice vector is an integer combination of the differences
`e_i - e_z` and of `2 e_z`, for any base index `z`. -/
theorem dLattice_decomp (n : ℕ) (x : E n) (hx : x ∈ dLattice n) (z : Fin n) :
    ∃ (k : Fin n → ℤ) (m : ℤ),
      x = ∑ i, k i • (Pi.single i (1 : ℚ) - Pi.single z 1 : E n) +
        m • ((2 : ℤ) • Pi.single z (1 : ℚ) : E n) := by
  obtain ⟨hk, m, hm⟩ := hx
  choose k hk using hk
  refine ⟨k, m, ?_⟩
  have hsum : ∑ i, k i = 2 * m := by
    have h : ((∑ i, k i : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
      push_cast
      rw [← hm]
      exact Finset.sum_congr rfl (fun i _ => (hk i).symm)
    exact_mod_cast h
  have hx : ∑ i, k i • (Pi.single i (1 : ℚ) : E n) = x := by
    have h : ∀ i, k i • (Pi.single i (1 : ℚ) : E n) = Pi.single i (x i) := by
      intro i
      rw [← Pi.single_smul, zsmul_one, hk i]
    simp_rw [h]
    exact Finset.univ_sum_single x
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hx, hsum, smul_smul]
  rw [mul_comm]
  abel

theorem dLattice_le_span (n : ℕ) (hn : 2 ≤ n) :
    dLattice n ≤ Submodule.span ℤ (Set.range (dSimple n)) := by
  intro x hx
  obtain ⟨k, m, rfl⟩ := dLattice_decomp n x hx ⟨0, by omega⟩
  refine Submodule.add_mem _ (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ (two_single_mem_span n hn _))
  exact single_sub_mem_span n i _

theorem dSimple_span (n : ℕ) (hn : 2 ≤ n) :
    Submodule.span ℤ (Set.range (dSimple n)) = dLattice n := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact dSimple_mem n i
  · exact dLattice_le_span n hn

/-! ### Rational independence -/

theorem dSimple_span_rat (n : ℕ) (hn : 2 ≤ n) :
    Submodule.span ℚ (Set.range (dSimple n)) = ⊤ := by
  rw [← Submodule.span_span_of_tower ℤ ℚ (Set.range (dSimple n)), dSimple_span n hn]
  exact dLattice_span n

theorem dSimple_independent (n : ℕ) (hn : 2 ≤ n) : LinearIndependent ℚ (dSimple n) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, dSimple_span_rat n hn,
    finrank_top, Module.finrank_fin_fun, Fintype.card_fin]

/-! ### The Gram model -/

theorem dSimple_gramMatrix (n : ℕ) (hn : 2 ≤ n) :
    (fun i j => dotForm n (dSimple n i) (dSimple n j)) = dCartan n := by
  funext i j
  exact dSimple_gram n hn i j

theorem dLattice_hasModel (n : ℕ) (hn : 2 ≤ n) :
    HasModel (dotForm n) (dLattice n) (dCartan n) := by
  have h := span_hasModel (dotForm n) (dSimple n) (dSimple_independent n hn)
  rw [dSimple_span n hn, dSimple_gramMatrix n hn] at h
  exact h

/-- The norm-two integer coordinate vectors of the `D_n` Cartan matrix
number `2n(n-1)`. -/
theorem dCartan_code_count (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {x : Fin n → ℤ // pairing (dCartan n) x x = 2} = 2 * n * (n - 1) := by
  obtain ⟨e⟩ := (dLattice_hasModel n hn).root_equiv
  rw [Nat.card_congr e]
  exact DRootCount.root_count n

end IntegralLattices.DSimpleRoots

