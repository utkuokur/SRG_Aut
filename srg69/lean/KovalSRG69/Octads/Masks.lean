import KovalSRG69.Octads.Fourier
import KovalSRG69.Octads.Compute
import Mathlib.Combinatorics.Colex

/-!
# Sets of coordinates as masks

For the computations which the kernel checks, a set `T ⊆ Fin 24` is the number `toMask T = Σ_{i ∈ T} 2^i`; `ofMask`
goes back.  Symmetric difference, intersection and cardinality become `^^^`, `&&&` and `pop24`, which the kernel
evaluates on binary numbers.  Membership in the concrete Golay code is twelve parity checks against the masks of the
generator rows (`inCode_iff`).
-/

namespace KovalSRG69.Octads

open Finset
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-- The coordinates `i < 24` whose bit is set. -/
def ofMask (m : ℕ) : Finset (Fin 24) := univ.filter fun i => m.testBit i

/-- The mask of a set of coordinates. -/
def toMask (T : Finset (Fin 24)) : ℕ := ∑ i ∈ T, 2 ^ (i : ℕ)

theorem toMask_eq_sum_map (T : Finset (Fin 24)) : toMask T = ∑ i ∈ T.map Fin.valEmbedding, 2 ^ i := by
  rw [toMask, Finset.sum_map]
  rfl

theorem testBit_toMask (T : Finset (Fin 24)) (j : ℕ) :
    (toMask T).testBit j = true ↔ ∃ i ∈ T, (i : ℕ) = j := by
  rw [← Nat.mem_bitIndices, toMask_eq_sum_map, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  simp [Finset.mem_map, Fin.valEmbedding]

@[simp] theorem ofMask_toMask (T : Finset (Fin 24)) : ofMask (toMask T) = T := by
  ext i
  simp only [ofMask, Finset.mem_filter, Finset.mem_univ, true_and, testBit_toMask]
  constructor
  · rintro ⟨i', hi', h⟩
    rwa [← Fin.ext h]
  · exact fun h => ⟨i, h, rfl⟩

theorem toMask_injective : Function.Injective toMask := fun T T' h => by
  rw [← ofMask_toMask T, h, ofMask_toMask]

theorem toMask_lt (T : Finset (Fin 24)) : toMask T < 2 ^ 24 := by
  have h : toMask T ≤ toMask univ := by
    unfold toMask
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ T)
  have hu : toMask univ = 2 ^ 24 - 1 := by decide
  omega

theorem testBit_eq_false_of_ge {m j : ℕ} (hm : m < 2 ^ 24) (hj : 24 ≤ j) : m.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hj))

theorem toMask_ofMask {m : ℕ} (hm : m < 2 ^ 24) : toMask (ofMask m) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 24
  · have h := testBit_toMask (ofMask m) j
    simp only [ofMask, Finset.mem_filter, Finset.mem_univ, true_and] at h
    cases hb : m.testBit j
    · cases hb' : (toMask (ofMask m)).testBit j
      · rfl
      · obtain ⟨i, hi, rfl⟩ := h.1 hb'
        rw [hi] at hb
        exact absurd hb (by decide)
    · exact h.2 ⟨⟨j, hj⟩, hb, rfl⟩
  · rw [testBit_eq_false_of_ge (toMask_lt _) (by omega), testBit_eq_false_of_ge hm (by omega)]

theorem mem_ofMask {m : ℕ} {i : Fin 24} : i ∈ ofMask m ↔ m.testBit i = true := by
  simp [ofMask]

theorem ofMask_xor (m m' : ℕ) : ofMask (m ^^^ m') = symmDiff (ofMask m) (ofMask m') := by
  ext i
  simp only [mem_ofMask, Nat.testBit_xor, Finset.mem_symmDiff]
  cases m.testBit i <;> cases m'.testBit i <;> simp

theorem ofMask_land (m m' : ℕ) : ofMask (m &&& m') = ofMask m ∩ ofMask m' := by
  ext i
  simp only [mem_ofMask, Nat.testBit_land, Finset.mem_inter, Bool.and_eq_true]



theorem card_ofMask (m : ℕ) : (ofMask m).card = pop24 m := by
  rw [ofMask, pop24, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  refine Finset.card_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h) (fun j hj => ?_)
  · rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨i.2, (Finset.mem_filter.1 hi).2⟩
  · rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
    exact ⟨⟨j, hj.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.2⟩, rfl⟩

end KovalSRG69.Octads
