import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The stabilizer chain bound

For a group `G` acting on `V`, points `b 0, b 1, …, b (m-1)` and sets `C i`: if every element of `G` which fixes
`b 0, …, b (i-1)` maps `b i` into `C i`, the `C i` are finite, and only `1` fixes all `b i`, then `G` is finite and
`|G| ≤ ∏ |C i|` (`card_le_of_chain`).  Proof: along the pointwise stabilizers `H_i` of `b 0, …, b (i-1)`,
`|H_i| = |H_{i+1}| |H_i b_i|` (orbit and stabilizer) and `H_i b_i ⊆ C i`.
-/

namespace KovalSRG69.Catalogue

open Finset

variable {G : Type*} [Group G] {V : Type*} [MulAction G V]

/-- The pointwise stabilizer of `b 0, …, b (i-1)`. -/
def stabUpTo (b : ℕ → V) (i : ℕ) : Subgroup G where
  carrier := {g | ∀ j < i, g • b j = b j}
  one_mem' := fun j _ => one_smul G (b j)
  mul_mem' := fun {g h} hg hh j hj => by
    show (g * h) • b j = b j
    rw [mul_smul, hh j hj, hg j hj]
  inv_mem' := fun {g} hg j hj => by
    show g⁻¹ • b j = b j
    rw [inv_smul_eq_iff, hg j hj]

theorem mem_stabUpTo {b : ℕ → V} {i : ℕ} {g : G} : g ∈ stabUpTo b i ↔ ∀ j < i, g • b j = b j := Iff.rfl

/-- The stabilizer of `b i` in `stabUpTo b i` is `stabUpTo b (i+1)`. -/
def stabEquiv (b : ℕ → V) (i : ℕ) :
    MulAction.stabilizer (stabUpTo (G := G) b i) (b i) ≃ stabUpTo (G := G) b (i + 1) where
  toFun s := ⟨s.1.1, fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact s.1.2 j h
    · rw [h]; exact MulAction.mem_stabilizer_iff.1 s.2⟩
  invFun g := ⟨⟨g.1, fun j hj => g.2 j (Nat.lt_succ_of_lt hj)⟩,
    MulAction.mem_stabilizer_iff.2 (g.2 i (Nat.lt_succ_self i))⟩
  left_inv s := rfl
  right_inv g := rfl

theorem card_stabUpTo_succ (b : ℕ → V) (i : ℕ) :
    Nat.card (stabUpTo (G := G) b i) = Nat.card (stabUpTo (G := G) b (i + 1)) *
      (MulAction.orbit (stabUpTo (G := G) b i) (b i)).ncard := by
  rw [← Subgroup.card_mul_index (MulAction.stabilizer (stabUpTo (G := G) b i) (b i)),
    MulAction.index_stabilizer, Nat.card_congr (stabEquiv b i)]

/-- The stabilizer chain bound. -/
theorem card_le_of_chain (b : ℕ → V) (m : ℕ) (C : ℕ → Set V)
    (hC : ∀ i < m, ∀ g ∈ stabUpTo (G := G) b i, g • b i ∈ C i) (hfin : ∀ i < m, (C i).Finite)
    (htriv : ∀ g ∈ stabUpTo (G := G) b m, g = 1) :
    0 < Nat.card G ∧ Nat.card G ≤ ∏ i ∈ range m, (C i).ncard := by
  have key : ∀ d, d ≤ m → 0 < Nat.card (stabUpTo (G := G) b (m - d)) ∧
      Nat.card (stabUpTo (G := G) b (m - d)) ≤ ∏ j ∈ Ico (m - d) m, (C j).ncard := by
    intro d
    induction d with
    | zero =>
      intro _
      have hbot : stabUpTo (G := G) b m = ⊥ := by
        ext g; simp only [Subgroup.mem_bot]
        exact ⟨htriv g, fun h => h ▸ (stabUpTo (G := G) b m).one_mem⟩
      simp [hbot]
    | succ d ih =>
      intro hd
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      set i := m - (d + 1) with hi
      have hi1 : i + 1 = m - d := by omega
      have him : i < m := by omega
      rw [card_stabUpTo_succ b i, hi1]
      have horb : MulAction.orbit (stabUpTo (G := G) b i) (b i) ⊆ C i := by
        rintro _ ⟨h, rfl⟩
        exact hC i him (h : G) h.2
      have hfinO : (MulAction.orbit (stabUpTo (G := G) b i) (b i)).Finite := (hfin i him).subset horb
      have hpos : 0 < (MulAction.orbit (stabUpTo (G := G) b i) (b i)).ncard :=
        (Set.ncard_pos hfinO).2 ⟨b i, MulAction.mem_orbit_self _⟩
      have hle : (MulAction.orbit (stabUpTo (G := G) b i) (b i)).ncard ≤ (C i).ncard :=
        Set.ncard_le_ncard horb (hfin i him)
      refine ⟨Nat.mul_pos ih1 hpos, ?_⟩
      rw [prod_eq_prod_Ico_succ_bot him, hi1, mul_comm ((C i).ncard)]
      exact Nat.mul_le_mul ih2 hle
  obtain ⟨h1, h2⟩ := key m le_rfl
  rw [Nat.sub_self] at h1 h2
  have htop : stabUpTo (G := G) b 0 = ⊤ := by ext g; simp [mem_stabUpTo]
  rw [htop, Subgroup.card_top] at h1 h2
  exact ⟨h1, by rwa [range_eq_Ico]⟩

end KovalSRG69.Catalogue
