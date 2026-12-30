import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# At most `30 r` roots in rank `r`

`ComponentType` lists the types `A_n`, `D_n`, `E6`, `E7`, `E8` with `rank` and `roots`.  An
admissible type of rank `r ≤ 16` has at most `30 r` roots (`roots_le`), with equality exactly for
`E8` and `D16` (`roots_eq`).  So a family of types of total rank at most 16 with 480 roots in total
has total rank 16 (`rank_of_480_fintype`) and consists of two `E8` or one `D16`
(`components_of_480_fintype`, `shapes_of_480_fintype`).
-/

namespace IntegralLattices.RootCountBound

/-- Abstract simply-laced component types with their ranks. -/
inductive ComponentType
  | path (n : ℕ)      -- `A_{n+1}`, rank `n+1`
  | dee (m : ℕ)       -- `D_m`, rank `m`, only used for `4 ≤ m`
  | e6 | e7 | e8
  deriving DecidableEq, Repr

namespace ComponentType

def rank : ComponentType → ℕ
  | path n => n + 1
  | dee m => m
  | e6 => 6
  | e7 => 7
  | e8 => 8

def roots : ComponentType → ℕ
  | path n => (n + 1) * (n + 2)
  | dee m => 2 * m * (m - 1)
  | e6 => 72
  | e7 => 126
  | e8 => 240

/-- Only `D_m` with `4 ≤ m` and small paths are admissible; ranks are positive. -/
def Admissible : ComponentType → Prop
  | dee m => 4 ≤ m
  | _ => True

theorem roots_le (c : ComponentType) (hc : c.Admissible) (hr : c.rank ≤ 16) :
    c.roots ≤ 30 * c.rank := by
  cases c with
  | path n => simp only [rank, roots] at *; nlinarith
  | dee m =>
    simp only [rank, roots, Admissible] at *
    rcases m with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]; nlinarith
  | e6 => decide
  | e7 => decide
  | e8 => decide

theorem roots_eq (c : ComponentType) (hc : c.Admissible) (hr : c.rank ≤ 16)
    (h : c.roots = 30 * c.rank) : c = e8 ∨ c = dee 16 := by
  cases c with
  | path n => simp only [rank, roots] at *; nlinarith
  | dee m =>
    simp only [rank, roots, Admissible] at *
    rcases m with _ | m
    · omega
    · simp only [Nat.add_sub_cancel] at h; right; congr 1; nlinarith
  | e6 => simp [rank, roots] at h
  | e7 => simp [rank, roots] at h
  | e8 => exact Or.inl rfl

end ComponentType

open ComponentType

section Fintype

variable {ι : Type*} [Fintype ι] (t : ι → ComponentType)

theorem sum_roots_le_fintype (hadm : ∀ c, (t c).Admissible) (hr : ∑ c, (t c).rank ≤ 16) :
    ∑ c, (t c).roots ≤ 30 * ∑ c, (t c).rank := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  exact roots_le _ (hadm c)
    (le_trans (Finset.single_le_sum (f := fun d => (t d).rank) (fun d _ => Nat.zero_le _) (Finset.mem_univ c)) hr)

theorem rank_of_480_fintype (hadm : ∀ c, (t c).Admissible) (hr : ∑ c, (t c).rank ≤ 16)
    (h480 : ∑ c, (t c).roots = 480) : ∑ c, (t c).rank = 16 := by
  have := sum_roots_le_fintype t hadm hr
  omega

theorem components_of_480_fintype (hadm : ∀ c, (t c).Admissible) (hr : ∑ c, (t c).rank ≤ 16)
    (h480 : ∑ c, (t c).roots = 480) : ∀ c, t c = e8 ∨ t c = dee 16 := by
  intro c
  have hle : ∀ d ∈ Finset.univ, (t d).roots ≤ 30 * (t d).rank := fun d _ =>
    roots_le _ (hadm d)
      (le_trans (Finset.single_le_sum (f := fun d => (t d).rank) (fun d _ => Nat.zero_le _) (Finset.mem_univ d)) hr)
  have heq : ∑ d, (t d).roots = ∑ d, 30 * (t d).rank := by
    rw [← Finset.mul_sum, rank_of_480_fintype t hadm hr h480, h480]
    norm_num
  have hc := (Finset.sum_eq_sum_iff_of_le hle).mp heq c (Finset.mem_univ c)
  exact roots_eq _ (hadm c)
    (le_trans (Finset.single_le_sum (f := fun d => (t d).rank) (fun d _ => Nat.zero_le _) (Finset.mem_univ c)) hr) hc

/-- `480` roots in rank at most sixteen: two `E8` components or one `D16`. -/
theorem shapes_of_480_fintype (hadm : ∀ c, (t c).Admissible) (hr : ∑ c, (t c).rank ≤ 16)
    (h480 : ∑ c, (t c).roots = 480) :
    (Fintype.card ι = 2 ∧ ∀ c, t c = e8) ∨ (Fintype.card ι = 1 ∧ ∀ c, t c = dee 16) := by
  classical
  have hall := components_of_480_fintype t hadm hr h480
  have hsum := rank_of_480_fintype t hadm hr h480
  by_cases hd : ∃ c₀, t c₀ = dee 16
  · obtain ⟨c₀, hc₀⟩ := hd
    right
    have hsplit : (t c₀).rank + ∑ c ∈ Finset.univ.erase c₀, (t c).rank = ∑ c, (t c).rank :=
      Finset.add_sum_erase _ (fun c => (t c).rank) (Finset.mem_univ c₀)
    have h8 : ∀ c, 8 ≤ (t c).rank := fun c => by rcases hall c with h | h <;> simp [h, rank]
    have h16 : (t c₀).rank = 16 := by simp [hc₀, rank]
    have hzero : ∑ c ∈ Finset.univ.erase c₀, (t c).rank = 0 := by omega
    have hempty : Finset.univ.erase c₀ = ∅ := by
      by_contra hne
      obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 : (t c).rank ≤ ∑ d ∈ Finset.univ.erase c₀, (t d).rank :=
        Finset.single_le_sum (f := fun d => (t d).rank) (fun d _ => Nat.zero_le _) hc
      have h2 := h8 c
      omega
    have hcard : Fintype.card ι = 1 := by
      have h1 := Finset.card_erase_of_mem (Finset.mem_univ c₀)
      rw [hempty, Finset.card_empty, Finset.card_univ] at h1
      have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨c₀⟩
      omega
    refine ⟨hcard, fun c => ?_⟩
    by_cases hcc : c = c₀
    · rw [hcc, hc₀]
    · exfalso
      have hmem : c ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hcc, Finset.mem_univ c⟩
      rw [hempty] at hmem
      simp at hmem
  · left
    have he : ∀ c, t c = e8 := fun c => by
      rcases hall c with h | h
      · exact h
      · exact absurd ⟨c, h⟩ hd
    refine ⟨?_, he⟩
    have hconst : ∑ c, (t c).rank = ∑ _c : ι, 8 :=
      Finset.sum_congr rfl (fun c _ => by simp [he c, rank])
    rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    omega

end Fintype

end IntegralLattices.RootCountBound
