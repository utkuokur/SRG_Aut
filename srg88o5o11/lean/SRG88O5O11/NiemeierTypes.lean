import IntegralLattices.RootCountBound
import Mathlib.Tactic.IntervalCases

/-!
# The component types allowed by Venkov and an automorphism of order 5

`types_enum`: components with types `t c` (`ComponentType` of IntegralLattices), ranks adding up to 24, a common Coxeter
number (`24 · roots = H · rank` for one `H`) and root counts divisible by 5 are six `A₄`, three `E₈`, or one of
them has type `A₉`, `D₆`, `A₂₄` or `D₁₆` (excluded separately by the discriminant group).
-/

namespace SRG88O5O11.NiemeierTypes

open IntegralLattices.RootCountBound IntegralLattices.RootCountBound.ComponentType

/-- The admissible types of rank at most 24 with `5 ∣ roots`, and their `H = 24 h`. -/
theorem single_type (τ : ComponentType) (hadm : τ.Admissible) (hr : τ.rank ≤ 24) (H : ℕ)
    (hcox : 24 * τ.roots = H * τ.rank) (h5 : 5 ∣ τ.roots) :
    (τ = path 3 ∧ H = 120) ∨ (τ = path 4 ∧ H = 144) ∨ (τ = path 8 ∧ H = 240) ∨
    (τ = path 9 ∧ H = 264) ∨ (τ = path 13 ∧ H = 360) ∨ (τ = path 14 ∧ H = 384) ∨
    (τ = path 18 ∧ H = 480) ∨ (τ = path 19 ∧ H = 504) ∨ (τ = path 23 ∧ H = 600) ∨
    (τ = dee 5 ∧ H = 192) ∨ (τ = dee 6 ∧ H = 240) ∨ (τ = dee 10 ∧ H = 432) ∨
    (τ = dee 11 ∧ H = 480) ∨ (τ = dee 15 ∧ H = 672) ∨ (τ = dee 16 ∧ H = 720) ∨
    (τ = dee 20 ∧ H = 912) ∨ (τ = dee 21 ∧ H = 960) ∨ (τ = e8 ∧ H = 720) := by
  cases τ with
  | path n =>
    simp only [rank, roots] at hr hcox h5
    have hn : n ≤ 23 := by omega
    interval_cases n <;> simp_all <;> omega
  | dee m =>
    simp only [rank, roots, Admissible] at hr hcox h5 hadm
    interval_cases m <;> simp_all <;> omega
  | e6 => simp [roots] at h5
  | e7 => simp [roots] at h5
  | e8 =>
    simp only [rank, roots] at hcox
    simp only [reduceCtorEq, false_and, true_and, false_or]
    omega

section Enum

variable {C : Type*} [Fintype C]

theorem sum_two (f : C → ℕ) (r1 r2 : ℕ) (hf : ∀ c, f c = r1 ∨ f c = r2) :
    ∃ a d, ∑ c, f c = r1 * a + r2 * d := by
  classical
  refine ⟨(Finset.univ.filter (f · = r1)).card, (Finset.univ.filter (¬ f · = r1)).card, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (f · = r1)]
  congr 1
  · rw [Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.1 hc).2), Finset.sum_const,
      smul_eq_mul, mul_comm]
  · rw [Finset.sum_congr rfl (fun c hc => (hf c).resolve_left (Finset.mem_filter.1 hc).2),
      Finset.sum_const, smul_eq_mul, mul_comm]

theorem no_two (t : C → ComponentType) (hrank : ∑ c, (t c).rank = 24) (τ1 τ2 : ComponentType)
    (hc : ∀ c, t c = τ1 ∨ t c = τ2) (h : ∀ a d, τ1.rank * a + τ2.rank * d ≠ 24) : False := by
  obtain ⟨a, d, hs⟩ := sum_two (fun c => (t c).rank) τ1.rank τ2.rank
    (fun c => (hc c).imp (fun h => by simp only [h]) (fun h => by simp only [h]))
  exact h a d (hs ▸ hrank)

theorem no_one (t : C → ComponentType) (hrank : ∑ c, (t c).rank = 24) (τ : ComponentType)
    (hc : ∀ c, t c = τ) (h : ∀ a, τ.rank * a ≠ 24) : False :=
  no_two t hrank τ τ (fun c => Or.inl (hc c)) (fun a d => by rw [← mul_add]; exact h _)

/-- **The enumeration.** -/
theorem types_enum (t : C → ComponentType) (hadm : ∀ c, (t c).Admissible)
    (hrank : ∑ c, (t c).rank = 24) (H : ℕ) (hcox : ∀ c, 24 * (t c).roots = H * (t c).rank)
    (h5 : ∀ c, 5 ∣ (t c).roots) :
    (∀ c, t c = path 3) ∨ (∀ c, t c = e8) ∨
      ∃ c, t c = path 8 ∨ t c = dee 6 ∨ t c = path 23 ∨ t c = dee 16 := by
  have hle : ∀ c, (t c).rank ≤ 24 := fun c => by
    rw [← hrank]
    exact Finset.single_le_sum (f := fun c => (t c).rank) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
  have hs := fun c => single_type (t c) (hadm c) (hle c) H (hcox c) (h5 c)
  obtain ⟨c0⟩ : Nonempty C := by
    by_contra hC
    rw [not_nonempty_iff] at hC
    simp at hrank
  rcases hs c0 with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ |
    ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ |
    ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩
  all_goals have hc := hs
  all_goals simp only [and_true, and_false, false_or, or_false, Nat.reduceEqDiff] at hc
  -- A₄⁶
  · exact Or.inl hc
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · exact Or.inr (Or.inr ⟨c0, by simp [h0]⟩)
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · exact (no_two t hrank _ _ hc (fun a d => by simp [rank]; omega)).elim
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · exact Or.inr (Or.inr ⟨c0, by simp [h0]⟩)
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · exact Or.inr (Or.inr ⟨c0, by simp [h0]⟩)
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · exact (no_two t hrank _ _ hc (fun a d => by simp [rank]; omega)).elim
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · exact Or.inr (Or.inr ⟨c0, by simp [h0]⟩)
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · exact (no_one t hrank _ hc (fun a => by simp [rank]; omega)).elim
  · by_cases hD : ∃ c, t c = dee 16
    · exact Or.inr (Or.inr (hD.imp fun c h => by simp [h]))
    · push Not at hD
      exact Or.inr (Or.inl fun c => (hc c).resolve_left (hD c))

end Enum

end SRG88O5O11.NiemeierTypes
