import IntegralLattices.DThreeArmReindex

/-! Relabelling the three arms by a permutation preserves the three-arm
Cartan matrix entrywise, hence the norm-two code count. Every exceptional
arm list therefore has the code count of a canonical `![1, 2, k]` list. -/

namespace IntegralLattices.ThreeArmPerm

open ThreeArmCartan IntegralGramCoordinates DThreeArm

variable (len : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3))

/-- A vertex on arm `r` of the relabelled list sits on arm `σ r` of the original. -/
def permVertex : Vertex (len ∘ σ) → Vertex len
  | none => none
  | some ⟨r, i⟩ => some ⟨σ r, i⟩

theorem permVertex_some (r : Fin 3) (i : Fin ((len ∘ σ) r)) :
    permVertex len σ (some ⟨r, i⟩) = some ⟨σ r, i⟩ := rfl

theorem permVertex_injective : Function.Injective (permVertex len σ) := by
  intro x y hxy
  rcases x with _ | ⟨r, i⟩ <;> rcases y with _ | ⟨s, j⟩
  · rfl
  · exact absurd hxy (by simp [permVertex])
  · exact absurd hxy (by simp [permVertex])
  · simp only [permVertex_some, Option.some.injEq, Sigma.mk.injEq] at hxy
    obtain ⟨hrs, hij⟩ := hxy
    have hrs' : r = s := σ.injective hrs
    subst hrs'
    rw [eq_of_heq hij]

theorem permVertex_surjective : Function.Surjective (permVertex len σ) := by
  intro y
  rcases y with _ | ⟨r, i⟩
  · exact ⟨none, rfl⟩
  · obtain ⟨r', rfl⟩ := σ.surjective r
    exact ⟨some ⟨r', i⟩, rfl⟩

/-- The arm relabelling as an equivalence of vertex types. -/
noncomputable def permEquiv : Vertex (len ∘ σ) ≃ Vertex len :=
  Equiv.ofBijective (permVertex len σ) ⟨permVertex_injective len σ, permVertex_surjective len σ⟩

theorem permEquiv_apply (x : Vertex (len ∘ σ)) : permEquiv len σ x = permVertex len σ x := rfl

/-- The three-arm matrix only depends on arm equality and positions. -/
theorem matrix_perm (x y : Vertex (len ∘ σ)) :
    matrix (len ∘ σ) x y = matrix len (permVertex len σ x) (permVertex len σ y) := by
  rcases x with _ | ⟨r, i⟩ <;> rcases y with _ | ⟨s, j⟩
  · rfl
  · rfl
  · rfl
  · simp only [permVertex_some, matrix, Equiv.apply_eq_iff_eq]

theorem code_card_perm :
    Nat.card {x : Vertex (len ∘ σ) → ℤ // pairing (matrix (len ∘ σ)) x x = 2} =
      Nat.card {y : Vertex len → ℤ // pairing (matrix len) y y = 2} :=
  code_card_reindex _ _ (permEquiv len σ) (matrix_perm len σ)

theorem code_card_congr {len₁ len₂ : Fin 3 → ℕ} (h : len₁ = len₂) :
    Nat.card {x : Vertex len₁ → ℤ // pairing (matrix len₁) x x = 2} =
      Nat.card {x : Vertex len₂ → ℤ // pairing (matrix len₂) x x = 2} := by
  subst h
  rfl

/-- The permutation sending `0, 1, 2` to three distinct indices. -/
noncomputable def permOfDistinct (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![a, b, c] (Finite.injective_iff_bijective.mp (by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all))

theorem permOfDistinct_apply (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (r : Fin 3) : permOfDistinct a b c hab hac hbc r = ![a, b, c] r := rfl

/-- The exceptional relabelling also fixes the vertex count: `3 + k` arm vertices. -/
theorem eShape_code_card_rank (hE : EShape len) :
    ∃ k : ℕ, (k = 2 ∨ k = 3 ∨ k = 4) ∧ len 0 + len 1 + len 2 = 3 + k ∧
      Nat.card {x : Vertex len → ℤ // pairing (matrix len) x x = 2} =
        Nat.card {x : Vertex ![1, 2, k] → ℤ // pairing (matrix ![1, 2, k]) x x = 2} := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := hE
  refine ⟨len c, hc, ?_, ?_⟩
  · have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
        Fintype.card_fin]
    have hsum : ∑ r, len r = len a + len b + len c := by
      rw [← huniv, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
      ring
    rw [Fin.sum_univ_three] at hsum
    omega
  · have hcomp : len ∘ permOfDistinct a b c hab hac hbc = ![1, 2, len c] := by
      funext r
      fin_cases r <;> simp [permOfDistinct_apply, ha, hb]
    rw [← code_card_perm len (permOfDistinct a b c hab hac hbc), code_card_congr hcomp]

end IntegralLattices.ThreeArmPerm
