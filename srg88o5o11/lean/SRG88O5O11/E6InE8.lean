import IntegralLattices.E8Subsystems

/-!
# The root subsystem `E₆` of `E₈`: normal form under the automorphisms

Six vectors of the `E₈` lattice with the Gram matrix of `E₆` (`IsChainE6`; chain `0 – 1 – 2 – 3 – 4`,
node `5` attached to `2`, as in `ComplementE6A1`) are moved by an automorphism of the lattice to

  `stdE6 = (z₀, e₃ − e₄, e₂ − e₃, e₁ − e₂, e₀ − e₁, e₃ + e₄)`,  `z₀ = (−½, −½, −½, −½, ½, ½, ½, ½)`

(`exists_aut_chainE6`).  The nodes `4, 3, 2, 1, 5` form a `D₅` chain, which is moved to its
standard form (`E8Subsystems.exists_aut_chainD5`); the sixth root then has the pairings of `z₀` with
that chain, which force its first five coordinates, and it has inner product 1 or 2 with `z₀`, so a
reflection fixing the chain moves it to `z₀`.

A root orthogonal to `stdE6` is moved to `e₅ − e₆` by an automorphism fixing `stdE6`
(`exists_aut_a1_in_orth_E6`): the roots orthogonal to `stdE6` are the six roots `±(eᵢ − eⱼ)`,
`i, j ∈ {5, 6, 7}`, of an `A₂`.
-/

namespace SRG88O5O11.E6InE8

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.E8Subsystems

/-- The Cartan matrix of `E₆`: chain `0 – 1 – 2 – 3 – 4`, node `5` attached to `2`. -/
def cartanE6 : Fin 6 → Fin 6 → ℚ :=
  ![![2, -1, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0], ![0, -1, 2, -1, 0, -1], ![0, 0, -1, 2, -1, 0],
    ![0, 0, 0, -1, 2, 0], ![0, 0, -1, 0, 0, 2]]

/-- The half root `(−½, −½, −½, −½, ½, ½, ½, ½)`. -/
def z0 : E 8 := ![-1 / 2, -1 / 2, -1 / 2, -1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2]

theorem z0_0 : z0 0 = -1 / 2 := rfl
theorem z0_1 : z0 1 = -1 / 2 := rfl
theorem z0_2 : z0 2 = -1 / 2 := rfl
theorem z0_3 : z0 3 = -1 / 2 := rfl
theorem z0_4 : z0 4 = 1 / 2 := rfl
theorem z0_5 : z0 5 = 1 / 2 := rfl
theorem z0_6 : z0 6 = 1 / 2 := rfl
theorem z0_7 : z0 7 = 1 / 2 := rfl

theorem z0_mem : z0 ∈ e8Lattice := by
  refine ⟨Or.inr fun i => ⟨![-1, -1, -1, -1, 0, 0, 0, 0] i, ?_⟩, 0, ?_⟩
  · fin_cases i <;> norm_num [z0]
  · rw [Fin.sum_univ_eight, z0_0, z0_1, z0_2, z0_3, z0_4, z0_5, z0_6, z0_7]
    norm_num

theorem dotForm_z0_right (x : E 8) : dotForm 8 x z0 =
    (-(x 0) - x 1 - x 2 - x 3 + x 4 + x 5 + x 6 + x 7) / 2 := by
  rw [dotForm_apply, Fin.sum_univ_eight, z0_0, z0_1, z0_2, z0_3, z0_4, z0_5, z0_6, z0_7]
  ring

theorem dotForm_z0_left (x : E 8) : dotForm 8 z0 x =
    (-(x 0) - x 1 - x 2 - x 3 + x 4 + x 5 + x 6 + x 7) / 2 := by
  rw [(dotForm_isSymm 8).eq, dotForm_z0_right]

theorem z0_norm : dotForm 8 z0 z0 = 2 := by
  rw [dotForm_z0_right, z0_0, z0_1, z0_2, z0_3, z0_4, z0_5, z0_6, z0_7]
  norm_num

/-- The standard `E₆` chain. -/
def stdE6 : Fin 6 → E 8 := ![z0, e 3 - e 4, e 2 - e 3, e 1 - e 2, e 0 - e 1, e 3 + e 4]

/-- An `E₆` chain: six lattice vectors with Gram matrix `cartanE6`. -/
structure IsChainE6 (r : Fin 6 → E 8) : Prop where
  mem : ∀ k, r k ∈ e8Lattice
  gram : ∀ k l, dotForm 8 (r k) (r l) = cartanE6 k l

/-- The pairings of `z₀` with the standard `D₅` chain. -/
theorem stdD5_z0 (k : Fin 5) : dotForm 8 (stdD5 k) z0 = ![0, 0, 0, -1, 0] k := by
  fin_cases k <;>
    simp [stdD5, dotForm_z0_right, e_apply] <;> norm_num

/-- A root with the pairings of `z₀` with the standard `D₅` chain is moved to `z₀` by an
automorphism fixing the chain. -/
theorem extend_E6 (z : E 8) (hz : z ∈ e8Lattice) (hz2 : dotForm 8 z z = 2)
    (h : ∀ k, dotForm 8 (stdD5 k) z = ![0, 0, 0, -1, 0] k) :
    ∃ φ : Aut8, (∀ k, φ.1 (stdD5 k) = stdD5 k) ∧ φ.1 z = z0 := by
  have h0 : z 0 - z 1 = 0 := by rw [← dotForm_e_sub_left]; exact h 0
  have h1 : z 1 - z 2 = 0 := by rw [← dotForm_e_sub_left]; exact h 1
  have h2 : z 2 - z 3 = 0 := by rw [← dotForm_e_sub_left]; exact h 2
  have h3 : z 3 - z 4 = -1 := by rw [← dotForm_e_sub_left]; exact h 3
  have h4 : z 3 + z 4 = 0 := by rw [← dotForm_e_add_left]; exact h 4
  have hz3 : z 3 = -1 / 2 := by linarith
  have hc : ∀ k, z k = -1 / 2 ∨ z k = 1 / 2 := by
    rcases root_coord_cases z hz hz2 with hc | hc
    · exfalso
      rcases hc 3 with h | h | h <;> rw [hz3] at h <;> norm_num at h
    · exact hc
  have hval : dotForm 8 z z0 = 5 / 4 + (z 5 + z 6 + z 7) / 2 := by
    rw [dotForm_z0_right]
    linarith
  have hpair : dotForm 8 z z0 = 1 ∨ dotForm 8 z z0 = 2 := by
    rcases pairing_cases z z0 hz hz2 z0_mem z0_norm with p | p | p | p | p
    · exfalso
      rw [p] at hval
      rcases hc 5 with h5 | h5 <;> rcases hc 6 with h6 | h6 <;> rcases hc 7 with h7 | h7 <;>
        rw [h5, h6, h7] at hval <;> norm_num at hval
    · exfalso
      rw [p] at hval
      rcases hc 5 with h5 | h5 <;> rcases hc 6 with h6 | h6 <;> rcases hc 7 with h7 | h7 <;>
        rw [h5, h6, h7] at hval <;> norm_num at hval
    · exfalso
      rw [p] at hval
      rcases hc 5 with h5 | h5 <;> rcases hc 6 with h6 | h6 <;> rcases hc 7 with h7 | h7 <;>
        rw [h5, h6, h7] at hval <;> norm_num at hval
    · exact Or.inl p
    · exact Or.inr p
  exact exists_fix_of_pairing_pos stdD5 z z0 hz hz2 z0_mem z0_norm
    (fun k => by rw [h k, stdD5_z0 k]) hpair

/-- **Normal form of an `E₆` chain in `E₈`.** -/
theorem exists_aut_chainE6 (r : Fin 6 → E 8) (hr : IsChainE6 r) :
    ∃ φ : Aut8, ∀ k, φ.1 (r k) = stdE6 k := by
  have hd : IsChainD5 ![r 4, r 3, r 2, r 1, r 5] := by
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k <;> exact hr.mem _
    · intro k l
      fin_cases k <;> fin_cases l <;> exact hr.gram _ _
  obtain ⟨φ, hφ⟩ := exists_aut_chainD5 _ hd
  have e0 : φ.1 (r 4) = e 0 - e 1 := hφ 0
  have e1 : φ.1 (r 3) = e 1 - e 2 := hφ 1
  have e2 : φ.1 (r 2) = e 2 - e 3 := hφ 2
  have e3 : φ.1 (r 1) = e 3 - e 4 := hφ 3
  have e4 : φ.1 (r 5) = e 3 + e 4 := hφ 4
  have hpair : ∀ k, dotForm 8 (stdD5 k) (φ.1 (r 0)) = ![0, 0, 0, -1, 0] k := by
    intro k
    rw [← hφ k, φ.isometry]
    fin_cases k <;> exact hr.gram _ _
  obtain ⟨ψ, hfix, hψ⟩ := extend_E6 (φ.1 (r 0)) ((φ.mem_iff _).mpr (hr.mem 0))
    (by rw [φ.isometry]; exact hr.gram 0 0) hpair
  have f0 : ψ.1 (e 0 - e 1) = e 0 - e 1 := hfix 0
  have f1 : ψ.1 (e 1 - e 2) = e 1 - e 2 := hfix 1
  have f2 : ψ.1 (e 2 - e 3) = e 2 - e 3 := hfix 2
  have f3 : ψ.1 (e 3 - e 4) = e 3 - e 4 := hfix 3
  have f4 : ψ.1 (e 3 + e 4) = e 3 + e 4 := hfix 4
  refine ⟨LatticeAut.comp ψ φ, ?_⟩
  intro k
  fin_cases k
  · change ψ.1 (φ.1 (r 0)) = z0
    exact hψ
  · change ψ.1 (φ.1 (r 1)) = e 3 - e 4
    rw [e3, f3]
  · change ψ.1 (φ.1 (r 2)) = e 2 - e 3
    rw [e2, f2]
  · change ψ.1 (φ.1 (r 3)) = e 1 - e 2
    rw [e1, f1]
  · change ψ.1 (φ.1 (r 4)) = e 0 - e 1
    rw [e0, f0]
  · change ψ.1 (φ.1 (r 5)) = e 3 + e 4
    rw [e4, f4]

/-- Vectors orthogonal to `stdE6`: the first five coordinates vanish and the last three sum to 0. -/
theorem orth_stdE6 (x : E 8) (h : ∀ k, dotForm 8 (stdE6 k) x = 0) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 + x 6 + x 7 = 0 := by
  have hD : ∀ k, dotForm 8 (stdD5 k) x = 0 := by
    intro k
    fin_cases k
    · exact h 4
    · exact h 3
    · exact h 2
    · exact h 1
    · exact h 5
  obtain ⟨h0, h1, h2, h3, h4⟩ := (orth_stdD5_iff x).mp hD
  have hz : dotForm 8 z0 x = 0 := h 0
  rw [dotForm_z0_left, h0, h1, h2, h3, h4] at hz
  exact ⟨h0, h1, h2, h3, h4, by linarith⟩

/-- `e₅ − e₆` is orthogonal to `stdE6`. -/
theorem stdE6_orth_e56 (k : Fin 6) : dotForm 8 (stdE6 k) (e 5 - e 6) = 0 := by
  fin_cases k <;>
    simp [stdE6, dotForm_e_sub_right, e_apply, z0_5, z0_6]

/-- **A root orthogonal to `stdE6` is moved to `e₅ − e₆` by an automorphism fixing `stdE6`.** -/
theorem exists_aut_a1_in_orth_E6 (s : E 8) (hs : s ∈ e8Lattice) (hs2 : dotForm 8 s s = 2)
    (h : ∀ k, dotForm 8 (stdE6 k) s = 0) :
    ∃ φ : Aut8, (∀ k, φ.1 (stdE6 k) = stdE6 k) ∧ φ.1 s = e 5 - e 6 := by
  obtain ⟨h0, h1, h2, h3, h4, hsum⟩ := orth_stdE6 s h
  have hne : dotForm 8 s (e 5 - e 6) ≠ 0 := by
    rw [dotForm_e_sub_right]
    intro h56
    have hn := dotForm_self_eight s
    rw [hs2, h0, h1, h2, h3, h4] at hn
    have h7 : s 7 = -2 * s 5 := by linarith
    have h6 : s 6 = s 5 := by linarith
    rw [h7, h6] at hn
    rcases root_coord_cases s hs hs2 with hc | hc
    · rcases hc 5 with h5 | h5 | h5 <;> rw [h5] at hn <;> norm_num at hn
    · rcases hc 5 with h5 | h5 <;> rw [h5] at hn <;> norm_num at hn
  exact exists_fix_of_pairing_ne stdE6 s (e 5 - e 6) hs hs2 (e_sub_mem 5 6)
    (e_sub_norm 5 6 (by decide)) h stdE6_orth_e56 hne

end SRG88O5O11.E6InE8
