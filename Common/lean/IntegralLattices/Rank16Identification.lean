import IntegralLattices.D16Overlattice
import IntegralLattices.EvenUnimodularRootShapes

/-! Identification of a positive even unimodular lattice of rank sixteen. Its
sixteen simple roots form two `E8` components or one `D16` component; the
component lattices are exact `E8` or `D_16` Gram models, and they span the
rational space. The lattice is therefore the orthogonal sum of two `E8` model
sublattices, or a rational isometry carries it onto `D16⁺` or its mirror
image. -/

namespace IntegralLattices.Rank16Identification

open LinearMap (BilinForm)
open scoped BigOperators
open IntegralGramCoordinates IntegralLatticeRoots ThreeArmCartan DThreeArm ThreeArmPerm DSimpleRoots
  EvenUnimodular RootOverlatticeTransport D16Overlattice

/-! ### Transport of Gram models along reindexings -/

section Reindex

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}

theorem pairing_submatrix {ι ι' : Type*} [Fintype ι] [Fintype ι'] (C : Matrix ι ι ℚ)
    (σ : ι' ≃ ι) (x y : ι' → ℤ) :
    pairing C (x ∘ σ.symm) (y ∘ σ.symm) = pairing (C.submatrix σ σ) x y := by
  unfold pairing
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Matrix.submatrix_apply]

/-- A Gram model transported along a reindexing of the coordinates. -/
theorem HasModel.reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] {C : Matrix ι ι ℚ}
    (h : HasModel B L C) (σ : ι' ≃ ι) : HasModel B L (C.submatrix σ σ) := by
  obtain ⟨e, he⟩ := h
  refine ⟨(LinearEquiv.funCongrLeft ℤ ℤ σ.symm).trans e, fun x y => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he]
  exact pairing_submatrix C σ x y

theorem HasModel.congr_matrix {ι : Type*} [Fintype ι] {C C' : Matrix ι ι ℚ}
    (h : HasModel B L C) (hC : C = C') : HasModel B L C' := hC ▸ h

theorem HasModel.congr_len {len₁ len₂ : Fin 3 → ℕ} (hl : len₁ = len₂)
    (h : HasModel B L (matrix len₁)) : HasModel B L (matrix len₂) := by
  subst hl
  exact h

theorem HasModel.congr_dCartan {m n : ℕ} (hmn : m = n)
    (h : HasModel B L (dCartan m)) : HasModel B L (dCartan n) := by
  subst hmn
  exact h

/-- A three-arm model relabelled by a permutation of the arms. -/
theorem HasModel.perm {len : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3))
    (h : HasModel B L (matrix len)) : HasModel B L (matrix (len ∘ σ)) := by
  refine HasModel.congr_matrix (HasModel.reindex h (permEquiv len σ)) ?_
  ext x y
  rw [Matrix.submatrix_apply, permEquiv_apply, permEquiv_apply, ← matrix_perm]

/-- A three-arm model with two arms of length one is a `D_{len r₀ + 3}` model. -/
theorem HasModel.dCartan_of_dShape {len : Fin 3 → ℕ} (r₀ : Fin 3)
    (hD : ∀ r, r ≠ r₀ → len r = 1) (hk : 0 < len r₀) (h : HasModel B L (matrix len)) :
    HasModel B L (dCartan (len r₀ + 3)) := by
  refine HasModel.congr_matrix (HasModel.reindex h (vertexEquiv len r₀ hD).symm) ?_
  ext i j
  rw [Matrix.submatrix_apply, matrix_eq_dCartan len r₀ hD hk]
  exact congrArg₂ _ ((vertexEquiv len r₀ hD).apply_symm_apply i)
    ((vertexEquiv len r₀ hD).apply_symm_apply j)

end Reindex

/-! ### Arm-length arithmetic -/

section Arms

theorem sum_of_dShape (len : Fin 3 → ℕ) (r₀ : Fin 3) (hD : ∀ r, r ≠ r₀ → len r = 1) :
    len 0 + len 1 + len 2 = len r₀ + 2 := by
  have h1 := Finset.sum_erase_add Finset.univ len (Finset.mem_univ r₀)
  rw [Finset.sum_eq_card_nsmul (fun r hr => hD r (Finset.ne_of_mem_erase hr)),
    Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_three, smul_eq_mul] at h1
  omega

theorem sum_of_distinct (len : Fin 3 → ℕ) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : len 0 + len 1 + len 2 = len i + len j + len k := by
  have huniv : ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk,
      Fintype.card_fin]
  have hsum : ∑ r, len r = len i + len j + len k := by
    rw [← huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
    ring
  rw [Fin.sum_univ_three] at hsum
  exact hsum

end Arms

/-! ### The component models forced by rank and root count -/

section Components

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) [Finite (Root B L)]
    (hsym : B.IsSymm) (hpos : B.toQuadraticMap.PosDef) (hint : L ≤ B.dualSubmodule L)
    (b : (rootPairing B L hsym hpos hint).Base)

/-- A component of rank eight with `240` roots is an exact `E8` model. -/
theorem e8_model_of_card (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent)
    (h8 : Nat.card c = 8)
    (h240 : Nat.card (Root B (componentLattice B L hsym hpos hint b c)) = 240) :
    HasModel B (componentLattice B L hsym hpos hint b c) (matrix ![1, 2, 4]) := by
  rcases component_rank_model B L hsym hpos hint b c with ⟨n, hr, hm⟩ | ⟨len, hlen, ha, hr, hm⟩
  · exfalso
    have hc := hm.path_root_count
    rw [h240] at hc
    obtain rfl : n = 7 := by omega
    norm_num at hc
  · rcases allowedUnordered_shape len ha with ⟨r₀, hD⟩ | hE
    · exfalso
      have hc := HasModel.dShape_root_count len r₀ hD (hlen r₀) hm
      have hs := sum_of_dShape len r₀ hD
      have h5 : len r₀ = 5 := by omega
      rw [h240, h5] at hc
      norm_num at hc
    · obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := hE
      have hs := sum_of_distinct len i j k hij hik hjk
      have hk4 : len k = 4 := by omega
      refine HasModel.congr_len ?_ (HasModel.perm (permOfDistinct i j k hij hik hjk) hm)
      funext r
      fin_cases r <;> simp [permOfDistinct_apply, hi, hj, hk4]

/-- A component of rank sixteen with `480` roots is an exact `D_16` model. -/
theorem d16_model_of_card (c : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent)
    (h16 : Nat.card c = 16)
    (h480 : Nat.card (Root B (componentLattice B L hsym hpos hint b c)) = 480) :
    HasModel B (componentLattice B L hsym hpos hint b c) (dCartan 16) := by
  rcases component_rank_model B L hsym hpos hint b c with ⟨n, hr, hm⟩ | ⟨len, hlen, ha, hr, hm⟩
  · exfalso
    have hc := hm.path_root_count
    rw [h480] at hc
    obtain rfl : n = 15 := by omega
    norm_num at hc
  · rcases allowedUnordered_shape len ha with ⟨r₀, hD⟩ | hE
    · have hs := sum_of_dShape len r₀ hD
      exact HasModel.congr_dCartan (by omega) (HasModel.dCartan_of_dShape r₀ hD (hlen r₀) hm)
    · exfalso
      obtain ⟨k, hk, hs, _⟩ := eShape_code_card_rank len hE
      omega

/-! ### The root lattice spans the rational space -/

/-- `n ≠ 0` simple roots in an `n`-dimensional space span it rationally. -/
theorem span_rootLattice_eq_top {n : ℕ} (hn : n ≠ 0) (hcardn : b.support.card = n)
    (hfin : Module.finrank ℚ E = n) :
    Submodule.span ℚ (rootLattice B L : Set E) = ⊤ := by
  have : Nonempty b.support := (Finset.card_pos.mp (by omega)).to_subtype
  have hcard : Fintype.card b.support = n := by rw [Fintype.card_coe]; exact hcardn
  rw [← span_simple_eq_rootLattice B L hsym hpos hint b, Submodule.span_span_of_tower ℤ ℚ]
  exact (simpleVector_independent B L hsym hpos hint b).span_eq_top_of_card_eq_finrank
    (hcard.trans hfin.symm)

theorem iSup_components_of_two (c₁ c₂ : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent)
    (hall : ∀ c, c = c₁ ∨ c = c₂) :
    (⨆ c, componentLattice B L hsym hpos hint b c) =
      componentLattice B L hsym hpos hint b c₁ ⊔ componentLattice B L hsym hpos hint b c₂ := by
  apply le_antisymm
  · refine iSup_le (fun c => ?_)
    rcases hall c with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (le_iSup _ c₁) (le_iSup _ c₂)

theorem iSup_components_of_one (c₀ : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent)
    (hall : ∀ c, c = c₀) :
    (⨆ c, componentLattice B L hsym hpos hint b c) = componentLattice B L hsym hpos hint b c₀ := by
  apply le_antisymm
  · exact iSup_le (fun c => by rw [hall c])
  · exact le_iSup _ c₀

/-- Two components carrying all `n ≠ 0` simple roots span the rational space of dimension `n`. -/
theorem span_two_components_eq_top {n : ℕ} (hn : n ≠ 0) (hcardn : b.support.card = n)
    (hfin : Module.finrank ℚ E = n)
    (c₁ c₂ : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent)
    (hall : ∀ c, c = c₁ ∨ c = c₂) :
    Submodule.span ℚ ((componentLattice B L hsym hpos hint b c₁ ⊔
      componentLattice B L hsym hpos hint b c₂ : Submodule ℤ E) : Set E) = ⊤ := by
  rw [← iSup_components_of_two B L hsym hpos hint b c₁ c₂ hall,
    ← rootLattice_eq_iSup_components B L hsym hpos hint b]
  exact span_rootLattice_eq_top B L hsym hpos hint b hn hcardn hfin

/-- A single component carrying all `n ≠ 0` simple roots spans the rational space of dimension `n`. -/
theorem span_one_component_eq_top {n : ℕ} (hn : n ≠ 0) (hcardn : b.support.card = n)
    (hfin : Module.finrank ℚ E = n)
    (c₀ : (dynkinDiagram B L hsym hpos hint b).ConnectedComponent) (hall : ∀ c, c = c₀) :
    Submodule.span ℚ (componentLattice B L hsym hpos hint b c₀ : Set E) = ⊤ := by
  rw [← iSup_components_of_one B L hsym hpos hint b c₀ hall,
    ← rootLattice_eq_iSup_components B L hsym hpos hint b]
  exact span_rootLattice_eq_top B L hsym hpos hint b hn hcardn hfin

end Components

/-! ### The identification -/

section Main

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E}

/-- A positive even unimodular lattice of rank sixteen whose root diagram has the
rank-sixteen shape is the orthogonal sum of two `E8` model sublattices, or it
contains a full-rank `D_16` model sublattice and a rational isometry carries it
onto `D16⁺` or its mirror image. -/
theorem identify {Λ : Submodule ℤ E} (hΛ : PositiveEvenUnimodular B Λ 16) [Finite (Root B Λ)]
    (b : (rootPairing B Λ hΛ.2.1 hΛ.2.2.1 hΛ.integral).Base)
    (hshape : HasRank16Shape B Λ hΛ.2.1 hΛ.2.2.1 hΛ.integral b) :
    (∃ R₁ R₂ : Submodule ℤ E, R₁ ≤ Λ ∧ R₂ ≤ Λ ∧ Λ = R₁ ⊔ R₂ ∧
      HasModel B Λ (Matrix.fromBlocks (matrix ![1, 2, 4]) 0 0 (matrix ![1, 2, 4]))) ∨
    (∃ R : Submodule ℤ E, R ≤ Λ ∧ HasModel B R (dCartan 16) ∧
      ∃ φ : E ≃ₗ[ℚ] RootLatticeD.E 16,
        (∀ x y, RootLatticeD.dotForm 16 (φ x) (φ y) = B x y) ∧
        (∀ x, x ∈ R ↔ φ x ∈ RootLatticeD.dLattice 16) ∧
        (Λ.map (zmap φ) = d16plus ∨ Λ.map (zmap φ) = d16minus)) := by
  obtain ⟨h16, t, hspec, hcase⟩ := hshape
  have hfin : Module.finrank ℚ E = 16 := (integer_finrank Λ hΛ.1).symm.trans hΛ.2.2.2.2.2
  have hle : ∀ c, componentLattice B Λ hΛ.2.1 hΛ.2.2.1 hΛ.integral b c ≤ Λ := fun c =>
    (componentLattice_le B Λ hΛ.2.1 hΛ.2.2.1 hΛ.integral b c).trans (rootLattice_le B Λ)
  rcases hcase with ⟨h2, he8⟩ | ⟨h1, hd⟩
  · obtain ⟨c₁, c₂, hne, huniv⟩ := Nat.card_eq_two_iff.mp h2
    have hall : ∀ c, c = c₁ ∨ c = c₂ := fun c => by
      simpa using Set.eq_univ_iff_forall.mp huniv c
    have m₁ := e8_model_of_card B Λ _ _ _ b c₁ (by rw [(hspec c₁).1, he8 c₁]; rfl)
      (by rw [(hspec c₁).2, he8 c₁]; rfl)
    have m₂ := e8_model_of_card B Λ _ _ _ b c₂ (by rw [(hspec c₂).1, he8 c₂]; rfl)
      (by rw [(hspec c₂).2, he8 c₂]; rfl)
    have horth : ∀ x ∈ componentLattice B Λ hΛ.2.1 hΛ.2.2.1 hΛ.integral b c₁,
        ∀ y ∈ componentLattice B Λ hΛ.2.1 hΛ.2.2.1 hΛ.integral b c₂, B x y = 0 :=
      fun x hx y hy => distinct_component_lattices_orthogonal B Λ _ _ _ b c₁ c₂ hne hx hy
    obtain ⟨heq, hmodel⟩ := eq_sup_of_two_e8 hΛ (hle c₁) (hle c₂) m₁ m₂ horth
      (span_two_components_eq_top B Λ _ _ _ b (by norm_num) h16 hfin c₁ c₂ hall)
    exact Or.inl ⟨_, _, hle c₁, hle c₂, heq, hmodel⟩
  · obtain ⟨c₀, hall⟩ := Nat.card_eq_one_iff_exists.mp h1
    have m := d16_model_of_card B Λ _ _ _ b c₀ (by rw [(hspec c₀).1, hd c₀]; rfl)
      (by rw [(hspec c₀).2, hd c₀]; rfl)
    obtain ⟨φ, hφ, hR, hmap, -⟩ := eq_d16plus hΛ (hle c₀) m
      (span_one_component_eq_top B Λ _ _ _ b (by norm_num) h16 hfin c₀ hall)
    exact Or.inr ⟨_, hle c₀, m, φ, hφ, hR, hmap⟩

end Main

end IntegralLattices.Rank16Identification

