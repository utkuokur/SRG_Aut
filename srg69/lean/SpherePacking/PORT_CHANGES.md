# Changes made for the first port: Mathlib v4.28.0 to Lean 4.30.0-rc2 / Mathlib 1b045b9 (file: change)
- Basic/SpherePacking.lean, scale_finiteDensity: hball by rw [smul_ball, smul_zero, norm_of_nonneg]; the two Haar rewrites with explicit volume (the simpa failed and repeat rw timed out with Mathlib 1b045b9).
- Basic/SpherePacking.lean, PeriodicSpherePacking.scale: lattice_discrete via the norm of the coercion (`AddSubgroupClass.coe_norm` no longer fires); lattice_isZLattice: `refine ⟨?_⟩` instead of `use ?_`.
- ForMathlib/Encard.lean: `zero_le _` → `zero_le` (argument now implicit).
- Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/R2AdjointFixed.lean, inner_mulR2Pk_eq_zero_of_mem_Harm: final simp → `rw` and `exact inner_zero_right p` (simp no longer closes `⟪p, 0⟫ = 0` on `Pk k`).
- Dim24/Uniqueness/BS81/EqCase24Support.lean, inner_eq_one_or_…: final `grind` → `tauto`.
- Dim24/Uniqueness/BS81/Thm15/Dn/Basic.lean, hPairLt: `Sym2.mk` is curried now; rewritten with `s(a, b)`, `Sym2.mk_isDiag_iff`, `Sym2.mk_eq_mk_iff`.
- Dim24/Uniqueness/BS81/Thm15/Lemma20/StepMinVec.lean, hnorm_smul_sqrt2_add_sub: `grind only` → two rewrites with `norm_smul_sqrt2_sq`.
- NEW Dim24/Uniqueness/Rigidity/Classify/CE/LatticeIdentification.lean: upstream GlobalRigidity.lean lines 24–247 (lattice_isometric_leech_of_contactSet_is_leech, made public) without the LocalRigidity import.
- Basic/PeriodicPacking/BoundaryControl.lean: `dsimp [cubeLattice]` → `unfold cubeLattice` before `infer_instance` (dsimp's form of the basis coercion hides the Mathlib instance); import Mathlib.Algebra.Module.ZLattice.Basic.
- Dim24/Uniqueness/BS81/Thm15/Lemma16/HalfInteger.lean: final `<;> grind` → `<;> (rw [hm]; norm_num)`.
- ModularForms/QExpansionLemmas/LimitsAtInfinity.lean: `SlashInvariantFormClass.cuspFunction` → `UpperHalfPlane.cuspFunction`; `cuspFunction_apply_zero` now takes analyticity and periodicity (`ModularFormClass.analyticAt_cuspFunction_zero`, `SlashInvariantFormClass.periodic_comp_ofComplex`).
- ModularForms/SummableLemmas/QExpansion.lean (two places): the membership in the image of `inclusion` given explicitly (`⟨s, Set.mem_univ _, rfl⟩`) instead of `by aesop`.
- Tactic/NormNumI.lean: split_add, split_mul proved by `Complex.ext` (Mathlib's `Ring.add_congr`/`Ring.mul_congr` moved).
- ModularForms/DimGenCongLevels/Aux.lean: q-expansion API moved to `UpperHalfPlane.*` for functions (cuspFunction_apply_zero, hasFPowerSeries_cuspFunction, qExpansion_coeff_eq_circleIntegral take periodicity/holomorphy/boundedness); cuspFunction_add/_smul via `ModularFormClass.cuspFunction_add/_smul`.
- Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/Determine.lean, submodule_permuteCode_eq_map: `grind` → explicit rintro/ext proof.
- Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ClassicalWitt/DesignCodeCard.lean: `finrank_orthogonal` no longer takes the reflexivity hypothesis.
- Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/HarmonicProjection24Proj.lean, ZscaledPk_sub_harmApproxPk_eq_mulR2_succ_succ: negation through `mulR2Pk` made explicit (`LinearMap.map_neg` via `congrArg Subtype.val`; the two `Neg` instances differ syntactically).
- ModularForms/Cauchylems.lean: `dist_eq_norm` applied to `H2` (the hypothesis is stated with `dist`).
- ModularForms/QExpansionLemmas/QExpansionAlgebra.lean, ModularForms/DimGenCongLevels/FiniteDimensional.lean: `qExpansion_add/_sub/_smul/_eq_zero_iff` qualified as `ModularFormClass.…`/`ModularForm.…` (the unqualified names now resolve to the function versions in `UpperHalfPlane`).
- Dim24/Uniqueness/BS81/Thm15/Lemma17/InnerProducts.lean, inner_mem_set_of_shell4: `interval_cases … <;> grind` → rewrite with `hm` and `norm_num` per case.
- Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/SumEqualsCount.lean (two places): `grind` → case split over the support values with `norm_num`.
- Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/GegenbauerBridge24.lean: calc chain stated as `A - B0 + SA - SB` (the new `ring_nf` normal form) instead of `A - B0 + (SA - SB)`.
- ModularForms/Eta.lean, Delta/Basic.lean, Delta/ImagAxis.lean, Derivative.lean: the function `η` renamed `etaSP` (Mathlib now has `scoped[ModularForm] notation "η"` for its own eta, which turns `η` into a token under `open ModularForm`).
- ModularForms/DimGenCongLevels/NormTransfer.lean: `qExpansion_coeff_zero`, `cuspFunction_apply_zero` via the `UpperHalfPlane` versions (analyticity and periodicity passed explicitly).
- Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/Bridge/HarmonicMeanZero24Gauss.lean: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` now takes pointwise differentiability on `tsupport` (`fun x _ => …`); `CancelDenoms.derive_trans` step replaced by `rw [← hlin]; exact hmul`.
- Dim24/Uniqueness/BS81/Thm14/Slack.lean, hs_eq: `CancelDenoms.derive_trans` step replaced by a rewrite.
- Dim24/Uniqueness/BS81/Thm15/Lemma21/CodeBounds/Basic.lean, scaledCoord_zsmul: `AddMonoidHom.map_zsmul` arguments reordered (n, x).
- Dim24/Uniqueness/Rigidity/Classify/IsotropicBound.lean: private instance `FinitePairing.instNormal` (via the removed `AddSubgroup.normal_of_comm`) deleted; Mathlib provides normality of subgroups of commutative groups as an instance.
- Dim24/Uniqueness/Rigidity/Classify/DiscriminantPairing.lean: `map_zsmul` argument order; two `simp [discPair…]` steps replaced by `rfl` (definitional, `liftQ_apply` no longer fires by simp).
- ModularForms/CuspFormIsoModforms.lean: `ModularFormClass.qExpansion` → `qExpansion` (UpperHalfPlane); `cuspform_weight_lt_12_zero` reproved via `ModularFormClass.levelOne_neg_weight_eq_zero` with a local `ModularFormClass … 𝒮ℒ` instance (level-one lemmas are now stated for `𝒮ℒ`, not `Γ(1)`).
- ModularForms/Eisensteinqexpansions.lean, E_k_q_expansion: `rw [ModularForm.IsGLPos.smul_apply]` → `change` (definitional); `rw [← HE2']` → `erw` inside the existing `conv` (two `AddCommMonoid ℂ` instance paths).
- Dim24/Uniqueness/Rigidity/Classify/Overlattice/IndexCovolume.lean, relIndex_preimageOverlattice_eq_card: `simp [… map_mkQ_preimageSubmodule]` → the term `map_mkQ_preimageSubmodule L H`; `simp [mkQAdd, mkQ]` → `Submodule.Quotient.mk_eq_zero` composed with `mem_latticeInDual_iff`.
- ModularForms/{EisensteinBase,Eisenstein,Derivative,DimensionFormulas,Lv1Lv2Identities}.lean: `open ModularForm hiding E₄ E₆` (Mathlib now defines `ModularForm.E₄/E₆`, ambiguous with the library's root `E₄/E₆`).
- ModularForms/JacobiTheta.lean: `ModularFormClass.qExpansion_coeff` → `UpperHalfPlane.qExpansion_coeff` (2 places); in Delta_eq_H₂_H₃_H₄, `levelOne_weight_zero_rank_one` (now for `𝒮ℒ`) replaced by Mathlib's argument redone for `Γ(1)` with a local `ModularFormClass … 𝒮ℒ 0` instance via `Gamma_one_coe_eq_SL ▸ inferInstance`.
- ModularForms/EisensteinBase.lean: `eq_cuspFunction` → `SlashInvariantFormClass.eq_cuspFunction`; `hasSum_qExpansion_of_norm_lt`, `hasFPowerSeries_cuspFunction` via the `UpperHalfPlane` function versions; `pow_le_pow_of_le_one … |>.trans_eq (pow_one _)` instead of `simpa` (the `set` variable `r`).
- ModularForms/EisensteinBase.lean, E4E6_coeff_zero_eq_zero: product formulas `hX`, `hY` stated with the literal `1 : ℝ` (the old `rw [← Nat.cast_one]` produced a `NatCast` instance path that no longer matches the lemma's) and applied with `erw` (the term carries weight `12`, the lemma `4 + (4 + 4)`).
- ModularForms/Lv1Lv2Identities.lean: `qExpansion_coeff_zero`, `qExpansion_coeff` via the `UpperHalfPlane` versions (analyticity and periodicity passed explicitly).
- ModularForms/Derivative.lean, eq_zero_of_tendsto_zero_atImInfty: `qExpansion_coeff_zero` via the `UpperHalfPlane` version.
- ModularForms/Eisenstein.lean, E4qSeries_hasSum: `hasSum_qExpansion` via the `UpperHalfPlane` version; `ModularFormClass.qExpansion` → `qExpansion`.
- Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaExtremal.lean: `cuspFunction_apply_zero`, `qExpansion_coeff_zero` via the `UpperHalfPlane` versions.
- ModularForms/DimensionFormulas.lean: private helpers `levelOne_neg_weight_rank_zero_Gamma_one`, `levelOne_weight_zero_rank_one_Gamma_one` restate Mathlib's level-one results (now for `𝒮ℒ`) for `Γ(1)` via `Gamma_one_coe_eq_SL ▸ inferInstance`, used in delta_eq_E4E6_const, dimension_level_one, finiteDimensional_modularForm_level_one; in Delta_E4_E6_aux_q_one_term, Delta_q_exp_two and weight_two_zero the q-expansion identities are stated in the goal's form (hidden weights `12` vs `4 + (4 + 4)`, `4` vs `2 + 2`) and proved as terms; Delta_apply_eq_…: explicit `hds`/`hd6` (`of_mul_of`, `rfl`); `erw` where simp leaves `↑4 - 12` unreduced in instance arguments; dim_gen_cong_levels: `ModularFormClass.qExpansion_add/_smul` qualified.
- ModularForms/DimensionFormulas.lean: the two `Γ(1)` helpers made `public` (used in ThetaEquality).
- Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaEquality.lean: `ModularFormClass.qExpansion_smul` qualified; `levelOne_weight_zero_rank_one_Gamma_one` instead of Mathlib's `𝒮ℒ` version.
- Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ExtremalCoeffTwo.lean: `open UpperHalfPlane` (for `qExpansion`); in E4_cubed_q_exp_two the product formula is stated in the goal's form and the `E₄²` coefficients are applied with `erw` (the literal `1 : ℝ` carries different `One` instance paths).
- Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/Bridge.lean: `CancelDenoms.mul_subst` (not visible here) → `linear_combination`; Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaExtremal.lean, E4_cubed_q_exp_one: `E₄²` coefficients applied with `erw` (`One ℝ` instance paths).
- ModularForms/DimensionFormulas.lean: `ModularForm.dimension_level_one` renamed `ModularForm.dimension_level_one_SP` (Mathlib's DimensionFormulas/LevelOne.lean, imported by our other libraries, now has a declaration of that name).

# Changes made for the second port: to Lean 4.36.0 / Mathlib v4.36.0 (2026-11-27)

No `sorry`, no new axiom, no raised limit.  The statements are unchanged, with these exceptions, which follow
changes of Mathlib: `MvPolynomial.coeff d p` is written `p.coeff d`; the class `NoAtoms` in two instance hypotheses
is `NullSingletonClass` (Mathlib renamed it); `ModularForm.slash_neg_one` and `ModularForm.slash_neg` are now
`ModularForm.SP.slash_neg_one` and `ModularForm.SP.slash_neg` (Mathlib has other lemmas under the old names); two
instances with hypotheses which instance search cannot find are a definition and a theorem; two local lemmas are
deleted (one is in Mathlib now, one could no longer be stated and was unused).  One definition
(`biplaneIncidence`) is elaborated with `set_option backward.isDefEq.respectTransparency false`.  The five modules
named `Aux` are named `Auxiliary`, because Lean rejects the module name `Aux`.  The most frequent change, about 200
places: `simpa … using h` is `simpa … using! h`, because the closing step of `simpa … using` no longer unfolds
definitions.

## Everything except `Dim24/Uniqueness/BS81`
- ForMathlib/VolumeOfBalls.lean, EuclideanSpace.volume_ball_lt_top: instance hypothesis `NoAtoms` → `NullSingletonClass` (Mathlib renamed the class "singletons have measure zero"; `MeasureTheory.NoAtoms` is now a different, stronger notion in a file that is not imported).
- ForMathlib/Encard.lean, tsum_le_tsum_comp_of_surjective: last argument `_` → `(fun x => g (φ x))` (the placeholder is no longer found by unification now that `tsum` carries a summation filter).
- Basic/SpherePacking.lean, SpherePacking.centers_dist': `simpa using …` → `have h : S.separation ≤ dist (⟨x, hx⟩ : S.centers) ⟨y, hy⟩ := …; rwa [Subtype.dist_eq] at h` (simp no longer rewrites the subtype distance; plain `exact` times out in `isDefEq`).
- Basic/SpherePacking.lean, SpherePacking.balls: marked `noncomputable` (the compiler now refuses the definition because `PiLp.instPseudoMetricSpace` is noncomputable).
- Basic/PeriodicPacking/Auxiliary.lean, finite_of_bounded_iUnion_of_volume_lower_bound: instance hypothesis `NoAtoms` → `NullSingletonClass` (Mathlib rename, as in VolumeOfBalls).
- Basic/PeriodicPacking/Auxiliary.lean, addActionOrbitRelEquiv (right_inv), addActionOrbitRelEquiv'' (left_inv, right_inv): `simp_rw [Subtype.mk.injEq, …]` → `refine Subtype.ext ?_` (+ `change` to the explicit goal) (simp/rw refuse the goal: "not type-correct under the implicit transparency level", because `hx.left` uses `x ∈ S.centers ∩ D` as a conjunction).
- Basic/PeriodicPacking/Auxiliary.lean, card_centers_inter_isFundamentalDomain, card_centers_inter_vadd_fundamentalDomain: `simpa … using e.symm` → `simp only [Set.mem_toFinset]; exact e.symm` (simp now also rewrites `x ∈ s ∩ t` to a conjunction in the subtype, so the types no longer match syntactically).
- Basic/PeriodicPacking/Auxiliary.lean, PeriodicSpherePacking.instFintypeNumReps': `instance` → `@[expose, reducible] def` (Lean 4.36 rejects instances with explicit arguments `hd`, `hD_isBounded` that typeclass synthesis cannot infer; it was only ever used by name).
- Basic/PeriodicPacking/Auxiliary.lean, disjoint_vadd_fundamentalDomain: `simpa [Λ] using` → `exact` (simp no longer turns `⟨x, hx'⟩ +ᵥ D` into `x +ᵥ D`; they are definitionally equal).
- Basic/PeriodicPacking/Theorem22.lean, ball_subset_iUnion_lattice_inter_ball_vadd (two places): `simpa using hg` → `simpa [Submodule.vadd_def] using hg` (simp no longer turns the submodule action `g +ᵥ x` into `↑g + x` by itself).
- Basic/PeriodicPacking/Theorem22.lean, aux2_ge, aux2_le: `simpa using disjoint_vadd_of_unique_covers …` → `exact …` (same reason; the two forms are definitionally equal).
- Basic/PeriodicPacking/PeriodicConstant.lean, abs_coord_le_norm: `EuclideanSpace.norm_single` → `PiLp.norm_single` (the `EuclideanSpace` name is gone; `EuclideanSpace.single` is an abbreviation of `PiLp.single 2`).
- Basic/PeriodicPacking/PeriodicConstant.lean, coordCube_unique_covers: `simpa [cubeLattice, …] using` → `have h := …; rw [fundamentalDomain_cubeBasis_eq_coordCube] at h; exact h` (simp no longer unfolds `cubeLattice` inside the instance argument of `+ᵥ`).
- Basic/PeriodicPacking/PeriodicConstant.lean, ball_subset_vadd_coordCube_of_mem_vadd_inner: `Submodule.vadd_def` added to the simp set of `hx'` (simp no longer turns the submodule action into `+` by itself).
- Basic/PeriodicPacking/BoundaryControl.lean, volume bound lemma with `hsub` (hx0, hx0_notInner, final step): `Submodule.vadd_def` added to the simp sets (simp no longer turns the submodule action into `+` by itself).
- Basic/PeriodicPacking/BoundaryControl.lean, covolume_cubeLattice_eq_volume_coordCube_toReal: `simpa [cubeLattice] using` → `exact` (simp no longer unfolds `cubeLattice` inside instance arguments).
- Basic/PeriodicPacking/BoundaryControl.lean, periodize_cube_density_eq: `show P.lattice = cubeLattice L hL from rfl` added to the final simp set (the lattice of the `let`-bound packing is no longer reduced by simp).
- Basic/PeriodicPacking/BoundaryControl.lean, tendsto_volume_cubeShell_div_volume_coordCube_zero (hof): `Function.comp_def` added to the simp set (`ENNReal.ofReal ∘ f` vs `fun L ↦ ENNReal.ofReal (f L)`).
- Dim24/LeechLattice/Instances.lean, linearIndependent_leechMatrixReal_rows: `Matrix.linearIndependent_rows_of_invertible (K := ℝ)` → `Matrix.linearIndependent_row_of_invertible (R := ℝ)` (renamed, ring argument now called `R`).
- Dim24/LeechLattice/Instances.lean, linearIndependent_leechGeneratorRowsUnscaled: `simpa [...] using` → `exact` (after simp the two families no longer agree up to reducible unfolding; they are definitionally equal).
- Dim24/LeechLattice/Norm.lean, codewordMask_eq_codewordMaskFold: `rfl` added after the simp (simp now leaves the two sides with differently written `Fin 12` indices, `⟨k, _⟩` vs numerals).
- Dim24/LeechLattice/Norm.lean, boolToZMod2_decide_ne_zero: `fin_cases x <;> decide` → `fin_cases x <;> rfl` (after `fin_cases` the goals contain `(fun i ↦ i) ⟨k, _⟩` and no `Decidable` instance is found).
- Dim24/LeechLattice/Basis.lean, linearIndependent_leechZGenerators: `simpa [leechZGenerators, Function.comp] using hlinZ` → `exact hlinZ` (simp leaves `Subtype.val ∘ leechZGenerators`; definitionally equal).
- Dim24/LeechLattice/Basis.lean, leechGeneratorMatrixInt_aboveDiag: `decide` → `@of_decide_eq_true _ (@Fintype.decidableForallFintype _ _ (fun _ => inferInstance) _) rfl` (instance search no longer finds `Decidable (∀ i j, …)`: under two binders the entry `M i j` of a `Matrix` is not unified with a function application because `Matrix` is not unfolded; with the inner instance given per row it works).
- Dim24/LeechLattice/Basis.lean, leech_volume_pres: `simpa using` → `exact` (`⇑(MeasurableEquiv.toLp 2 _)` vs `WithLp.toLp 2` after simp).
- Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/Discrete.lean, instDiscreteTopology_of_even_rootless: `instance` → `theorem` (Lean 4.36 rejects instances with explicit hypotheses `hEven`, `hRootless` that typeclass synthesis cannot infer; it is only used by name).
- CohnElkies/PoissonSummationLattices/UnitAddTorus.lean, continuous_coeFun, measurePreserving_coeFun, volume_restrict_pi_eq_pi_restrict: `simpa [...] using` → `exact` (after simp the function `coeFun n` / the measure `volume` on a pi type no longer agree syntactically with the term; definitionally equal).
- CohnElkies/PoissonSummationLattices/UnitAddTorus.lean, finSuccPiHomeomorph: `continuous_invFun := by fun_prop` → `(continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)` (`fun_prop` no longer unfolds `(Fin.consEquiv _).invFun`).
- CohnElkies/PoissonSummationLattices/UnitAddTorus.lean, isOpenQuotientMap_coeFun: `hconj` cases by `rfl` (simp no longer evaluates the homeomorphism structure applied to a point); final `simpa [hconj] using` → `rw [hconj]; exact` (simp now splits the open-quotient-map statement of the composition into a conjunction).
- ForMathlib/RadialSchwartz/Cutoff.lean, cutoff_contDiff, cutoffC_contDiff: `simpa [cutoff] using …` → `change ContDiff ℝ ⊤ (g ∘ f); exact …` (simp does not unfold the unapplied `cutoff`/`cutoffC`, and the final check of `simpa` no longer unfolds them either).
- ForMathlib/RadialSchwartz/Multidimensional.lean: `import Mathlib.Analysis.InnerProductSpace.Calculus` added (`HasFDerivAt.norm_sq` is no longer imported through `SchwartzSpace.Deriv`).
- CohnElkies/PoissonSummationLattices/PoissonSummation.lean, standardLattice.instDiscreteTopology, continuous_coeFunE, isOpenQuotientMap_coeFunE: `simpa [...] using` → `exact` (same reason: unapplied definitions `standardLattice`, `coeFunE` are no longer unfolded by simp / the final check).
- CohnElkies/PoissonSummationSchwartz/Basic.lean, instMeasurableVAdd_standardLattice (both fields): `simpa [Submodule.vadd_def, vadd_eq_add] using …` → `have h : Measurable fun … => … + … := …; exact h` (simp now rewrites the term's type to the pointwise sum `(fun x ↦ ↑c) + id`, which no longer matches the goal).
- CohnElkies/PoissonSummationSchwartz/Basic.lean, finite_norm_le_lattice (hfin_pre): `simpa using` → `exact` (simp now distributes the preimage over the intersection in the goal only).
- CohnElkies/PoissonSummationSchwartz/Basic.lean, two bounds on `(translate f ℓ).restrict K`: `simpa [translate, ContinuousMap.restrict_apply, …] using` → `exact` (simp no longer evaluates the restricted map at the point; definitionally equal).
- Dim24/Uniqueness/Rigidity/Classify/DualCovolume.lean: `public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace` added (the `MeasureSpace ℝ²⁴` instance and `PiLp.volume_preserving_toLp` are no longer imported transitively).
- ForMathlib/SlashActions.lean, ModularForm.slash_neg_one, ModularForm.slash_neg (the `GL (Fin 2) ℝ` versions with hypothesis `Even k`): moved to the namespace `ModularForm.SP` (`ModularForm.SP.slash_neg_one`, `ModularForm.SP.slash_neg`), statements unchanged (Mathlib now has `ModularForm.slash_neg_one`/`slash_neg` with DIFFERENT statements, `f ∣[k] (-g) = (-1) ^ k * f ∣[k] g` without the evenness hypothesis; the two were used only inside this file).
- ForMathlib/SlashActions.lean, ModularForm.slash_neg': proof `simpa [SL_slash] using (slash_neg …)` → `rw [← neg_one_mul, SlashAction.slash_mul, ModularForm.slash_neg_one' f hk, SlashAction.slash_one]` (simp no longer moves the negation through the coercion `SL(2, ℤ) → GL (Fin 2) ℝ`).
- ModularForms/SlashActionAuxil.lean, negI, α, β: the `SL(2, ℤ)` element is written `.mk !![…] (by simp)` instead of the anonymous constructor `⟨!![…], by simp⟩` (DEFINITION BODY changed to a definitionally equal term, as Mathlib now does for `S`, `T`: the anonymous constructor gives a term of type `{A // A.det = 1}`, which simp no longer accepts as an element of `SL(2, ℤ)` — "not type-correct under the implicit transparency level" — so the membership proofs and all later `simp [α]`, `simp [negI]` failed; with `SpecialLinearGroup.mk` the simp lemma `coe_mk` applies and the old proofs work).
- ModularForms/SlashActionAuxil.lean, α_zpow_val: `pow_two` added to the simp set of `hα` (`T ^ (2 : ℤ)` is now normalised to `T ^ 2`); `zpow_mul` → `_root_.zpow_mul`; β_zpow_val: `zpow_add`, `zpow_sub` → `_root_.zpow_add`, `_root_.zpow_sub` (ambiguous with `Matrix.zpow_*` under `open Matrix`).
- ModularForms/SummableLemmas/G2.lean (G_2_alt_summable_δ), ModularForms/EisensteinBase.lean: `summable_of_finite_support` → `summable_of_hasFiniteSupport` (deprecated alias removed).
- ModularForms/ResToImagAxis.lean, ResToImagAxis.Differentiable (h_diff): `rfl` added after the `convert … using 1` (convert no longer closes the remaining function equality `(fun t => F (ofComplex (I * t))) = (F ∘ ofComplex) ∘ fun y => I * ofRealCLM y` by itself).
- ModularForms/SummableLemmas/QExpansion.lean, a33: `hs.subtype (s := {n | 0 < n})` → `hs.subtype (p := fun n : ℕ => 0 < n)` with `using!` (`Summable.subtype` now takes a predicate `p` instead of a set `s`).
- ModularForms/SummableLemmas/QExpansion.lean, a4: `dsimp only [uncurry, PNat.val]` added before the final `ring_nf` (`uncurry_apply_pair` and `PNat.mk_coe` no longer fire in `simp only` on the pair of `ℕ+` elements built by `divisorsAntidiagonalFactors` with anonymous constructors).
- ModularForms/MultipliableLemmas.lean, hasProd_le_nonneg: `Finset.prod_le_prod` → `Finset.prod_le_prod₀` (the unsubscripted name now is the ordered-monoid lemma, formerly `prod_le_prod'`).
- Tactic/NormNumI.lean, normalize: `, ..` added to the two `Simp.Result` structure patterns (Lean 4.36 demands all fields in a structure pattern; "Fields missing: `cache`").
- Tactic/NormNumI.lean, evalComplexEq: `match ba with` / `match bb with` → `match (dependent := true) … with` (the type `BoolResult p b` of the proof is no longer refined by a plain `match` on the Boolean).
- ModularForms/IsCuspForm.lean, CuspFormSubmodule.funLike: field `coe_injective'` → `coe_injective` (renamed in `DFunLike`).
- ModularForms/E2/Transform.lean, ModularGroup.coe_mul: DELETED (module-private `@[simp]` lemma `(ModularGroup.coe A) * B = ModularGroup.coe (A * B)` about the embedding `ModularGroup.coe : SL(2, ℤ) → GL(2, ℝ)⁺`, which Mathlib removed after deprecating it on 2026-04-29, so the statement can no longer be written; the lemma was not used).
- ModularForms/E2/Transform.lean, D2_mul: the last five lines (`rw [sub_div, …]` … `ring`) → `simp only [Fin.isValue, ModularGroup.sl_moeb, coe2_smul]; ring` (`field_simp` now leaves a division-free goal, so the `sub_div` rewrite no longer applies).
- ModularForms/E2/Transform.lean, G₂_transform: three `dsimp` lines removed ("made no progress": the goals are already beta-reduced) and a `norm_cast` after `simp [inv_pow, inv_inj]` removed (no goals left); E₂_S_transform: `simp only at h'` removed (no progress).
- ModularForms/Eta.lean, eta_logDeriv, eta_logDeriv_eql: `logDeriv_mul` → `logDeriv_fun_mul` (`logDeriv_mul` is now stated for the pointwise product `f * g`; the `fun z => f z * g z` form got the `_fun_` name).
- ModularForms/Eta.lean, eta_logderivs_const: `use ({z : ℂ | 0 < z.im})` → `exact ({z : ℂ | 0 < z.im})` (`Set` is now a structure, so `use` tries to fill its field `ℂ → Prop`).
- ModularForms/Delta/ImagAxis.lean (two places, `haa` and `HH`): `simp only [natPosSMul_apply, PNat.mk_coe, …, K]` split into `simp only [natPosSMul_apply]` followed by `simp only [PNat.mk_coe, …, K]` (once the `let`-variable `K := ⟨k+1, _⟩` is unfolded, the anonymous-constructor term is no longer accepted as an element of `ℕ+` by simp, so `natPosSMul_apply` must fire first).
- ModularForms/CuspFormIsoModforms.lean (cuspform_weight_lt_12_zero), ModularForms/DimensionFormulas.lean (levelOne_neg_weight_rank_zero_Gamma_one): `simpa [← ModularForm.coe_eq_zero_iff]` → `simpa [← FunLike.coe_zero_iff]` (the old name is a deprecated alias of the simp lemma `FunLike.coe_zero_iff`; through the alias the forward direction stays in the simp set and simp loops: "maximum recursion depth").
- ModularForms/Eisensteinqexpansions.lean: `import Mathlib.Analysis.PSeriesComplex` added (`Complex.summable_one_div_nat_cpow` is no longer imported transitively).
- ModularForms/JacobiTheta.lean: `public import Mathlib.Algebra.Field.Power` → `public import Mathlib.Algebra.Ring.Int.Parity` (the old module was a deprecated shim for it and is gone).
- ModularForms/JacobiTheta.lean, H₂_S_action, H₃_S_action: `zpow_neg` → `_root_.zpow_neg` (ambiguous with `Matrix.zpow_neg` under `open Matrix`).
- ModularForms/JacobiTheta.lean, H₃_S_action: the last five lines (`ring_nf!; rw [← mul_inv, cpow_ofNat, …]; ring_nf!; rw [inv_pow, inv_I, …]; exact …`) → explicit `h2 : 1 / 2 * ↑4 = ↑2`, `hI : (I * x⁻¹) ^ 2 = -(x ^ 2)⁻¹`, `rw [h2, cpow_natCast, hI, zpow_two]; field_simp` (the normal form of `ring_nf!` changed, so the following rewrites no longer matched).
- ModularForms/JacobiTheta.lean, Complex.norm_exp_mul_I: local copy DELETED (Mathlib now has `Complex.norm_exp_mul_I` with the same statement).
- ModularForms/JacobiTheta.lean (four places in the boundedness proof for `H₂, H₃, H₄`): `isBoundedAtImInfty_neg_iff` → `_root_.isBoundedAtImInfty_neg_iff` (ambiguous with the new `UpperHalfPlane.isBoundedAtImInfty_neg_iff`, which has `f` implicit).
- ModularForms/EisensteinBase.lean (hmem in the cusp-function limit lemma): the set `{y | y ≠ 0 ∧ ‖y‖ < 1}` first rewritten as `{0}ᶜ ∩ {y | ‖y‖ < 1}` (`hEq`, by `ext y; simp`) before `Filter.inter_mem` (`Set` is now a structure, so a set-builder with a conjunction no longer unifies with an intersection `?s ∩ ?t`).
- ModularForms/EisensteinBase.lean (three places), Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaExtremal.lean (two places): `Finset.antidiagonal_zero` → `Finset.Nat.antidiagonal_zero` (the general `HasAntidiagonal` lemma is gone).
- ModularForms/EisensteinBase.lean, diffwithinat_prod_1: `DifferentiableOn.finset_prod` → `DifferentiableOn.finsetProd` (deprecated alias removed).
- ModularForms/EisensteinBase.lean, E_even_imag_axis_real: `simp only at hq ⊢` removed (no progress).
- ModularForms/DimGenCongLevels/Auxiliary.lean (hKpos, h1): `Real.pi_pos` added to the simp set (simp now reduces the norm positivity to `0 < π`).
- ModularForms/Derivative.lean, E₂_holo' (hη): the set placeholder `_` written out as `{z | 0 < z.im}` (with `Set` a structure, `hz : z ∈ ?s` can no longer be used as `0 < z.im` before the set is known).
- ModularForms/Derivative.lean, D_slash: `deriv_denom_zpow` → `_root_.deriv_denom_zpow` (ambiguous with the new `UpperHalfPlane.deriv_denom_zpow`, which has a different statement).
- ModularForms/Derivative.lean, serre_D_isBoundedAtImInfty (hE₂f): `convert … using 1; ext z; …` → explicit function equality `hfun` (same `ext`/`ring` proof), `rw [hfun]; exact …` (`convert … using 1` now leaves an `↔` between the two boundedness statements instead of the function equality).
- ModularForms/DimGenCongLevels/NormTransfer.lean (two places), ModularForms/DimensionFormulas.lean (one place): `Subgroup.IsArithmetic.isFiniteRelIndexSL (𝒢 := G)` → `Subgroup.IsArithmetic.isFiniteRelIndex G 𝒮ℒ` (the instance was generalised to two arithmetic subgroups and renamed).
- ModularForms/DimensionFormulas.lean (HF12): `rfl` after `ring_nf` removed (no goals left); dim_gen_cong_levels: `(coe_eq_zero_iff (f - g)).mp hf0` → `FunLike.coe_zero_iff.mp hf0` (`ModularForm.coe_eq_zero_iff` is now a deprecated alias with the form implicit).

### `simpa … using e` → `simpa … using! e` (the places, by file)
In Lean 4.36 the closing check of `simpa … using e` is done at reducible transparency ("Type mismatch: After simplification, term … has type … but is expected to have type …" where the two types agree only after unfolding a definition or an instance); `using!` keeps the old default-transparency check. Nothing else was changed in these 134 places. File (number of places): declarations.
- CohnElkies/PoissonSummationSchwartz/PoissonSummation.lean (3): norm_mFourier_mul_translate_le, summable_mFourierCoeff_descended.
- CohnElkies/PoissonSummationGeneral.lean (4): volume_real_fundamentalDomain_stdBasis, covolume_eq_abs_det_A, equivStandardLattice, equivStandardLatticeToDual.
- ForMathlib/RadialSchwartz/OneSided.lean (5): cutoffC_mul_decay_of_nonneg_of_contDiff, fCut_contDiff, fCut_decay, schwartzMap_norm_sq_of_cutoffMul_contDiff_decay_nonneg.
- Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/ThetaTransform.lean (1): thetaProfile_contDiff.
- Dim24/Uniqueness/Rigidity/Classify/DualLatticeFinite.lean (1): finite_discriminantGroup_of_le_dual.
- Dim24/Uniqueness/Rigidity/Classify/DualCovolume.lean (1): covolume_dualLattice_eq_inv.
- ModularForms/SlashActionAuxil.lean (1): slashaction_generators_GL2R.
- ModularForms/IteratedDerivs.lean (1): aut_contDiffOn.
- ModularForms/SummableLemmas/Basic.lean (2): summable_neg, nat_pos_tsum2.
- ModularForms/SummableLemmas/Cotangent.lean (1): summable_pain.
- ModularForms/SummableLemmas/G2.lean (1): G2_alt_indexing2_δ.
- ModularForms/SummableLemmas/QExpansion.lean (4): summable_3, a33, diff_on_aux.
- ModularForms/Cauchylems.lean (8): CauchySeq_Icc_iff_CauchySeq_Ico, extracted_2, extracted_2_δ, extracted_4, extracted_5, cauchy_seq_mul_const, G2_c_tendsto.
- ModularForms/LimUnderLemmas.lean (4): limUnder_add, limUnder_mul_const, limUnder_sub, tsum_limUnder_atTop.
- ModularForms/E2/Basic.lean (1): G2_S_act.
- ModularForms/MultipliableLemmas.lean (3): Multipliable_pow, tprod_pow.
- ModularForms/Eta.lean (1): logDeriv_eta_factor.
- ModularForms/Delta/Basic.lean (1): Δ_periodic.
- ModularForms/CLogArgLemmas.lean (1): arg_pow_filter.
- ModularForms/Delta/ImagAxis.lean (1): re_ResToImagAxis_Delta_eq_real_prod.
- ModularForms/QExpansionLemmas/LimitsAtInfinity.lean (1): modularForm_tendsto_atImInfty.
- ModularForms/IsCuspForm.lean (3): CuspForm_iso_CuspFormSubmodule, instance, CuspForm_to_ModularForm_coe.
- ModularForms/CuspFormIsoModforms.lean (1): Modform_mul_Delta_apply.
- ModularForms/JacobiTheta.lean (13): jacobiTheta₂_half_apply_tendsto_atImInfty, H₂_tendsto_atImInfty, H₃_tendsto_atImInfty, H₄_tendsto_atImInfty, jacobi_g_tendsto_atImInfty, jacobi_f_tendsto_atImInfty, jacobi_f_slash_eq, jacobi_f_MF_IsCuspForm, Delta_eq_H₂_H₃_H₄.
- Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaMF.lean (2): thetaSeries_is_MDifferentiable, thetaSeries_is_modularForm_weight12.
- Dim24/Uniqueness/Rigidity/Classify/Niemeier/FullRank/InfiniteVolume.lean (1): isAddFundamentalDomain_F0.
- ModularForms/Eisensteinqexpansions.lean (2): gammaSetN_Equiv, EQ1.
- ModularForms/EisensteinBase.lean (2): modfom_q_exp_cuspfunc, norm_tsum_logDeriv_expo_le.
- ModularForms/DimGenCongLevels/Auxiliary.lean (2): valueAtInfty_add, valueAtInfty_smul.
- ModularForms/DimGenCongLevels/FiniteDimensional.lean (1): exists_qKerBelow_eq_bot.
- ModularForms/DimGenCongLevels/NormReduction.lean (2): quotientFunc_isBoundedAtImInfty, restProd_isBoundedAtImInfty.
- ModularForms/DimGenCongLevels/NormTransfer.lean (4): tendsto_τfun_atImInfty, valueAtInfty_norm_eq_zero_of_valueAtInfty_eq_zero, qExpansion_coeff_eq_zero_norm_of_qExpansion_coeff_eq_zero.
- Tactic/FunPropExt.lean (1): mdifferentiable_ofNat.
- ModularForms/Lv1Lv2Identities.lean (18): thetaE4_tendsto_atImInfty, thetaE4_slash_eq, E₄_eq_thetaE4, thetaE6_tendsto_atImInfty, thetaE6_slash_eq, E₆_eq_thetaE6.
- ModularForms/Derivative.lean (22): D_add, D_smul, D_mul, deriv_denom_zpow, D_slash, D_Delta_eq_E₂_mul_Delta, antiSerreDerPos, tendsto_serre_D_E₄_atImInfty, tendsto_serre_D_E₆_atImInfty, serreD_modularForm, ramanujan_E₂', ramanujan_E₄', ramanujan_E₆', ramanujan_E₂.
- ModularForms/Eisenstein.lean (1): E₂_mul_E₄_sub_E₆.
- ModularForms/DimensionFormulas.lean (3): Delta_E4_E6_eq, Delta_E4_eqn, dim_gen_cong_levels.
- Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaEquality.lean (1): qParamPowInvMulThetaTerm.
- Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaExtremal.lean (1): qExpansion_coeff_two_thetaSeries_of_even_unimodular_rootless.
- Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/QExpansionCoeffTwo.lean (1): qExpansion_coeff_two_thetaSeries_eq_thetaCoeff.
- Dim24/Uniqueness/Rigidity/Classify/DiscriminantNondegenerate.lean (1): discPair_eq_zero_forall_iff.
- Dim24/Uniqueness/Rigidity/Classify/Overlattice/IndexCovolume.lean (3): relIndex_preimageOverlattice_eq_card, covolume_eq_one_of_covolume_eq_numReps_and_subgroup_card.
- Dim24/Uniqueness/Rigidity/Classify/CE/LatticeIdentification.lean (3): lattice_isometric_leech_of_contactSet_is_leech.

## `Dim24/Uniqueness/BS81`
- Dim24/Uniqueness/BS81/CodingTheory/SteinerDerived.lean, emb22_ne_zero, emb22_ne_one, map_drop2_eq_erase01: `rw [Fin.addNatEmb_apply]` before the `simp` instead of `simp [Fin.addNatEmb, …]` (simp no longer reduces the application of the unfolded embedding with Mathlib v4.36.0).
- Dim24/Uniqueness/BS81/CodingTheory/WittParams.lean (4 places), CodingTheory/Design23632Forced.lean (9 places), CodingTheory/GolayDefs.lean (3 places): `simpa … using h` → `simpa … using! h` (in Lean 4.36 `simpa … using` closes the goal only up to reducible unfolding; `using!` is the old behaviour, needed here for `Nat.choose 5 2 = 10`, the unfolding of `pairCount`, pointwise `x + y`).
- Dim24/Uniqueness/BS81/CodingTheory/GolayDefs.lean, blockFromWord_eq_drop2_support: `simp [blockFromWord, puncture22, drop2, support, Fin.addNatEmb]` → `rw [mem_drop2, Fin.addNatEmb_apply]; simp only […, Finset.mem_filter, …]; rfl` (simp unfolded `puncture22` in the filter predicate but not in its `Decidable` instance, after which `Finset.mem_filter` no longer applies).
- Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneIso.lean, mem_mapBlocks, mapBlocks_trans: `simp [mapBlocks, …]` → `unfold`/`rw [Finset.mem_map]`/`exists_congr` and an explicit two-direction proof (simp refuses the unfolded embedding: its `inj'` proof is not type-correct at the `implicit` transparency level).
- Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/PunctureEven.lean (6 places): `simpa … using` → `simpa … using!`; pinnedHyperplane_eraseCoords_isEquiv_of_sharp, hd0: `simpa [g, f] using this` → `exact this` (simp now turns `↑(g d) = ↑0` into `g d = 0` before it unfolds the `codRestrict`).
- Dim24/Uniqueness/BS81/CodingTheory/GolayConcrete.lean, biplaneIncidence (definition, text unchanged): `set_option backward.isDefEq.respectTransparency false in` added (the membership `(j : ZMod 11) - (i : ZMod 11) ∈ squareSet` is elaborated with a subtraction in `Fin 11`; the instance `Finset.decidableMem` is no longer found without unfolding `ZMod 11` to `Fin 11`); one `simpa … using!`.
- Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ClassicalWitt/DesignCodeCard.lean: `LinearMap.BilinForm.IsOrtho` removed from two simp sets and from one `have` (now stated as `Bdot _ w = 0`; Mathlib dropped `BilinForm.IsOrtho`, `mem_orthogonal_iff` is stated with `B n m = 0`); `Nat.strong_induction_on (p := p)` → `(motive := p)` (argument renamed); 6 × `simpa … using` → `using!`.
- Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/Weight8CountAux.lean (4 places), GolayUniqueness/Weight8Count.lean (1), WittDesignUniqueTheory/Step4/Step4Iso.lean (1): `simpa … using` → `simpa … using!`.
- Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/Fischer.lean (statements of Pk.coeff_eq_zero_of_degree_ne and the definition `inner` included): `MvPolynomial.coeff d p` → `p.coeff d` (Mathlib v4.36.0 has no `MvPolynomial.coeff`; the coefficient function is `AddMonoidAlgebra.coeff p d`, polynomial first; same meaning, only the spelling of the statement changes).
- Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/FiniteDimensional.lean, finiteDimensional_Pk: `Finsupp.supported`/`Finsupp.supportedEquivFinsupp` → `AddMonoidAlgebra.supported`/`AddMonoidAlgebra.supportedEquivFinsupp` (`MvPolynomial` is no longer a `Finsupp` by unfolding; `homogeneousSubmodule_eq_finsupp_supported` is stated with `AddMonoidAlgebra.supported`); `simpa … using!`.
- Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/Adjoint.lean, PSD/AdjointOpsFixed.lean, LP/Gegenbauer24/ZonalKernelPSD.lean, Thm14/AdditionTheorem/MeanZeroHarmonics24/AtZero.lean, Thm14/AdditionTheorem/Bridge/HarmonicMeanZero24Gauss.lean: `MvPolynomial.coeff d p` (or `coeff d p`) → `p.coeff d` throughout, statements included (as in Fischer.lean); in ZonalKernelPSD `congrArg (MvPolynomial.coeff d) hZ` → `congrArg (fun q : Poly => q.coeff d) hZ`.
- Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/HarmonicProjection24Proj.lean, ZscaledPk_sub_harmApproxPk_eq_mulR2_succ_succ: `hmul_pos` added to the final simp set (simp now moves the negation out of `mulR2Pk` before `hneg` applies); mulR2Pk_val: `simpa … using!`.
- Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/LinOps.lean (3 places): `simpa … using` → `simpa … using!`.
- Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/GegenbauerBridge24.lean, gPoly_eq_gegenbauer: `Nat.twoStepInduction (P := …)` → `(motive := …)` (argument renamed).
- Dim24/Uniqueness/BS81/Thm15/Dn/Basic.lean, Thm15/Dn/Lemma18Count.lean, Thm14/AdditionTheorem/Bridge/HarmonicMeanZero24Gauss.lean: `EuclideanSpace.single_apply` → `PiLp.single_apply`, `EuclideanSpace.norm_single` → `PiLp.norm_single` (`EuclideanSpace.single` is now an abbreviation of `PiLp.single 2`; the `EuclideanSpace.*` lemmas are gone).
- Dim24/Uniqueness/BS81/Thm14/Design/SphereAvgMoments.lean, Thm14/Design/SphereAvg24Lemmas.lean, Thm14/AdditionTheorem/Bridge/HarmonicMeanZero24Gauss.lean: `integral_finset_sum` → `integral_finsetSum` (Mathlib rename).
- Dim24/Uniqueness/BS81/Thm15/Lemma21/CodeCardBound.lean, card_ball3_zero (hdescr): `simp only [ball3, Finset.mem_filter, …]` before `simp [hammingDist, CodingTheory.weight]` (simp unfolded `weight` in the filter predicate but not in its `Decidable` instance, after which `Finset.mem_filter` no longer applies); 2 × `simpa … using!`.
- Dim24/Uniqueness/BS81/Thm14/Design/SphereAvg24Lemmas.lean, Thm14/CommonNeighbors44/Moments/Core.lean, Thm14/Design/SphereAvgFourthMoment24Final.lean: `integrable_finset_sum` → `integrable_finsetSum` (Mathlib rename).
- Dim24/Uniqueness/BS81/Thm15/Lemma21/CodeBounds/Basic.lean, scaledCoord_zsmul (h'), hadd in the proof below: `simpa [scaledCoordAddHom] using X` → `exact X` (simp now rewrites the `map_zsmul`/`map_add` instance to `True` instead of unfolding `scaledCoordAddHom`).
- Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/Bridge/HarmonicMeanZero24Gauss.lean: integrable_norm_pow_mul_gaussWeight: `beta_reduce` before `rw [hp]` (the goal of `congr_fun` is no longer beta-reduced); `Finset.prod_le_prod` → `Finset.prod_le_prod₀` (Mathlib rename: the old `prod_le_prod'` took the name `prod_le_prod`); 5 × `simpa … using!`.
- `simpa … using h` → `simpa … using! h` (nothing else changed; the closing check of `simpa … using` is reducible-only in Lean 4.36, `using!` is the old default-transparency check) in: CodingTheory/WittDesignUniqueTheory/BiplaneFromSharp/Blocks.lean (2), BiplaneFromSharp/Lifts.lean (1), ClassicalWitt/SharpInput.lean (1), SharpGolayAux/Span.lean (1), SharpGolayUniqueFromBiplane.lean (2), EqCase24Support.lean (1), LP/Gegenbauer24/AdditionTheorem/ZonalPolynomial24.lean (2), Thm14/AdditionTheorem/DesignEquivBridge24.lean (1), Thm14/AdditionTheorem/DoubleSumsToHarmonics24.lean (1), Thm14/AdditionTheorem/IntegrableEvalPk24.lean (1), Thm14/CommonNeighbors44/Auxiliary.lean (2), Thm14/CommonNeighbors44/Moments/Core.lean (2), Thm14/Design/MvPolyEval24Deriv.lean (2), Thm14/Design/SphereAvgMoments.lean (1), Thm15/Lemma21/Shell4/DnFrameGauge.lean (1), Shell4/LeechConstructionALiftParity.lean (1), Shell4/LeechMembershipTypeIII.lean (1), Shell4/LeechParityCode.lean (2).
- Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/Bridge.lean (2 places, lines 130 and 217): `simpa … using` → `simpa … using!` (`halfWord`/`permuteWord` and the pointwise subtraction are only equal after unfolding).

# Compiler warnings removed (2026-11-28; no statement changed)
After the port the build printed 330 warnings in these files.  All are removed; only proofs and imports changed:
- renamed constants replaced by their new names, at the positions the warnings gave (130 places, among them
  `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`, `Set.restrict` → `Set.domRestrict`, `dif_pos`/`dif_neg` →
  `dite_eq_left`/`dite_eq_right`, `if_neg` → `ite_eq_right`, `FiniteDimensional.complete` →
  `FiniteDimensional.completeSpace`, the `qExpansion_*` and `coe_*` lemmas of modular forms under their new
  namespaces); `ENat.one_le_iff_ne_zero` → `Order.one_le_iff_ne_zero`, `PNat.one_le` → `one_le`; the deprecated
  `mul_le_one₀` (no replacement) in SphereAvg24Lemmas.lean by `mul_le_mul … |>.trans_eq (one_mul 1)`;
- `haveI`/`letI` → `have`/`let` where the goal is a proposition (112 places);
- simp arguments that simp does not use, removed (about 35 places, among them the syntactic equalities
  `Finset.sup_eq_union`, `Set.inf_eq_inter`); `simpa … using e` → `simp …` where simp alone closes the goal (5);
- tactic steps that do nothing: `change` that does not change the goal (BiplaneParams.lean, 3), a `simp` (QExpansion.lean),
  a `try` (Lemma20/Step.lean), a `done` (Lemma17/InnerProducts.lean);
- `@[expose]` on declarations that are exposed anyway (OrthogonalDecomp.lean 2, IsZLatticeOfUnimodular.lean 1);
- `open UnitAddTorus` inside `namespace SchwartzMap…` written `open _root_.SchwartzMap.UnitAddTorus`, the namespace
  Lean chose (PoissonSummationSchwartz/Basic.lean, PoissonSummation.lean; PoissonSummationLattices/PoissonSummation.lean 2);
- the imports which Mathlib split or moved (`Mathlib.Data.Real.Basic`, `Mathlib.Data.Complex.Basic`, `Mathlib.Data.ENNReal.*`,
  `Mathlib.Data.Real.StarOrdered`, `Mathlib.Data.Int.Star`, `Mathlib.Data.Rat.Star`, `Mathlib.Data.Finite.Prod`,
  `Mathlib.NumberTheory.ModularForms.LevelOne`) replaced by the files the warnings name (21 imports in 17 files).
