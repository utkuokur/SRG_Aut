import KovalSRG69.Rank
import KovalSRG69.SignatureZero
import IntegralLattices.MaximalEvenEnlargement
import IntegralLattices.Milgram

/-!
# Maximal even overlattices of the vertex lattice

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 4: Lemma 4.1, Computation
4.2 and Proposition 4.3.

We place the vertex lattice `L_X` (`latticeIn`) in the space of the vertex vectors (`space Γ`, of dimension 24 by
`finrank_space`) with the form `spaceForm`.  This is the setting of the library `IntegralLattices`: a lattice is a
`ℤ`-submodule of a `ℚ`-vector space with a symmetric bilinear form.  `L_X` is finitely generated, spans the space,
is integral and even, and `8 L_X^# ⊆ L_X` (Lemma 3.4).  The library gives a maximal even overlattice `N` of `L_X`;
its discriminant form is anisotropic (maximality), killed by 4 (Lemma 4.1), with nondegenerate pairing, so it has
one of the models of the classification (Computation 4.2 (i)).  Milgram's formula for rank 24 makes its Gauss sum
positive, and the only models with a positive Gauss sum (`zero_direction_model`) give **Proposition 4.3**
(`exists_maximal_host`): `N` is unimodular, or its discriminant form is `⟨7/4⟩ ⊕ ⟨1/2⟩`.
-/

namespace KovalSRG69

open LinearMap (BilinForm)
open IntegralLattices EvenExtension DiscriminantGroup DiscriminantNorm DiscriminantQuadratic MaximalEvenEnlargement
  GaussCharacter EvenLatticeGaussTransfer QuadraticGaussReduction ElementaryModels CyclicModels

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-! ### The vertex lattice in the space -/

variable (Γ) in
/-- The form on the space of the vertex vectors. -/
def spaceForm : BilinForm ℚ (space Γ) := form.compl₁₂ (space Γ).subtype (space Γ).subtype

omit [DecidableEq V] in
theorem spaceForm_apply (x y : space Γ) : spaceForm Γ x y = form (x : V → ℚ) y := rfl

omit [DecidableEq V] in
theorem spaceForm_symm : (spaceForm Γ).IsSymm := ⟨fun _ _ => form_comm _ _⟩

omit [DecidableEq V] in
theorem spaceForm_pos (h : Γ.IsSRGWith 69 20 7 5) (x : space Γ) (hx : x ≠ 0) : 0 < spaceForm Γ x x :=
  form_self_pos h fun e => hx (Submodule.coe_eq_zero.mp e)

omit [DecidableEq V] in
theorem spaceForm_nondegenerate (h : Γ.IsSRGWith 69 20 7 5) : (spaceForm Γ).Nondegenerate := by
  constructor
  · intro x hx
    by_contra hne
    exact (ne_of_gt (spaceForm_pos h x hne)) (hx x)
  · intro x hx
    by_contra hne
    exact (ne_of_gt (spaceForm_pos h x hne)) (hx x)

/-- The vertex vectors as vectors of the space. -/
def vertexIn (h : Γ.IsSRGWith 69 20 7 5) (k : V) : space Γ := ⟨vertex Γ k, vertex_mem_space h k⟩

/-- The vertex lattice `L_X` as a lattice in the space. -/
def latticeIn (h : Γ.IsSRGWith 69 20 7 5) : Submodule ℤ (space Γ) := Submodule.span ℤ (Set.range (vertexIn h))

theorem mem_latticeIn (h : Γ.IsSRGWith 69 20 7 5) {x : space Γ} : x ∈ latticeIn h ↔ (x : V → ℚ) ∈ lattice Γ := by
  rw [latticeIn, lattice, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by simp [vertexIn]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext (by simpa [vertexIn] using hc)⟩

theorem vertexIn_mem (h : Γ.IsSRGWith 69 20 7 5) (k : V) : vertexIn h k ∈ latticeIn h :=
  Submodule.subset_span ⟨k, rfl⟩

theorem latticeIn_fg (h : Γ.IsSRGWith 69 20 7 5) : (latticeIn h).FG :=
  Submodule.fg_span (Set.finite_range _)

/-- The vertex vectors span the space over `ℚ` (`eq_sum_vertex`). -/
theorem latticeIn_span (h : Γ.IsSRGWith 69 20 7 5) :
    Submodule.span ℚ (latticeIn h : Set (space Γ)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  let uIn : space Γ := ⟨u, u_mem_space h⟩
  have huL : uIn ∈ latticeIn h := (mem_latticeIn h).2 (u_mem_lattice h)
  have e : y = (1 / 8 : ℚ) • ∑ k, (y : V → ℚ) k • vertexIn h k - (7 / 184 * tot (y : V → ℚ)) • uIn := by
    apply Subtype.ext
    simpa [vertexIn, uIn] using eq_sum_vertex y.2
  rw [e]
  exact sub_mem (Submodule.smul_mem _ _ (sum_mem fun k _ => Submodule.smul_mem _ _
    (Submodule.subset_span (vertexIn_mem h k)))) (Submodule.smul_mem _ _ (Submodule.subset_span huL))

/-- `L_X` is integral: the vertex vectors pair `4`, `2` or `1`. -/
theorem latticeIn_integral (h : Γ.IsSRGWith 69 20 7 5) :
    latticeIn h ≤ (spaceForm Γ).dualSubmodule (latticeIn h) :=
  span_integral (spaceForm Γ) _ (by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    refine ⟨(if k = l then 3 else 0) + (if Γ.Adj k l then 1 else 0) + 1, ?_⟩
    rw [spaceForm_apply]
    simp only [vertexIn, form_vertex_vertex h, SimpleGraph.adjMatrix_apply]
    push_cast
    split_ifs <;> norm_num)

/-- `L_X` is even: the vertex vectors have norm 4. -/
theorem latticeIn_even (h : Γ.IsSRGWith 69 20 7 5) : EvenOn (spaceForm Γ) (latticeIn h) :=
  span_even (spaceForm Γ) spaceForm_symm _ (latticeIn_integral h) (by
    rintro _ ⟨k, rfl⟩
    exact ⟨2, by rw [spaceForm_apply]; simp only [vertexIn, form_vertex_self h]; norm_num⟩)

/-- The dual of `L_X` in the space is the dual lattice `dual` (the vectors with integer coordinates). -/
theorem mem_dualIn (h : Γ.IsSRGWith 69 20 7 5) {x : space Γ} :
    x ∈ (spaceForm Γ).dualSubmodule (latticeIn h) ↔ (x : V → ℚ) ∈ dual Γ := by
  constructor
  · intro hx
    refine ⟨x.2, fun i => ?_⟩
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp (hx (vertexIn h i) (vertexIn_mem h i))
    refine ⟨z, ?_⟩
    rw [spaceForm_apply, form_comm] at hz
    simpa [vertexIn, form_vertex h i x.2] using hz
  · intro hx y hy
    obtain ⟨z, hz⟩ := form_lattice_dual h ((mem_latticeIn h).1 hy) hx
    exact Submodule.mem_one.mpr ⟨z, by rw [spaceForm_apply, form_comm]; simpa using hz⟩

/-- **Lemma 3.4** in the space: `8 L_X^# ⊆ L_X`. -/
theorem eight_mem_latticeIn (h : Γ.IsSRGWith 69 20 7 5) :
    ∀ x ∈ (spaceForm Γ).dualSubmodule (latticeIn h), (8 : ℤ) • x ∈ latticeIn h := by
  intro x hx
  apply (mem_latticeIn h).2
  simpa using eight_smul_mem_lattice h ((mem_dualIn h).1 hx)

/-! ### Proposition 4.3 -/

theorem zeta_pow_24 : zeta ^ 24 = 1 := by
  rw [show (24 : ℕ) = 8 * 3 from rfl, pow_mul, zeta_eight, one_pow]

/-- **Kovaľ, Proposition 4.3.**  The vertex lattice has a maximal even overlattice `N` (a *host*), and every
maximal even overlattice is unimodular (its discriminant group is trivial) or has the discriminant form
`⟨7/4⟩ ⊕ ⟨1/2⟩` on `ℤ/4 × ℤ/2` (`pairNorm 3 0`: half-norms `7/8` and `1/4`). -/
theorem exists_maximal_host (h : Γ.IsSRGWith 69 20 7 5) :
    ∃ (N : Submodule ℤ (space Γ)) (hN : Admissible (spaceForm Γ) (latticeIn h) N),
      (∀ M, Admissible (spaceForm Γ) (latticeIn h) M → N ≤ M → M ≤ N) ∧
      N.FG ∧ Submodule.span ℚ (N : Set (space Γ)) = ⊤ ∧ Finite (Disc (spaceForm Γ) N) ∧
      ((∀ q : Disc (spaceForm Γ) N, q = 0) ∨
        Realizes (quadratic (spaceForm Γ) spaceForm_symm N hN.2.2) (pairNorm 3 0)) := by
  obtain ⟨N, hN, hfg, hspan, hmax, hfin, -, -, -, hmodels⟩ :=
    exists_maximal_model (spaceForm Γ) (latticeIn h) spaceForm_symm (spaceForm_nondegenerate h)
      (latticeIn_fg h) (latticeIn_span h) (latticeIn_integral h) (latticeIn_even h) (eight_mem_latticeIn h)
  refine ⟨N, hN, hmax, hfg, hspan, hfin, ?_⟩
  have hmil := milgram (spaceForm Γ) spaceForm_symm (spaceForm_pos h) N hfg hspan hN.2.1 hN.2.2
  rw [finrank_space h, zeta_pow_24] at hmil
  let := Fintype.ofFinite (Disc (spaceForm Γ) N)
  set Q := quadratic (spaceForm Γ) spaceForm_symm N hN.2.2
  have hcard : (0 : ℝ) < Fintype.card (Disc (spaceForm Γ) N) := by exact_mod_cast Fintype.card_pos
  have hsq : (Real.sqrt (Fintype.card (Disc (spaceForm Γ) N)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hcard).ne'
  have hg : gauss Q = Real.sqrt (Fintype.card (Disc (spaceForm Γ) N)) := by
    have hn : normalizedGauss Q = 1 := hmil
    rw [normalizedGauss, div_eq_one_iff_eq hsq] at hn
    exact hn
  have hd : ZeroDirection (gauss Q) := by
    rw [hg]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr hcard⟩
  exact zero_direction_model Q hmodels hd

end KovalSRG69
