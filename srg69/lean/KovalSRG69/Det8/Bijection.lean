import KovalSRG69.Reduction

/-!
# Kovaľ, Lemma 7.1 (`lem:bij`), the construction `N ↦ (U, t)`

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 7.1:

> Let `t` be a vector of norm 2 and `N ⊕ ℤt` the orthogonal sum.  This lattice has a unique odd unimodular
> overlattice `U`. [...] Moreover `U ∩ t^⊥ = N + ℤ\widetilde{2a}`, whose even part is `N`.

Here `N` is a lattice of `G8` in the abstract setting of `NoG8Configuration` (`EvenLattice24 B N` with discriminant
form `pairNorm 3 0`), `N ⊕ ℤt` lives in `E × ℚ` with the form `sumForm B` (`B ⊕ ⟨2⟩`), and `t = (0, 1)`.

* `OddUnimodular B U n`: a positive definite odd unimodular lattice of rank `n` (the analogue of `EvenLattice24`).
* `GlueData B N a b`: `a, b ∈ N^#` are lifts of generators of `D(N) = ⟨a⟩ ⊕ ⟨b⟩` with `q(a) = 7/4`, `q(b) = 1/2`
  (`B a a ≡ 7/4`, `B b b ≡ 1/2 mod 2`, `B a b ∈ ℤ`, `4a, 2b ∈ N`, and `a, b` generate `N^#` modulo `N`);
  `exists_glueData` gets them from `Realizes (quadratic …) (pairNorm 3 0)`.
* `glue N a b`: the lattice `N ⊕ ℤt + ℤ(2a, 0) + ℤ(b, 1/2)`, Kovaľ's `U` for `H = {0, 2a, b + c, 2a + b + c}`,
  `c = t/2`.  It is integral (`glue_integral`), unimodular (`glue_unimodular`), odd (`glue_odd`), its vectors
  orthogonal to `t` with even norm are exactly `N` (`glue_even_perp`), and every integral overlattice of
  `N ⊕ ℤt` lies in it (`le_glue`), so it is the unique unimodular one (`eq_glue`).
* **`exists_glue`**: Lemma 7.1, the direction `N ↦ (U, t)`.
-/

namespace KovalSRG69.Det8

open LinearMap (BilinForm)
open IntegralLattices EvenExtension DiscriminantGroup DiscriminantNorm DiscriminantQuadratic
  ElementaryModels CyclicModels

/-! ### Odd unimodular lattices -/

/-- A positive definite **odd unimodular** lattice of rank `n`: `U` is finitely generated, spans the rational space
`E'` of dimension `n`, is integral and equal to its dual, and has a vector of odd norm. -/
structure OddUnimodular {E' : Type*} [AddCommGroup E'] [Module ℚ E'] (B' : BilinForm ℚ E') (U : Submodule ℤ E')
    (n : ℕ) : Prop where
  symm : B'.IsSymm
  pos : ∀ x, x ≠ 0 → 0 < B' x x
  rank : Module.finrank ℚ E' = n
  fg : U.FG
  span : Submodule.span ℚ (U : Set E') = ⊤
  integral : U ≤ B'.dualSubmodule U
  unimodular : B'.dualSubmodule U ≤ U
  odd : ∃ x ∈ U, ∃ k : ℤ, B' x x = 2 * k + 1

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-! ### The form `B ⊕ ⟨2⟩` on `E × ℚ` -/

/-- The form `B ⊕ ⟨2⟩` on `E × ℚ`: `⟨(x, a), (y, b)⟩ = B x y + 2ab`; the vector `t = (0, 1)` has norm 2. -/
def sumForm (B : BilinForm ℚ E) : BilinForm ℚ (E × ℚ) :=
  LinearMap.mk₂ ℚ (fun p q => B p.1 q.1 + 2 * (p.2 * q.2))
    (fun p p' q => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun p q q' => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c p q => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

theorem sumForm_apply (B : BilinForm ℚ E) (p q : E × ℚ) :
    sumForm B p q = B p.1 q.1 + 2 * (p.2 * q.2) := rfl

variable {B : BilinForm ℚ E}

theorem sumForm_symm (hsym : B.IsSymm) : (sumForm B).IsSymm :=
  ⟨fun p q => by rw [sumForm_apply, sumForm_apply, hsym.eq p.1 q.1]; ring⟩

theorem sumForm_pos (hpos : ∀ x, x ≠ 0 → 0 < B x x) (p : E × ℚ) (hp : p ≠ 0) : 0 < sumForm B p p := by
  rw [sumForm_apply]
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    simp only [h1, map_zero]
    have := mul_self_pos.mpr h2
    linarith
  · have := hpos p.1 h1
    nlinarith [mul_self_nonneg p.2]

theorem sumForm_root (p : E × ℚ) : sumForm B p ((0 : E), (1 : ℚ)) = 2 * p.2 := by
  rw [sumForm_apply, map_zero]
  ring

theorem sumForm_root_root : sumForm B ((0 : E), (1 : ℚ)) ((0 : E), (1 : ℚ)) = 2 := by
  rw [sumForm_root]
  ring

theorem sumForm_inl (x y : E) : sumForm B (x, 0) (y, 0) = B x y := by
  rw [sumForm_apply]
  ring

theorem finrank_prod_rat [FiniteDimensional ℚ E] : Module.finrank ℚ (E × ℚ) = Module.finrank ℚ E + 1 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-! ### Lifts of the generators of `⟨7/4⟩ ⊕ ⟨1/2⟩` -/

/-- `a, b ∈ N^#` are lifts of generators of `D(N) ≅ ⟨7/4⟩ ⊕ ⟨1/2⟩`. -/
structure GlueData (B : BilinForm ℚ E) (N : Submodule ℤ E) (a b : E) : Prop where
  a_dual : a ∈ B.dualSubmodule N
  b_dual : b ∈ B.dualSubmodule N
  aa : ∃ k : ℤ, B a a = 7 / 4 + 2 * k
  bb : ∃ k : ℤ, B b b = 1 / 2 + 2 * k
  ab : ∃ k : ℤ, B a b = k
  four_a : (4 : ℚ) • a ∈ N
  two_b : (2 : ℚ) • b ∈ N
  gen : ∀ x ∈ B.dualSubmodule N, ∃ i j : ℤ, x - ((i : ℚ) • a + (j : ℚ) • b) ∈ N

theorem pairNorm_one_zero : pairNorm 3 0 (1, 0) = integerClass (7 / 8) := by
  have h : pairNorm 3 0 (1, 0) = integerClass (((7 * 1 ^ 2 + 2 * 0 ^ 2 : ℕ) : ℚ) / 8) :=
    KovalSRG69.pairNorm_eq 3 0 (1, 0)
  rw [h]
  norm_num

theorem pairNorm_zero_one : pairNorm 3 0 (0, 1) = integerClass (1 / 4) := by
  have h : pairNorm 3 0 (0, 1) = integerClass (((7 * 0 ^ 2 + 2 * 1 ^ 2 : ℕ) : ℚ) / 8) :=
    KovalSRG69.pairNorm_eq 3 0 (0, 1)
  rw [h]
  norm_num

theorem pairNorm_one_one : pairNorm 3 0 (1, 1) = integerClass (9 / 8) := by
  have h : pairNorm 3 0 (1, 1) = integerClass (((7 * 1 ^ 2 + 2 * 1 ^ 2 : ℕ) : ℚ) / 8) :=
    KovalSRG69.pairNorm_eq 3 0 (1, 1)
  rw [h]
  norm_num

/-- Two rationals with the same class modulo 1 differ by an integer. -/
theorem exists_int_of_integerClass_eq {r s : ℚ} (h : integerClass r = integerClass s) : ∃ k : ℤ, r = s + k := by
  rw [← sub_eq_zero, ← map_sub, integerClass_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by linarith⟩

theorem halfNorm_lift (hsym : B.IsSymm) {N : Submodule ℤ E} (heven : EvenOn B N) (x : B.dualSubmodule N) :
    quadratic B hsym N heven (classOf B N x) = integerClass (B x.val x.val / 2) := rfl

/-- The lifts exist for a lattice with discriminant form `pairNorm 3 0`. -/
theorem exists_glueData (hsym : B.IsSymm) {N : Submodule ℤ E} (heven : EvenOn B N)
    (hq : Realizes (quadratic B hsym N heven) (pairNorm 3 0)) : ∃ a b : E, GlueData B N a b := by
  obtain ⟨e, he⟩ := hq
  obtain ⟨a, ha⟩ := (latticeInDual B N).mkQ_surjective (e (1, 0))
  obtain ⟨b, hb⟩ := (latticeInDual B N).mkQ_surjective (e (0, 1))
  have ha' : classOf B N a = e (1, 0) := ha
  have hb' : classOf B N b = e (0, 1) := hb
  have haa := he (1, 0)
  rw [← ha', halfNorm_lift, pairNorm_one_zero] at haa
  obtain ⟨k₁, hk₁⟩ := exists_int_of_integerClass_eq haa
  have hbb := he (0, 1)
  rw [← hb', halfNorm_lift, pairNorm_zero_one] at hbb
  obtain ⟨k₂, hk₂⟩ := exists_int_of_integerClass_eq hbb
  have hsum : e (1, 1) = classOf B N (a + b) := by
    rw [map_add, ha', hb', ← map_add]
    exact congrArg e (by decide)
  have hab := he (1, 1)
  rw [hsum, halfNorm_lift, pairNorm_one_one] at hab
  obtain ⟨k₃, hk₃⟩ := exists_int_of_integerClass_eq hab
  have hsplit : B (a + b).val (a + b).val = B a.val a.val + 2 * B a.val b.val + B b.val b.val := by
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
    rw [hsym.eq b.val a.val]
    ring
  rw [hsplit] at hk₃
  refine ⟨a.val, b.val, a.property, b.property, ⟨k₁, by linarith⟩, ⟨k₂, by linarith⟩,
    ⟨k₃ - k₁ - k₂, by push_cast; linarith⟩, ?_, ?_, ?_⟩
  · have h4 : classOf B N ((4 : ℤ) • a) = 0 := by
      rw [map_zsmul, ha', ← map_zsmul]
      rw [show (4 : ℤ) • ((1, 0) : ZMod 4 × ZMod 2) = 0 by decide, map_zero]
    have := (classOf_zero_iff B N _).mp h4
    rwa [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat] at this
  · have h2 : classOf B N ((2 : ℤ) • b) = 0 := by
      rw [map_zsmul, hb', ← map_zsmul]
      rw [show (2 : ℤ) • ((0, 1) : ZMod 4 × ZMod 2) = 0 by decide, map_zero]
    have := (classOf_zero_iff B N _).mp h2
    rwa [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_ofNat] at this
  · intro x hx
    set z := e.symm (classOf B N ⟨x, hx⟩)
    refine ⟨z.1.val, z.2.val, ?_⟩
    have hz : z = ((z.1.val : ℕ) : ℤ) • ((1, 0) : ZMod 4 × ZMod 2) + ((z.2.val : ℕ) : ℤ) • (0, 1) := by
      ext <;> simp
    have hcl : classOf B N ⟨x, hx⟩ = classOf B N (((z.1.val : ℕ) : ℤ) • a + ((z.2.val : ℕ) : ℤ) • b) := by
      rw [map_add, map_zsmul, map_zsmul, ha', hb', ← map_zsmul, ← map_zsmul, ← map_add, ← hz,
        LinearEquiv.apply_symm_apply]
    have := (classOf_eq_iff B N _ _).mp hcl
    simp only [Submodule.coe_add, Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℚ] at this
    exact_mod_cast this

/-! ### The overlattice -/

section Glue

variable (N : Submodule ℤ E) (a b : E)

/-- The lattice `N ⊕ ℤt + ℤ(2a, 0) + ℤ(b, 1/2)` in `E × ℚ` (`t = (0, 1)`): the vectors
`(n + 2i a + j b, j/2 + m)` with `n ∈ N` and integers `i, j, m`. -/
def glue : Submodule ℤ (E × ℚ) where
  carrier := {p | ∃ n ∈ N, ∃ i j m : ℤ, p.1 = n + ((2 * i : ℤ) : ℚ) • a + (j : ℚ) • b ∧ p.2 = (j : ℚ) / 2 + m}
  add_mem' := by
    rintro p q ⟨n, hn, i, j, m, h1, h2⟩ ⟨n', hn', i', j', m', h1', h2'⟩
    refine ⟨n + n', N.add_mem hn hn', i + i', j + j', m + m', ?_, ?_⟩
    · rw [Prod.fst_add, h1, h1']
      push_cast
      module
    · rw [Prod.snd_add, h2, h2']
      push_cast
      ring
  zero_mem' := ⟨0, N.zero_mem, 0, 0, 0, by simp, by simp⟩
  smul_mem' := by
    rintro c p ⟨n, hn, i, j, m, h1, h2⟩
    refine ⟨c • n, N.smul_mem c hn, c * i, c * j, c * m, ?_, ?_⟩
    · rw [Prod.smul_fst, h1]
      push_cast
      module
    · rw [Prod.smul_snd, h2, zsmul_eq_mul]
      push_cast
      ring

variable {N} in
theorem inl_mem_glue {n : E} (hn : n ∈ N) : ((n, 0) : E × ℚ) ∈ glue N a b :=
  ⟨n, hn, 0, 0, 0, by simp, by simp⟩

theorem root_mem_glue : ((0 : E), (1 : ℚ)) ∈ glue N a b :=
  ⟨0, N.zero_mem, 0, 0, 1, by simp, by simp⟩

theorem twoA_mem_glue : (((2 : ℚ) • a, 0) : E × ℚ) ∈ glue N a b :=
  ⟨0, N.zero_mem, 1, 0, 0, by simp, by simp⟩

theorem bHalf_mem_glue : ((b, 1 / 2) : E × ℚ) ∈ glue N a b :=
  ⟨0, N.zero_mem, 0, 1, 0, by simp, by norm_num⟩

end Glue

section GlueProps

variable {N : Submodule ℤ E} {a b : E} (hsym : B.IsSymm) (hint : N ≤ B.dualSubmodule N)
  (heven : EvenOn B N) (hd : GlueData B N a b)
include hsym hint hd

omit hsym hd in
/-- Integer values of the form on `N` and on `N × {a, b}`. -/
theorem int_NN {n n' : E} (hn : n ∈ N) (hn' : n' ∈ N) : ∃ z : ℤ, B n n' = z :=
  int_of_mem_one (hint hn n' hn')

omit hint in
theorem int_aN {n : E} (hn : n ∈ N) : ∃ z : ℤ, B a n = z ∧ B n a = z := by
  obtain ⟨z, hz⟩ := int_of_mem_one (hd.a_dual n hn)
  exact ⟨z, hz, by rw [hsym.eq n a, hz]⟩

omit hint in
theorem int_bN {n : E} (hn : n ∈ N) : ∃ z : ℤ, B b n = z ∧ B n b = z := by
  obtain ⟨z, hz⟩ := int_of_mem_one (hd.b_dual n hn)
  exact ⟨z, hz, by rw [hsym.eq n b, hz]⟩

/-- **`U` is integral.** -/
theorem glue_integral : glue N a b ≤ (sumForm B).dualSubmodule (glue N a b) := by
  rintro p ⟨n, hn, i, j, m, h1, h2⟩ q ⟨n', hn', i', j', m', h1', h2'⟩
  obtain ⟨z₁, hz₁⟩ := int_NN hint hn hn'
  obtain ⟨z₂, -, hz₂⟩ := int_aN hsym hd hn
  obtain ⟨z₃, -, hz₃⟩ := int_bN hsym hd hn
  obtain ⟨z₄, hz₄, -⟩ := int_aN hsym hd hn'
  obtain ⟨z₅, hz₅, -⟩ := int_bN hsym hd hn'
  obtain ⟨k₁, hk₁⟩ := hd.aa
  obtain ⟨k₂, hk₂⟩ := hd.bb
  obtain ⟨k₃, hk₃⟩ := hd.ab
  have hba : B b a = k₃ := by rw [hsym.eq b a, hk₃]
  refine mem_one_of_int (z₁ + 2 * i' * z₂ + j' * z₃ + 2 * i * z₄ + 7 * i * i' + 8 * i * i' * k₁ +
    2 * i * j' * k₃ + j * z₅ + 2 * i' * j * k₃ + 2 * j * j' * k₂ + j * j' + j * m' + m * j' + 2 * m * m') ?_
  rw [sumForm_apply, h1, h1', h2, h2']
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  push_cast
  linear_combination hz₁ + 2 * (i' : ℚ) * hz₂ + (j' : ℚ) * hz₃ + 2 * (i : ℚ) * hz₄ +
    4 * (i : ℚ) * (i' : ℚ) * hk₁ + 2 * (i : ℚ) * (j' : ℚ) * hk₃ + (j : ℚ) * hz₅ +
    2 * (i' : ℚ) * (j : ℚ) * hba + (j : ℚ) * (j' : ℚ) * hk₂

omit hint in
/-- **`U` is unimodular**: every vector pairing integrally with `U` lies in `U`. -/
theorem glue_unimodular : (sumForm B).dualSubmodule (glue N a b) ≤ glue N a b := by
  rintro ⟨x, s⟩ hp
  -- `x ∈ N^#`
  have hx : x ∈ B.dualSubmodule N := fun y hy => by
    have := hp (y, 0) (inl_mem_glue a b hy)
    rwa [sumForm_apply, mul_zero, mul_zero, add_zero] at this
  obtain ⟨i, j, hij⟩ := hd.gen x hx
  set n := x - ((i : ℚ) • a + (j : ℚ) • b) with hn_def
  have hxn : x = n + (i : ℚ) • a + (j : ℚ) • b := by rw [hn_def]; abel
  obtain ⟨z₂, -, hz₂⟩ := int_aN hsym hd hij
  obtain ⟨z₃, -, hz₃⟩ := int_bN hsym hd hij
  obtain ⟨k₁, hk₁⟩ := hd.aa
  obtain ⟨k₂, hk₂⟩ := hd.bb
  obtain ⟨k₃, hk₃⟩ := hd.ab
  have hba : B b a = k₃ := by rw [hsym.eq b a, hk₃]
  -- pairing with `t`, `(2a, 0)`, `(b, 1/2)`
  obtain ⟨σ, hσ⟩ := int_of_mem_one (hp _ (root_mem_glue N a b))
  rw [sumForm_root] at hσ
  obtain ⟨w₁, hw₁⟩ := int_of_mem_one (hp _ (twoA_mem_glue N a b))
  obtain ⟨w₂, hw₂⟩ := int_of_mem_one (hp _ (bHalf_mem_glue N a b))
  rw [sumForm_apply, hxn] at hw₁ hw₂
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hw₁ hw₂
  rw [hz₂, hk₁, hba] at hw₁
  rw [hz₃, hk₃, hk₂] at hw₂
  -- `i` is even and `σ ≡ j mod 2`
  have hi : (7 * i : ℤ) = 2 * (w₁ - 2 * z₂ - 4 * i * k₁ - 2 * j * k₃) := by
    have : ((7 * i : ℤ) : ℚ) = ((2 * (w₁ - 2 * z₂ - 4 * i * k₁ - 2 * j * k₃) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hj : (σ : ℤ) = 2 * (w₂ - z₃ - i * k₃ - 2 * j * k₂) - j := by
    have : ((σ : ℤ) : ℚ) = ((2 * (w₂ - z₃ - i * k₃ - 2 * j * k₂) - j : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨i₀, rfl⟩ : ∃ i₀, i = 2 * i₀ := ⟨i / 2, by omega⟩
  refine ⟨n, hij, i₀, j, w₂ - z₃ - 2 * i₀ * k₃ - 2 * j * k₂ - j, ?_, ?_⟩
  · rw [hxn]
  · change s = _
    have hs : (2 : ℚ) * s = σ := hσ
    rw [hj] at hs
    push_cast at hs ⊢
    linarith

omit hsym hint in
/-- **`U` is odd**: `(2a, 0)` has the odd norm `4 B a a = 7 + 8k`. -/
theorem glue_odd : ∃ p ∈ glue N a b, ∃ k : ℤ, sumForm B p p = 2 * k + 1 := by
  obtain ⟨k₁, hk₁⟩ := hd.aa
  refine ⟨_, twoA_mem_glue N a b, 4 * k₁ + 3, ?_⟩
  rw [sumForm_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hk₁]
  push_cast
  ring

omit hint in
include heven in
/-- **The even part of `U ∩ t^⊥` is `N`**: the vectors `(x, 0)` of `U` with even norm are those with `x ∈ N`. -/
theorem glue_even_perp (x : E) : ((x, 0) ∈ glue N a b ∧ ∃ k : ℤ, B x x = 2 * k) ↔ x ∈ N := by
  constructor
  · rintro ⟨⟨n, hn, i, j, m, h1, h2⟩, k, hk⟩
    change x = _ at h1
    change (0 : ℚ) = _ at h2
    have hj : j = -2 * m := by
      have : ((j : ℤ) : ℚ) = ((-2 * m : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    -- `x = n₁ + 2i a` with `n₁ = n + j b ∈ N`
    have hn₁ : n + (j : ℚ) • b ∈ N := by
      refine N.add_mem hn ?_
      have : (-m) • ((2 : ℚ) • b) ∈ N := N.smul_mem (-m) hd.two_b
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul] at this
      rw [hj]
      convert this using 2
      push_cast
      ring
    set n₁ := n + (j : ℚ) • b
    have hx : x = n₁ + ((2 * i : ℤ) : ℚ) • a := by rw [h1]; simp only [n₁]; abel
    obtain ⟨e, he⟩ := heven n₁ hn₁
    obtain ⟨z, hz, hz'⟩ := int_aN hsym hd hn₁
    obtain ⟨k₁, hk₁⟩ := hd.aa
    rw [hx] at hk
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hk
    rw [he, hz, hz', hk₁] at hk
    -- `7 i² = 2 (k - e - 2 i z - 4 i² k₁)`, so `i` is even
    have h7 : (7 * i * i : ℤ) = 2 * (k - e - 2 * i * z - 4 * i * i * k₁) := by
      have : ((7 * i * i : ℤ) : ℚ) = ((2 * (k - e - 2 * i * z - 4 * i * i * k₁) : ℤ) : ℚ) := by
        push_cast at hk ⊢
        linear_combination hk
      exact_mod_cast this
    have hev : Even (7 * i * i) := ⟨k - e - 2 * i * z - 4 * i * i * k₁, by rw [h7]; ring⟩
    have hi : Even i := by
      rcases Int.even_mul.mp hev with h | h
      · rcases Int.even_mul.mp h with h' | h'
        · exact absurd h' (by decide)
        · exact h'
      · exact h
    obtain ⟨i₀, rfl⟩ := hi
    rw [hx]
    refine N.add_mem hn₁ ?_
    have : i₀ • ((4 : ℚ) • a) ∈ N := N.smul_mem i₀ hd.four_a
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul] at this
    convert this using 2
    push_cast
    ring
  · intro hx
    exact ⟨inl_mem_glue a b hx, heven x hx⟩

omit hint in
include heven in
/-- **Every integral overlattice of `N ⊕ ℤt` lies in `U`** (Kovaľ: the only subgroup of `D(N ⊕ ℤt)` of order 4
with integral norms is `{0, 2a, b + c, 2a + b + c}`). -/
theorem le_glue (U' : Submodule ℤ (E × ℚ)) (hN : ∀ n ∈ N, ((n, 0) : E × ℚ) ∈ U')
    (ht : ((0 : E), (1 : ℚ)) ∈ U') (hU' : U' ≤ (sumForm B).dualSubmodule U') : U' ≤ glue N a b := by
  rintro ⟨x, s⟩ hp
  have hx : x ∈ B.dualSubmodule N := fun y hy => by
    have := hU' hp (y, 0) (hN y hy)
    rwa [sumForm_apply, mul_zero, mul_zero, add_zero] at this
  obtain ⟨i, j, hij⟩ := hd.gen x hx
  set n := x - ((i : ℚ) • a + (j : ℚ) • b) with hn_def
  have hxn : x = n + (i : ℚ) • a + (j : ℚ) • b := by rw [hn_def]; abel
  obtain ⟨σ, hσ⟩ := int_of_mem_one (hU' hp _ ht)
  rw [sumForm_root] at hσ
  change 2 * s = σ at hσ
  obtain ⟨w, hw⟩ := int_of_mem_one (hU' hp _ hp)
  rw [sumForm_apply] at hw
  change B x x + 2 * (s * s) = w at hw
  rw [hxn] at hw
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hw
  obtain ⟨e, he⟩ := heven n hij
  obtain ⟨z₂, hz₂a, hz₂⟩ := int_aN hsym hd hij
  obtain ⟨z₃, hz₃b, hz₃⟩ := int_bN hsym hd hij
  obtain ⟨k₁, hk₁⟩ := hd.aa
  obtain ⟨k₂, hk₂⟩ := hd.bb
  obtain ⟨k₃, hk₃⟩ := hd.ab
  have hba : B b a = k₃ := by rw [hsym.eq b a, hk₃]
  rw [he, hz₂a, hz₂, hz₃b, hz₃, hk₁, hk₂, hk₃, hba] at hw
  have hs : s = σ / 2 := by linarith
  rw [hs] at hw
  -- `7 i² + 2 j² + 2 σ² ≡ 0 mod 4`
  have h4 : (7 * i * i + 2 * j * j + 2 * σ * σ : ℤ) =
      4 * (w - 2 * e - 2 * i * z₂ - 2 * j * z₃ - 2 * i * i * k₁ - 2 * i * j * k₃ - 2 * j * j * k₂) := by
    have : ((7 * i * i + 2 * j * j + 2 * σ * σ : ℤ) : ℚ) =
        ((4 * (w - 2 * e - 2 * i * z₂ - 2 * j * z₃ - 2 * i * i * k₁ - 2 * i * j * k₃ - 2 * j * j * k₂) : ℤ) : ℚ) := by
      push_cast
      linear_combination 4 * hw
    exact_mod_cast this
  set W := w - 2 * e - 2 * i * z₂ - 2 * j * z₃ - 2 * i * i * k₁ - 2 * i * j * k₃ - 2 * j * j * k₂
  have h7 : Even (7 * i * i) := ⟨2 * W - j * j - σ * σ, by linear_combination h4⟩
  have hi : Even i := by
    rcases Int.even_mul.mp h7 with h | h
    · rcases Int.even_mul.mp h with h' | h'
      · exact absurd h' (by decide)
      · exact h'
    · exact h
  obtain ⟨i₀, hi₀⟩ := hi
  have hjs : Even (j * j + σ * σ) := ⟨W - 7 * i₀ * i₀, by rw [hi₀] at h4; linarith⟩
  have hpar : (Even j ↔ Even σ) := by
    have := Int.even_add.mp hjs
    rwa [Int.even_mul, Int.even_mul, or_self, or_self] at this
  obtain ⟨r, hr⟩ := Int.even_sub.mpr hpar.symm
  refine ⟨n, hij, i₀, j, r, ?_, ?_⟩
  · change x = _
    rw [hxn, hi₀]
    push_cast
    ring_nf
  · change s = _
    have hσr : (σ : ℚ) = j + 2 * r := by
      have : σ = j + 2 * r := by linarith
      exact_mod_cast this
    rw [hs, hσr]
    ring

include heven in
/-- **Uniqueness**: `U` is the only integral unimodular overlattice of `N ⊕ ℤt`. -/
theorem eq_glue (U' : Submodule ℤ (E × ℚ)) (hN : ∀ n ∈ N, ((n, 0) : E × ℚ) ∈ U')
    (ht : ((0 : E), (1 : ℚ)) ∈ U') (hU' : U' ≤ (sumForm B).dualSubmodule U')
    (huni : (sumForm B).dualSubmodule U' ≤ U') : U' = glue N a b := by
  have hle := le_glue hsym heven hd U' hN ht hU'
  refine le_antisymm hle ?_
  intro p hp
  exact huni (fun q hq => glue_integral hsym hint hd hp q (hle hq))

end GlueProps

section GlueLattice

variable {N : Submodule ℤ E} {a b : E}

/-- `U` is finitely generated: it lies in `N ⊕ ℤ(2a, 0) + ℤ(b, 1/2) + ℤt`. -/
theorem glue_fg (hfg : N.FG) : (glue N a b).FG := by
  let ι : E →ₗ[ℤ] E × ℚ := (LinearMap.inl ℚ E ℚ).restrictScalars ℤ
  have hS : ({((2 : ℚ) • a, 0), (b, 1 / 2), ((0 : E), (1 : ℚ))} : Set (E × ℚ)).Finite := Set.toFinite _
  refine ((hfg.map ι).sup (Submodule.fg_span hS)).of_le ?_
  rintro p ⟨n, hn, i, j, m, h1, h2⟩
  refine Submodule.mem_sup.mpr ⟨ι n, ⟨n, hn, rfl⟩,
    i • ((2 : ℚ) • a, (0 : ℚ)) + j • (b, (1 / 2 : ℚ)) + m • ((0 : E), (1 : ℚ)), ?_, ?_⟩
  · refine add_mem (add_mem ?_ ?_) ?_ <;> refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
  · ext
    · change n + (i • ((2 : ℚ) • a) + j • b + m • (0 : E)) = p.1
      rw [h1]
      push_cast
      module
    · change (0 : ℚ) + (i • (0 : ℚ) + j • (1 / 2 : ℚ) + m • (1 : ℚ)) = p.2
      rw [h2]
      simp only [zsmul_eq_mul]
      ring

/-- `U` spans `E × ℚ`. -/
theorem glue_span (hspan : Submodule.span ℚ (N : Set E) = ⊤) :
    Submodule.span ℚ (glue N a b : Set (E × ℚ)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, s⟩ -
  have hx : x ∈ Submodule.span ℚ (N : Set E) := hspan ▸ Submodule.mem_top
  have h1 : ((x, 0) : E × ℚ) ∈ Submodule.span ℚ (glue N a b : Set (E × ℚ)) := by
    have hle : Submodule.map (LinearMap.inl ℚ E ℚ) (Submodule.span ℚ (N : Set E)) ≤
        Submodule.span ℚ (glue N a b : Set (E × ℚ)) := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨n, hn, rfl⟩
      exact inl_mem_glue a b hn
    exact hle ⟨x, hx, rfl⟩
  have h2 : ((0 : E), (1 : ℚ)) ∈ Submodule.span ℚ (glue N a b : Set (E × ℚ)) :=
    Submodule.subset_span (root_mem_glue N a b)
  have he : ((x, s) : E × ℚ) = (x, 0) + s • ((0 : E), (1 : ℚ)) := by ext <;> simp
  rw [he]
  exact add_mem h1 (Submodule.smul_mem _ s h2)

end GlueLattice

/-- **Kovaľ, Lemma 7.1 (`lem:bij`), the construction `N ↦ (U, t)`.**  For a lattice `N` of `G8` (an even lattice of
rank 24 with discriminant form `⟨7/4⟩ ⊕ ⟨1/2⟩`) and the root `t = (0, 1)` of `E × ℚ` with the form `B ⊕ ⟨2⟩`,
there is an odd unimodular lattice `U` of rank 25 containing `N ⊕ ℤt`, the even part of `U ∩ t^⊥` is `N`, and `U` is
the only integral unimodular overlattice of `N ⊕ ℤt`. -/
theorem exists_glue [FiniteDimensional ℚ E] {N : Submodule ℤ E} (hN : EvenLattice24 B N)
    (hq : Realizes (quadratic B hN.symm N hN.even) (pairNorm 3 0)) :
    ∃ U : Submodule ℤ (E × ℚ), OddUnimodular (sumForm B) U 25 ∧
      (∀ n ∈ N, ((n, 0) : E × ℚ) ∈ U) ∧ ((0 : E), (1 : ℚ)) ∈ U ∧
      (∀ p ∈ U, sumForm B p ((0 : E), (1 : ℚ)) = 0 → p.2 = 0) ∧
      (∀ x : E, ((x, 0) ∈ U ∧ ∃ k : ℤ, B x x = 2 * k) ↔ x ∈ N) ∧
      ∀ U' : Submodule ℤ (E × ℚ), (∀ n ∈ N, ((n, 0) : E × ℚ) ∈ U') → ((0 : E), (1 : ℚ)) ∈ U' →
        U' ≤ (sumForm B).dualSubmodule U' → (sumForm B).dualSubmodule U' ≤ U' → U' = U := by
  obtain ⟨a, b, hd⟩ := exists_glueData hN.symm hN.even hq
  refine ⟨glue N a b, ⟨sumForm_symm hN.symm, sumForm_pos hN.pos, by rw [finrank_prod_rat, hN.rank],
    glue_fg hN.fg, glue_span hN.span, glue_integral hN.symm hN.integral hd,
    glue_unimodular hN.symm hd, glue_odd hd⟩, fun n hn => inl_mem_glue a b hn,
    root_mem_glue N a b, fun p _ hp => ?_, glue_even_perp hN.symm hN.even hd,
    fun U' h1 h2 h3 h4 => eq_glue hN.symm hN.integral hN.even hd U' h1 h2 h3 h4⟩
  rw [sumForm_root] at hp
  linarith

end KovalSRG69.Det8
