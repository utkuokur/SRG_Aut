import IntegralLattices.RootSaturation

/-!
# Adjoining a vector to an even lattice

`EvenOn B M`: every vector of `M` has even norm `B x x`.  For a symmetric form `B`, an integral even
lattice `M` and a vector `v` of the dual of `M` with even norm, the lattice `extension M v = M + ℤ
v` contains `M` (`le_extension`) and `v` (`mem_extension`) and is again integral
(`extension_integral`) and even (`extension_even`); `span_integral` and `span_even` are these two
statements for the span of a set.  Consequence: an even lattice which is maximal among the integral
even lattices contains every vector of even norm of its dual.
-/

namespace IntegralLattices.EvenExtension

open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E)

/-! ### Integers in `ℚ`, integer multiples -/

theorem int_of_mem_one {q : ℚ} (h : q ∈ (1 : Submodule ℤ ℚ)) : ∃ n : ℤ, q = n := by
  obtain ⟨n, hn⟩ := Submodule.mem_one.mp h
  exact ⟨n, hn.symm⟩

theorem mem_one_of_int {q : ℚ} (n : ℤ) (h : q = n) : q ∈ (1 : Submodule ℤ ℚ) :=
  Submodule.mem_one.mpr ⟨n, h.symm⟩

theorem bilin_zsmul_left (k : ℤ) (x y : E) : B (k • x) y = k * B x y := by
  rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]

theorem bilin_zsmul_right (k : ℤ) (x y : E) : B x (k • y) = k * B x y := by
  rw [map_zsmul, zsmul_eq_mul]

/-! ### Even lattices -/

def EvenOn (M : Submodule ℤ E) : Prop := ∀ x ∈ M, ∃ n : ℤ, B x x = 2*(n : ℚ)

theorem span_integral (S : Set E)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, ∃ n : ℤ, B x y = n) :
    Submodule.span ℤ S ≤ B.dualSubmodule (Submodule.span ℤ S) := by
  apply Submodule.span_le.mpr
  intro x hx
  exact RootSaturation.mem_dual_of_generators B S x (hpair x hx)

theorem span_even (hsym : B.IsSymm) (S : Set E)
    (hInt : Submodule.span ℤ S ≤ B.dualSubmodule (Submodule.span ℤ S))
    (heven : ∀ x ∈ S, ∃ n : ℤ, B x x = 2*(n : ℚ)) :
    EvenOn B (Submodule.span ℤ S) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact heven y hy
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    obtain ⟨c, hc⟩ := Submodule.mem_one.mp (hInt hx y hy)
    change (c : ℚ) = B x y at hc
    refine ⟨a+b+c, ?_⟩
    simp only [BilinForm.add_left, BilinForm.add_right]
    rw [hsym.eq y x, ha, hb, ← hc]
    push_cast
    ring
  | smul a x hx ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a*a*b, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℚ]
    simp only [BilinForm.smul_left, BilinForm.smul_right, hb]
    push_cast
    ring

def extension (M : Submodule ℤ E) (x : E) : Submodule ℤ E :=
  Submodule.span ℤ ((M : Set E) ∪ {x})

omit [Module ℚ E] in
theorem le_extension (M : Submodule ℤ E) (x : E) : M ≤ extension M x :=
  fun _ hy => Submodule.subset_span (Or.inl hy)

omit [Module ℚ E] in
theorem mem_extension (M : Submodule ℤ E) (x : E) : x ∈ extension M x :=
  Submodule.subset_span (Or.inr (Set.mem_singleton x))

/-- Integral pairings are checked on the enlarged generating set,
including the new vector's self-pairing. -/
theorem extension_integral (hsym : B.IsSymm) (M : Submodule ℤ E)
    (hInt : M ≤ B.dualSubmodule M) (x : E) (hx : x ∈ B.dualSubmodule M)
    (hxx : ∃ n : ℤ, B x x = n) :
    extension M x ≤ B.dualSubmodule (extension M x) := by
  apply span_integral
  intro y hy z hz
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hInt hy z hz)
    exact ⟨n, hn.symm⟩
  · obtain rfl := Set.mem_singleton_iff.mp hz
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hx y hy)
    exact ⟨n, (hsym.eq y _).trans hn.symm⟩
  · obtain rfl := Set.mem_singleton_iff.mp hy
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hx z hz)
    exact ⟨n, hn.symm⟩
  · obtain rfl := Set.mem_singleton_iff.mp hy
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact hxx

theorem extension_even (hsym : B.IsSymm) (M : Submodule ℤ E)
    (hInt : M ≤ B.dualSubmodule M) (heven : EvenOn B M)
    (x : E) (hx : x ∈ B.dualSubmodule M) (hxx : ∃ n : ℤ, B x x = 2*(n : ℚ)) :
    EvenOn B (extension M x) := by
  obtain ⟨n, hn⟩ := hxx
  apply span_even B hsym _ (extension_integral B hsym M hInt x hx
    ⟨2*n, by push_cast; exact hn⟩)
  intro y hy
  rcases hy with hy | hy
  · exact heven y hy
  · obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨n, hn⟩

end IntegralLattices.EvenExtension
