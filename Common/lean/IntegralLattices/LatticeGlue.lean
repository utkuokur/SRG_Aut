import IntegralLattices.EvenLatticeGaussSubgroup

/-!
# Overlattices from subgroups of the discriminant group

For an even lattice `L` and a subgroup `H` of its discriminant group, `glue L H` is the preimage of
`H` in the dual of `L`: a lattice between `L` and its dual (`le_glue`, `glue_le_dual`).  It is even
when the norm vanishes on `H` (`glue_even`), its dual is the glue of the orthogonal complement of
`H` (`dual_glue`), and it is equal to its dual when `H` is its own orthogonal complement
(`glue_selfDual`; all together: `glue_structure`).
-/

namespace IntegralLattices.LatticeGlue

open LinearMap (BilinForm)
open DiscriminantGroup DiscriminantNorm DiscriminantQuadratic EvenExtension
  QuadraticGaussOrthogonality EvenLatticeGaussSubgroup

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : BilinForm ℚ E) (L : Submodule ℤ E) (H : Submodule ℤ (Disc B L))

/-- The vectors of `L*` whose classes lie in `H`. -/
def glue : Submodule ℤ E := (H.comap (classOf B L)).map (B.dualSubmodule L).subtype

theorem mem_glue (x : E) :
    x ∈ glue B L H ↔ ∃ hx : x ∈ B.dualSubmodule L, classOf B L ⟨x, hx⟩ ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, hH⟩
    exact ⟨⟨x, hx⟩, hH, rfl⟩

theorem val_mem_glue_iff (x : B.dualSubmodule L) : x.val ∈ glue B L H ↔ classOf B L x ∈ H := by
  rw [mem_glue]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨x.property, h⟩

theorem glue_le_dual : glue B L H ≤ B.dualSubmodule L := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

theorem le_glue (hInt : L ≤ B.dualSubmodule L) : L ≤ glue B L H := by
  intro x hx
  refine (mem_glue B L H x).mpr ⟨hInt hx, ?_⟩
  rw [(classOf_zero_iff B L ⟨x, hInt hx⟩).mpr hx]
  exact H.zero_mem

variable (hsym : B.IsSymm) (hL : EvenOn B L)

/-- Half-norm zero on `H` is exactly evenness of the glue. -/
theorem glue_even (hiso : ∀ h ∈ H, quadratic B hsym L hL h = 0) : EvenOn B (glue B L H) := by
  intro x hx
  obtain ⟨hxd, hxH⟩ := (mem_glue B L H x).mp hx
  have h := hiso _ hxH
  rw [quadratic_apply] at h
  exact (halfNorm_class_zero_iff B hsym L hL ⟨x, hxd⟩).mp h

/-- Isotropy of `H` also makes the glue integral: the polar pairing of
two isotropic classes vanishes. -/
theorem glue_pairing (hiso : ∀ h ∈ H, quadratic B hsym L hL h = 0)
    (x y : E) (hx : x ∈ glue B L H) (hy : y ∈ glue B L H) : ∃ n : ℤ, B x y = n := by
  obtain ⟨hxd, hxH⟩ := (mem_glue B L H x).mp hx
  obtain ⟨hyd, hyH⟩ := (mem_glue B L H y).mp hy
  have hp : QuadraticMap.polar (quadratic B hsym L hL) (classOf B L ⟨x, hxd⟩)
      (classOf B L ⟨y, hyd⟩) = 0 := by
    rw [QuadraticMap.polar, hiso _ (H.add_mem hxH hyH), hiso _ hxH, hiso _ hyH]
    simp
  change QuadraticMap.polar (halfNorm B hsym L hL) _ _ = 0 at hp
  rw [polar_classOf, integerClass_zero_iff] at hp
  exact hp

theorem glue_integral (hiso : ∀ h ∈ H, quadratic B hsym L hL h = 0) :
    glue B L H ≤ B.dualSubmodule (glue B L H) := by
  intro x hx y hy
  obtain ⟨n, hn⟩ := glue_pairing B L H hsym hL hiso x y hx hy
  exact Submodule.mem_one.mpr ⟨n, hn.symm⟩

/-- The image of the glue in `L*/L` is `H` itself. -/
theorem extensionSubgroup_glue (hInt : L ≤ B.dualSubmodule L)
    (hiso : ∀ h ∈ H, quadratic B hsym L hL h = 0) :
    extensionSubgroup B L (glue B L H) (le_glue B L H hInt)
      (glue_integral B L H hsym hL hiso) = H := by
  ext q
  constructor
  · rintro ⟨n, rfl⟩
    exact (val_mem_glue_iff B L H _).mp n.property
  · intro hq
    obtain ⟨x, rfl⟩ := (latticeInDual B L).mkQ_surjective q
    refine ⟨⟨x.val, (val_mem_glue_iff B L H x).mpr hq⟩, ?_⟩
    rfl

/-- The dual of the glue is the glue of the orthogonal complement. -/
theorem dual_glue (hInt : L ≤ B.dualSubmodule L)
    (hiso : ∀ h ∈ H, quadratic B hsym L hL h = 0) :
    B.dualSubmodule (glue B L H) = glue B L (perp (quadratic B hsym L hL) H) := by
  ext z
  constructor
  · intro hz
    have hzL : z ∈ B.dualSubmodule L := fun l hl => hz l (le_glue B L H hInt hl)
    refine (mem_glue B L _ z).mpr ⟨hzL, ?_⟩
    have h := (class_mem_perp_iff B L (glue B L H) (le_glue B L H hInt)
      (glue_integral B L H hsym hL hiso) hsym hL ⟨z, hzL⟩).mpr hz
    rwa [extensionSubgroup_glue B L H hsym hL hInt hiso] at h
  · intro hz
    obtain ⟨hzL, hzP⟩ := (mem_glue B L _ z).mp hz
    have h := (class_mem_perp_iff B L (glue B L H) (le_glue B L H hInt)
      (glue_integral B L H hsym hL hiso) hsym hL ⟨z, hzL⟩).mp
    rw [extensionSubgroup_glue B L H hsym hL hInt hiso] at h
    exact h hzP

/-- Gluing along a self-perpendicular isotropic subgroup gives an even
self-dual overlattice; no classification is assumed. -/
theorem glue_selfDual (hInt : L ≤ B.dualSubmodule L)
    (hiso : ∀ h ∈ H, quadratic B hsym L hL h = 0)
    (hperp : perp (quadratic B hsym L hL) H = H) :
    B.dualSubmodule (glue B L H) = glue B L H := by
  rw [dual_glue B L H hsym hL hInt hiso, hperp]

/-- Packaged conclusion: `L ≤ glue ≤ L*`, the glue is even and self-dual. -/
theorem glue_structure (hInt : L ≤ B.dualSubmodule L)
    (hiso : ∀ h ∈ H, quadratic B hsym L hL h = 0)
    (hperp : perp (quadratic B hsym L hL) H = H) :
    L ≤ glue B L H ∧ glue B L H ≤ B.dualSubmodule L ∧ EvenOn B (glue B L H) ∧
      B.dualSubmodule (glue B L H) = glue B L H :=
  ⟨le_glue B L H hInt, glue_le_dual B L H, glue_even B L H hsym hL hiso,
    glue_selfDual B L H hsym hL hInt hiso hperp⟩

/-! ### Transport of orthogonal complements along value-preserving equivalences -/

section Transport
variable {A A' : Type*} [AddCommGroup A] [AddCommGroup A']

theorem polarBilin_transport (Q : QuadraticMap ℤ A ModZ) (Q' : QuadraticMap ℤ A' ModZ)
    (φ : A ≃ₗ[ℤ] A') (hQ : ∀ x, Q x = Q' (φ x)) (x y : A) :
    Q.polarBilin x y = Q'.polarBilin (φ x) (φ y) := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ, map_add]

/-- Orthogonal complements pull back along a value-preserving linear
equivalence; this moves the finite graph lemma to the product discriminant. -/
theorem perp_comap (Q : QuadraticMap ℤ A ModZ) (Q' : QuadraticMap ℤ A' ModZ)
    (φ : A ≃ₗ[ℤ] A') (hQ : ∀ x, Q x = Q' (φ x)) (G : Submodule ℤ A') :
    perp Q (G.comap φ.toLinearMap) = (perp Q' G).comap φ.toLinearMap := by
  ext x
  constructor
  · intro hx g
    have h := hx ⟨φ.symm g.val, by
      change φ (φ.symm g.val) ∈ G
      rw [LinearEquiv.apply_symm_apply]
      exact g.property⟩
    rw [polarBilin_transport Q Q' φ hQ] at h
    simpa using h
  · intro hx h
    rw [polarBilin_transport Q Q' φ hQ]
    exact hx ⟨φ h.val, h.property⟩

end Transport

end IntegralLattices.LatticeGlue
