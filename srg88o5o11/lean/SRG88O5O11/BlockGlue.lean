import SRG88O5O11.CoxBlocks
import SRG88O5O11.GlueCode

/-!
# The lattice from six blocks and the glue code

Let `L` be even unimodular of rank 24 with `ζ` (order 5, no fixed vectors) and six pairwise orthogonal
blocks `r_a` (`CoxBlocks.exists_blocks`).  For `g` put `ψ(g)_{a,j} = B(g, ζʲ r_a)` and
`κ(g)_a = Σ_j (j + 1) ψ(g)_{a,j} mod 5`.

* `reconstruct`: the 24 vectors `ζʲ r_a` form a basis, and `g = Σ_{a,j} (C⁻¹ ψ_a(g))_j ζʲ r_a`
  (`C` the Cartan matrix of `A₄`); so `5 B(g, g') = Σ_a ψ_a(g)ᵀ adj ψ_a(g')`.
* `code_lagr`: the glue code `κ(L) ⊂ F₅⁶` is a Lagrangian (`adj + v vᵀ ≡ 0 mod 5` with `v = (1, 2, 3, 4)`
  gives isotropy; the fundamental weights give self-duality, by `L^# = L`).
* `mem_iff`: `g ∈ L` iff all `ψ(g)` are integers and `κ(g)` lies in the code (if `κ(d) = 0`, the
  coordinates `C⁻¹ ψ_a(d)` are integers).
* `roots_model`: with `GlueCode.classify`, **`g ∈ L` iff `ψ(g) ∈ ℤ²⁴` and the relabelled `κ(g)` lies in the
  graph of `AX` (the Niemeier lattice `A₄⁶`) or of `AE` (`E₈³`).**
-/

namespace SRG88O5O11.BlockGlue

open LinearMap (BilinForm)
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.GlueCode

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {L : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

/-- `ψ(g)_{a,j} = B(g, ζʲ r_a)`. -/
def psi (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (g : E) (p : Fin 6 × Fin 4) : ℚ :=
  B g (vv ζ r p)

/-- `Σ_j (j + 1) z_j`. -/
def kint (z : Fin 4 → ℤ) : ℤ := z 0 + 2 * z 1 + 3 * z 2 + 4 * z 3

/-- The glue class `κ(g) ∈ F₅⁶` (of the integer parts of `ψ(g)`). -/
def kap (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (g : E) : V6 :=
  fun a => ((kint fun j => ⌊psi B ζ r g (a, j)⌋ : ℤ) : ZMod 5)

/-- All `ψ(g)` are integers. -/
def IntPsi (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (g : E) : Prop :=
  ∀ p, ∃ n : ℤ, psi B ζ r g p = n

/-! ### Integer identities for `A₄` -/

open Matrix in
/-- `adj + v vᵀ = 5 · (min(i, j) + 1)`. -/
theorem adj_kint (z z' : Fin 4 → ℤ) :
    ∑ i, (adjM *ᵥ z) i * z' i + kint z * kint z' =
      5 * (z 0 * (z' 0 + z' 1 + z' 2 + z' 3) + z 1 * (z' 0 + 2 * z' 1 + 2 * z' 2 + 2 * z' 3) +
        z 2 * (z' 0 + 2 * z' 1 + 3 * z' 2 + 3 * z' 3) + z 3 * (z' 0 + 2 * z' 1 + 3 * z' 2 + 4 * z' 3)) := by
  simp only [adjM, kint, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp
  ring

open Matrix in
/-- The rows of `adj` are multiples of `v` modulo 5. -/
theorem adj_row (z : Fin 4 → ℤ) (j : Fin 4) :
    ∃ q : ℤ, (adjM *ᵥ z) j = ![-1, 3, 2, 1] j * kint z + 5 * q := by
  fin_cases j
  · exact ⟨z 0 + z 1 + z 2 + z 3, by simp [adjM, kint, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring⟩
  · exact ⟨-z 2 - 2 * z 3, by simp [adjM, kint, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring⟩
  · exact ⟨-z 3, by simp [adjM, kint, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring⟩
  · exact ⟨0, by simp [adjM, kint, Matrix.mulVec, dotProduct, Fin.sum_univ_four]⟩

/-- `C · adj = 5` (rational form). -/
theorem cart_adjM (c : Fin 4 → ℚ) (m : Fin 4) :
    ∑ i, (∑ j, c j * (cart j i : ℚ)) * (adjM i m : ℚ) = 5 * c m := by
  fin_cases m <;> simp [cart, adjM, Fin.sum_univ_four] <;> ring

/-- `adj · C = 5` (rational form). -/
theorem adjM_cart (z : Fin 4 → ℚ) (m : Fin 4) :
    ∑ j, (1 / 5 * ∑ i, (adjM j i : ℚ) * z i) * (cart j m : ℚ) = z m := by
  fin_cases m <;> simp [cart, adjM, Fin.sum_univ_four] <;> ring

/-! ### Six blocks span -/

section Span

variable (h : PositiveEvenUnimodular B L 24) (hz : IsZeta B L ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B L ζ (r a)) (ho : Orth B ζ r)
include h hz hr ho

theorem lin_indep : LinearIndependent ℚ (vv ζ r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have h0 : ∀ q : Fin 6 × Fin 4, ∑ j, c (q.1, j) * (cart j q.2 : ℚ) = 0 := fun q => by
    rw [← B_comb_vv hz h.2.1 hr ho]
    change B (∑ p, c p • vv ζ r p) _ = 0
    rw [hc]; simp
  have := cart_adjM (fun j => c (p.1, j)) p.2
  have hz0 : ∀ i, (∑ j, c (p.1, j) * (cart j i : ℚ)) = 0 := fun i => h0 (p.1, i)
  simp only [hz0, zero_mul, Finset.sum_const_zero] at this
  have : c (p.1, p.2) = 0 := by linarith
  exact this

theorem span_top : Submodule.span ℚ (Set.range (vv ζ r)) = ⊤ := by
  have : FiniteDimensional ℚ E := Module.Finite.of_basis (IntegralLattices.LatticeGramBasis.qbasis h)
  have hdim : Module.finrank ℚ E = 24 := by rw [← integer_finrank L h.1, h.2.2.2.2.2]
  exact (lin_indep h hz hr ho).span_eq_top_of_card_eq_finrank' (by simp [hdim])

theorem eq_zero_of_orth {x : E} (hx : ∀ p, B x (vv ζ r p) = 0) : x = 0 := by
  have hle : Submodule.span ℚ (Set.range (vv ζ r)) ≤ LinearMap.ker (B x) :=
    Submodule.span_le.2 fun y ⟨p, hp⟩ => by rw [← hp]; exact hx p
  rw [span_top h hz hr ho] at hle
  have hxx : B x x = 0 := hle Submodule.mem_top
  exact h.2.2.1.anisotropic _ (by rw [LinearMap.BilinMap.toQuadraticMap_apply]; exact hxx)

/-- **Coordinates**: `g = Σ (C⁻¹ ψ_a(g))_j ζʲ r_a`. -/
theorem reconstruct (g : E) :
    g = comb ζ r (fun p => 1 / 5 * ∑ i, (adjM p.2 i : ℚ) * psi B ζ r g (p.1, i)) := by
  rw [← sub_eq_zero]
  apply eq_zero_of_orth h hz hr ho
  intro q
  rw [map_sub, LinearMap.sub_apply, B_comb_vv hz h.2.1 hr ho]
  have := adjM_cart (fun i => psi B ζ r g (q.1, i)) q.2
  simp only at this ⊢
  rw [this]
  simp [psi]

/-- **The form in the coordinates `ψ`.** -/
theorem form (g g' : E) :
    5 * B g g' = ∑ a, ∑ j, (∑ i, (adjM j i : ℚ) * psi B ζ r g (a, i)) * psi B ζ r g' (a, j) := by
  conv_lhs => rw [reconstruct h hz hr ho g]
  rw [B_comb_x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.2.1.eq (vv ζ r (a, j)) g']
  simp only [psi]
  ring

end Span

/-! ### The glue code -/

section Code

/-- The integer parts `z_a = (⌊ψ(g)_{a,j}⌋)_j`. -/
def zof (B : BilinForm ℚ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (g : E) (a : Fin 6) : Fin 4 → ℤ :=
  fun j => ⌊psi B ζ r g (a, j)⌋

theorem zof_eq {r : Fin 6 → E} {g : E} (hg : IntPsi B ζ r g) (a : Fin 6) (j : Fin 4) :
    (zof B ζ r g a j : ℚ) = psi B ζ r g (a, j) := by
  obtain ⟨n, hn⟩ := hg (a, j)
  simp only [zof, hn, Int.floor_intCast]

theorem kap_eq (r : Fin 6 → E) (g : E) (a : Fin 6) : kap B ζ r g a = (kint (zof B ζ r g a) : ZMod 5) :=
  rfl

theorem IntPsi.add {r : Fin 6 → E} {g g' : E} (hg : IntPsi B ζ r g) (hg' : IntPsi B ζ r g') :
    IntPsi B ζ r (g + g') := fun p => by
  obtain ⟨n, hn⟩ := hg p; obtain ⟨n', hn'⟩ := hg' p
  exact ⟨n + n', by simp only [psi, map_add, LinearMap.add_apply] at hn hn' ⊢; rw [hn, hn']; push_cast; rfl⟩

theorem IntPsi.neg {r : Fin 6 → E} {g : E} (hg : IntPsi B ζ r g) : IntPsi B ζ r (-g) := fun p => by
  obtain ⟨n, hn⟩ := hg p
  exact ⟨-n, by simp only [psi, map_neg, LinearMap.neg_apply] at hn ⊢; rw [hn]; push_cast; rfl⟩

theorem zof_add {r : Fin 6 → E} {g g' : E} (hg : IntPsi B ζ r g) (hg' : IntPsi B ζ r g')
    (a : Fin 6) : zof B ζ r (g + g') a = zof B ζ r g a + zof B ζ r g' a := by
  funext j
  have h1 := zof_eq (hg.add hg') a j
  have h2 := zof_eq hg a j
  have h3 := zof_eq hg' a j
  simp only [psi, map_add, LinearMap.add_apply] at h1 h2 h3
  have : ((zof B ζ r (g + g') a j : ℤ) : ℚ) = ((zof B ζ r g a j + zof B ζ r g' a j : ℤ) : ℚ) := by
    push_cast; rw [h1, h2, h3]
  exact_mod_cast this

theorem zof_neg {r : Fin 6 → E} {g : E} (hg : IntPsi B ζ r g) (a : Fin 6) :
    zof B ζ r (-g) a = -zof B ζ r g a := by
  funext j
  have h1 := zof_eq hg.neg a j
  have h2 := zof_eq hg a j
  simp only [psi, map_neg, LinearMap.neg_apply] at h1 h2
  have : ((zof B ζ r (-g) a j : ℤ) : ℚ) = ((-zof B ζ r g a j : ℤ) : ℚ) := by
    push_cast; rw [h1, h2]
  exact_mod_cast this

theorem kint_add (z z' : Fin 4 → ℤ) : kint (z + z') = kint z + kint z' := by
  simp only [kint, Pi.add_apply]; ring

theorem kint_neg (z : Fin 4 → ℤ) : kint (-z) = -kint z := by
  simp only [kint, Pi.neg_apply]; ring

variable (h : PositiveEvenUnimodular B L 24) (hz : IsZeta B L ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B L ζ (r a)) (ho : Orth B ζ r)

include h hz hr in
theorem intPsi_of_mem {g : E} (hg : g ∈ L) : IntPsi B ζ r g := fun p => by
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (h.integral hg _ (vv_mem hz hr p))
  exact ⟨k, hk.symm⟩

/-- The glue code `κ(L)`. -/
def code (B : BilinForm ℚ E) (L : Submodule ℤ E) (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E)
    (hI : ∀ g ∈ L, IntPsi B ζ r g) : AddSubgroup V6 where
  carrier := {x | ∃ g ∈ L, kap B ζ r g = x}
  zero_mem' := ⟨0, L.zero_mem, by
    funext a
    have : zof B ζ r 0 a = 0 := by funext j; simp [zof, psi]
    rw [kap_eq, this]; simp [kint]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    refine ⟨g + g', L.add_mem hg hg', funext fun a => ?_⟩
    simp only [Pi.add_apply, kap_eq, zof_add (hI g hg) (hI g' hg'), kint_add]; push_cast; rfl
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨-g, L.neg_mem hg, funext fun a => ?_⟩
    simp only [Pi.neg_apply, kap_eq, zof_neg (hI g hg), kint_neg]; push_cast; rfl

end Code

/-! ### The code is a Lagrangian; membership -/

section Lagr

open Matrix

variable (h : PositiveEvenUnimodular B L 24) (hz : IsZeta B L ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B L ζ (r a)) (ho : Orth B ζ r)
include h hz hr ho

theorem code_iso {g g' : E} (hg : g ∈ L) (hg' : g' ∈ L) :
    dot6 (kap B ζ r g) (kap B ζ r g') = 0 := by
  have hI := intPsi_of_mem h hz hr hg
  have hI' := intPsi_of_mem h hz hr hg'
  obtain ⟨n, hn⟩ := Submodule.mem_one.mp (h.integral hg g' hg')
  have hf := form h hz hr ho g g'
  have hint : 5 * n = ∑ a, ∑ j, (adjM *ᵥ zof B ζ r g a) j * zof B ζ r g' a j := by
    have : ((5 * n : ℤ) : ℚ) =
        ((∑ a, ∑ j, (adjM *ᵥ zof B ζ r g a) j * zof B ζ r g' a j : ℤ) : ℚ) := by
      push_cast
      have hn' : ((n : ℤ) : ℚ) = B g g' := hn
      rw [hn', hf]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.mulVec, dotProduct, zof_eq hI']
      push_cast
      simp only [zof_eq hI]
    exact_mod_cast this
  have hk : ∀ a, kint (zof B ζ r g a) * kint (zof B ζ r g' a) =
      5 * (zof B ζ r g a 0 * (zof B ζ r g' a 0 + zof B ζ r g' a 1 + zof B ζ r g' a 2 + zof B ζ r g' a 3) +
        zof B ζ r g a 1 * (zof B ζ r g' a 0 + 2 * zof B ζ r g' a 1 + 2 * zof B ζ r g' a 2 +
          2 * zof B ζ r g' a 3) +
        zof B ζ r g a 2 * (zof B ζ r g' a 0 + 2 * zof B ζ r g' a 1 + 3 * zof B ζ r g' a 2 +
          3 * zof B ζ r g' a 3) +
        zof B ζ r g a 3 * (zof B ζ r g' a 0 + 2 * zof B ζ r g' a 1 + 3 * zof B ζ r g' a 2 +
          4 * zof B ζ r g' a 3)) - ∑ i, (adjM *ᵥ zof B ζ r g a) i * zof B ζ r g' a i := by
    intro a
    have := adj_kint (zof B ζ r g a) (zof B ζ r g' a)
    linarith
  unfold dot6
  simp only [kap_eq]
  rw [← (by push_cast; rfl : ((∑ a, kint (zof B ζ r g a) * kint (zof B ζ r g' a) : ℤ) : ZMod 5) =
    ∑ a, (kint (zof B ζ r g a) : ZMod 5) * (kint (zof B ζ r g' a) : ZMod 5))]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [hk, Finset.sum_sub_distrib, ← hint, ← Finset.mul_sum]
  push_cast
  exact Dvd.dvd.sub (dvd_mul_right _ _) (dvd_mul_right _ _)

/-- The first row of `C⁻¹`. -/
def c0 : Fin 4 → ℚ := ![4 / 5, 3 / 5, 2 / 5, 1 / 5]

omit h hz hr ho in
theorem c0_cart (i : Fin 4) : ∑ j, c0 j * (cart j i : ℚ) = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [c0, cart, Fin.sum_univ_four] <;> norm_num

theorem code_dual (x : V6) (hx : ∀ g ∈ L, dot6 x (kap B ζ r g) = 0) : ∃ v ∈ L, kap B ζ r v = x := by
  set v := comb ζ r (fun p => ((x p.1).val : ℚ) * c0 p.2) with hv
  have hpv : ∀ q : Fin 6 × Fin 4, psi B ζ r v q = if q.2 = 0 then ((x q.1).val : ℚ) else 0 := by
    intro q
    simp only [psi, hv, B_comb_vv hz h.2.1 hr ho, mul_assoc, ← Finset.mul_sum, c0_cart]
    split_ifs <;> simp
  refine ⟨v, ?_, ?_⟩
  · rw [← h.2.2.2.2.1]
    intro g hg
    have hI := intPsi_of_mem h hz hr hg
    -- `5 B(v, g) = Σ_a xₐ (4z₀ + 3z₁ + 2z₂ + z₃)`
    set N : ℤ := ∑ a, ((x a).val : ℤ) * (4 * zof B ζ r g a 0 + 3 * zof B ζ r g a 1 +
      2 * zof B ζ r g a 2 + zof B ζ r g a 3) with hN
    have hBv : 5 * B v g = N := by
      rw [hv, B_comb_x, Fintype.sum_prod_type, hN]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Fin.sum_univ_four, c0, h.2.1.eq (vv ζ r _) g]
      have e := fun j => zof_eq hI a j
      simp only [psi] at e
      rw [← e 0, ← e 1, ← e 2, ← e 3]
      simp
      ring
    have hdvd : (5 : ℤ) ∣ N := by
      have h1 := hx g hg
      have h2 : N = 5 * ∑ a, ((x a).val : ℤ) * (zof B ζ r g a 0 + zof B ζ r g a 1 +
          zof B ζ r g a 2 + zof B ζ r g a 3) - ∑ a, ((x a).val : ℤ) * kint (zof B ζ r g a) := by
        rw [hN, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [kint]; ring
      rw [h2]
      refine Dvd.dvd.sub (dvd_mul_right _ _) ?_
      have key : ((∑ a, ((x a).val : ℤ) * kint (zof B ζ r g a) : ℤ) : ZMod 5) = 0 := by
        unfold dot6 at h1
        simp only [kap_eq] at h1
        push_cast
        simpa [ZMod.natCast_zmod_val] using h1
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 key
    obtain ⟨m, hm⟩ := hdvd
    refine Submodule.mem_one.mpr ⟨m, ?_⟩
    have : (5 : ℚ) * B v g = 5 * m := by rw [hBv, hm]; push_cast; ring
    simp only [algebraMap_int_eq, eq_intCast]
    linarith
  · funext a
    rw [kap_eq]
    have hz' : ∀ j, zof B ζ r v a j = if j = 0 then ((x a).val : ℤ) else 0 := by
      intro j
      simp only [zof, hpv]
      split_ifs
      · exact Int.floor_natCast _
      · exact Int.floor_zero
    have : kint (zof B ζ r v a) = ((x a).val : ℤ) := by
      simp only [kint, hz']; simp
    rw [this, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **The glue code is a Lagrangian.** -/
theorem code_lagr :
    Lagr (code B L ζ r fun _ hg => intPsi_of_mem h hz hr hg) := by
  constructor
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
    exact code_iso h hz hr ho hg hg'
  · intro x hx
    obtain ⟨v, hv, hvx⟩ := code_dual h hz hr ho x fun g hg => hx _ ⟨g, hg, rfl⟩
    exact ⟨v, hv, hvx⟩

/-- **Membership**: `g ∈ L` iff all `ψ(g)` are integers and `κ(g)` is in the code. -/
theorem mem_iff (g : E) :
    g ∈ L ↔ IntPsi B ζ r g ∧ kap B ζ r g ∈ code B L ζ r (fun _ hg => intPsi_of_mem h hz hr hg) := by
  constructor
  · intro hg; exact ⟨intPsi_of_mem h hz hr hg, g, hg, rfl⟩
  · rintro ⟨hI, g', hg', hk⟩
    have hI' := intPsi_of_mem h hz hr hg'
    set d := g + -g' with hd
    have hId : IntPsi B ζ r d := hI.add hI'.neg
    have hz0 : ∀ a, (5 : ℤ) ∣ kint (zof B ζ r d a) := fun a => by
      suffices hs : ((kint (zof B ζ r d a) : ℤ) : ZMod 5) = 0 by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 hs
      have := congrFun hk a
      rw [kap_eq, kap_eq] at this
      rw [hd, zof_add hI hI'.neg, zof_neg hI', kint_add, kint_neg]
      push_cast
      rw [this]; ring
    have hcoef : ∀ p : Fin 6 × Fin 4, ∃ m : ℤ,
        1 / 5 * ∑ i, (adjM p.2 i : ℚ) * psi B ζ r d (p.1, i) = m := by
      intro p
      obtain ⟨q, hq⟩ := adj_row (zof B ζ r d p.1) p.2
      obtain ⟨t, ht⟩ := hz0 p.1
      refine ⟨![-1, 3, 2, 1] p.2 * t + q, ?_⟩
      have e : ∑ i, (adjM p.2 i : ℚ) * psi B ζ r d (p.1, i) =
          (((adjM *ᵥ zof B ζ r d p.1) p.2 : ℤ) : ℚ) := by
        simp only [Matrix.mulVec, dotProduct]; push_cast
        exact Finset.sum_congr rfl fun i _ => by rw [zof_eq hId]
      rw [e, hq, ht]; push_cast; ring
    choose m hm using hcoef
    have hdL : d ∈ L := by
      rw [reconstruct h hz hr ho d]
      have : (fun p : Fin 6 × Fin 4 => 1 / 5 * ∑ i, (adjM p.2 i : ℚ) * psi B ζ r d (p.1, i)) =
          fun p => (m p : ℚ) := funext hm
      rw [this]
      exact comb_mem hz hr m
    have : g = g' + d := by rw [hd]; abel
    rw [this]; exact L.add_mem hg' hdL

end Lagr

/-! ### The model -/

/-- **Even unimodular rank 24 with roots and `ζ`: the explicit model.**  There are six orthogonal blocks `r_a`
and a signed permutation `(π, ε)` of `F₅⁶` such that `g ∈ L` iff all `ψ(g)_{a,j} = B(g, ζʲ r_a)` are integers
and `κ(g) = (εᵢ y_{π i})ᵢ` for some `y` in the graph of `AX` (glue of the Niemeier lattice `A₄⁶`), or in all
cases of `AE` (three copies of `E₈ ⊃ A₄ ⊕ A₄`). -/
theorem roots_model (h : PositiveEvenUnimodular B L 24) (hne : Nonempty (Root B L))
    (hz : IsZeta B L ζ) :
    ∃ r : Fin 6 → E, (∀ a, IsBlock B L ζ (r a)) ∧ Orth B ζ r ∧
      ∃ (π : Fin 6 → Fin 6) (ε : Fin 6 → ZMod 5), Function.Injective π ∧ Sign ε ∧
        ((∀ g, g ∈ L ↔ IntPsi B ζ r g ∧ ∃ y, rl π ε y = kap B ζ r g ∧ InGraph AX y) ∨
         (∀ g, g ∈ L ↔ IntPsi B ζ r g ∧ ∃ y, rl π ε y = kap B ζ r g ∧ InGraph AE y)) := by
  obtain ⟨r, hr, ho⟩ := exists_blocks h hne hz 6 le_rfl
  obtain ⟨π, ε, hπ, hε, hM⟩ := classify (code_lagr h hz hr ho)
  refine ⟨r, hr, ho, π, ε, hπ, hε, ?_⟩
  have key : ∀ M : Fin 3 → Fin 3 → ZMod 5,
      (∀ y, rl π ε y ∈ code B L ζ r (fun _ hg => intPsi_of_mem h hz hr hg) ↔ InGraph M y) →
      ∀ g, g ∈ L ↔ IntPsi B ζ r g ∧ ∃ y, rl π ε y = kap B ζ r g ∧ InGraph M y := by
    intro M hMy g
    rw [mem_iff h hz hr ho]
    refine and_congr_right fun _ => ⟨fun hk => ?_, fun ⟨y, hy, hyM⟩ => ?_⟩
    · obtain ⟨y, hy⟩ := rl_surjective hπ hε (kap B ζ r g)
      exact ⟨y, hy, (hMy y).1 (hy ▸ hk)⟩
    · rw [← hy]; exact (hMy y).2 hyM
  rcases hM with hM | hM
  · exact Or.inl (key _ hM)
  · exact Or.inr (key _ hM)

end SRG88O5O11.BlockGlue
