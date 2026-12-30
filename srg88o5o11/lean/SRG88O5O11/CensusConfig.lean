import SRG88O5O11.CensusDiscriminant
import SRG88O5O11.OrbitForm
import SRG88O5O11.Trace

/-!
# The configuration of an automorphism of order 5 in the census lattice

For a labelling of the vertices by `Fin 3 ⊕ (Fin 17 × ZMod 5)` (`OrbitForm.exists_equiv`: three fixed
vertices `fx i`, seventeen orbits `orbS t` of length 5) the census lattice contains

* `avec i = S e_{fx i}`, the vectors of the fixed vertices, and
* `uvec t = S 1_{orbS t}`, the orbit sums of the moving orbits,

and the space contains `w` (`Census.wvec`).  This file computes their inner products:

* `form_avec_avec`: `⟨a_i, a_j⟩ = T (fx i) (fx j)` (4, 0 or 1);
* `form_avec_uvec`: `⟨a_i, u_t⟩ = 5 − (number of neighbours of fx i in orbS t)`;
* `form_uvec_uvec`: `⟨u_s, u_t⟩ = 15 [s = t] − 5 q + 25`, `q` the number of neighbours of a vertex
  of `orbS s` in `orbS t` (the entry of the orbit matrix);
* `form_wvec_avec`, `form_wvec_uvec`: `⟨w, a_i⟩ = 1`, `⟨w, u_t⟩ = 5`;
* `sum_avec_add_sum_uvec`: `Σ a_i + Σ u_t = 64 w`.

So the orbit matrix is read off from the inner products of the configuration
`(4w, a_1, a_2, a_3, u_1, …, u_17)`.
-/

namespace SRG88O5O11.Census

open Finset Matrix
open LinearMap (BilinForm)

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-! ### The vector of an invariant set of vertices -/

/-- The integer indicator function of a set of vertices. -/
def indZ (S : Finset (Fin 88)) : Fin 88 → ℤ := fun y => if y ∈ S then 1 else 0

theorem castVec_indZ (S : Finset (Fin 88)) : castVec (indZ S) = indVec S := by
  funext y
  rw [castVec_apply]
  unfold indZ indVec
  split_ifs <;> simp

section SetVec

variable (σ : G ≃g G)

/-- The vector `S · 1_X` of a set `X` of vertices that is invariant under `σ`. -/
def setVec (X : Finset (Fin 88)) (hX : ∀ y, σ y ∈ X ↔ y ∈ X) : Space σ :=
  toSpace σ ⟨indZ X, fun y => by simp only [indZ, hX y]⟩

theorem setVec_val (X : Finset (Fin 88)) (hX : ∀ y, σ y ∈ X ↔ y ∈ X) :
    (setVec σ X hX).val = (censusRoot G).mulVec (indVec X) := by
  change (censusRoot G).mulVec (castVec (indZ X)) = _
  rw [castVec_indZ]

theorem setVec_mem (X : Finset (Fin 88)) (hX : ∀ y, σ y ∈ X ↔ y ∈ X) :
    setVec σ X hX ∈ lattice σ := ⟨_, rfl⟩

/-- The inner product of the vectors of two invariant sets. -/
theorem form_setVec (hG : IsSRG88 G) (X Y : Finset (Fin 88)) (hX : ∀ y, σ y ∈ X ↔ y ∈ X)
    (hY : ∀ y, σ y ∈ Y ↔ y ∈ Y) :
    form σ (setVec σ X hX) (setVec σ Y hY) = ((∑ x ∈ X, ∑ y ∈ Y, censusForm G x y : ℤ) : ℚ) := by
  rw [form_apply, setVec_val, setVec_val, orbitVec_dot hG]

/-- For a constant number `q` of neighbours:
`⟨S 1_X, S 1_Y⟩ = 3 |X ∩ Y| − |X| q + |X| |Y|`. -/
theorem form_setVec_of_const (hG : IsSRG88 G) (X Y : Finset (Fin 88))
    (hX : ∀ y, σ y ∈ X ↔ y ∈ X) (hY : ∀ y, σ y ∈ Y ↔ y ∈ Y) (q : ℕ)
    (h : ∀ x ∈ X, nbrIn G Y x = q) :
    form σ (setVec σ X hX) (setVec σ Y hY) =
      3 * ((X ∩ Y).card : ℚ) - (X.card : ℚ) * (q : ℚ) + (X.card : ℚ) * (Y.card : ℚ) := by
  rw [form_apply, setVec_val, setVec_val, orbitVec_dot_of_const hG X Y q h]

/-- `⟨w, S 1_X⟩ = |X|`. -/
theorem form_wvec_setVec (hG : IsSRG88 G) (X : Finset (Fin 88)) (hX : ∀ y, σ y ∈ X ↔ y ∈ X) :
    form σ (wvec hG σ) (setVec σ X hX) = (X.card : ℚ) := by
  rw [form_wvec, setVec_val, sum_censusRoot_mulVec hG]
  have h : ∑ y, indVec X y = (X.card : ℚ) := by
    simp [indVec]
  rw [h]
  ring

end SetVec

/-! ### The labelling of the vertices -/

/-- A labelling of the vertices: three fixed vertices and seventeen orbits of length 5. -/
structure Labelling (σ : G ≃g G) where
  e : Fin 3 ⊕ (Fin 17 × ZMod 5) ≃ Fin 88
  fix : ∀ f, σ (e (Sum.inl f)) = e (Sum.inl f)
  shift : ∀ t a, σ (e (Sum.inr (t, a))) = e (Sum.inr (t, a + 1))

omit [DecidableRel G.Adj] in
/-- An automorphism of order 5 with three fixed vertices has a labelling. -/
theorem exists_labelling (σ : G ≃g G) (hord : orderOf σ = 5) (hphi : phi σ = 3) :
    Nonempty (Labelling σ) := by
  obtain ⟨e, h1, h2⟩ := OrbitForm.exists_equiv σ Nat.prime_five hord hphi (m := 17) (by norm_num)
  exact ⟨⟨e, h1, h2⟩⟩

namespace Labelling

variable {σ : G ≃g G} (L : Labelling σ)

/-- The fixed vertices. -/
def fx (i : Fin 3) : Fin 88 := L.e (Sum.inl i)

/-- The vertices of the moving orbits. -/
def pt (t : Fin 17) (a : ZMod 5) : Fin 88 := L.e (Sum.inr (t, a))

/-- The moving orbits. -/
def orbS (t : Fin 17) : Finset (Fin 88) := Finset.univ.image (L.pt t)

omit [DecidableRel G.Adj] in
theorem pt_injective (t : Fin 17) : Function.Injective (L.pt t) := by
  intro a b h
  have h1 := L.e.injective h
  simpa using h1

omit [DecidableRel G.Adj] in
theorem card_orbS (t : Fin 17) : (L.orbS t).card = 5 := by
  rw [orbS, Finset.card_image_of_injective _ (L.pt_injective t), Finset.card_univ, ZMod.card]

omit [DecidableRel G.Adj] in
theorem pt_mem (t : Fin 17) (a : ZMod 5) : L.pt t a ∈ L.orbS t :=
  Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩

omit [DecidableRel G.Adj] in
theorem apply_pt (t : Fin 17) (a : ZMod 5) : σ (L.pt t a) = L.pt t (a + 1) := L.shift t a

omit [DecidableRel G.Adj] in
theorem apply_fx (i : Fin 3) : σ (L.fx i) = L.fx i := L.fix i

omit [DecidableRel G.Adj] in
/-- The orbits are invariant under `σ`. -/
theorem orbS_inv (t : Fin 17) (y : Fin 88) : σ y ∈ L.orbS t ↔ y ∈ L.orbS t := by
  constructor
  · intro h
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
    have h1 : σ (L.pt t (a - 1)) = σ y := by
      rw [L.apply_pt, sub_add_cancel, ha]
    rw [← σ.injective h1]
    exact L.pt_mem t (a - 1)
  · intro h
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
    rw [← ha, L.apply_pt]
    exact L.pt_mem t (a + 1)

omit [DecidableRel G.Adj] in
/-- The set of a fixed vertex is invariant under `σ`. -/
theorem single_inv (i : Fin 3) (y : Fin 88) :
    σ y ∈ ({L.fx i} : Finset (Fin 88)) ↔ y ∈ ({L.fx i} : Finset (Fin 88)) := by
  rw [Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · intro h
    apply σ.injective
    rw [h, L.apply_fx]
  · intro h
    rw [h, L.apply_fx]

omit [DecidableRel G.Adj] in
theorem fx_notMem_orbS (i : Fin 3) (t : Fin 17) : L.fx i ∉ L.orbS t := by
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp h
  have h1 := L.e.injective ha
  simp at h1

omit [DecidableRel G.Adj] in
theorem fx_injective : Function.Injective L.fx := by
  intro i j h
  have h1 := L.e.injective h
  simpa using h1

omit [DecidableRel G.Adj] in
/-- Different orbits are disjoint. -/
theorem orbS_inter (s t : Fin 17) (hst : s ≠ t) : L.orbS s ∩ L.orbS t = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hy
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hs
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp ht
  have h1 := L.e.injective (ha.trans hb.symm)
  simp only [Sum.inr.injEq, Prod.mk.injEq] at h1
  exact hst h1.1

/-- The vector of a fixed vertex. -/
def avec (i : Fin 3) : Space σ := setVec σ {L.fx i} (L.single_inv i)

/-- The sum of a moving orbit. -/
def uvec (t : Fin 17) : Space σ := setVec σ (L.orbS t) (L.orbS_inv t)

theorem avec_mem (i : Fin 3) : L.avec i ∈ lattice σ := setVec_mem σ _ _

theorem uvec_mem (t : Fin 17) : L.uvec t ∈ lattice σ := setVec_mem σ _ _

/-- `⟨a_i, a_j⟩ = T (fx i) (fx j)`. -/
theorem form_avec_avec (hG : IsSRG88 G) (i j : Fin 3) :
    form σ (L.avec i) (L.avec j) = (censusForm G (L.fx i) (L.fx j) : ℚ) := by
  rw [avec, avec, form_setVec σ hG]
  simp

/-- `⟨w, a_i⟩ = 1`. -/
theorem form_wvec_avec (hG : IsSRG88 G) (i : Fin 3) : form σ (wvec hG σ) (L.avec i) = 1 := by
  rw [avec, form_wvec_setVec σ hG]
  simp

/-- `⟨w, u_t⟩ = 5`. -/
theorem form_wvec_uvec (hG : IsSRG88 G) (t : Fin 17) : form σ (wvec hG σ) (L.uvec t) = 5 := by
  rw [uvec, form_wvec_setVec σ hG, L.card_orbS]
  norm_num

/-- The number of neighbours in an orbit is constant along an orbit. -/
theorem nbrIn_pt (s t : Fin 17) (a : ZMod 5) :
    nbrIn G (L.orbS t) (L.pt s a) = nbrIn G (L.orbS t) (L.pt s 0) := by
  have key : ∀ k : ℕ, nbrIn G (L.orbS t) (L.pt s (k : ZMod 5)) = nbrIn G (L.orbS t) (L.pt s 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← L.apply_pt, nbrIn_apply σ (L.orbS_inv t), ih]
  have h := key a.val
  rwa [ZMod.natCast_zmod_val] at h

/-- **`⟨u_s, u_t⟩ = 15 [s = t] − 5 q + 25`**, `q` the number of neighbours of a vertex of the orbit
`s` in the orbit `t`. -/
theorem form_uvec_uvec (hG : IsSRG88 G) (s t : Fin 17) :
    form σ (L.uvec s) (L.uvec t) =
      (if s = t then 15 else 0) - 5 * (nbrIn G (L.orbS t) (L.pt s 0) : ℚ) + 25 := by
  have hconst : ∀ x ∈ L.orbS s, nbrIn G (L.orbS t) x = nbrIn G (L.orbS t) (L.pt s 0) := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact L.nbrIn_pt s t a
  rw [uvec, uvec, form_setVec_of_const σ hG _ _ _ _ _ hconst, L.card_orbS, L.card_orbS]
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, Finset.inter_self, L.card_orbS]
    push_cast
    ring
  · rw [ite_eq_right hst, L.orbS_inter s t hst]
    simp
    ring

/-- **`⟨a_i, u_t⟩ = 5 − (number of neighbours of the fixed vertex in the orbit)`.** -/
theorem form_avec_uvec (hG : IsSRG88 G) (i : Fin 3) (t : Fin 17) :
    form σ (L.avec i) (L.uvec t) = 5 - (nbrIn G (L.orbS t) (L.fx i) : ℚ) := by
  have hconst : ∀ x ∈ ({L.fx i} : Finset (Fin 88)), nbrIn G (L.orbS t) x =
      nbrIn G (L.orbS t) (L.fx i) := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
  have hint : ({L.fx i} : Finset (Fin 88)) ∩ L.orbS t = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hy
    rw [Finset.mem_singleton.mp h1] at h2
    exact L.fx_notMem_orbS i t h2
  rw [avec, uvec, form_setVec_of_const σ hG _ _ _ _ _ hconst, hint, L.card_orbS]
  simp
  ring

/-! ### Sums over all vertices -/

omit [DecidableRel G.Adj] in
/-- A sum over the vertices, split into the fixed vertices and the orbits. -/
theorem sum_split (g : Fin 88 → ℚ) :
    ∑ y, g y = ∑ i, g (L.fx i) + ∑ t, ∑ y ∈ L.orbS t, g y := by
  rw [← Equiv.sum_comp L.e g, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [orbS, Finset.sum_image fun a _ b _ h => L.pt_injective t h]
  rfl

theorem mulVec_indVec (X : Finset (Fin 88)) (z : Fin 88) :
    (censusRoot G).mulVec (indVec X) z = ∑ y ∈ X, censusRoot G z y := by
  simp only [Matrix.mulVec, dotProduct, indVec, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The rows of `S` sum to 8. -/
theorem sum_censusRoot_row (hG : IsSRG88 G) (z : Fin 88) : ∑ y, censusRoot G z y = 8 := by
  have hr : (∑ y, (censusForm G z y : ℚ)) = 64 := by
    exact_mod_cast sum_censusForm_row hG z
  have e : ∀ y, censusRoot G z y = (censusForm G z y : ℚ) * (11 / 33) - 5 / 33 * 1 := by
    intro y
    rw [censusRoot_apply]
    ring
  have h88 : ∑ _y : Fin 88, (1 : ℚ) = 88 := by simp
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hr, h88]
  norm_num

/-- **`Σ a_i + Σ u_t = 64 w`.** -/
theorem sum_avec_add_sum_uvec (hG : IsSRG88 G) :
    ∑ i, L.avec i + ∑ t, L.uvec t = (64 : ℤ) • wvec hG σ := by
  apply Subtype.ext
  funext z
  have h1 : (∑ i, L.avec i + ∑ t, L.uvec t).val z =
      ∑ i, (L.avec i).val z + ∑ t, (L.uvec t).val z := by
    rw [Submodule.coe_add, Pi.add_apply, Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply,
      Finset.sum_apply]
  have h2 : ∀ i, (L.avec i).val z = ∑ y ∈ ({L.fx i} : Finset (Fin 88)), censusRoot G z y := by
    intro i
    rw [avec, setVec_val, mulVec_indVec]
  have h3 : ∀ t, (L.uvec t).val z = ∑ y ∈ L.orbS t, censusRoot G z y := by
    intro t
    rw [uvec, setVec_val, mulVec_indVec]
  rw [h1, zsmul_val, wvec_val]
  simp only [h2, h3, Finset.sum_singleton]
  rw [← L.sum_split (fun y => censusRoot G z y), sum_censusRoot_row hG]
  norm_num

/-! ### The frame identity -/

/-- The inner product of the vector of an invariant set with `x = S c`. -/
theorem form_setVec_root (hG : IsSRG88 G) (X : Finset (Fin 88)) (hX : ∀ y, σ y ∈ X ↔ y ∈ X)
    (x : Space σ) (c : Fin 88 → ℚ) (hx : x.val = (censusRoot G).mulVec c) :
    form σ (setVec σ X hX) x = ∑ y ∈ X, formVec G c y := by
  rw [form_apply, setVec_val, hx, censusRoot_dot hG]
  simp only [indVec, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **The frame identity**:
`Σ ⟨a_i, x⟩² + (1/5) Σ ⟨u_t, x⟩² = 9 ⟨x, x⟩ + 40 ⟨w, x⟩²` for every `x` in the space. -/
theorem frame (hG : IsSRG88 G) (x : Space σ) :
    ∑ i, (form σ (L.avec i) x) ^ 2 + 1 / 5 * ∑ t, (form σ (L.uvec t) x) ^ 2 =
      9 * form σ x x + 40 * (form σ (wvec hG σ) x) ^ 2 := by
  obtain ⟨c, hc, hxc⟩ := Submodule.mem_map.mp x.property
  have hx : x.val = (censusRoot G).mulVec c := hxc.symm
  have hinv : ∀ z, formVec G c (σ z) = formVec G c z := formVec_map σ c hc
  -- the pairings
  have ha : ∀ i, form σ (L.avec i) x = formVec G c (L.fx i) := by
    intro i
    rw [avec, form_setVec_root hG _ _ x c hx, Finset.sum_singleton]
  have hpt : ∀ (t : Fin 17) (a : ZMod 5), formVec G c (L.pt t a) = formVec G c (L.pt t 0) := by
    intro t a
    have key : ∀ k : ℕ, formVec G c (L.pt t (k : ZMod 5)) = formVec G c (L.pt t 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, ← L.apply_pt, hinv, ih]
    have h := key a.val
    rwa [ZMod.natCast_zmod_val] at h
  have hconst : ∀ (t : Fin 17), ∀ y ∈ L.orbS t, formVec G c y = formVec G c (L.pt t 0) := by
    intro t y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    exact hpt t a
  have hu : ∀ t, form σ (L.uvec t) x = 5 * formVec G c (L.pt t 0) := by
    intro t
    rw [uvec, form_setVec_root hG _ _ x c hx, Finset.sum_congr rfl (hconst t), Finset.sum_const,
      L.card_orbS]
    simp
  have husq : ∀ t, 1 / 5 * (form σ (L.uvec t) x) ^ 2 = ∑ y ∈ L.orbS t, formVec G c y ^ 2 := by
    intro t
    rw [hu t, Finset.sum_congr rfl fun y hy => by rw [hconst t y hy], Finset.sum_const, L.card_orbS]
    simp
    ring
  -- the left side is the sum of the squares of `T c`
  have hleft : ∑ i, (form σ (L.avec i) x) ^ 2 + 1 / 5 * ∑ t, (form σ (L.uvec t) x) ^ 2 =
      ∑ y, formVec G c y ^ 2 := by
    rw [L.sum_split (fun y => formVec G c y ^ 2), Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [ha i]
    · exact Finset.sum_congr rfl fun t _ => husq t
  -- the right side
  have hxx : form σ x x = ∑ y, c y * formVec G c y := by
    rw [form_apply, hx, censusRoot_dot hG]
  have hwx : form σ (wvec hG σ) x = ∑ y, c y := by
    rw [form_wvec, hx, sum_censusRoot_mulVec hG]
    ring
  have hsq : ∑ y, formVec G c y ^ 2 = ∑ y, c y * formVec G (formVec G c) y := by
    have e1 : ∀ y, formVec G c y ^ 2 = ∑ z, formVec G c y * ((censusForm G y z : ℚ) * c z) := by
      intro y
      rw [sq, ← Finset.mul_sum]
      rfl
    have e2 : ∀ z, c z * formVec G (formVec G c) z =
        ∑ y, formVec G c y * ((censusForm G y z : ℚ) * c z) := by
      intro z
      rw [formVec_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [(censusForm_isSymm G).apply y z]
      ring
    simp only [e1, e2]
    exact Finset.sum_comm
  rw [hleft, hsq, hxx, hwx]
  simp only [formVec_formVec hG]
  have e3 : ∀ y, c y * (9 * formVec G c y + 40 * ∑ z, c z) =
      9 * (c y * formVec G c y) + 40 * (c y * ∑ z, c z) := fun y => by ring
  simp only [e3]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-! ### The possible values of the inner products -/

omit [DecidableRel G.Adj] in
theorem pow_apply_pt (t : Fin 17) (a : ZMod 5) (k : ℕ) : (σ ^ k) (L.pt t a) = L.pt t (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', RelIso.coe_mul, Function.comp_apply, ih, L.apply_pt, Nat.cast_succ, add_assoc]

omit [DecidableRel G.Adj] in
/-- Adjacency of a fixed vertex with the vertices of an orbit does not depend on the vertex. -/
theorem adj_fx_pt (i : Fin 3) (t : Fin 17) (a : ZMod 5) :
    G.Adj (L.fx i) (L.pt t a) ↔ G.Adj (L.fx i) (L.pt t 0) := by
  have h := (σ ^ a.val).map_rel_iff (a := L.fx i) (b := L.pt t 0)
  rw [L.pow_apply_pt, pow_apply_eq_self σ (L.apply_fx i), ZMod.natCast_zmod_val, zero_add] at h
  exact h

/-- A fixed vertex is adjacent to all or to none of the vertices of an orbit. -/
theorem nbrIn_fx (i : Fin 3) (t : Fin 17) :
    nbrIn G (L.orbS t) (L.fx i) = if G.Adj (L.fx i) (L.pt t 0) then 5 else 0 := by
  unfold nbrIn
  rw [orbS, Finset.sum_image fun a _ b _ h => L.pt_injective t h]
  simp only [L.adj_fx_pt i t]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  split_ifs <;> simp

/-- **`⟨a_i, u_t⟩` is 0 or 5.** -/
theorem form_avec_uvec_cases (hG : IsSRG88 G) (i : Fin 3) (t : Fin 17) :
    form σ (L.avec i) (L.uvec t) = 0 ∨ form σ (L.avec i) (L.uvec t) = 5 := by
  rw [L.form_avec_uvec hG, L.nbrIn_fx]
  split_ifs
  · left
    norm_num
  · right
    norm_num

omit [DecidableRel G.Adj] in
/-- Adjacency inside an orbit is invariant under the shift. -/
theorem adj_pt_pt (t : Fin 17) (a b : ZMod 5) (k : ℕ) :
    G.Adj (L.pt t (a + k)) (L.pt t (b + k)) ↔ G.Adj (L.pt t a) (L.pt t b) := by
  have h := (σ ^ k).map_rel_iff (a := L.pt t a) (b := L.pt t b)
  rw [L.pow_apply_pt, L.pow_apply_pt] at h
  exact h

/-- **A vertex has 0 or 2 neighbours in its own orbit.** -/
theorem nbrIn_self_cases (hG : IsSRG88 G) (hord : orderOf σ = 5) (t : Fin 17) :
    nbrIn G (L.orbS t) (L.pt t 0) = 0 ∨ nbrIn G (L.orbS t) (L.pt t 0) = 2 := by
  have hmoved : σ (L.pt t 0) ≠ L.pt t 0 := by
    rw [L.apply_pt]
    intro h
    have h1 := L.pt_injective t h
    exact absurd h1 (by decide)
  have hnot := not_adj_and_adj_of_orderOf_eq_five hG σ hord hmoved
  have hs1 : σ (L.pt t 0) = L.pt t 1 := by rw [L.apply_pt, zero_add]
  have hs2 : (σ ^ 2) (L.pt t 0) = L.pt t 2 := by
    rw [L.pow_apply_pt, zero_add]
    rfl
  rw [hs1, hs2] at hnot
  -- the four other vertices of the orbit
  have h4 : G.Adj (L.pt t 0) (L.pt t 4) ↔ G.Adj (L.pt t 0) (L.pt t 1) := by
    have h := L.adj_pt_pt t 0 4 1
    have e1 : ((0 : ZMod 5) + (1 : ℕ)) = 1 := by decide
    have e2 : ((4 : ZMod 5) + (1 : ℕ)) = 0 := by decide
    rw [e1, e2] at h
    rw [← h]
    exact G.adj_comm _ _
  have h3 : G.Adj (L.pt t 0) (L.pt t 3) ↔ G.Adj (L.pt t 0) (L.pt t 2) := by
    have h := L.adj_pt_pt t 0 3 2
    have e1 : ((0 : ZMod 5) + (2 : ℕ)) = 2 := by decide
    have e2 : ((3 : ZMod 5) + (2 : ℕ)) = 0 := by decide
    rw [e1, e2] at h
    rw [← h]
    exact G.adj_comm _ _
  have hsum : nbrIn G (L.orbS t) (L.pt t 0) =
      (if G.Adj (L.pt t 0) (L.pt t 0) then 1 else 0) + (if G.Adj (L.pt t 0) (L.pt t 1) then 1 else 0)
        + (if G.Adj (L.pt t 0) (L.pt t 2) then 1 else 0) + (if G.Adj (L.pt t 0) (L.pt t 3) then 1 else 0)
        + (if G.Adj (L.pt t 0) (L.pt t 4) then 1 else 0) := by
    unfold nbrIn
    rw [orbS, Finset.sum_image fun a _ b _ h => L.pt_injective t h]
    exact Fin.sum_univ_five (fun x : Fin 5 => if G.Adj (L.pt t 0) (L.pt t x) then 1 else 0)
  have h0 : ¬G.Adj (L.pt t 0) (L.pt t 0) := G.irrefl
  rw [hsum, ite_eq_right h0]
  simp only [h3, h4]
  by_cases p1 : G.Adj (L.pt t 0) (L.pt t 1) <;> by_cases p2 : G.Adj (L.pt t 0) (L.pt t 2)
  · exact absurd ⟨p1, p2⟩ hnot
  · right
    simp [p1, p2]
  · right
    simp [p1, p2]
  · left
    simp [p1, p2]

/-- **The norm of an orbit sum is 40 or 30.** -/
theorem form_uvec_self_cases (hG : IsSRG88 G) (hord : orderOf σ = 5) (t : Fin 17) :
    form σ (L.uvec t) (L.uvec t) = 40 ∨ form σ (L.uvec t) (L.uvec t) = 30 := by
  rw [L.form_uvec_uvec hG, ite_eq_left rfl]
  rcases L.nbrIn_self_cases hG hord t with h | h
  · left
    rw [h]
    norm_num
  · right
    rw [h]
    norm_num

/-- **`⟨u_s, u_t⟩ ∈ {0, 5, …, 25}` for different orbits.** -/
theorem form_uvec_uvec_cases (hG : IsSRG88 G) (s t : Fin 17) (hst : s ≠ t) :
    ∃ k : ℕ, k ≤ 5 ∧ form σ (L.uvec s) (L.uvec t) = 5 * (k : ℚ) := by
  have hle : nbrIn G (L.orbS t) (L.pt s 0) ≤ 5 := by
    unfold nbrIn
    calc ∑ c ∈ L.orbS t, (if G.Adj (L.pt s 0) c then 1 else 0)
        ≤ ∑ _c ∈ L.orbS t, 1 := Finset.sum_le_sum fun c _ => by split_ifs <;> omega
      _ = 5 := by rw [Finset.sum_const, L.card_orbS]; rfl
  refine ⟨5 - nbrIn G (L.orbS t) (L.pt s 0), by omega, ?_⟩
  rw [L.form_uvec_uvec hG, ite_eq_right hst, Nat.cast_sub hle]
  push_cast
  ring

/-! ### The fixed vertices form a triangle -/

/-- **The vectors of different fixed vertices are orthogonal** (the fixed vertices are pairwise
adjacent).  From the frame identity at `x = a_i`: `16 + k + 5n = 76`, where `k ≤ 2` counts the fixed
vertices not adjacent to `fx i` and `n` the orbits not adjacent to it; so `k = 0`. -/
theorem form_avec_avec_of_ne (hG : IsSRG88 G) {i j : Fin 3} (hij : j ≠ i) :
    form σ (L.avec j) (L.avec i) = 0 := by
  have hf := L.frame hG (L.avec i)
  have hii : form σ (L.avec i) (L.avec i) = 4 := by
    rw [L.form_avec_avec hG, censusForm_apply, ite_eq_left rfl]
    norm_num
  rw [hii, L.form_wvec_avec hG] at hf
  -- the orbit part
  have hu : ∀ t, (form σ (L.uvec t) (L.avec i)) ^ 2 =
      if form σ (L.avec i) (L.uvec t) = 5 then 25 else 0 := by
    intro t
    rw [(form_symm σ).eq]
    rcases L.form_avec_uvec_cases hG i t with h | h
    · rw [h, ite_eq_right (by norm_num)]
      norm_num
    · rw [h, ite_eq_left rfl]
      norm_num
  have hsumu : ∑ t, (form σ (L.uvec t) (L.avec i)) ^ 2 =
      25 * ((Finset.univ.filter fun t => form σ (L.avec i) (L.uvec t) = 5).card : ℚ) := by
    simp only [hu]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  -- the fixed part
  have hε : ∀ k, k ≠ i → (form σ (L.avec k) (L.avec i)) ^ 2 =
      if form σ (L.avec k) (L.avec i) = 1 then 1 else 0 := by
    intro k hk
    rw [L.form_avec_avec hG, censusForm_apply, ite_eq_right (fun h => hk (L.fx_injective h))]
    by_cases hadj : G.Adj (L.fx k) (L.fx i)
    · rw [ite_eq_left hadj]
      simp
    · rw [ite_eq_right hadj]
      simp
  have hsuma : ∑ k, (form σ (L.avec k) (L.avec i)) ^ 2 = 16 +
      (((Finset.univ.erase i).filter fun k => form σ (L.avec k) (L.avec i) = 1).card : ℚ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hii]
    have h1 : ∑ k ∈ Finset.univ.erase i, (form σ (L.avec k) (L.avec i)) ^ 2 =
        ∑ k ∈ Finset.univ.erase i, if form σ (L.avec k) (L.avec i) = 1 then (1 : ℚ) else 0 :=
      Finset.sum_congr rfl fun k hk => hε k (Finset.ne_of_mem_erase hk)
    rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    norm_num
  rw [hsuma, hsumu] at hf
  have hle : ((Finset.univ.erase i).filter fun k => form σ (L.avec k) (L.avec i) = 1).card ≤ 2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hnat : ((Finset.univ.erase i).filter fun k => form σ (L.avec k) (L.avec i) = 1).card +
      5 * (Finset.univ.filter fun t => form σ (L.avec i) (L.uvec t) = 5).card = 60 := by
    have h2 : ((((Finset.univ.erase i).filter fun k => form σ (L.avec k) (L.avec i) = 1).card +
        5 * (Finset.univ.filter fun t => form σ (L.avec i) (L.uvec t) = 5).card : ℕ) : ℚ) = 60 := by
      push_cast
      linarith
    exact_mod_cast h2
  have hzero : ((Finset.univ.erase i).filter fun k => form σ (L.avec k) (L.avec i) = 1).card = 0 := by
    omega
  have hempty := Finset.card_eq_zero.mp hzero
  have hne1 : form σ (L.avec j) (L.avec i) ≠ 1 := by
    intro h
    have hmem : j ∈ (Finset.univ.erase i).filter fun k => form σ (L.avec k) (L.avec i) = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩, h⟩
    rw [hempty] at hmem
    exact absurd hmem (Finset.notMem_empty j)
  rw [L.form_avec_avec hG, censusForm_apply, ite_eq_right (fun h => hij (L.fx_injective h))] at hne1 ⊢
  split_ifs with hadj
  · norm_num
  · rw [ite_eq_right hadj] at hne1
    exact absurd (by norm_num) hne1

/-- `⟨a_i, a_j⟩ = 4 [i = j]`. -/
theorem form_avec_avec_eq (hG : IsSRG88 G) (i j : Fin 3) :
    form σ (L.avec i) (L.avec j) = if i = j then 4 else 0 := by
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, L.form_avec_avec hG, censusForm_apply, ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right h]
    exact L.form_avec_avec_of_ne hG h

/-- **The norms of the orbit vectors add up to 620**: the trace of the frame identity on the space
of dimension 9 (`12 + (1/5) Σ ⟨u_t, u_t⟩ − 40 · 11/8 = 9 · 9`).  So six orbit vectors have norm 30
and eleven have norm 40. -/
theorem sum_form_uvec_self (hG : IsSRG88 G) (hord : orderOf σ = 5) :
    ∑ t, form σ (L.uvec t) (L.uvec t) = 620 := by
  have htr := trace_identity (form σ) (form_nondegenerate σ) (fun x y => (form_symm σ).eq x y)
    (Sum.elim (fun i => L.avec i) (Sum.elim (fun t => L.uvec t) (fun _ : Unit => wvec hG σ)))
    (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1 / 5) (fun _ => -40))) 9 (by
      intro x
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, one_mul, Finset.univ_unique, Finset.sum_singleton]
      have h1 := L.frame hG x
      rw [← Finset.mul_sum]
      linarith)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, finrank_space hG σ hord] at htr
  simp only [Sum.elim_inl, Sum.elim_inr, one_mul, Finset.univ_unique, Finset.sum_singleton,
    L.form_avec_avec_eq hG, ite_true, form_wvec_wvec hG σ] at htr
  rw [← Finset.mul_sum] at htr
  have h3 : ∑ _i : Fin 3, (4 : ℚ) = 12 := by
    simp
    norm_num
  rw [h3] at htr
  push_cast at htr
  linarith

end Labelling

end SRG88O5O11.Census
