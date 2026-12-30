import SRG88O5O11.LeechPairSpec
import SRG88O5O11.BlockCanon

/-!
# The Leech lattice with `ζ`: the structural normalisation

Setting: `N` with six orthogonal blocks `r` and the canonical model `g ∈ N ↔ ψ(g) ∈ ℤ²⁴ ∧ κ(g) ∈ graph M`.

Part 1 (this section): `vecOf ψ` (the vector with coordinates `ψ`), the code generators `gen M i` and the glue
vectors `ωᵢ = vecOf (gen M i · e₀)`, and the decomposition (`decomp`): every `g ∈ N` is
`Σᵢ yᵢ ωᵢ + Σ c_{a,j} ζʲ r_a` with `yᵢ = κ(g)ᵢ` and integers `c`.
-/

namespace SRG88O5O11.LeechStruct

open LinearMap (BilinForm)
open Matrix
open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.GlueCode SRG88O5O11.BlockGlue

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E} {N : Submodule ℤ E}
  {ζ : E ≃ₗ[ℚ] E}

/-- The vector with coordinates `ψ`. -/
def vecOf (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (ψ : Fin 6 × Fin 4 → ℚ) : E :=
  comb ζ r (fun p => 1 / 5 * ∑ i, (adjM p.2 i : ℚ) * ψ (p.1, i))

/-- The code generators `(eᵢ, M row i)`. -/
def gen (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) : V6 :=
  fun a => if h : (a : ℕ) < 3 then (if (a : ℕ) = i then 1 else 0) else M i ⟨a - 3, by omega⟩

/-- `ψ(ωᵢ)`: `gen M i a` at `j = 0`. -/
def omPsi (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) (p : Fin 6 × Fin 4) : ℚ :=
  if p.2 = 0 then ((gen M i p.1).val : ℚ) else 0

/-- The glue vectors. -/
def om (ζ : E ≃ₗ[ℚ] E) (r : Fin 6 → E) (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) : E :=
  vecOf ζ r (omPsi M i)

theorem gen_lo (M : Fin 3 → Fin 3 → ZMod 5) (i l : Fin 3) : gen M i (lo l) = if l = i then 1 else 0 := by
  have h3 : ((lo l : Fin 6) : ℕ) < 3 := l.2
  have hval : ((lo l : Fin 6) : ℕ) = l := rfl
  rw [gen, dite_eq_left h3, hval]
  by_cases h : l = i
  · subst h; simp
  · rw [ite_eq_right (fun e => h (Fin.ext e)), ite_eq_right h]

theorem gen_hi (M : Fin 3 → Fin 3 → ZMod 5) (i k : Fin 3) : gen M i (hi k) = M i k := by
  have h3 : ¬ ((hi k : Fin 6) : ℕ) < 3 := by simp [hi]
  rw [gen, dite_eq_right h3]
  congr 1

theorem gen_graph (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) : InGraph M (gen M i) := by
  intro k
  rw [gen_hi]
  simp only [gen_lo, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A graph word is the combination of the generators with its first three coordinates. -/
theorem graph_eq {M : Fin 3 → Fin 3 → ZMod 5} {x : V6} (hx : InGraph M x) :
    x = ∑ i, x (lo i) • gen M i := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases ha : (a : ℕ) < 3
  · have : a = lo ⟨a, ha⟩ := rfl
    rw [this]
    simp only [gen_lo, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · have : a = hi ⟨a - 3, by omega⟩ := by ext; simp [hi]; omega
    rw [this, hx]
    simp only [gen_hi]

section Model

variable (hN : PositiveEvenUnimodular B N 24) (hz : IsZeta B N ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)
include hN hz hr ho

theorem psi_vecOf (ψ : Fin 6 × Fin 4 → ℚ) : psi B ζ r (vecOf ζ r ψ) = ψ := by
  funext q
  simp only [psi, vecOf]
  rw [B_comb_vv hz hN.2.1 hr ho]
  exact adjM_cart (fun i => ψ (q.1, i)) q.2

theorem eq_of_psi {g g' : E} (h : psi B ζ r g = psi B ζ r g') : g = g' := by
  rw [reconstruct hN hz hr ho g, reconstruct hN hz hr ho g', h]

theorem om_psi (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) :
    psi B ζ r (om ζ r M i) = omPsi M i := psi_vecOf hN hz hr ho _

theorem om_int (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) : IntPsi B ζ r (om ζ r M i) := by
  intro p
  rw [om_psi hN hz hr ho]
  simp only [omPsi]
  split_ifs
  · exact ⟨(gen M i p.1).val, by push_cast; rfl⟩
  · exact ⟨0, by simp⟩

theorem om_kap (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) :
    kap B ζ r (om ζ r M i) = gen M i := by
  funext a
  rw [kap_eq]
  have hz' : ∀ j, zof B ζ r (om ζ r M i) a j = if j = 0 then ((gen M i a).val : ℤ) else 0 := by
    intro j
    simp only [zof]
    rw [om_psi hN hz hr ho]
    simp only [omPsi]
    split_ifs
    · exact Int.floor_natCast _
    · exact Int.floor_zero
  have : kint (zof B ζ r (om ζ r M i) a) = ((gen M i a).val : ℤ) := by
    simp only [kint, hz']; simp
  rw [this, Int.cast_natCast, ZMod.natCast_zmod_val]

omit hN hz hr ho in
/-- Integer coefficients when the glue class vanishes. -/
theorem coeff_int {d : E} (hd : IntPsi B ζ r d) (h5 : ∀ a, (5 : ℤ) ∣ kint (zof B ζ r d a))
    (p : Fin 6 × Fin 4) : ∃ m : ℤ, 1 / 5 * ∑ i, (adjM p.2 i : ℚ) * psi B ζ r d (p.1, i) = m := by
  obtain ⟨q, hq⟩ := adj_row (zof B ζ r d p.1) p.2
  obtain ⟨t, ht⟩ := h5 p.1
  refine ⟨![-1, 3, 2, 1] p.2 * t + q, ?_⟩
  have e : ∑ i, (adjM p.2 i : ℚ) * psi B ζ r d (p.1, i) =
      (((adjM *ᵥ zof B ζ r d p.1) p.2 : ℤ) : ℚ) := by
    simp only [Matrix.mulVec, dotProduct]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [zof_eq hd]
  rw [e, hq, ht]; push_cast; ring

/-- **Decomposition.** -/
theorem decomp {M : Fin 3 → Fin 3 → ZMod 5}
    (hM : ∀ g, g ∈ N ↔ IntPsi B ζ r g ∧ InGraph M (kap B ζ r g)) {g : E} (hg : g ∈ N) :
    ∃ c : Fin 6 × Fin 4 → ℤ, g = ∑ i, ((kap B ζ r g (lo i)).val : ℤ) • om ζ r M i +
      comb ζ r (fun p => (c p : ℚ)) := by
  obtain ⟨hgI, hgM⟩ := (hM g).1 hg
  set y : Fin 3 → ℤ := fun i => ((kap B ζ r g (lo i)).val : ℤ) with hy
  set d := g - ∑ i, y i • om ζ r M i with hd
  have hpsi : ∀ p, psi B ζ r d p = psi B ζ r g p - ∑ i, (y i : ℚ) * omPsi M i p := by
    intro p
    simp only [hd, psi, map_sub, map_sum, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    have := congrFun (om_psi hN hz hr ho M i) p
    simpa [psi] using this
  have hdI : IntPsi B ζ r d := by
    intro p
    obtain ⟨n, hn⟩ := hgI p
    refine ⟨n - ∑ i, y i * (if p.2 = 0 then ((gen M i p.1).val : ℤ) else 0), ?_⟩
    rw [hpsi, hn]; push_cast
    simp only [omPsi]
  have hzof : ∀ a, zof B ζ r d a = fun j => zof B ζ r g a j -
      ∑ i, y i * (if j = 0 then ((gen M i a).val : ℤ) else 0) := by
    intro a; funext j
    have h1 := zof_eq hdI a j
    have h2 := zof_eq hgI a j
    rw [hpsi, ← h2] at h1
    have : ((zof B ζ r d a j : ℤ) : ℚ) = ((zof B ζ r g a j -
        ∑ i, y i * (if j = 0 then ((gen M i a).val : ℤ) else 0) : ℤ) : ℚ) := by
      rw [h1]; push_cast
      simp only [omPsi]
    exact_mod_cast this
  have h5 : ∀ a, (5 : ℤ) ∣ kint (zof B ζ r d a) := by
    intro a
    suffices hs : ((kint (zof B ζ r d a) : ℤ) : ZMod 5) = 0 by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 hs
    rw [hzof a]
    have hk : (kint (zof B ζ r g a) : ZMod 5) = kap B ζ r g a := (kap_eq r g a).symm
    have e : kint (fun j => zof B ζ r g a j - ∑ i, y i * (if j = 0 then ((gen M i a).val : ℤ) else 0))
        = kint (zof B ζ r g a) - ∑ i, y i * ((gen M i a).val : ℤ) := by
      simp only [kint]; simp only [Fin.isValue, ite_true, show (1 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ite_false, mul_zero,
        Finset.sum_const_zero, sub_zero]; ring
    rw [e]; push_cast
    rw [hk]
    have hg' := congrFun (graph_eq hgM) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hg'
    simp only [hy, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [sub_eq_zero]; exact hg'
  choose c hc using coeff_int hdI h5
  refine ⟨c, ?_⟩
  have hrec := reconstruct hN hz hr ho d
  have : (fun p : Fin 6 × Fin 4 => 1 / 5 * ∑ i, (adjM p.2 i : ℚ) * psi B ζ r d (p.1, i)) =
      fun p => (c p : ℚ) := funext hc
  rw [this] at hrec
  rw [← hrec, hd]; abel

end Model

/-! ### The functional `φ = 5 B(u, ·) mod 5` -/

section Phi

variable (hN : PositiveEvenUnimodular B N 24) (hz : IsZeta B N ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r) {u : E}
  (hu1 : ∀ h ∈ N, ∃ n : ℤ, B u (ζ h - h) = n)
include hz hu1

theorem it_diff {h : E} (hh : h ∈ N) (j : ℕ) : ∃ n : ℤ, B u ((⇑ζ)^[j] h) = B u h + n := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := hu1 _ (it_mem hz j hh)
    refine ⟨n + m, ?_⟩
    rw [Function.iterate_succ_apply']
    have : B u (ζ ((⇑ζ)^[j] h)) = B u ((⇑ζ)^[j] h) + m := by
      rw [← hm, map_sub]; ring
    rw [this, hn]; push_cast; ring

include hr in
/-- **`B(u, Σ c ζʲ r_a) ≡ Σ_a (Σ_j c_{a,j}) B(u, r_a)` mod ℤ.** -/
theorem B_comb_mod (c : Fin 6 × Fin 4 → ℤ) :
    ∃ t : ℤ, B u (comb ζ r (fun p => (c p : ℚ))) =
      ∑ a, ((∑ j, c (a, j) : ℤ) : ℚ) * B u (r a) + t := by
  have hd : ∀ p : Fin 6 × Fin 4, ∃ n : ℤ, B u (vv ζ r p) = B u (r p.1) + n :=
    fun p => it_diff hz hu1 (hr p.1).mem p.2
  choose n hn using hd
  refine ⟨∑ p, c p * n p, ?_⟩
  rw [B_x_comb]
  simp only [hn, mul_add, Finset.sum_add_distrib]
  push_cast
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]

end Phi

/-! ### `(1 − ζ) ωᵢ = Σ_a gen(i)_a r_a` -/

section OneMinus

variable (hN : PositiveEvenUnimodular B N 24) (hz : IsZeta B N ζ) {r : Fin 6 → E}
  (hr : ∀ a, IsBlock B N ζ (r a)) (ho : Orth B ζ r)
include hN hz hr ho

omit hN hr ho in
theorem psi_zeta (g : E) (b : Fin 6) (j : Fin 4) :
    psi B ζ r (ζ g) (b, j) = if j = 0 then -(∑ k : Fin 4, psi B ζ r g (b, k))
      else psi B ζ r g (b, ⟨j - 1, by omega⟩) := by
  simp only [psi, vv]
  rw [show ζ g = (⇑ζ)^[1] g from rfl, B_it_left hz 1, it_comp, it_mod hz]
  fin_cases j
  · show B g ((⇑ζ)^[4] (r b)) = _
    rw [ite_eq_left (by rfl), it_four hz]
    simp only [map_neg, map_add, Fin.sum_univ_four]; rfl
  · simp only [ite_eq_right (show (⟨1, by omega⟩ : Fin 4) ≠ 0 by decide)]
  · simp only [ite_eq_right (show (⟨2, by omega⟩ : Fin 4) ≠ 0 by decide)]
  · simp only [ite_eq_right (show (⟨3, by omega⟩ : Fin 4) ≠ 0 by decide)]

theorem psi_block (a b : Fin 6) (j : Fin 4) :
    psi B ζ r (r a) (b, j) = if b = a then (cart 0 j : ℚ) else 0 := by
  have := B_vv hz hN.2.1 hr ho (a, 0) (b, j)
  simp only [vv] at this
  rw [show ((0 : Fin 4) : ℕ) = 0 from rfl, Function.iterate_zero_apply] at this
  simp only [psi, vv]
  rw [this]
  by_cases h : b = a
  · subst h; simp
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- **`(1 − ζ) ωᵢ = Σ_a gen(i)_a r_a`.** -/
theorem om_sub_zeta (M : Fin 3 → Fin 3 → ZMod 5) (i : Fin 3) :
    om ζ r M i - ζ (om ζ r M i) = ∑ a, ((gen M i a).val : ℤ) • r a := by
  apply eq_of_psi hN hz hr ho
  funext p
  obtain ⟨b, j⟩ := p
  have e1 : psi B ζ r (om ζ r M i - ζ (om ζ r M i)) (b, j) =
      psi B ζ r (om ζ r M i) (b, j) - psi B ζ r (ζ (om ζ r M i)) (b, j) := by
    simp only [psi, map_sub, LinearMap.sub_apply]
  have e2 : psi B ζ r (∑ a, ((gen M i a).val : ℤ) • r a) (b, j) =
      ∑ a, ((gen M i a).val : ℚ) * psi B ζ r (r a) (b, j) := by
    simp only [psi, map_sum, LinearMap.coe_sum, Finset.sum_apply, ← Int.cast_smul_eq_zsmul ℚ,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    push_cast; rfl
  rw [e1, e2, psi_zeta hz]
  simp only [psi_block hN hz hr ho, om_psi hN hz hr ho, omPsi, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  fin_cases j <;> simp [cart]; ring

end OneMinus

end SRG88O5O11.LeechStruct
