import KovalSRG69.Det8.Moments
import IntegralLattices.EvenExtension

/-!
# The constraints on `z`

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Section 7.3: Lemma 7.4
(`lem:zperp`, `HalfHost.zperp`) and Lemma 7.5 (`lem:units`, `HalfHost.no_unit`, `HalfHost.no_unit_of_orth`).

`HalfHost B Γ v U z`: an integral lattice `U` of a positive definite space contains a configuration `v` and a vector
`z` with `u = 2z`.  This is the situation of Kovaľ's Lemma 7.3 (`lem:2neigh`, see `Neighbour.lean`), where `U` is
odd unimodular of rank 25 and `z ∈ K = U ∩ t^⊥`; the two lemmas need neither unimodularity nor `t`, except that
Lemma 7.5 needs the unit in the span of the vertices, which for `K` holds in rank 25 (`mem_span_of_orth`).

* **Every root and every unit of `U` is orthogonal to `z`** (`zperp`).  For `r ∈ U` of norm `n ∈ {1, 2}`, the
  integers `c_k = ⟨r, v_k⟩` and `g = ⟨r, z⟩` satisfy `Σ c = 46 g` and `Σ c² ≤ 8n + 28 g²` (`moment_le`; Kovaľ applies
  the identity to the projection of `r` to `t^⊥`), and `g² ≤ 3n` (Cauchy–Schwarz).  The sums
  `Σ (c_k − a)(c_k − a − 1) ≥ 0` for `a = 0, −1, 1, −2` exclude `g = ±1, ±2`.
* **No unit in the span of the vertices** (`no_unit`): for a unit `e` and a vertex `v`, `w = v − z` has norm 3 and
  `⟨w, z⟩ = −1`; `⟨w, e⟩ = ±1` would make `w ∓ e` a root pairing `−1` with `z`, so `⟨v, e⟩ = 0` for all vertices,
  and `e = 0`.  (Kovaľ: `eᵀMe = 0`, whereas `eᵀMe = 8`.)
-/

namespace KovalSRG69.Det8

open Finset Module
open LinearMap (BilinForm)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]
variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- A **host with `u = 2z`**: an integral lattice `U` of a positive definite space containing a configuration `v`
and a vector `z` with `u = 2z`. -/
structure HalfHost (B : BilinForm ℚ E) (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V → E) (U : Submodule ℤ E)
    (z : E) : Prop where
  config : SpaceConfig B Γ v
  integral : U ≤ B.dualSubmodule U
  mem : ∀ k, v k ∈ U
  z_mem : z ∈ U
  u_eq : uOf v = (2 : ℚ) • z

namespace HalfHost

variable {B : BilinForm ℚ E} {v : V → E} {U : Submodule ℤ E} {z : E}

theorem int (H : HalfHost B Γ v U z) {x y : E} (hx : x ∈ U) (hy : y ∈ U) : ∃ n : ℤ, B x y = n :=
  IntegralLattices.EvenExtension.int_of_mem_one (H.integral hx y hy)

theorem form_u (H : HalfHost B Γ v U z) (x : E) : B x (uOf v) = 2 * B x z := by
  rw [H.u_eq, map_smul, smul_eq_mul]

theorem vertex_z (H : HalfHost B Γ v U z) (k : V) : B (v k) z = 2 := by
  have e := H.config.vertex_u k
  rw [H.form_u] at e
  linarith

theorem z_vertex (H : HalfHost B Γ v U z) (k : V) : B z (v k) = 2 := by
  rw [H.config.comm, H.vertex_z]

theorem z_z (H : HalfHost B Γ v U z) : B z z = 3 := by
  have e := H.config.u_u
  rw [H.form_u, H.u_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  linarith

omit [DecidableEq V] in
/-- The integer inequalities: `Σ (c_k − a)(c_k − a − 1) ≥ 0`. -/
theorem sum_sq_ge (hcard : Fintype.card V = 69) (c : V → ℤ) (a : ℤ) :
    0 ≤ ∑ k, c k ^ 2 - (2 * a + 1) * ∑ k, c k + 69 * (a * (a + 1)) := by
  have e : ∑ k, (c k - a) * (c k - (a + 1)) = ∑ k, c k ^ 2 - (2 * a + 1) * ∑ k, c k + 69 * (a * (a + 1)) := by
    have e1 : ∀ k, (c k - a) * (c k - (a + 1)) = c k ^ 2 - (2 * a + 1) * c k + a * (a + 1) := fun k => by ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, hcard, nsmul_eq_mul]
    push_cast; ring
  rw [← e]
  refine sum_nonneg fun k _ => ?_
  rcases le_or_gt (c k) a with h | h <;> nlinarith

/-- **Lemma 7.4 (`lem:zperp`)**: every root and every unit of `U` is orthogonal to `z`. -/
theorem zperp (H : HalfHost B Γ v U z) {r : E} (hr : r ∈ U) (hn : B r r = 1 ∨ B r r = 2) : B r z = 0 := by
  have HC := H.config
  obtain ⟨g, hg⟩ := H.int hr H.z_mem
  choose c hc using fun k => H.int hr (H.mem k)
  obtain ⟨n, hrn, hn12⟩ : ∃ n : ℤ, B r r = n ∧ (n = 1 ∨ n = 2) := by
    rcases hn with h | h
    · exact ⟨1, by rw [h]; norm_num, Or.inl rfl⟩
    · exact ⟨2, by rw [h]; norm_num, Or.inr rfl⟩
  have hu : B r (uOf v) = 2 * g := by rw [H.form_u, hg]
  have hsum : ∑ k, c k = 46 * g := by
    have e := sum_coord B v r
    simp only [hc, hu] at e
    exact_mod_cast (show ((∑ k, c k : ℤ) : ℚ) = ((46 * g : ℤ) : ℚ) by push_cast; linarith)
  have hsq : ∑ k, c k ^ 2 ≤ 8 * n + 28 * g ^ 2 := by
    have e := HC.moment_le r
    simp only [hc, hu, hrn] at e
    exact_mod_cast (show ((∑ k, c k ^ 2 : ℤ) : ℚ) ≤ ((8 * n + 28 * g ^ 2 : ℤ) : ℚ) by push_cast; linarith)
  have hg2 : g ^ 2 ≤ 3 * n := by
    have e := HC.sq_le r (uOf v)
    rw [hu, hrn, HC.u_u] at e
    exact_mod_cast (show ((g ^ 2 : ℤ) : ℚ) ≤ ((3 * n : ℤ) : ℚ) by push_cast; nlinarith)
  have k0 := sum_sq_ge HC.srg.card c 0
  have k1 := sum_sq_ge HC.srg.card c (-1)
  have k2 := sum_sq_ge HC.srg.card c 1
  have k3 := sum_sq_ge HC.srg.card c (-2)
  rw [hsum] at k0 k1 k2 k3
  have hn3 : n ≤ 2 := by omega
  have hlo : -2 ≤ g := by nlinarith
  have hhi : g ≤ 2 := by nlinarith
  have hg0 : g = 0 := by
    interval_cases g <;> omega
  rw [hg, hg0]; norm_num

/-- The pool (Kovaľ, Section 7.4): `w = v_k − z` lies in `U`, has norm 3 and pairs `−1` with `z`. -/
theorem pool (H : HalfHost B Γ v U z) (k : V) :
    v k - z ∈ U ∧ B (v k - z) (v k - z) = 3 ∧ B (v k - z) z = -1 := by
  have HC := H.config
  refine ⟨U.sub_mem (H.mem k) H.z_mem, ?_, ?_⟩
  · simp only [map_sub, LinearMap.sub_apply]
    rw [HC.vertex_self, H.vertex_z, H.z_vertex, H.z_z]; norm_num
  · rw [map_sub, LinearMap.sub_apply, H.vertex_z, H.z_z]; norm_num

/-- **Lemma 7.5 (`lem:units`)**: no unit of `U` lies in the span of the vertices. -/
theorem no_unit (H : HalfHost B Γ v U z) {e : E} (he : e ∈ U) (h1 : B e e = 1)
    (hspan : e ∈ Submodule.span ℚ (Set.range v)) : False := by
  have HC := H.config
  have hez := H.zperp he (Or.inl h1)
  have hve : ∀ k, B e (v k) = 0 := by
    intro k
    obtain ⟨hw, hww, hwz⟩ := H.pool k
    have hvk : v k = (v k - z) + z := by abel
    generalize v k - z = w at hw hww hwz hvk
    obtain ⟨d, hd⟩ := H.int hw he
    have hd2 : d ^ 2 ≤ 3 := by
      have e2 := HC.sq_le w e
      rw [hd, hww, h1] at e2
      exact_mod_cast (show ((d ^ 2 : ℤ) : ℚ) ≤ ((3 : ℤ) : ℚ) by push_cast; linarith)
    have hd0 : d = 0 := by
      by_contra hne
      have hdd : d ^ 2 = 1 := by
        have : -1 ≤ d := by nlinarith
        have : d ≤ 1 := by nlinarith
        interval_cases d <;> simp_all
      have hrU : w - d • e ∈ U := U.sub_mem hw (U.smul_mem d he)
      have hed : B e w = d := by rw [HC.comm, hd]
      have hrr : B (w - d • e) (w - d • e) = 2 := by
        simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul]
        rw [hww, hd, hed, h1]
        have : ((d : ℚ)) ^ 2 = 1 := by exact_mod_cast hdd
        nlinarith
      have hrz := H.zperp hrU (Or.inr hrr)
      rw [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, hwz, hez, smul_zero] at hrz
      norm_num at hrz
    rw [HC.comm, hvk, map_add, LinearMap.add_apply, hd, hd0, HC.comm z e, hez]
    norm_num
  have := HC.eq_zero_of_coord hspan hve
  rw [this] at h1
  simp at h1

/-- **Lemma 7.5 in rank 25**: if the space has dimension 25 and `t ≠ 0` is orthogonal to the vertices, then
`K = U ∩ t^⊥` contains no unit. -/
theorem no_unit_of_orth (H : HalfHost B Γ v U z) (hE : finrank ℚ E = 25) {t : E} (ht : t ≠ 0)
    (htv : ∀ k, B (v k) t = 0) {e : E} (he : e ∈ U) (het : B e t = 0) (h1 : B e e = 1) : False :=
  H.no_unit he h1 (H.config.mem_span_of_orth hE ht htv het)

end HalfHost

end KovalSRG69.Det8
