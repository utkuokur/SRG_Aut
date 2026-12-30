import SRG88O5O11.ZetaComponents
import IntegralLattices.DSimpleRoots
import IntegralLattices.PathRootCoordinates

/-!
# Components of type `D₆`, `D₁₆`, `A₉`, `A₂₄` admit no automorphism of order 5 without fixed vectors

*Fixed classes* (`fc_plus`, `fc_minus`): if `1 + ζ + … + ζ⁴ = 0` and `ζ` preserves `Q`, then
`ζ a ≡ a (mod kQ)` gives `5a ∈ kQ`, and `ζ a ≡ −a (mod kQ)` gives `a ∈ kQ`.

*`A_9`, `A_24`* (`no_path`): with `a = N e₀ − 𝟙` (`N = 10, 25`) in the sum-zero model, `ζa` has the same
norm and pairings `≡ 0 (mod N)`; `s² ≡ 1 ⇒ s ≡ ±1 (mod N)` gives `ζ a ≡ ±a (mod NQ)`, so `5a ∈ NQ` or `a ∈ NQ`,
both false.

*`D_m`, `m ≥ 5`* (`dee_std`): a vector `b ∈ D_m` with `b · D_m ⊂ 2ℤ` and `|b|² = 4` satisfies
`b ≡ 2e₀ (mod 2D_m)` (all coordinates have the parity of `b₀`; odd ones would give `|b|² ≥ m`).  With
`a = 2e₀` and `b = ζa` this gives `ζa ≡ a (mod 2Q)`, so `5a ∈ 2Q`, so `a ∈ 2Q`, but `e₀ ∉ D_m`.
-/

namespace SRG88O5O11.ZetaExclusion

open LinearMap (BilinForm)

section FC

variable {M : Type*} [AddCommGroup M] (Q : AddSubgroup M) (ζ : M →+ M)
  (hQ : ∀ x ∈ Q, ζ x ∈ Q) (hΦ : ∀ x, ∑ j ∈ Finset.range 5, ζ^[j] x = 0)

/-- Multiples `k q`, `q ∈ Q`. -/
def mulSub (k : ℤ) : AddSubgroup M := Q.map (smulAddHom ℤ M k)

theorem mem_mulSub {k : ℤ} {x : M} : x ∈ mulSub Q k ↔ ∃ q ∈ Q, k • q = x := by
  simp [mulSub, smulAddHom_apply]

include hQ in
theorem map_mulSub {k : ℤ} {x : M} (hx : x ∈ mulSub Q k) : ζ x ∈ mulSub Q k := by
  obtain ⟨q, hq, rfl⟩ := (mem_mulSub Q).1 hx
  exact (mem_mulSub Q).2 ⟨ζ q, hQ q hq, (map_zsmul ζ k q).symm⟩

include hQ hΦ in
theorem fc_plus {k : ℤ} {a : M} (ha : ζ a - a ∈ mulSub Q k) : (5 : ℤ) • a ∈ mulSub Q k := by
  have hj : ∀ j, ζ^[j] a - a ∈ mulSub Q k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have : ζ^[j+1] a - a = ζ (ζ^[j] a - a) + (ζ a - a) := by
        rw [Function.iterate_succ_apply', map_sub]; abel
      rw [this]
      exact add_mem (map_mulSub Q ζ hQ ih) ha
  have hsum : (5 : ℤ) • a = -∑ j ∈ Finset.range 5, (ζ^[j] a - a) := by
    rw [Finset.sum_sub_distrib, hΦ]
    simp
    abel
  rw [hsum]
  exact neg_mem (sum_mem fun j _ => hj j)

include hQ hΦ in
theorem fc_minus {k : ℤ} {a : M} (ha : ζ a + a ∈ mulSub Q k) : a ∈ mulSub Q k := by
  have hj : ∀ j, ζ^[j] a - (-1 : ℤ) ^ j • a ∈ mulSub Q k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have : ζ^[j+1] a - (-1 : ℤ) ^ (j+1) • a =
          ζ (ζ^[j] a - (-1 : ℤ) ^ j • a) + (-1 : ℤ) ^ j • (ζ a + a) := by
        rw [Function.iterate_succ_apply', map_sub, map_zsmul, pow_succ, smul_add, mul_neg, mul_one,
          neg_smul]
        abel
      rw [this]
      exact add_mem (map_mulSub Q ζ hQ ih) (zsmul_mem ha _)
  have hsum : a = -∑ j ∈ Finset.range 5, (ζ^[j] a - (-1 : ℤ) ^ j • a) := by
    rw [Finset.sum_sub_distrib, hΦ]
    simp [Finset.sum_range_succ]
  rw [hsum]
  exact neg_mem (sum_mem fun j _ => hj j)

end FC

section DStd

open IntegralLattices.RootLatticeD IntegralLattices.DSimpleRoots

/-- **`D_m`, `m ≥ 5`**: `b ∈ D_m`, `b · D_m ⊂ 2ℤ`, `|b|² = 4` give `b ≡ 2e₀ (mod 2D_m)`. -/
theorem dee_std {m : ℕ} (hm : 5 ≤ m) (b : E m) (hb : b ∈ dLattice m)
    (hpair : ∀ d ∈ dLattice m, ∃ k : ℤ, dotForm m b d = 2 * k) (hnorm : dotForm m b b = 4) :
    ∃ d ∈ dLattice m, b - (2 : ℤ) • (Pi.single ⟨0, by omega⟩ (1 : ℚ) : E m) = (2 : ℤ) • d := by
  set i0 : Fin m := ⟨0, by omega⟩
  obtain ⟨hint, -⟩ := hb
  choose β hβ using hint
  have hpar : ∀ i j, i ≠ j → Even (β i + β j) := by
    intro i j hij
    obtain ⟨k, hk⟩ := hpair _ (singleAdd_mem_dLattice m i j)
    rw [dotForm_apply] at hk
    simp only [Pi.add_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hβ] at hk
    have h2 : ((β i + β j : ℤ) : ℚ) = ((k + k : ℤ) : ℚ) := by push_cast; linarith
    exact ⟨k, by exact_mod_cast h2⟩
  have hsame : ∀ i, (Even (β i) ↔ Even (β i0)) := by
    intro i
    by_cases hi : i = i0
    · rw [hi]
    · have := hpar i i0 hi
      rw [Int.even_add] at this
      exact this
  have hn : ∑ i, ((β i : ℚ)) ^ 2 = 4 := by
    rw [dotForm_apply] at hnorm
    simpa only [hβ, sq] using hnorm
  by_cases h0 : Even (β i0)
  · -- all even: `b = 2γ`
    have hev : ∀ i, Even (β i) := fun i => (hsame i).2 h0
    choose γ hγ using hev
    have hγ2 : ∑ i, γ i ^ 2 = 1 := by
      have : ∑ i, ((γ i : ℚ)) ^ 2 = 1 := by
        have h4 : ∑ i, ((β i : ℚ)) ^ 2 = 4 * ∑ i, ((γ i : ℚ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hγ i]; push_cast; ring
        linarith
      exact_mod_cast this
    have hsum : Even (∑ i, γ i - 1) := by
      have h1 : ∑ i, γ i - 1 = ∑ i, (γ i - γ i ^ 2) := by
        rw [Finset.sum_sub_distrib, hγ2]
      rw [h1]
      refine Finset.even_sum _ fun i _ => ?_
      have : γ i - γ i ^ 2 = -(γ i * (γ i - 1)) := by ring
      rw [this, even_neg]
      exact Int.even_mul_pred_self _
    refine ⟨fun i => (γ i : ℚ) - (Pi.single i0 (1 : ℚ) : Fin m → ℚ) i, ⟨fun i => ⟨γ i - if i = i0 then 1 else 0, ?_⟩, ?_⟩, ?_⟩
    · simp only [Pi.single_apply]; split_ifs <;> push_cast <;> ring
    · obtain ⟨k, hk⟩ := hsum
      refine ⟨k, ?_⟩
      rw [Finset.sum_sub_distrib, Finset.sum_pi_single']
      simp only [Finset.mem_univ, ite_true]
      have : ((∑ i, γ i - 1 : ℤ) : ℚ) = k + k := by exact_mod_cast hk
      push_cast at this
      linarith
    · funext i
      simp only [Pi.sub_apply, Pi.smul_apply, hβ, hγ i, zsmul_eq_mul, Pi.mul_apply]
      push_cast
      simp only [Pi.ofNat_apply]
      ring
  · -- all odd: `|b|² ≥ m`
    exfalso
    have hodd : ∀ i, 1 ≤ ((β i : ℚ)) ^ 2 := by
      intro i
      have hi : ¬ Even (β i) := fun h => h0 ((hsame i).1 h)
      have hne : β i ≠ 0 := fun h => hi (h ▸ ⟨0, by norm_num⟩)
      have : (1 : ℤ) ≤ β i ^ 2 := by
        have := sq_pos_of_ne_zero hne
        omega
      exact_mod_cast this
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hodd i)
    rw [hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    have : (m : ℚ) ≥ 5 := by exact_mod_cast hm
    linarith

end DStd

section Transport

open IntegralLattices.IntegralGramCoordinates

variable {E : Type*} [AddCommGroup E] [Module ℚ E] {B : BilinForm ℚ E}

/-- Two models with the same Gram matrix give an isometric `ℤ`-isomorphism. -/
theorem exists_iso {ι F : Type*} [Fintype ι] [AddCommGroup F] [Module ℚ F] {B' : BilinForm ℚ F}
    {C : Matrix ι ι ℚ} {Q : Submodule ℤ E} {S : Submodule ℤ F} (hQ : HasModel B Q C)
    (hS : HasModel B' S C) :
    ∃ ψ : Q ≃ₗ[ℤ] S, ∀ q q' : Q, B' (ψ q) (ψ q') = B q q' := by
  obtain ⟨e, he⟩ := hQ
  obtain ⟨e', he'⟩ := hS
  refine ⟨e.symm.trans e', fun q q' => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [he', ← he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The hypotheses on `ζ` and a `ζ`-stable lattice `Q`. -/
structure ZetaOn (B : BilinForm ℚ E) (Q : Submodule ℤ E) (ζ : E ≃ₗ[ℚ] E) : Prop where
  isom : ∀ x y, B (ζ x) (ζ y) = B x y
  stable : ∀ x ∈ Q, ζ x ∈ Q
  pow5 : ∀ x, (⇑ζ)^[5] x = x
  phi : ∀ x, ∑ j ∈ Finset.range 5, (⇑ζ)^[j] x = 0

variable {Q : Submodule ℤ E} {ζ : E ≃ₗ[ℚ] E}

theorem ZetaOn.iter_mem (hz : ZetaOn B Q ζ) (j : ℕ) {x : E} (hx : x ∈ Q) : (⇑ζ)^[j] x ∈ Q := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact hz.stable _ ih

/-- `B(ζ a, q) = B(a, ζ⁴ q)`. -/
theorem ZetaOn.pair_left (hz : ZetaOn B Q ζ) (a y : E) : B (ζ a) y = B a ((⇑ζ)^[4] y) := by
  conv_lhs => rw [← hz.pow5 y, Function.iterate_succ_apply']
  exact hz.isom _ _

end Transport

section DExclusion

open IntegralLattices.RootLatticeD IntegralLattices.DSimpleRoots
  IntegralLattices.IntegralGramCoordinates

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V} {Q : Submodule ℤ V}
  {ζ : V ≃ₗ[ℚ] V}

/-- **No `D_m` (`m ≥ 5`) component carries `ζ`.** -/
theorem no_dee {m : ℕ} (hm : 5 ≤ m) (hQ : HasModel B Q (dCartan m)) (hz : ZetaOn B Q ζ) : False := by
  obtain ⟨ψ, hψ⟩ := exists_iso hQ (dLattice_hasModel m (by omega))
  set i0 : Fin m := ⟨0, by omega⟩
  have ha0 : ((2 : ℤ) • (Pi.single i0 (1 : ℚ) : E m)) ∈ dLattice m := by
    have := singleAdd_mem_dLattice m i0 i0
    rwa [← two_smul ℤ] at this
  set a : Q := ψ.symm ⟨_, ha0⟩
  have hψa : (ψ a : E m) = (2 : ℤ) • (Pi.single i0 (1 : ℚ) : E m) := by simp [a]
  -- pairings of `a` are even
  have hpa : ∀ q : Q, ∃ k : ℤ, B a q = 2 * k := by
    intro q
    rw [← hψ, hψa]
    obtain ⟨hint, -⟩ := (ψ q).2
    obtain ⟨k, hk⟩ := hint i0
    refine ⟨k, ?_⟩
    rw [dotForm_apply, Finset.sum_eq_single i0]
    · simp [hk, zsmul_eq_mul]
    · intro j _ hj; simp [hj]
    · simp
  set za : Q := ⟨ζ a, hz.stable _ a.2⟩
  set bv : dLattice m := ψ za
  have hb_pair : ∀ d ∈ dLattice m, ∃ k : ℤ, dotForm m (bv : E m) d = 2 * k := by
    intro d hd
    have hq := hψ za (ψ.symm ⟨d, hd⟩)
    rw [LinearEquiv.apply_symm_apply] at hq
    rw [hq]
    show ∃ k : ℤ, B (ζ a) _ = 2 * k
    rw [hz.pair_left]
    exact hpa ⟨_, hz.iter_mem 4 (ψ.symm ⟨d, hd⟩).2⟩
  have hb_norm : dotForm m (bv : E m) bv = 4 := by
    rw [hψ za za]
    show B (ζ a) (ζ a) = 4
    rw [hz.isom, ← hψ, hψa]
    simp [dotForm_apply, Pi.single_apply]
    norm_num
  obtain ⟨d, hd, hbd⟩ := dee_std hm (bv : E m) bv.2 hb_pair hb_norm
  -- back in `Q`: `ζ a - a = 2 ψ⁻¹ d`
  have hdiff : ζ (a : V) - a ∈ mulSub Q.toAddSubgroup 2 := by
    have h1 : ψ (za - a) = ψ ((2 : ℤ) • ψ.symm ⟨d, hd⟩) := by
      rw [map_sub, map_zsmul, LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_smul, LinearEquiv.apply_symm_apply]
      simpa [za, a] using! hbd
    have h3 := congrArg Subtype.val (ψ.injective h1)
    simp only [Submodule.coe_sub, Submodule.coe_smul] at h3
    exact (mem_mulSub _).2 ⟨_, (ψ.symm ⟨d, hd⟩).2, h3.symm⟩
  have h5 := fc_plus Q.toAddSubgroup ζ.toLinearMap.toAddMonoidHom (fun x hx => hz.stable x hx)
    (fun x => hz.phi x) hdiff
  obtain ⟨q, hq, hq5⟩ := (mem_mulSub _).1 h5
  set w : Q := ⟨q, hq⟩ - (2 : ℤ) • a
  have haw : a = (2 : ℤ) • w := by
    apply Subtype.ext
    simp only [w, Submodule.coe_smul, Submodule.coe_sub, smul_sub]
    rw [hq5]
    simp only [smul_smul]
    norm_num
    rw [← sub_smul]
    norm_num
  have hψw := congrArg (fun x => ((ψ x : dLattice m) : IntegralLattices.RootLatticeD.E m)) haw
  simp only [map_zsmul, Submodule.coe_smul] at hψw
  rw [hψa] at hψw
  have hsingle : (Pi.single i0 (1 : ℚ) : IntegralLattices.RootLatticeD.E m) = ψ w :=
    smul_right_injective (IntegralLattices.RootLatticeD.E m) (two_ne_zero : (2 : ℤ) ≠ 0) hψw
  obtain ⟨-, k, hk⟩ := (ψ w).2
  rw [← hsingle, Finset.sum_pi_single'] at hk
  simp only [Finset.mem_univ, ite_true] at hk
  have : (1 : ℚ) = 2 * k := hk
  have h2 : (1 : ℤ) = 2 * k := by exact_mod_cast this
  omega

end DExclusion

section AStd

open IntegralLattices.PathRootCoordinates

/-- **`A_n` with `n + 1 = N`**: a sum-zero `b` with `b_i ≡ b_j (mod N)` and `|b|² = (N−1)N` has all
coordinates `≡ −1` or all `≡ 1 (mod N)`, provided `±1` are the only square roots of 1 modulo `N`. -/
theorem a_std {N : ℕ} (hN : 0 < N) (hsq : ∀ z : ZMod N, z ^ 2 = 1 → z = 1 ∨ z = -1)
    (b : Fin N → ℤ) (hsum : ∑ i, b i = 0) (hdiff : ∀ i j, (N : ℤ) ∣ b i - b j)
    (hnorm : ∑ i, b i ^ 2 = ((N : ℤ) - 1) * N) :
    (∀ i, (N : ℤ) ∣ b i + 1) ∨ (∀ i, (N : ℤ) ∣ b i - 1) := by
  set i0 : Fin N := ⟨0, hN⟩
  choose u hu using fun i => hdiff i i0
  set c := b i0
  have hb : ∀ i, b i = c + N * u i := fun i => by linarith [hu i]
  have hc : c = -∑ i, u i := by
    have h1 : ∑ i, b i = N * c + N * ∑ i, u i := by
      simp only [hb, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsum] at h1
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have : (N : ℤ) * (c + ∑ i, u i) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hN'
    linarith
  have hsq1 : c ^ 2 = N * (∑ i, u i ^ 2 - 1) + 1 := by
    have h1 : ∑ i, b i ^ 2 = N * c ^ 2 + 2 * c * N * ∑ i, u i + N ^ 2 * ∑ i, u i ^ 2 := by
      simp only [hb, add_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_pow, ← Finset.mul_sum]
      ring
    rw [hnorm, ← neg_neg (∑ i, u i), ← hc] at h1
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have h2 : (N : ℤ) * (c ^ 2 - N * (∑ i, u i ^ 2 - 1) - 1) = 0 := by linear_combination h1
    have := (mul_eq_zero.1 h2).resolve_left hN'
    linarith
  have hz : ((c : ZMod N)) ^ 2 = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod N)) hsq1
    simpa using this
  rcases hsq _ hz with h1 | h1
  · right
    intro i
    rw [hb i, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h1]; simp
  · left
    intro i
    rw [hb i, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h1]; simp

/-- The bilinear form of the path model through `lift`. -/
theorem lift_pair (n : ℕ) (x y : Fin n → ℤ) :
    ((∑ k, lift n x k * lift n y k : ℤ) : ℚ) =
      IntegralLattices.IntegralGramCoordinates.pairing (IntegralLattices.PathCartanHarmonic.pathCartan n) x y := by
  have h1 : ∀ k, ((lift n x k : ℤ) : ℚ) * (lift n y k : ℚ) =
      ∑ i, ∑ j, (x i : ℚ) * (y j : ℚ) * ((edge n i k : ℚ) * (edge n j k : ℚ)) := by
    intro k
    simp only [lift, Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Int.cast_sum]
  simp only [Int.cast_mul, h1]
  rw [Finset.sum_comm]
  unfold IntegralLattices.IntegralGramCoordinates.pairing
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, edge_gram]

/-- Divisibility of all `lift` coordinates gives divisibility of the coordinates. -/
theorem dvd_of_lift (n : ℕ) (N : ℤ) (x : Fin n → ℤ) (h : ∀ k, N ∣ lift n x k) : ∀ i, N ∣ x i := by
  have he : ∀ k (hk : k < n), N ∣ x ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have := h ⟨0, by omega⟩
      simpa [lift_apply, hk] using this
    | succ k ih =>
      intro hk
      have := h ⟨k + 1, by omega⟩
      simp only [lift_apply, dite_eq_left hk, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at this
      have h2 := ih (by omega)
      have := dvd_add this h2
      simpa using this
  intro i
  exact he i.val i.isLt

/-- The coordinates `x_i = n − i` of `N e₀ − 𝟙`. -/
theorem lift_aVec (n : ℕ) (k : Fin (n + 1)) :
    lift n (fun i => (n : ℤ) - i.val) k = (if k.val = 0 then (n : ℤ) + 1 else 0) - 1 := by
  rw [lift_apply]
  by_cases h0 : k.val = 0
  · rw [ite_eq_left h0]
    by_cases hn : k.val < n
    · rw [dite_eq_left hn, dite_eq_right (by omega : ¬ 0 < k.val)]
      simp only [h0]
      ring
    · rw [dite_eq_right hn, dite_eq_right (by omega : ¬ 0 < k.val)]
      have : n = 0 := by omega
      subst this
      simp
  · rw [ite_eq_right h0]
    by_cases hk : k.val < n
    · rw [dite_eq_left hk, dite_eq_left (by omega)]
      push_cast
      have : ((k.val - 1 : ℕ) : ℤ) = k.val - 1 := by omega
      rw [this]; ring
    · rw [dite_eq_right hk, dite_eq_left (by omega)]
      have : k.val = n := by omega
      push_cast
      have : ((k.val - 1 : ℕ) : ℤ) = n - 1 := by omega
      rw [this]; ring

end AStd

section AExclusion

open IntegralLattices.PathRootCoordinates IntegralLattices.IntegralGramCoordinates
  IntegralLattices.PathCartanHarmonic

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V} {Q : Submodule ℤ V}
  {ζ : V ≃ₗ[ℚ] V}

theorem sq_roots_ten : ∀ z : ZMod 10, z ^ 2 = 1 → z = 1 ∨ z = -1 := by decide
theorem sq_roots_25 : ∀ z : ZMod 25, z ^ 2 = 1 → z = 1 ∨ z = -1 := by decide

/-- **No `A_9` or `A_24` component carries `ζ`.** -/
theorem no_path {n : ℕ} (hn : n = 9 ∨ n = 24) (hQ : HasModel B Q (pathCartan n))
    (hz : ZetaOn B Q ζ) : False := by
  obtain ⟨e, he⟩ := hQ
  have hn1 : 1 ≤ n := by omega
  set N : ℤ := (n : ℤ) + 1 with hNdef
  set xa : Fin n → ℤ := fun i => (n : ℤ) - i.val
  set a : Q := e xa
  have hpairQ : ∀ q q' : Q, B q q' =
      ((∑ k, lift n (e.symm q) k * lift n (e.symm q') k : ℤ) : ℚ) := by
    intro q q'
    rw [lift_pair, ← he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hliftA : ∀ k, lift n (e.symm a) k = (if k.val = 0 then N else 0) - 1 := by
    intro k
    simp only [a, LinearEquiv.symm_apply_apply]
    exact lift_aVec n k
  -- pairings of `a` are multiples of `N`
  have hpa : ∀ q : Q, ∃ t : ℤ, B a q = N * t := by
    intro q
    refine ⟨lift n (e.symm q) ⟨0, by omega⟩, ?_⟩
    rw [hpairQ]
    simp only [hliftA, sub_mul, Finset.sum_sub_distrib, one_mul, lift_sum, sub_zero, ite_mul,
      zero_mul]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (n + 1))]
    · simp
    · intro k _ hk
      have : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [this]
    · simp
  set za : Q := ⟨ζ a, hz.stable _ a.2⟩
  set b : Fin (n + 1) → ℤ := lift n (e.symm za)
  have hsum : ∑ i, b i = 0 := lift_sum n _
  have hdiff : ∀ i j, ((n + 1 : ℕ) : ℤ) ∣ b i - b j := by
    intro i j
    set qij : Q := e (interval n i j)
    obtain ⟨t, ht⟩ := hpa ⟨_, hz.iter_mem 4 qij.2⟩
    have h1 : B za qij = ((b i - b j : ℤ) : ℚ) := by
      rw [hpairQ]
      simp only [qij, LinearEquiv.symm_apply_apply, lift_interval]
      congr 1
      simp only [IntegralLattices.IntegerNormTwo.pairVector, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    have h2 : B za qij = B a ((⇑ζ)^[4] qij) := hz.pair_left _ _
    rw [h1, ht] at h2
    refine ⟨t, ?_⟩
    have : ((b i - b j : ℤ) : ℚ) = ((N * t : ℤ) : ℚ) := by rw [h2]; push_cast; ring
    have := Int.cast_injective this
    rw [this]; push_cast; ring
  have hnorm : ∑ i, b i ^ 2 = (((n + 1 : ℕ) : ℤ) - 1) * ((n + 1 : ℕ) : ℤ) := by
    have h1 : ((∑ i, b i ^ 2 : ℤ) : ℚ) = B a a := by
      rw [show B a a = B za za from (hz.isom _ _).symm, hpairQ]
      simp only [b, sq]
    have h2 : B a a = (((n : ℤ) * (n + 1) : ℤ) : ℚ) := by
      rw [hpairQ]
      congr 1
      simp only [hliftA]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false]
      simp [N]
      ring
    rw [h2] at h1
    have := Int.cast_injective h1
    rw [this]; push_cast; ring
  have hstd := a_std (N := n + 1) (by omega)
    (by rcases hn with rfl | rfl; exacts [sq_roots_ten, sq_roots_25]) b hsum hdiff hnorm
  -- the class of `a`: `lift (e⁻¹ a) ≡ -1`
  have hdvd5 : ¬ ((n + 1 : ℕ) : ℤ) ∣ 5 := by rcases hn with rfl | rfl <;> decide
  have hdvd1 : ¬ ((n + 1 : ℕ) : ℤ) ∣ 1 := by rcases hn with rfl | rfl <;> decide
  have hxa1 : xa ⟨n - 1, by omega⟩ = 1 := by simp [xa]; omega
  rcases hstd with h | h
  · -- `ζ a ≡ a`
    have hd : ∀ k, ((n + 1 : ℕ) : ℤ) ∣ lift n (e.symm za - e.symm a) k := by
      intro k
      have hl : lift n (e.symm za - e.symm a) k = b k - lift n (e.symm a) k := by
        simp only [lift, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, b]
      rw [hl, hliftA]
      have := h k
      split_ifs
      · have : b k - (N - 1) = (b k + 1) - (n + 1 : ℕ) := by push_cast [N]; ring
        rw [this]; exact dvd_sub (h k) (dvd_refl _)
      · simpa using h k
    choose y hy using dvd_of_lift n _ _ hd
    have hdiff' : ζ (a : V) - a ∈ mulSub Q.toAddSubgroup ((n + 1 : ℕ) : ℤ) := by
      refine (mem_mulSub _).2 ⟨(e y : V), (e y).2, ?_⟩
      have : e.symm za - e.symm a = ((n + 1 : ℕ) : ℤ) • y := funext fun i => by
        simpa [Pi.smul_apply] using hy i
      have h2 := congrArg (fun x => ((e x : Q) : V)) this
      simp only [map_sub, LinearEquiv.apply_symm_apply, map_zsmul, Submodule.coe_sub,
        Submodule.coe_smul] at h2
      exact h2.symm
    have h5 := fc_plus Q.toAddSubgroup ζ.toLinearMap.toAddMonoidHom (fun x hx => hz.stable x hx)
      (fun x => hz.phi x) hdiff'
    obtain ⟨q, hq, hq5⟩ := (mem_mulSub _).1 h5
    have h3 : ((n + 1 : ℕ) : ℤ) • e.symm ⟨q, hq⟩ = (5 : ℤ) • xa := by
      have : ((n + 1 : ℕ) : ℤ) • (⟨q, hq⟩ : Q) = (5 : ℤ) • a := Subtype.ext hq5
      have := congrArg e.symm this
      simpa [a] using this
    have h4 := congrFun h3 ⟨n - 1, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, hxa1] at h4
    exact hdvd5 ⟨e.symm ⟨q, hq⟩ ⟨n - 1, by omega⟩, by linarith⟩
  · -- `ζ a ≡ -a`
    have hd : ∀ k, ((n + 1 : ℕ) : ℤ) ∣ lift n (e.symm za + e.symm a) k := by
      intro k
      have hl : lift n (e.symm za + e.symm a) k = b k + lift n (e.symm a) k := by
        simp only [lift, Pi.add_apply, add_mul, Finset.sum_add_distrib, b]
      rw [hl, hliftA]
      split_ifs
      · have : b k + (N - 1) = (b k - 1) + (n + 1 : ℕ) := by push_cast [N]; ring
        rw [this]; exact dvd_add (h k) (dvd_refl _)
      · simpa using! h k
    choose y hy using dvd_of_lift n _ _ hd
    have hsum' : ζ (a : V) + a ∈ mulSub Q.toAddSubgroup ((n + 1 : ℕ) : ℤ) := by
      refine (mem_mulSub _).2 ⟨(e y : V), (e y).2, ?_⟩
      have : e.symm za + e.symm a = ((n + 1 : ℕ) : ℤ) • y := funext fun i => by
        simpa [Pi.smul_apply] using hy i
      have h2 := congrArg (fun x => ((e x : Q) : V)) this
      simp only [map_add, LinearEquiv.apply_symm_apply, map_zsmul, Submodule.coe_add,
        Submodule.coe_smul] at h2
      exact h2.symm
    have h1 := fc_minus Q.toAddSubgroup ζ.toLinearMap.toAddMonoidHom (fun x hx => hz.stable x hx)
      (fun x => hz.phi x) hsum'
    obtain ⟨q, hq, hq1⟩ := (mem_mulSub _).1 h1
    have h3 : ((n + 1 : ℕ) : ℤ) • e.symm ⟨q, hq⟩ = xa := by
      have : ((n + 1 : ℕ) : ℤ) • (⟨q, hq⟩ : Q) = a := Subtype.ext hq1
      have := congrArg e.symm this
      simpa [a] using this
    have h4 := congrFun h3 ⟨n - 1, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, hxa1] at h4
    exact hdvd1 ⟨_, h4.symm⟩

end AExclusion

end SRG88O5O11.ZetaExclusion
