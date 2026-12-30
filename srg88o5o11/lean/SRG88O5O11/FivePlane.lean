import SRG88O5O11.DiscSix

/-!
# Anisotropic quadratic forms on elementary abelian 5-groups

Let `P` be a finite abelian group killed by 5 with an anisotropic quadratic form `Q` with values in
`ℚ/ℤ`, and `|P| > 5`.  Then `(P, Q)` is the anisotropic plane: **`FivePlane.realizes`**: there is a
linear equivalence `ℤ/5 × ℤ/5 ≃ P` under which `Q (a, b) = (a² + 2b²)/5`.  So `|P| = 25`, and
**`FivePlane.gauss_planeNorm`**: the Gauss sum of the plane is `−5`.

This is the 5-part of the discriminant form of the maximal even overlattice of the census lattice in
the case of determinant 150.

Proof.  Values of `Q` and of its polar form lie in `(1/5)ℤ/ℤ`, written `fifth k` with `k ∈ ℤ/5`.  Take
`x ≠ 0`, a vector `w` outside `ℤx`, and `y = w − a x` orthogonal to `x`.  Anisotropy says that
`a² α + b² β ≠ 0` for `(a, b) ≠ 0` (`α`, `β` the values of `x`, `y`), so `αβ` is a non-square and
rescaling gives `e`, `f` with values `1/5`, `2/5`, orthogonal.  They are independent (pair with `e` and
`f`), and they span: if `z` minus its projection were not zero, it would be orthogonal to `e` and `f`
and the ternary form `a² + 2b² + c² ε` would be isotropic with `c ≠ 0`.  The case distinctions over
`ℤ/5` are finite (`decide`).
-/

namespace SRG88O5O11.FivePlane

open IntegralLattices IntegralLattices.DiscriminantNorm IntegralLattices.GaussCharacter
  IntegralLattices.PrimarySplit IntegralLattices.CyclicModels IntegralLattices.ElementaryModels

/-! ### Fifths in `ℚ/ℤ` -/

theorem five_smul_fifthGen : ((5 : ℕ) : ℤ) • integerClass (1 / 5 : ℚ) = 0 := by
  rw [← map_zsmul]
  apply (integerClass_zero_iff _).mpr
  exact ⟨1, by norm_num⟩

/-- `k ↦ k/5`, from `ℤ/5` to `ℚ/ℤ`. -/
def fifth : ZMod 5 →+ ModZ := generatorHom 5 (integerClass (1 / 5 : ℚ)) five_smul_fifthGen

theorem fifth_intCast (n : ℤ) : fifth (n : ZMod 5) = integerClass ((n : ℚ) / 5) := by
  rw [fifth, generatorHom_intCast, ← map_zsmul, zsmul_eq_mul]
  congr 1
  ring

theorem fifth_eq_zero (k : ZMod 5) : fifth k = 0 ↔ k = 0 := by
  constructor
  · intro h
    have hk : ((k.val : ℤ) : ZMod 5) = k := by simp
    rw [← hk, fifth_intCast] at h
    obtain ⟨n, hn⟩ := (integerClass_zero_iff _).mp h
    have h5 : (k.val : ℤ) = 5 * n := by
      have : ((k.val : ℤ) : ℚ) = 5 * n := by linarith [hn]
      exact_mod_cast this
    have hlt := ZMod.val_lt k
    have h0 : k.val = 0 := by omega
    exact (ZMod.val_eq_zero k).mp h0
  · rintro rfl
    exact map_zero fifth

theorem zsmul_fifth (n : ℤ) (k : ZMod 5) : n • fifth k = fifth ((n : ZMod 5) * k) := by
  rw [← map_zsmul, zsmul_eq_mul]

theorem exists_fifth (r : ModZ) (h : (5 : ℤ) • r = 0) : ∃ k : ZMod 5, r = fifth k := by
  obtain ⟨q, rfl⟩ := (1 : Submodule ℤ ℚ).mkQ_surjective r
  change (5 : ℤ) • integerClass q = 0 at h
  rw [← map_zsmul] at h
  obtain ⟨n, hn⟩ := (integerClass_zero_iff _).mp h
  rw [zsmul_eq_mul] at hn
  push_cast at hn
  refine ⟨(n : ZMod 5), ?_⟩
  rw [fifth_intCast]
  change integerClass q = _
  congr 1
  linarith

/-! ### Finite facts over `ℤ/5` -/

theorem half_exists : ∀ α γ : ZMod 5, α ≠ 0 → ∃ a : ZMod 5, 2 * a * α = γ := by decide

theorem cancel_two : ∀ a α : ZMod 5, α ≠ 0 → a * (2 * α) = 0 → a = 0 := by decide

set_option synthInstance.maxSize 100000 in
set_option maxSynthPendingDepth 4 in
theorem rescale : ∀ α β : ZMod 5, α ≠ 0 → β ≠ 0 →
    (∀ a b : ZMod 5, a ^ 2 * α + b ^ 2 * β = 0 → a = 0 ∧ b = 0) →
    (∃ s t : ZMod 5, s ^ 2 * α = 1 ∧ t ^ 2 * β = 2) ∨
      (∃ s t : ZMod 5, s ^ 2 * β = 1 ∧ t ^ 2 * α = 2) := by decide

theorem two_mul_cancel : ∀ a : ZMod 5, 2 * a = 0 → a = 0 := by decide

theorem four_mul_cancel : ∀ a : ZMod 5, 4 * a = 0 → a = 0 := by decide

theorem proj_e : ∀ c : ZMod 5, c - 2 * (3 * c) = 0 := by decide

theorem proj_f : ∀ d : ZMod 5, d - 4 * (4 * d) = 0 := by decide

theorem ternary : ∀ ε : ZMod 5, ε ≠ 0 → ∃ a b : ZMod 5, a ^ 2 + 2 * b ^ 2 + ε = 0 := by decide

/-! ### The plane -/

/-- The anisotropic plane `(a, b) ↦ (a² + 2b²)/5` over `ℤ/5`. -/
def planeNorm (x : ZMod 5 × ZMod 5) : ModZ := fifth (x.1 ^ 2 + 2 * x.2 ^ 2)

section Main

variable {P : Type*} [AddCommGroup P] (Q : QuadraticMap ℤ P ModZ)
  (h5 : ∀ x : P, (5 : ℤ) • x = 0)

include h5 in
theorem five_smul_value (x : P) : (5 : ℤ) • Q x = 0 := by
  have h10 := twice_exponent_kills_value Q 5 x (h5 x)
  have h25 : ((5 : ℤ) * 5) • Q x = 0 := by
    rw [← QuadraticMap.map_smul, h5 x, QuadraticMap.map_zero]
  have h : (5 : ℤ) • Q x = ((5 : ℤ) * 5) • Q x - (2 : ℤ) • ((2 * 5 : ℤ) • Q x) := by module
  rw [h, h25, h10]
  exact (sub_eq_self.mpr (smul_zero _))

include h5 in
theorem five_smul_polar (x y : P) : (5 : ℤ) • QuadraticMap.polar Q x y = 0 := by
  rw [← QuadraticMap.polar_smul_left, h5 x, QuadraticMap.polar_zero_left]

include h5 in
theorem exists_value (x : P) : ∃ k : ZMod 5, Q x = fifth k :=
  exists_fifth _ (five_smul_value Q h5 x)

include h5 in
theorem exists_polar (x y : P) : ∃ k : ZMod 5, QuadraticMap.polar Q x y = fifth k :=
  exists_fifth _ (five_smul_polar Q h5 x y)

theorem value_smul (x : P) (α : ZMod 5) (hx : Q x = fifth α) (n : ℤ) :
    Q (n • x) = fifth ((n : ZMod 5) ^ 2 * α) := by
  rw [QuadraticMap.map_smul, hx, zsmul_fifth]
  push_cast
  ring_nf

theorem value_add (u v : P) (hp : QuadraticMap.polar Q u v = 0) : Q (u + v) = Q u + Q v := by
  have h : QuadraticMap.polar Q u v = Q (u + v) - Q u - Q v := rfl
  rw [hp] at h
  have h' : Q (u + v) = Q u + Q v + (Q (u + v) - Q u - Q v) := by abel
  rw [h', ← h, add_zero]

theorem polar_self_fifth (x : P) (α : ZMod 5) (hx : Q x = fifth α) :
    QuadraticMap.polar Q x x = fifth (2 * α) := by
  rw [QuadraticMap.polar_self, hx, ← map_nsmul, nsmul_eq_mul]
  norm_num

theorem polar_smul_smul (x y : P) (m n : ℤ) :
    QuadraticMap.polar Q (m • x) (n • y) = (m * n) • QuadraticMap.polar Q x y := by
  rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_smul]

theorem polar_smul_right0 (x y : P) (n : ℤ) (h : QuadraticMap.polar Q x y = 0) :
    QuadraticMap.polar Q x (n • y) = 0 := by
  rw [QuadraticMap.polar_smul_right, h]
  exact smul_zero _

theorem polar_smul_smul0 (x y : P) (m n : ℤ) (h : QuadraticMap.polar Q x y = 0) :
    QuadraticMap.polar Q (m • x) (n • y) = 0 := by
  rw [polar_smul_smul, h]
  exact smul_zero _

/-- Pairing with a combination of an orthogonal pair. -/
theorem polar_comb (x y : P) (α : ZMod 5) (hx : Q x = fifth α) (m n : ℤ)
    (h : QuadraticMap.polar Q x y = 0) :
    QuadraticMap.polar Q x (m • x + n • y) = fifth ((m : ZMod 5) * (2 * α)) := by
  rw [QuadraticMap.polar_add_right, polar_smul_right0 Q x y n h, add_zero,
    QuadraticMap.polar_smul_right, polar_self_fifth Q x α hx, zsmul_fifth]

theorem cast_val (a : ZMod 5) : ((a.val : ℤ) : ZMod 5) = a := by simp

include h5 in
/-- Two orthogonal vectors with values `1/5` and `2/5`. -/
theorem exists_basis [Fintype P] (ha : Q.Anisotropic) (hcard : 5 < Fintype.card P) :
    ∃ e f : P, Q e = fifth 1 ∧ Q f = fifth 2 ∧ QuadraticMap.polar Q e f = 0 := by
  classical
  -- a non-zero vector
  obtain ⟨x, hx0⟩ : ∃ x : P, x ≠ 0 := by
    by_contra h
    push Not at h
    have : Fintype.card P ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [h a, h b]
    omega
  -- a vector outside `ℤ x`
  obtain ⟨w, hw⟩ : ∃ w : P, ∀ k : ZMod 5, w ≠ (k.val : ℤ) • x := by
    by_contra h
    push Not at h
    have hs : Function.Surjective fun k : ZMod 5 => (k.val : ℤ) • x := fun w => by
      obtain ⟨k, hk⟩ := h w
      exact ⟨k, hk.symm⟩
    have := Fintype.card_le_of_surjective _ hs
    rw [ZMod.card] at this
    omega
  obtain ⟨α, hα⟩ := exists_value Q h5 x
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hx0 (ha x (by rw [hα, map_zero]))
  obtain ⟨γ, hγ⟩ := exists_polar Q h5 x w
  obtain ⟨a, haγ⟩ := half_exists α γ hα0
  set y := w - (a.val : ℤ) • x with hy
  have hxy : QuadraticMap.polar Q x y = 0 := by
    rw [hy, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, hγ,
      polar_self_fifth Q x α hα, zsmul_fifth, ← map_sub]
    rw [(fifth_eq_zero _), cast_val, ← haγ]
    ring
  have hy0 : y ≠ 0 := by
    intro h
    apply hw a
    rw [hy, sub_eq_zero] at h
    exact h
  obtain ⟨β, hβ⟩ := exists_value Q h5 y
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hy0 (ha y (by rw [hβ, map_zero]))
  -- anisotropy on the span of `x` and `y`
  have hyx : QuadraticMap.polar Q y x = 0 := by rw [QuadraticMap.polar_comm, hxy]
  have haniso : ∀ a b : ZMod 5, a ^ 2 * α + b ^ 2 * β = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hv : Q ((a.val : ℤ) • x + (b.val : ℤ) • y) = 0 := by
      rw [value_add Q _ _ (polar_smul_smul0 Q _ _ _ _ hxy),
        value_smul Q x α hα, value_smul Q y β hβ, ← map_add]
      simp only [cast_val]
      rw [hab, map_zero]
    have h0 := ha _ hv
    have hpx := polar_comb Q x y α hα (a.val : ℤ) (b.val : ℤ) hxy
    have hpy := polar_comb Q y x β hβ (b.val : ℤ) (a.val : ℤ) hyx
    rw [h0, QuadraticMap.polar_zero_right, eq_comm, fifth_eq_zero, cast_val] at hpx
    rw [add_comm, h0, QuadraticMap.polar_zero_right, eq_comm, fifth_eq_zero, cast_val] at hpy
    exact ⟨cancel_two a α hα0 hpx, cancel_two b β hβ0 hpy⟩
  rcases rescale α β hα0 hβ0 haniso with ⟨s, t, hs, ht⟩ | ⟨s, t, hs, ht⟩
  · refine ⟨(s.val : ℤ) • x, (t.val : ℤ) • y, ?_, ?_, ?_⟩
    · rw [value_smul Q x α hα]
      simp only [cast_val]
      rw [hs]
    · rw [value_smul Q y β hβ]
      simp only [cast_val]
      rw [ht]
    · exact polar_smul_smul0 Q _ _ _ _ hxy
  · refine ⟨(s.val : ℤ) • y, (t.val : ℤ) • x, ?_, ?_, ?_⟩
    · rw [value_smul Q y β hβ]
      simp only [cast_val]
      rw [hs]
    · rw [value_smul Q x α hα]
      simp only [cast_val]
      rw [ht]
    · exact polar_smul_smul0 Q _ _ _ _ hyx

include h5 in
/-- **An anisotropic form on an elementary abelian 5-group with more than 5 elements is the plane
`(a² + 2b²)/5`.** -/
theorem realizes [Fintype P] (ha : Q.Anisotropic) (hcard : 5 < Fintype.card P) : Realizes Q planeNorm := by
  classical
  obtain ⟨e, f, he, hf, hef⟩ := exists_basis Q h5 ha hcard
  have hfe : QuadraticMap.polar Q f e = 0 := by rw [QuadraticMap.polar_comm, hef]
  set Φ : ZMod 5 × ZMod 5 →+ P :=
    (generatorHom 5 e (by exact_mod_cast h5 e)).coprod (generatorHom 5 f (by exact_mod_cast h5 f))
    with hΦ
  have hΦapp : ∀ a b : ZMod 5, Φ (a, b) = (a.val : ℤ) • e + (b.val : ℤ) • f := by
    intro a b
    rw [hΦ, AddMonoidHom.coprod_apply, generatorHom_val, generatorHom_val]
  have hval : ∀ a b : ZMod 5, Q (Φ (a, b)) = planeNorm (a, b) := by
    intro a b
    rw [hΦapp, value_add Q _ _ (polar_smul_smul0 Q _ _ _ _ hef), value_smul Q e 1 he,
      value_smul Q f 2 hf, ← map_add, planeNorm]
    simp only [cast_val]
    ring_nf
  -- pairings with `e` and `f`
  have hpe : ∀ a b : ZMod 5, QuadraticMap.polar Q e (Φ (a, b)) = fifth (2 * a) := by
    intro a b
    rw [hΦapp, polar_comb Q e f 1 he _ _ hef, cast_val]
    congr 1
    ring
  have hpf : ∀ a b : ZMod 5, QuadraticMap.polar Q f (Φ (a, b)) = fifth (4 * b) := by
    intro a b
    rw [hΦapp, add_comm, polar_comb Q f e 2 hf _ _ hfe, cast_val]
    congr 1
    ring
  have hinj : Function.Injective Φ := by
    apply (injective_iff_map_eq_zero Φ).mpr
    rintro ⟨a, b⟩ h0
    have h1 := hpe a b
    have h2 := hpf a b
    rw [h0, QuadraticMap.polar_zero_right, eq_comm, fifth_eq_zero] at h1 h2
    rw [two_mul_cancel a h1, four_mul_cancel b h2]
    rfl
  have hsurj : Function.Surjective Φ := by
    intro z
    obtain ⟨c, hc⟩ := exists_polar Q h5 e z
    obtain ⟨d, hd⟩ := exists_polar Q h5 f z
    refine ⟨(3 * c, 4 * d), ?_⟩
    set z' := z - Φ (3 * c, 4 * d) with hz'
    have he' : QuadraticMap.polar Q e z' = 0 := by
      rw [hz', QuadraticMap.polar_sub_right, hc, hpe, ← map_sub, fifth_eq_zero]
      exact proj_e c
    have hf' : QuadraticMap.polar Q f z' = 0 := by
      rw [hz', QuadraticMap.polar_sub_right, hd, hpf, ← map_sub, fifth_eq_zero]
      exact proj_f d
    by_contra hne
    have hz0 : z' ≠ 0 := fun h => hne (by rw [hz', sub_eq_zero] at h; exact h.symm)
    obtain ⟨ε, hε⟩ := exists_value Q h5 z'
    have hε0 : ε ≠ 0 := by
      rintro rfl
      exact hz0 (ha z' (by rw [hε, map_zero]))
    obtain ⟨a, b, hab⟩ := ternary ε hε0
    have hpz : QuadraticMap.polar Q (Φ (a, b)) z' = 0 := by
      have h1 : QuadraticMap.polar Q ((a.val : ℤ) • e) z' = 0 := by
        rw [QuadraticMap.polar_smul_left, he']
        exact smul_zero _
      have h2 : QuadraticMap.polar Q ((b.val : ℤ) • f) z' = 0 := by
        rw [QuadraticMap.polar_smul_left, hf']
        exact smul_zero _
      rw [hΦapp, QuadraticMap.polar_add_left, h1, h2, add_zero]
    have hv : Q (Φ (a, b) + z') = 0 := by
      rw [value_add Q _ _ hpz, hval, hε, planeNorm, ← map_add, hab, map_zero]
    have h0 := ha _ hv
    have hp : QuadraticMap.polar Q z' (Φ (a, b) + z') = 0 := by
      rw [h0, QuadraticMap.polar_zero_right]
    rw [QuadraticMap.polar_add_right, QuadraticMap.polar_comm Q z' (Φ (a, b)), hpz, zero_add,
      polar_self_fifth Q z' ε hε, fifth_eq_zero] at hp
    exact hε0 (two_mul_cancel ε hp)
  exact ⟨(AddEquiv.ofBijective Φ ⟨hinj, hsurj⟩).toIntLinearEquiv, fun x => hval x.1 x.2⟩

end Main

/-! ### The Gauss sum of the plane -/

/-- The character `k ↦ e(k/5)` of `ℤ/5`. -/
noncomputable def chi : AddChar (ZMod 5) ℂ := phase.compAddMonoidHom fifth

theorem chi_apply (k : ZMod 5) : chi k = phase (fifth k) := rfl

theorem chi_ne_one : chi ≠ 1 := by
  intro h
  have h1 : chi 1 = 1 := by rw [h, one_apply]
  rw [chi_apply] at h1
  have hf : fifth 1 = integerClass ((1 : ℚ) / 5) := by
    have := fifth_intCast 1
    push_cast at this
    exact this
  rw [hf, phase_integerClass, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : ((1 / 5 : ℚ) : ℂ) = n := by
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [hpi, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2
    linear_combination hn
  have hq : (1 / 5 : ℚ) = n := by exact_mod_cast hn'
  have h5 : (1 : ℚ) = 5 * n := by linarith
  have h5' : (1 : ℤ) = 5 * n := by exact_mod_cast h5
  omega

theorem fiber_card (c : ZMod 5) :
    (Finset.univ.filter fun x : ZMod 5 × ZMod 5 => x.1 ^ 2 + 2 * x.2 ^ 2 = c).card =
      if c = 0 then 1 else 6 := by
  revert c
  decide

/-- **The Gauss sum of the anisotropic plane is `−5`.** -/
theorem gauss_planeNorm : gauss planeNorm = -5 := by
  classical
  have hsum : ∑ c : ZMod 5, chi c = 0 := AddChar.sum_eq_zero_of_ne_one chi_ne_one
  have h1 : gauss planeNorm = ∑ c : ZMod 5,
      ((Finset.univ.filter fun x : ZMod 5 × ZMod 5 => x.1 ^ 2 + 2 * x.2 ^ 2 = c).card : ℂ) *
        chi c := by
    unfold gauss planeNorm
    rw [← Finset.sum_fiberwise Finset.univ (fun x : ZMod 5 × ZMod 5 => x.1 ^ 2 + 2 * x.2 ^ 2)]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_congr rfl (g := fun _ => chi c), Finset.sum_const, nsmul_eq_mul]
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
    rfl
  rw [h1]
  simp only [fiber_card]
  have h2 : ∑ c : ZMod 5, ((if c = 0 then (1 : ℕ) else 6 : ℕ) : ℂ) * chi c =
      6 * ∑ c : ZMod 5, chi c - 5 * chi 0 := by
    rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod 5)),
      ← Finset.sum_erase_add (Finset.univ : Finset (ZMod 5)) (fun c => 6 * chi c)
        (Finset.mem_univ (0 : ZMod 5))]
    have h3 : ∑ x ∈ Finset.univ.erase (0 : ZMod 5),
        ((if x = 0 then (1 : ℕ) else 6 : ℕ) : ℂ) * chi x =
        ∑ x ∈ Finset.univ.erase (0 : ZMod 5), 6 * chi x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
      push_cast
      ring
    rw [h3, ite_eq_left rfl]
    push_cast
    ring
  push_cast at h2 ⊢
  rw [h2, hsum, AddChar.map_zero_eq_one]
  ring

end SRG88O5O11.FivePlane
