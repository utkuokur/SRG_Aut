import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Lagrangians of `(F₅⁶, J)` in charts

`V = F₅⁶` with the standard alternating form `J(x, y) = Σᵢ xᵢ y₃₊ᵢ − x₃₊ᵢ yᵢ`.  A *chart* is a subset `K` of
`{0, 1, 2}` (a function `Fin 3 → Bool`): `bᵢ = eᵢ` for `i ∈ K`, else `f_i = e₃₊ᵢ`, and `b'ᵢ` is the other
one (coordinates `posB K i`, `posB' K i`).  `W` is *transverse* to `K` if `W ∩ span(b') = 0`.

* `exists_transverse`: every isotropic `W` is transverse to some chart.  With `A = W ∩ span(f)` and `I` a
  set of coordinates on which the functionals `a ↦ a₃₊ᵢ` are a basis of the span of all of them
  (`exists_linearIndepOn_extension`), the chart `K = Iᶜ` works: for `w ∈ W ∩ span(b')`, `J(w, A) = 0`
  forces `wᵢ = 0` (`i ∈ I`, linear independence), so `w ∈ A`, and then its `I`-coordinates vanish.
* `graph`: if `W` is also coisotropic (`W^⊥ ⊆ W`) and transverse to `K`, then `W` has rows
  `rᵢ = bᵢ + Σⱼ Sᵢⱼ b'ⱼ` (`W` is spanned by them), with `Sⱼᵢ = sᵢ sⱼ Sᵢⱼ` (`sg`).  The projection to the
  `b`-coordinates is onto, else a functional `y` vanishing on its image gives `v = Σ sⱼ yⱼ b'ⱼ ∈ W^⊥ ⊆ W`.
* `transverse_of_det`: a nonzero `3 × 3` minor of the rows on the `b`-coordinates of another chart gives
  transversality to it.
* `first_chart`: the first chart (in the order `chartK c`, `c < 8`) to which `W` is transverse: the rows,
  and every earlier chart has a zero minor.  This is what the kernel check of the certificate consumes.
-/

namespace SRG88O5O11.LagrChart

open Finset

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

abbrev F := ZMod 5
abbrev V := Fin 6 → F

def lo (i : Fin 3) : Fin 6 := ⟨i, by omega⟩
def hi (i : Fin 3) : Fin 6 := ⟨i + 3, by omega⟩

/-- The standard alternating form `J = [[0, I], [−I, 0]]`. -/
def J : LinearMap.BilinForm F V :=
  LinearMap.mk₂ F (fun x y => ∑ i : Fin 3, (x (lo i) * y (hi i) - x (hi i) * y (lo i)))
    (fun x x' y => by simp only [Pi.add_apply, ← sum_add_distrib]; congr 1; ext i; ring)
    (fun a x y => by simp only [Pi.smul_apply, smul_eq_mul, mul_sum]; congr 1; ext i; ring)
    (fun x y y' => by simp only [Pi.add_apply, ← sum_add_distrib]; congr 1; ext i; ring)
    (fun a x y => by simp only [Pi.smul_apply, smul_eq_mul, mul_sum]; congr 1; ext i; ring)

theorem J_apply (x y : V) : J x y = ∑ i : Fin 3, (x (lo i) * y (hi i) - x (hi i) * y (lo i)) := rfl

theorem J_antisymm (x y : V) : J y x = -J x y := by
  simp only [J_apply, ← sum_neg_distrib]; congr 1; ext i; ring

/-! ### Charts -/

def posB (K : Fin 3 → Bool) (i : Fin 3) : Fin 6 := if K i then lo i else hi i
def posB' (K : Fin 3 → Bool) (i : Fin 3) : Fin 6 := if K i then hi i else lo i
/-- `J(bᵢ, b'ᵢ)`. -/
def sg (K : Fin 3 → Bool) (i : Fin 3) : F := if K i then 1 else -1

theorem sg_mul_self (K : Fin 3 → Bool) (i : Fin 3) : sg K i * sg K i = 1 := by
  unfold sg; split_ifs <;> ring

theorem posB_ne_posB' (K : Fin 3 → Bool) (i j : Fin 3) : posB K i ≠ posB' K j := by
  unfold posB posB'
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp only [lo, hi, ne_eq, Fin.ext_iff] <;> omega
  · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    split_ifs <;> simp only [lo, hi, ne_eq, Fin.ext_iff] <;> omega

theorem posB'_inj (K : Fin 3 → Bool) {i j : Fin 3} (h : posB' K i = posB' K j) : i = j := by
  unfold posB' at h; split_ifs at h <;> simp only [lo, hi, Fin.ext_iff] at h <;> omega

/-- `J` in the coordinates of a chart. -/
theorem J_chart (K : Fin 3 → Bool) (x y : V) :
    J x y = ∑ k : Fin 3, sg K k * (x (posB K k) * y (posB' K k) - x (posB' K k) * y (posB K k)) := by
  rw [J_apply]; refine sum_congr rfl fun k _ => ?_
  unfold sg posB posB'; split_ifs <;> ring

theorem sum_single_apply (c : Fin 3 → F) (q : Fin 3 → Fin 6) (x : Fin 6) :
    (∑ j, c j • Pi.single (q j) (1 : F) : V) x = ∑ j, if q j = x then c j else 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, eq_comm]

/-- `W ∩ span(b') = 0`. -/
def Transverse (W : Submodule F V) (K : Fin 3 → Bool) : Prop :=
  ∀ w ∈ W, (∀ i, w (posB K i) = 0) → w = 0

def Isotropic (W : Submodule F V) : Prop := ∀ x ∈ W, ∀ y ∈ W, J x y = 0

/-- `W^⊥ ⊆ W`. -/
def CoIsotropic (W : Submodule F V) : Prop := ∀ v : V, (∀ w ∈ W, J v w = 0) → v ∈ W

/-! ### Every isotropic subspace is transverse to a chart -/

theorem exists_transverse (W : Submodule F V) (hW : Isotropic W) : ∃ K, Transverse W K := by
  classical
  let A : Submodule F V :=
    W ⊓ ⨅ i : Fin 3, LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : Fin 6 => F) (lo i))
  have memA : ∀ x, x ∈ A ↔ x ∈ W ∧ ∀ i, x (lo i) = 0 := fun x => by
    simp only [A, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
  let π : Fin 3 → Module.Dual F A := fun i =>
    (LinearMap.proj (R := F) (φ := fun _ : Fin 6 => F) (hi i)).comp A.subtype
  have hπ : ∀ i (x : A), π i x = (x : V) (hi i) := fun _ _ => rfl
  obtain ⟨b, -, -, hspan, hli⟩ :=
    exists_linearIndepOn_extension (K := F) (v := π) (linearIndepOn_empty F π)
      (Set.empty_subset (Set.univ : Set (Fin 3)))
  refine ⟨fun i => decide (i ∉ b), fun w hw hb => ?_⟩
  have hlo_nb : ∀ i, i ∉ b → w (lo i) = 0 := fun i h => by simpa [posB, h] using hb i
  have hhi_b : ∀ i, i ∈ b → w (hi i) = 0 := fun i h => by simpa [posB, h] using hb i
  -- step 1: `J(w, A) = 0` and the independence of `π` on `b` give `w (lo i) = 0`
  have hlo : ∀ i, w (lo i) = 0 := by
    let l : Fin 3 →₀ F := Finsupp.equivFunOnFinite.symm fun i => w (lo i)
    have hl : l ∈ Finsupp.supported F F b := by
      rw [Finsupp.mem_supported']
      intro i hi'
      simp only [l, Finsupp.coe_equivFunOnFinite_symm]
      exact hlo_nb i hi'
    have key : Finsupp.linearCombination F π l = 0 := by
      refine LinearMap.ext fun x => ?_
      obtain ⟨hxW, hx0⟩ := (memA x).mp x.2
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype l (fun i a => a • π i) (fun i => zero_smul F _)]
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, hπ, smul_eq_mul,
        LinearMap.zero_apply, l, Finsupp.coe_equivFunOnFinite_symm]
      have := hW w hw x hxW
      rw [J_apply] at this
      simpa [hx0] using this
    have h0 := linearIndepOn_iff.mp hli l hl key
    intro i
    have := congrArg (fun l : Fin 3 →₀ F => l i) h0
    simpa [l] using this
  -- step 2: so `w ∈ A`; its coordinates on `b` vanish, hence all (`π i ∈ span (π '' b)`)
  have hwA : w ∈ A := (memA w).mpr ⟨hw, hlo⟩
  have hhi : ∀ j, w (hi j) = 0 := by
    intro j
    have hle : Submodule.span F (π '' b) ≤ LinearMap.ker (Module.Dual.eval F A ⟨w, hwA⟩) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hib, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, hπ]
      exact hhi_b i hib
    have := hle (hspan ⟨j, Set.mem_univ _, rfl⟩)
    simpa [LinearMap.mem_ker, Module.Dual.eval_apply, hπ] using this
  funext q
  have hq : (∃ i, q = lo i) ∨ (∃ i, q = hi i) := by revert q; decide
  rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [hlo i, Pi.zero_apply]
  · rw [hhi i, Pi.zero_apply]

/-! ### Graph form in a transverse chart -/

theorem J_single_posB' (K : Fin 3 → Bool) (x : V) (j : Fin 3) :
    J x (Pi.single (posB' K j) 1) = sg K j * x (posB K j) := by
  rw [J_chart K]
  simp only [Pi.single_apply, (posB_ne_posB' K _ j), ite_false, mul_zero, sub_zero]
  rw [sum_eq_single j]
  · simp
  · intro k _ hk; rw [ite_eq_right (fun h => hk (posB'_inj K h))]; ring
  · simp

theorem graph (W : Submodule F V) (hmax : CoIsotropic W) (K : Fin 3 → Bool)
    (hK : Transverse W K) :
    ∃ r : Fin 3 → V, (∀ i, r i ∈ W) ∧ (∀ i j, r i (posB K j) = if i = j then 1 else 0) ∧
      ∀ w ∈ W, w = ∑ i, w (posB K i) • r i := by
  classical
  let p : W →ₗ[F] (Fin 3 → F) :=
    (LinearMap.pi fun i => LinearMap.proj (R := F) (φ := fun _ : Fin 6 => F) (posB K i)).comp W.subtype
  have hp : ∀ w : W, p w = fun i => (w : V) (posB K i) := fun _ => rfl
  have hsurj : LinearMap.range p = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range p) (lt_top_iff_ne_top.mpr hne)
    set y : Fin 3 → F := fun j => f (Pi.single j 1) with hy
    have hf : ∀ z, f z = ∑ j, z j * y j := by
      intro z
      conv_lhs => rw [pi_eq_sum_univ z]
      simp only [map_sum, map_smul, smul_eq_mul, y]
      refine sum_congr rfl fun x _ => ?_
      congr 2; ext j; simp [Pi.single_apply, eq_comm]
    set v : V := ∑ j, (sg K j * y j) • Pi.single (posB' K j) (1 : F) with hv
    have hJ : ∀ w ∈ W, J w v = 0 := by
      intro w hw
      have h2 : f (p ⟨w, hw⟩) = 0 := hle ⟨⟨w, hw⟩, rfl⟩
      rw [hf, hp] at h2
      rw [hv, map_sum]
      simp only [map_smul, J_single_posB', smul_eq_mul]
      rw [← h2]; refine sum_congr rfl fun j _ => ?_
      linear_combination (y j * w (posB K j)) * sg_mul_self K j
    have hvW : v ∈ W := hmax v fun w hw => by rw [J_antisymm, hJ w hw, neg_zero]
    have hv0 : v = 0 := hK v hvW fun i => by
      rw [hv, sum_single_apply]
      exact sum_eq_zero fun j _ => ite_eq_right (posB_ne_posB' K i j).symm
    have hy0 : ∀ j, y j = 0 := by
      intro j
      have h := congrFun hv0 (posB' K j)
      rw [hv, sum_single_apply, sum_eq_single j (fun k _ hk => ite_eq_right fun h => hk (posB'_inj K h))
        (by simp)] at h
      simp only [ite_true, Pi.zero_apply] at h
      have := congrArg (sg K j * ·) h
      simp only [← mul_assoc, sg_mul_self, one_mul, mul_zero] at this
      exact this
    exact hf0 (LinearMap.ext fun z => by simp [hf z, hy0])
  have hr : ∀ i, ∃ w : W, p w = Pi.single i 1 := fun i => by
    have : Pi.single i (1 : F) ∈ LinearMap.range p := hsurj ▸ Submodule.mem_top
    exact this
  choose r hr using hr
  refine ⟨fun i => r i, fun i => (r i).2, fun i j => ?_, fun w hw => ?_⟩
  · have := congrFun (hr i) j
    rw [hp] at this
    simp only at this
    show (r i : V) (posB K j) = _
    rw [this, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  · have hu : w - ∑ i, w (posB K i) • (r i : V) ∈ W :=
      sub_mem hw (sum_mem fun i _ => W.smul_mem _ (r i).2)
    have h0 := hK _ hu fun j => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_eq_single j]
      · have := congrFun (hr j) j
        rw [hp] at this
        simp only at this
        rw [this]; simp
      · intro k _ hk
        have := congrFun (hr k) j
        rw [hp] at this
        simp only at this
        rw [this, Pi.single_apply, ite_eq_right (Ne.symm hk), mul_zero]
      · simp
    exact sub_eq_zero.mp h0

/-- The rows of an isotropic graph: `Sⱼᵢ = sᵢ sⱼ Sᵢⱼ` for `Sᵢⱼ = rᵢ(b'ⱼ)`. -/
theorem graph_symm (K : Fin 3 → Bool) (r : Fin 3 → V)
    (hr : ∀ i j, r i (posB K j) = if i = j then 1 else 0) (hiso : ∀ i j, J (r i) (r j) = 0) (i j : Fin 3) :
    r j (posB' K i) = sg K i * sg K j * r i (posB' K j) := by
  have h : sg K i * r j (posB' K i) - sg K j * r i (posB' K j) = 0 := by
    rw [← hiso i j, J_chart K]
    simp [hr, mul_sub, sum_sub_distrib]
  linear_combination sg K i * h - r j (posB' K i) * sg_mul_self K i

/-! ### Transversality from a minor -/

theorem transverse_of_det (W : Submodule F V) (r : Fin 3 → V) (hspan : ∀ w ∈ W, ∃ a : Fin 3 → F, w = ∑ i, a i • r i)
    (K' : Fin 3 → Bool) (hdet : (Matrix.of fun i j => r i (posB K' j)).det ≠ 0) : Transverse W K' := by
  intro w hw h0
  obtain ⟨a, rfl⟩ := hspan w hw
  have ha : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun j => by
    have := h0 j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this)
  simp [ha]

/-! ### The first transverse chart -/

/-- Chart number `c < 8` is the subset `7 − c` of `{0, 1, 2}` (the order of the certificate). -/
def chartK (c : ℕ) (i : Fin 3) : Bool := (7 - c) / 2 ^ (i : ℕ) % 2 == 1

theorem chartK_surj : ∀ K : Fin 3 → Bool, ∃ c < 8, chartK c = K := by decide

theorem first_chart (W : Submodule F V) (hiso : Isotropic W) (hmax : CoIsotropic W) :
    ∃ c < 8, ∃ r : Fin 3 → V, (∀ i, r i ∈ W) ∧
      (∀ i j, r i (posB (chartK c) j) = if i = j then 1 else 0) ∧
      (∀ w ∈ W, w = ∑ i, w (posB (chartK c) i) • r i) ∧
      ∀ c' < c, (Matrix.of fun i j => r i (posB (chartK c') j)).det = 0 := by
  classical
  obtain ⟨K, hK⟩ := exists_transverse W hiso
  obtain ⟨c, hc8, rfl⟩ := chartK_surj K
  have hex : ∃ c, c < 8 ∧ Transverse W (chartK c) := ⟨c, hc8, hK⟩
  obtain ⟨hlt, htr⟩ := Nat.find_spec hex
  obtain ⟨r, hrW, hr, hsp⟩ := graph W hmax _ htr
  refine ⟨Nat.find hex, hlt, r, hrW, hr, hsp, fun c' hc' => ?_⟩
  by_contra hdet
  exact Nat.find_min hex hc' ⟨hc'.trans hlt,
    transverse_of_det W r (fun w hw => ⟨_, hsp w hw⟩) _ hdet⟩

end SRG88O5O11.LagrChart
