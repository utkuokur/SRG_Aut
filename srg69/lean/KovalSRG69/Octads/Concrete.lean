import KovalSRG69.Octads.GolayTransport
import KovalSRG69.RootHost

/-!
# From the glue code to the concrete Golay code

`NoOctadFamily` (`RootHost.lean`) is stated for an abstract code `C` on a finite set `P`: linear, containing every
set which meets all its words evenly, doubly even, without words of size 4.  Such a code on 24 points is an
extended binary Golay code, hence the concrete code `extendedBinaryGolayConcrete` of the vendored Sphere-Packing
files after a bijection `P ≃ Fin 24` (`exists_perm_eq_concrete`).  So `NoOctadFamily` follows from
`NoConcreteOctadDesign`: no family of octads of the concrete code is a 2-(24, 8, 7) design
(`noOctadFamily_of_concrete`).  The family is indexed by any finite type; the design counts force 69 members.
-/

universe u

namespace KovalSRG69.Octads

open Finset
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-- The word of a set of coordinates. -/
def wordOf (T : Finset (Fin 24)) : BinWord 24 := fun i => if i ∈ T then 1 else 0

/-- **No 2-(24, 8, 7) design of concrete octads**: a family of octads of `extendedBinaryGolayConcrete` in which every
point lies in 23 members and every pair of points in 7 does not exist. -/
def NoConcreteOctadDesign : Prop :=
  ∀ (V : Type u) [Fintype V] (S : V → Finset (Fin 24)),
    (∀ k, wordOf (S k) ∈ extendedBinaryGolayConcrete ∧ (S k).card = 8) →
    (∀ x, (univ.filter fun k => x ∈ S k).card = 23) →
    (∀ x y, x ≠ y → (univ.filter fun k => x ∈ S k ∧ y ∈ S k).card = 7) → False

section Transport

variable {X : Type u} [DecidableEq X] {P : Finset X}

/-- The word of a subset of `P`, through a bijection `P ≃ Fin 24`. -/
def wordVia (e : P ≃ Fin 24) (T : Finset X) : BinWord 24 := fun i => if ((e.symm i : P) : X) ∈ T then 1 else 0

theorem wordVia_symmDiff (e : P ≃ Fin 24) (T T' : Finset X) :
    wordVia e (symmDiff T T') = fun i => wordVia e T i + wordVia e T' i := by
  funext i
  simp only [wordVia, Finset.mem_symmDiff]
  by_cases h : ((e.symm i : P) : X) ∈ T <;> by_cases h' : ((e.symm i : P) : X) ∈ T' <;> simp [h, h']

theorem card_filter_wordVia (e : P ≃ Fin 24) {T : Finset X} (hT : T ⊆ P) :
    (univ.filter fun i : Fin 24 => ((e.symm i : P) : X) ∈ T).card = T.card := by
  refine Finset.card_bij (fun i _ => ((e.symm i : P) : X)) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i _ j _ hij => e.symm.injective (Subtype.ext hij)) (fun x hx => ?_)
  exact ⟨e ⟨x, hT hx⟩, by simp [hx], by simp⟩

theorem weight_wordVia (e : P ≃ Fin 24) {T : Finset X} (hT : T ⊆ P) : weight (wordVia e T) = T.card := by
  have := card_filter_wordVia e hT
  simpa [weight, wordVia] using this

theorem dot_wordVia (e : P ≃ Fin 24) {T : Finset X} (hT : T ⊆ P) (T' : Finset X) :
    dot (wordVia e T) (wordVia e T') = ((T ∩ T').card : ZMod 2) := by
  have h := card_filter_wordVia e (T := T ∩ T') (fun x hx => hT (Finset.mem_inter.1 hx).1)
  simp only [dot, wordVia, mul_ite, mul_one, mul_zero]
  rw [← h, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : ((e.symm i : P) : X) ∈ T <;> by_cases h2 : ((e.symm i : P) : X) ∈ T' <;> simp [h1, h2]

/-- Every word is the word of a subset of `P`. -/
theorem exists_wordVia (e : P ≃ Fin 24) (v : BinWord 24) : ∃ T ⊆ P, wordVia e T = v := by
  refine ⟨(univ.filter fun i => v i = 1).image fun i => ((e.symm i : P) : X), fun x hx => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact (e.symm i).2
  · funext i
    have hinj : ∀ j, ((e.symm j : P) : X) = ((e.symm i : P) : X) → j = i := fun j hj =>
      e.symm.injective (Subtype.ext hj)
    simp only [wordVia, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hv
    · exact hv.choose_spec.1.symm.trans (congrArg v (hinj _ hv.choose_spec.2))
    · rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (v i) with h | h
      · exact h.symm
      · exact absurd ⟨i, h, rfl⟩ hv

end Transport

section Golay

variable {X : Type u} [DecidableEq X] {P : Finset X} {C : Set (Finset X)}

/-- The words of the sets of `C`. -/
def codeVia (e : P ≃ Fin 24) (C : Set (Finset X)) : Code 24 := {v | ∃ T ∈ C, wordVia e T = v}

theorem codeVia_linear (e : P ≃ Fin 24) (h0 : ∅ ∈ C) (hsymm : ∀ T ∈ C, ∀ T' ∈ C, symmDiff T T' ∈ C) :
    IsLinearCode (codeVia e C) := by
  refine ⟨⟨∅, h0, funext fun i => by simp [wordVia]⟩, ?_⟩
  rintro x y ⟨T, hT, rfl⟩ ⟨T', hT', rfl⟩
  exact ⟨symmDiff T T', hsymm T hT T' hT', wordVia_symmDiff e T T'⟩

theorem even_inter_of_doublyEven (h4 : ∀ T ∈ C, 4 ∣ T.card ∧ T.card ≠ 4)
    (hsymm : ∀ T ∈ C, ∀ T' ∈ C, symmDiff T T' ∈ C) {T T' : Finset X} (hT : T ∈ C) (hT' : T' ∈ C) :
    Even (T ∩ T').card := by
  have h1 := (h4 T hT).1
  have h2 := (h4 T' hT').1
  have h3 := (h4 _ (hsymm T hT T' hT')).1
  have hc : (symmDiff T T').card + 2 * (T ∩ T').card = T.card + T'.card := by
    have e1 := Finset.card_sdiff_add_card_inter T T'
    have e2 := Finset.card_sdiff_add_card_inter T' T
    have e3 : (symmDiff T T').card = (T \ T').card + (T' \ T).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    rw [Finset.inter_comm] at e2
    omega
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc'⟩ := h3
  exact ⟨a + b - c, by omega⟩

/-- **The glue code is an extended binary Golay code.** -/
theorem codeVia_golay (e : P ≃ Fin 24) (hP : ∀ T ∈ C, T ⊆ P) (h0 : ∅ ∈ C)
    (hsymm : ∀ T ∈ C, ∀ T' ∈ C, symmDiff T T' ∈ C)
    (hdual : ∀ T ⊆ P, (∀ T' ∈ C, Even (T ∩ T').card) → T ∈ C) (h4 : ∀ T ∈ C, 4 ∣ T.card ∧ T.card ≠ 4)
    {B : Finset X} (hB : B ∈ C) (hB8 : B.card = 8) : IsExtendedBinaryGolayCode (codeVia e C) := by
  classical
  have hlin := codeVia_linear e h0 hsymm
  let W : Submodule (ZMod 2) (BinWord 24) := LinearCode.submodule (codeVia e C) hlin
  let Bd := DotBilin.dotBilinForm 24
  have hcast : ∀ n : ℕ, ((n : ZMod 2) = 0 ↔ Even n) := fun n => by
    exact ZMod.natCast_eq_zero_iff_even
  have hW : Bd.orthogonal W = W := by
    ext v
    simp only [LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro hv
      obtain ⟨T, hTP, rfl⟩ := exists_wordVia e v
      refine ⟨T, hdual T hTP fun T' hT' => ?_, rfl⟩
      have h := hv (wordVia e T') ⟨T', hT', rfl⟩
      rw [DotBilin.dotBilinForm_apply, dot_wordVia e (hP T' hT'), hcast, Finset.inter_comm] at h
      exact h
    · rintro ⟨T, hT, rfl⟩ n ⟨T', hT', rfl⟩
      rw [DotBilin.dotBilinForm_apply, dot_wordVia e (hP T' hT'), hcast]
      exact even_inter_of_doublyEven h4 hsymm hT' hT
  have hBnondeg : Bd.Nondegenerate := DotBilin.dotBilinForm_nondegenerate 24
  have hV : Module.finrank (ZMod 2) (BinWord 24) = 24 := Module.finrank_fin_fun (ZMod 2)
  have hWfin : Module.finrank (ZMod 2) W = 12 := by
    have horth := LinearMap.BilinForm.finrank_orthogonal (B := Bd) hBnondeg W
    have hle : Module.finrank (ZMod 2) W ≤ 24 := (Submodule.finrank_le W).trans hV.le
    have heq : Module.finrank (ZMod 2) (Bd.orthogonal W) = Module.finrank (ZMod 2) W :=
      LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hW)
    rw [hV] at horth
    omega
  have hcard : Set.ncard (codeVia e C) = 2 ^ 12 := by
    have hCardW : Fintype.card W = 2 ^ 12 := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
      simpa [ZMod.card, hWfin] using this
    calc Set.ncard (codeVia e C) = Set.ncard (W : Set (BinWord 24)) := rfl
      _ = Nat.card (W : Set (BinWord 24)) := (Nat.card_coe_set_eq _).symm
      _ = Fintype.card W := Nat.card_eq_fintype_card
      _ = 2 ^ 12 := hCardW
  have hdist : minDist (codeVia e C) = 8 := by
    have h8 : 8 ∈ {d : ℕ | ∃ x y : BinWord 24, x ∈ codeVia e C ∧ y ∈ codeVia e C ∧ x ≠ y ∧
        hammingDist x y = d} := by
      refine ⟨wordVia e B, wordVia e ∅, ⟨B, hB, rfl⟩, ⟨∅, h0, rfl⟩, fun h => ?_, ?_⟩
      · have := congrArg weight h
        rw [weight_wordVia e (hP B hB), weight_wordVia e (Finset.empty_subset _), hB8] at this
        simp at this
      · have : (fun i => wordVia e B i + wordVia e ∅ i) = wordVia e B := funext fun i => by simp [wordVia]
        rw [hammingDist, this, weight_wordVia e (hP B hB), hB8]
    refine le_antisymm (Nat.sInf_le h8) (le_csInf ⟨8, h8⟩ ?_)
    rintro d ⟨x, y, ⟨T, hT, rfl⟩, ⟨T', hT', rfl⟩, hne, rfl⟩
    have hST := hsymm T hT T' hT'
    rw [hammingDist, ← wordVia_symmDiff, weight_wordVia e (hP _ hST)]
    obtain ⟨hdvd, h4'⟩ := h4 _ hST
    have h0' : (symmDiff T T').card ≠ 0 := fun h => hne (by
      rw [Finset.card_eq_zero] at h
      rw [symmDiff_eq_bot.1 h])
    omega
  exact ⟨hlin, hcard, hdist⟩

end Golay

/-- **`NoOctadFamily` from its concrete form.**  The design counts give `|P| = 24`; the glue code is an extended
binary Golay code (`codeVia_golay`), carried to `extendedBinaryGolayConcrete` by a bijection `P ≃ Fin 24`; the
octads `S k` become concrete octads forming a 2-(24, 8, 7) design. -/
theorem noOctadFamily_of_concrete (h : NoConcreteOctadDesign.{u}) : NoOctadFamily.{u} := by
  intro X _ P C hP h0 hsymm hdual h4 V _ _ Γ _ hsrg S hS _ h23 h7
  classical
  -- `|P| = 24`
  have hV : Fintype.card V = 69 := hsrg.card
  have hsum : ∑ x ∈ P, (univ.filter fun k => x ∈ S k).card = ∑ k, (S k).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => hP _ (hS k).1 hx
  rw [Finset.sum_congr rfl h23, Finset.sum_congr rfl fun k _ => (hS k).2] at hsum
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, hV] at hsum
  have hP24 : Fintype.card P = 24 := by
    rw [Fintype.card_coe]
    omega
  let e : P ≃ Fin 24 := Fintype.equivFinOfCardEq hP24
  -- the code and the permutation
  obtain ⟨k₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hG := codeVia_golay e hP h0 hsymm hdual h4 (hS k₀).1 (hS k₀).2
  obtain ⟨σ, hσ⟩ := exists_perm_eq_concrete _ hG
  -- the concrete octads
  let S' : V → Finset (Fin 24) := fun k => univ.filter fun i => ((e.symm (σ i) : P) : X) ∈ S k
  let φ : Fin 24 → X := fun i => ((e.symm (σ i) : P) : X)
  have hφ : Function.Injective φ := fun i j hij => σ.injective (e.symm.injective (Subtype.ext hij))
  refine h V S' (fun k => ⟨?_, ?_⟩) (fun i => ?_) (fun i j hij => ?_)
  · rw [← hσ]
    exact ⟨wordVia e (S k), ⟨S k, (hS k).1, rfl⟩, funext fun i => by simp [permuteWord, wordVia, wordOf, S']⟩
  · rw [← (hS k).2]
    refine Finset.card_bij (fun i _ => φ i) (fun i hi => (Finset.mem_filter.1 hi).2)
      (fun i _ j _ hij => hφ hij) (fun x hx => ?_)
    have hxP := hP _ (hS k).1 hx
    exact ⟨σ.symm (e ⟨x, hxP⟩), by simp [S', hx], by simp [φ]⟩
  · simpa [S'] using h23 (φ i) (e.symm (σ i)).2
  · simpa [S'] using h7 (φ i) (e.symm (σ i)).2 (φ j) (e.symm (σ j)).2 (fun h => hij (hφ h))

end KovalSRG69.Octads
