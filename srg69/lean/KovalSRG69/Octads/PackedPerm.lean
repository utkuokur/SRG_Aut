import KovalSRG69.Octads.BaseFormula
import KovalSRG69.Octads.Nbhd

/-!
# Packed permutations and words in generators

A permutation is packed as the number `n` with the image of `i` in the bits `5i, …, 5i+4` (`pget n i`); the
kernel reads it with shifts.  `pmask n m` moves the bits of the mask `m` (`ofMask_pmask`).  A *word* is a list of
indices into a list of generators; `wordMask gens w m` applies the generators one after another.  When every
generator is a permutation preserving the code (`genOK`), so is every word (`wordEmb`, `mem_concrete_wordEmb`), and
a design moved by a word is a design (`IsOctadDesign.mapEmb`).  The check that each generator preserves the code is
then done once per generator, not once per element of the case split.
-/

namespace KovalSRG69.Octads

open Finset
open SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

/-- An embedding commutes with symmetric differences. -/
theorem map_symmDiff' (f : Fin 24 ↪ Fin 24) (A B : Finset (Fin 24)) :
    (symmDiff A B).map f = symmDiff (A.map f) (B.map f) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_symmDiff]
  constructor
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl ⟨⟨a, ha.1, rfl⟩, fun ⟨b, hb, hba⟩ => ha.2 (f.injective hba ▸ hb)⟩
    · exact Or.inr ⟨⟨a, ha.1, rfl⟩, fun ⟨b, hb, hba⟩ => ha.2 (f.injective hba ▸ hb)⟩
  · rintro (⟨⟨a, ha, rfl⟩, h⟩ | ⟨⟨a, ha, rfl⟩, h⟩)
    · exact ⟨a, Or.inl ⟨ha, fun hb => h ⟨a, hb, rfl⟩⟩, rfl⟩
    · exact ⟨a, Or.inr ⟨ha, fun hb => h ⟨a, hb, rfl⟩⟩, rfl⟩

def pfunP (n : ℕ) (i : Fin 24) : Fin 24 := ⟨pget n i % 24, Nat.mod_lt _ (by norm_num)⟩

theorem pget_lt {n : ℕ} (hn : validP n = true) {i : ℕ} (hi : i < 24) : pget n i < 24 := by
  simp only [validP, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hn
  exact hn.1 i hi

theorem pfunP_val {n : ℕ} (hn : validP n = true) (i : Fin 24) : (pfunP n i : ℕ) = pget n i :=
  Nat.mod_eq_of_lt (pget_lt hn i.2)

theorem pfunP_injective {n : ℕ} (hn : validP n = true) : Function.Injective (pfunP n) := by
  intro i j h
  have hnd : ((List.range 24).map (pget n)).Nodup := by
    simp only [validP, Bool.and_eq_true, decide_eq_true_eq] at hn; exact hn.2
  have h' : pget n i = pget n j := by rw [← pfunP_val hn, ← pfunP_val hn, h]
  exact Fin.ext ((List.inj_on_of_nodup_map hnd) (List.mem_range.2 i.2) (List.mem_range.2 j.2) h')

def pembP (n : ℕ) (hn : validP n = true) : Fin 24 ↪ Fin 24 := ⟨pfunP n, pfunP_injective hn⟩

theorem testBit_pmaskAux (n m j : ℕ) : ∀ k,
    (pmaskAux n m k).testBit j = true ↔ ∃ i < k, m.testBit i = true ∧ pget n i = j
  | 0 => by simp [pmaskAux]
  | k + 1 => by
    rw [pmaskAux, Nat.testBit_or, Bool.or_eq_true, testBit_pmaskAux n m j k]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · split_ifs at h with hk
        · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
          exact ⟨k, by omega, hk, by simpa using h⟩
        · simp at h
    · rintro ⟨i, hi, hm, hj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inl ⟨i, hi, hm, hj⟩
      · right
        simp only [hm, ite_true, Nat.one_shiftLeft, Nat.testBit_two_pow]
        simpa using hj

theorem ofMask_pmask {n : ℕ} (hn : validP n = true) (m : ℕ) :
    ofMask (pmask n m) = (ofMask m).map (pembP n hn) := by
  ext j
  rw [mem_ofMask, pmask, testBit_pmaskAux, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, hm, hj⟩
    refine ⟨⟨i, hi⟩, mem_ofMask.2 hm, Fin.ext ?_⟩
    rw [← hj]
    exact pfunP_val hn ⟨i, hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, i.2, mem_ofMask.1 hi, (pfunP_val hn i).symm⟩

theorem pmask_lt {n : ℕ} (hn : validP n = true) (m : ℕ) : pmask n m < 2 ^ 24 := by
  suffices ∀ k ≤ 24, pmaskAux n m k < 2 ^ 24 from this 24 le_rfl
  intro k
  induction k with
  | zero => simp [pmaskAux]
  | succ k ih =>
    intro hk
    rw [pmaskAux]
    refine Nat.or_lt_two_pow (ih (by omega)) ?_
    split_ifs
    · rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (pget_lt hn (by omega))
    · norm_num

/-! ### Words -/

theorem genOK_valid {n : ℕ} (h : genOK n = true) : validP n = true := by
  simp only [genOK, Bool.and_eq_true] at h; exact h.1

/-- The embedding of a word. -/
def wordEmb (gens : List ℕ) : (w : List ℕ) → wordOK gens w = true → (Fin 24 ↪ Fin 24)
  | [], _ => Function.Embedding.refl _
  | g :: w, h => by
    simp only [wordOK, List.all_cons, Bool.and_eq_true] at h
    exact (wordEmb gens w (by simpa [wordOK] using h.2)).trans (pembP _ (genOK_valid h.1))

theorem ofMask_wordMask (gens : List ℕ) : ∀ (w : List ℕ) (h : wordOK gens w = true) (m : ℕ),
    ofMask (wordMask gens w m) = (ofMask m).map (wordEmb gens w h)
  | [], _, m => by simp [wordMask, wordEmb]
  | g :: w, h, m => by
    simp only [wordOK, List.all_cons, Bool.and_eq_true] at h
    simp only [wordMask, List.foldr_cons]
    rw [ofMask_pmask (genOK_valid h.1)]
    have ih := ofMask_wordMask gens w (by simpa [wordOK] using h.2) m
    rw [show w.foldr (fun g acc => pmask (gens.getD g 0) acc) m = wordMask gens w m from rfl, ih,
      Finset.map_map]
    rfl

/-- **A generator preserves the code.** -/
theorem mem_concrete_pembP {n : ℕ} (hn : genOK n = true) {T : Finset (Fin 24)}
    (hT : wordOf T ∈ extendedBinaryGolayConcrete) :
    wordOf (T.map (pembP n (genOK_valid hn))) ∈ extendedBinaryGolayConcrete := by
  have hv := genOK_valid hn
  have hpres : preservesP n = true := by simp only [genOK, Bool.and_eq_true] at hn; exact hn.2
  have hrow : ∀ i < 12, wordOf ((ofMask (rowMask i)).map (pembP n hv)) ∈ extendedBinaryGolayConcrete :=
    fun i hi => by
      have := List.all_eq_true.1 hpres i (List.mem_range.2 hi)
      rw [inCodeB_iff, ofMask_pmask hv] at this
      exact this
  have key : ∀ msg k, k ≤ 12 →
      wordOf ((ofMask (xorSpanAux msg k)).map (pembP n hv)) ∈ extendedBinaryGolayConcrete := by
    intro msg k
    induction k with
    | zero =>
      intro _
      have : ofMask (xorSpanAux msg 0) = ∅ := by ext j; simp [xorSpanAux, mem_ofMask]
      rw [this, Finset.map_empty]
      exact extendedBinaryGolayConcrete_linear.1
    | succ k ih =>
      intro hk
      rw [xorSpanAux, ofMask_xor, map_symmDiff']
      refine mem_concrete_symmDiff (ih (by omega)) ?_
      split_ifs
      · exact hrow k (by omega)
      · have : ofMask 0 = ∅ := by ext j; simp [mem_ofMask]
        rw [this, Finset.map_empty]
        exact extendedBinaryGolayConcrete_linear.1
  have h := key (octMsg T) 12 le_rfl
  rwa [← xorSpan, ofMask_xorSpan_octMsg hT] at h

/-- **A word preserves the code.** -/
theorem mem_concrete_wordEmb (gens : List ℕ) : ∀ (w : List ℕ) (h : wordOK gens w = true) {T : Finset (Fin 24)},
    wordOf T ∈ extendedBinaryGolayConcrete → wordOf (T.map (wordEmb gens w h)) ∈ extendedBinaryGolayConcrete
  | [], _, T, hT => by simpa [wordEmb] using hT
  | g :: w, h, T, hT => by
    simp only [wordOK, List.all_cons, Bool.and_eq_true] at h
    have ih := mem_concrete_wordEmb gens w (by simpa [wordOK] using h.2) hT
    have := mem_concrete_pembP h.1 ih
    simpa [wordEmb, Finset.map_map] using this

variable {V : Type*} [Fintype V] {S : V → Finset (Fin 24)}

/-- **A design moved by a code-preserving embedding is a design.** -/
theorem IsOctadDesign.mapEmb (hS : IsOctadDesign S) (f : Fin 24 ↪ Fin 24)
    (hf : ∀ T : Finset (Fin 24), wordOf T ∈ extendedBinaryGolayConcrete →
      wordOf (T.map f) ∈ extendedBinaryGolayConcrete) : IsOctadDesign fun k => (S k).map f := by
  classical
  have hsurj : Function.Surjective f := (Finite.injective_iff_surjective).1 f.injective
  refine ⟨fun k => ⟨hf _ (hS.octad k).1, by rw [Finset.card_map, (hS.octad k).2]⟩, fun x => ?_, fun x y hxy => ?_⟩
  · obtain ⟨x', rfl⟩ := hsurj x
    simp only [Finset.mem_map' f]
    exact hS.point x'
  · obtain ⟨x', rfl⟩ := hsurj x
    obtain ⟨y', rfl⟩ := hsurj y
    simp only [Finset.mem_map' f]
    exact hS.pair x' y' (fun h => hxy (by rw [h]))

end KovalSRG69.Octads
