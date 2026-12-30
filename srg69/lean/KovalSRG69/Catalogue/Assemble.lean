import KovalSRG69.Catalogue.Check

/-!
# The bound on `|Aut|` for one lattice

The records of all chunks (`allRecs`) cover the vectors `v ≠ 0` with `Q v ≤ c` up to sign (`cover`), so each class
`C i` of the stabilizer chain is at most the number of records `r` (with a sign) whose packed vector passes the
linear test of level `i` (`ncard_lin_le`).  With the chain bound (`card_le_of_chain`) this gives
`|Aut G| ≤ ∏ count i` (`card_aut_le`).
-/

namespace KovalSRG69.Catalogue

open Finset

namespace RowData

variable {R : RowData}

/-- The records of all chunks. -/
noncomputable def allRecs (R : RowData) (front : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  front.flatMap (R.toSetup.chunk R.fuel R.k0)

/-- The packed vector of a record with a sign. -/
def packOf (R : RowData) (r : ℕ × ℕ) (s : Bool) : ℕ := if s then r.1 else R.toSetup.negPack r.1

/-- The vector of a record with a sign. -/
def decode (R : RowData) (p : (ℕ × ℕ) × Bool) : Fin R.n → ℤ := R.vecOf (R.toSetup.unpack (R.packOf p.1 p.2))

/-- The facts about the enumeration which the kernel checks. -/
structure EnumOK (R : RowData) : Prop where
  fuel : 2 * R.OFF < R.fuel
  k0 : R.k0 ≤ R.n
  E0 : (R.E0 : ℤ) * nget R.sc R.n = R.c * R.Λ
  badFront : bad ∉ R.toSetup.front R.fuel R.k0 R.E0
  badChunks : ∀ st ∈ R.toSetup.front R.fuel R.k0 R.E0, bad ∉ R.toSetup.chunk R.fuel R.k0 st
  digits : 2 * R.OFF ≤ 2 ^ R.F

theorem T_eq' (hs : R.StaticOK) (v : Fin R.n → ℤ) : (R.Λ : ℤ) * Q R.G v = R.toSetup.T 0 (ext v) :=
  hs.represents.T_eq v

theorem vecOf_ext (v : Fin R.n → ℤ) : R.vecOf (ext v) = v := by
  funext a; simp [vecOf, ext]

theorem Q_neg (v : Fin R.n → ℤ) : Q R.G (-v) = Q R.G v := by
  unfold Q; simp [Matrix.mulVec_neg]

/-- Every short nonzero vector is the decoded vector of a record of a chunk, with a sign. -/
theorem cover (hs : R.StaticOK) (he : R.EnumOK) (v : Fin R.n → ℤ) (hv0 : v ≠ 0) (hvc : Q R.G v ≤ R.c) :
    ∃ r ∈ R.allRecs (R.toSetup.front R.fuel R.k0 R.E0), ∃ s : Bool, ∃ x : ℕ → ℤ, R.toSetup.InRange 0 x ∧
      R.packOf r s = R.toSetup.packFrom 0 x ∧ R.vecOf x = v ∧ (r.2 : ℤ) = Q R.G v := by
  have hΛ : (0 : ℤ) < R.Λ := by exact_mod_cast hs.valid.Λpos
  have hT : R.toSetup.T 0 (ext v) ≤ R.toSetup.c * R.toSetup.Λ := by
    rw [← T_eq' hs v]
    simp only [toSetup_c, toSetup_Λ]
    nlinarith
  have hne : ∃ j < R.n, ext v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext fun a => by have := h a a.2; simpa [ext] using this)
  have hext_neg : (fun j => -ext v j) = ext (-v) := by funext j; simp [ext]; split_ifs <;> simp
  rcases Setup.pos_or_neg R.n (ext v) hne with hp | hp
  · obtain ⟨hin, st, hst, q, hq, hm⟩ := hs.valid.chunks_complete R.fuel he.fuel R.k0 R.E0 he.k0 he.E0
      he.badFront he.badChunks (ext v) hT hp
    refine ⟨(R.toSetup.packFrom 0 (ext v), q), List.mem_flatMap.2 ⟨st, hst, hm⟩, true, ext v, hin, rfl,
      vecOf_ext v, ?_⟩
    show (q : ℤ) = Q R.G v
    have := T_eq' hs v
    simp only [toSetup_Λ] at hq
    exact mul_right_cancel₀ hΛ.ne' (by linarith)
  · have hT' : R.toSetup.T 0 (fun j => -ext v j) ≤ R.toSetup.c * R.toSetup.Λ := by
      rw [hext_neg, ← T_eq' hs (-v), Q_neg]
      simp only [toSetup_c, toSetup_Λ]
      nlinarith
    obtain ⟨hin, st, hst, q, hq, hm⟩ := hs.valid.chunks_complete R.fuel he.fuel R.k0 R.E0 he.k0 he.E0
      he.badFront he.badChunks (fun j => -ext v j) hT' hp
    obtain ⟨hneg, hin'⟩ := Setup.negPack_packFrom (S := R.toSetup) _ hin
    have hnn : (fun j => -(fun j => -ext v j) j) = ext v := by funext j; simp
    rw [hnn] at hneg hin'
    refine ⟨(R.toSetup.packFrom 0 (fun j => -ext v j), q), List.mem_flatMap.2 ⟨st, hst, hm⟩, false, ext v, hin',
      hneg, vecOf_ext v, ?_⟩
    show (q : ℤ) = Q R.G v
    have := T_eq' hs (-v)
    rw [← hext_neg, Q_neg] at this
    simp only [toSetup_Λ] at hq
    exact mul_right_cancel₀ hΛ.ne' (by linarith)

/-! ### Counting -/

theorem ncard_le_of_cover {α β : Type*} (C : Set β) (P : List α) (dec : α → β) (test : α → Bool)
    (h : ∀ v ∈ C, ∃ p ∈ P, test p = true ∧ dec p = v) : C.ncard ≤ (P.filter test).length ∧ C.Finite := by
  classical
  have hsub : C ⊆ dec '' ↑(P.filter test).toFinset := fun v hv => by
    obtain ⟨p, hp, ht, rfl⟩ := h v hv
    exact ⟨p, by simp [hp, ht], rfl⟩
  have hfin : (dec '' ↑(P.filter test).toFinset).Finite := Set.Finite.image _ (Finset.finite_toSet _)
  refine ⟨?_, hfin.subset hsub⟩
  calc C.ncard ≤ (dec '' ↑(P.filter test).toFinset).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (↑(P.filter test).toFinset : Set α).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = (P.filter test).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (P.filter test).length := List.toFinset_card_le _

/-- The records with both signs. -/
def signed (recs : List (ℕ × ℕ)) : List ((ℕ × ℕ) × Bool) := recs.flatMap fun r => [(r, true), (r, false)]

theorem length_filter_signed (recs : List (ℕ × ℕ)) (t : (ℕ × ℕ) × Bool → Bool) :
    ((signed recs).filter t).length =
      (recs.filter fun r => t (r, true)).length + (recs.filter fun r => t (r, false)).length := by
  induction recs with
  | nil => rfl
  | cons r rest ih =>
    simp only [signed, List.flatMap_cons, List.filter_append, List.length_append] at ih ⊢
    rw [ih]
    simp only [List.filter_cons]
    split_ifs <;> simp <;> omega

/-- The number of records with a sign whose packed vector passes the linear test of level `i`. -/
def linCount (R : RowData) (i : ℕ) (recs : List (ℕ × ℕ)) : ℕ :=
  (recs.filter fun r => R.linOK i r.1 r.2).length + (recs.filter fun r => R.linOK i (R.toSetup.negPack r.1) r.2).length

/-- The class of level `i` for the linear tests. -/
def linClass (R : RowData) (i : ℕ) : Set (Fin R.n → ℤ) :=
  {v | v ≠ 0 ∧ Q R.G v ≤ R.c ∧ Q R.G v = R.beta i i ∧ ∀ j < i, Bf R.G v (R.b j) = R.beta i j}

theorem ncard_linClass_le (hs : R.StaticOK) (he : R.EnumOK) (i : ℕ) (hi : i ≤ R.n) (hβ : 0 ≤ R.beta i i) :
    (R.linClass i).ncard ≤ R.linCount i (R.allRecs (R.toSetup.front R.fuel R.k0 R.E0)) ∧ (R.linClass i).Finite := by
  have h := ncard_le_of_cover (R.linClass i) (signed (R.allRecs (R.toSetup.front R.fuel R.k0 R.E0))) R.decode
    (fun p => R.linOK i (R.packOf p.1 p.2) p.1.2) (fun v hv => ?_)
  · rw [length_filter_signed] at h
    exact h
  · obtain ⟨hv0, hvc, hq, hb⟩ := hv
    obtain ⟨r, hr, s, x, hin, hpack, hvec, hr2⟩ := cover hs he v hv0 hvc
    refine ⟨(r, s), List.mem_flatMap.2 ⟨r, hr, by cases s <;> simp⟩, ?_, ?_⟩
    · show R.linOK i (R.packOf r s) r.2 = true
      rw [hpack, linOK_iff hs x hin i hi hβ r.2 (by rw [hr2, hvec]), hvec]
      exact ⟨hq, hb⟩
    · show R.vecOf (R.toSetup.unpack (R.packOf r s)) = v
      rw [hpack, ← hvec]
      funext a
      exact Setup.unpack_packFrom (S := R.toSetup) he.digits x hin a a.2

/-! ### The chain -/

/-- The facts about the base which the kernel checks. -/
structure BaseOK (R : RowData) : Prop where
  betaPos : ∀ i < R.n, 1 ≤ R.beta i i
  betaC : ∀ i < R.n, R.beta i i ≤ R.c
  adj : ∀ i j : Fin R.n, ∑ k : Fin R.n, lget R.base k i * lget R.adjB k j = if i = j then R.δ else 0
  δne : R.δ ≠ 0

theorem beta_eq (hs : R.StaticOK) (i j : ℕ) (hj : j < R.n) : R.beta i j = Bf R.G (R.b i) (R.b j) := by
  have := bf_eq hs (fun a => lget R.base i a) j hj
  exact this.symm

theorem smul_mem_linClass (hs : R.StaticOK) (hb : R.BaseOK) (i : ℕ) (hi : i < R.n) (g : autGroup R.G)
    (hg : g ∈ stabUpTo (G := autGroup R.G) R.b i) : g • R.b i ∈ R.linClass i := by
  have hQ : Q R.G (g • R.b i) = R.beta i i := by rw [aut_Q, beta_eq hs i i hi]; rfl
  refine ⟨fun h0 => ?_, by rw [hQ]; exact hb.betaC i hi, hQ, fun j hj => ?_⟩
  · have : Q R.G (g • R.b i) = 0 := by rw [h0]; simp [Q]
    have := hb.betaPos i hi
    omega
  · rw [← hg j hj, aut_Bf, beta_eq hs i j (by omega)]

end RowData

end KovalSRG69.Catalogue
