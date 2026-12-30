import KovalSRG69.Catalogue.InvRow

/-!
# The checks of a row with many chunks

The check of the chunk `j` of a row reads the entries `j` of the lists `front`, `lcounts`, `kcounts`, `ncounts`.  A
block of chunks can be checked as `(List.range' a n).all fun j => … (front.getD j _) …`, but then the kernel walks to
the entry `j` from the beginning of each list, for every `j`, and keeps the intermediate terms.  The rows whose
enumeration goes up to the norm 4 have up to 44,103 chunks, and their last blocks would need hundreds of GB.
`chunksB` walks along the lists once instead.  The blocks of a row are put together one after another
(`ChunksUpTo.step`), and `ChunksUpTo` for all chunks is what `rowOK_of_checks` and `invOK_of_checks` need.

For the same reason the bounds of the levels are computed one by one in these rows (`prod_range_of_levels`), and the
list `front` is stored with salts (`unsalt`): the packed starts of the chunks end with more than 64 zero bits.
-/

namespace KovalSRG69.Catalogue

/-- The first entry of the rest of a list from the place `a` on. -/
theorem headD_drop {α : Type*} (l : List α) (a : ℕ) (d : α) : (l.drop a).headD d = l.getD a d := by
  rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

/-- A product over `i < n` from its factors, computed one by one. -/
theorem prod_range_of_levels {f : ℕ → ℕ} (l : List ℕ) (h : ∀ i < l.length, f i = l.getD i 1) :
    ∏ i ∈ Finset.range l.length, f i = l.prod := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.prod_cons, mul_comm, h 0 (by simp),
      ih fun i hi => h (i + 1) (by simpa using hi)]
    rfl

namespace RowData

variable (R : RowData)

/-- The checks of the first `n` chunks of the lists. -/
noncomputable def chunksB : ℕ → List (ℕ × ℕ) → List (List ℕ) → List (List (List (List ℕ))) → List (List ℕ) → Bool
  | 0, _, _, _, _ => true
  | n + 1, front, lcounts, kcounts, ncounts =>
    (R.chunkFull (front.headD (0, 0)) (lcounts.headD []) (kcounts.headD []) &&
      R.chunkInv (front.headD (0, 0)) (ncounts.headD [])) &&
    chunksB n front.tail lcounts.tail kcounts.tail ncounts.tail

/-- The chunks `j < m` of a row pass their checks. -/
def ChunksUpTo (front : List (ℕ × ℕ)) (lcounts : List (List ℕ)) (kcounts : List (List (List (List ℕ))))
    (ncounts : List (List ℕ)) (m : ℕ) : Prop :=
  ∀ j < m, R.chunkFull (front.getD j (0, 0)) (lcounts.getD j []) (kcounts.getD j []) = true ∧
    R.chunkInv (front.getD j (0, 0)) (ncounts.getD j []) = true

variable {R} {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)} {kcounts : List (List (List (List ℕ)))}
  {ncounts : List (List ℕ)}

theorem chunksUpTo_zero : R.ChunksUpTo front lcounts kcounts ncounts 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- One more block: the `n` chunks after the first `a`. -/
theorem ChunksUpTo.step {a : ℕ} (h : R.ChunksUpTo front lcounts kcounts ncounts a) (n : ℕ)
    (hb : R.chunksB n (front.drop a) (lcounts.drop a) (kcounts.drop a) (ncounts.drop a) = true) :
    R.ChunksUpTo front lcounts kcounts ncounts (a + n) := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih =>
    simp only [chunksB, headD_drop, List.tail_drop, Bool.and_eq_true] at hb
    rw [Nat.add_succ, ← Nat.succ_add]
    refine ih (fun j hj => ?_) hb.2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [h j hj, hb.1]

/-- One more chunk, which passed its check by itself (`chunkFull_of_blocks`). -/
theorem ChunksUpTo.step_chunk {a : ℕ} (h : R.ChunksUpTo front lcounts kcounts ncounts a)
    (hc : R.chunkFull (front.getD a (0, 0)) (lcounts.getD a []) (kcounts.getD a []) = true ∧
      R.chunkInv (front.getD a (0, 0)) (ncounts.getD a []) = true) :
    R.ChunksUpTo front lcounts kcounts ncounts (a + 1) := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  exacts [h j hj, hc]

end RowData

end KovalSRG69.Catalogue
