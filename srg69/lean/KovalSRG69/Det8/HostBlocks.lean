import KovalSRG69.Catalogue.ChunkBlocks
import KovalSRG69.Det8.HostCheck

/-!
# The checks of the hosts of a row with many chunks

The records of the chunk `j` of a row are checked with the entries `j` of the lists `front`, `candsC` and `rootsC`.
As in `Catalogue/ChunkBlocks.lean`, `recsB` walks along these lists once for a block of chunks, and the blocks are put
together one after another (`RecsUpTo.step`).
-/

namespace KovalSRG69.Det8.Host

open KovalSRG69.Catalogue

variable (R : RowData) (D : HostsData)

/-- The checks of the records of one chunk, with the candidates `cs` and the root positions `rs` of the chunk. -/
noncomputable def chunkRecsB (st : ℕ × ℕ) (cs : List (ℕ × List ℤ)) (rs : List (ℕ × ℕ × ℕ)) : Bool :=
  (R.toSetup.chunk R.fuel R.k0 st).all fun r =>
    decide (r ≠ bad) && D.recB cs rs r.1 (r.2, decodeF (2 ^ R.F) R.OFF R.n r.1)

/-- The checks of the records of the first `n` chunks of the lists. -/
noncomputable def recsB : ℕ → List (ℕ × ℕ) → List (List (ℕ × List ℤ)) → List (List (ℕ × ℕ × ℕ)) → Bool
  | 0, _, _, _ => true
  | n + 1, front, candsC, rootsC =>
    chunkRecsB R D (front.headD (0, 0)) (candsC.headD []) (rootsC.headD []) &&
      recsB n front.tail candsC.tail rootsC.tail

/-- The records of the chunks `j < m` pass their checks. -/
def RecsUpTo (front : List (ℕ × ℕ)) (m : ℕ) : Prop :=
  ∀ j < m, chunkRecsB R D (front.getD j (0, 0)) (D.candsC.getD j []) (D.rootsC.getD j []) = true

variable {R D} {front : List (ℕ × ℕ)}

theorem recsUpTo_zero : RecsUpTo R D front 0 := fun _ h => absurd h (Nat.not_lt_zero _)

/-- One more block: the `n` chunks after the first `a`. -/
theorem RecsUpTo.step {a : ℕ} (h : RecsUpTo R D front a) (n : ℕ)
    (hb : recsB R D n (front.drop a) (D.candsC.drop a) (D.rootsC.drop a) = true) : RecsUpTo R D front (a + n) := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih =>
    simp only [recsB, headD_drop, List.tail_drop, Bool.and_eq_true] at hb
    rw [Nat.add_succ, ← Nat.succ_add]
    refine ih (fun j hj => ?_) hb.2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [h j hj, hb.1]

end KovalSRG69.Det8.Host
