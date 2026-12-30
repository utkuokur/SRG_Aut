import KovalSRG69.Catalogue.Enum

/-!
# The enumeration in chunks

The top levels (coordinates `n-1, …, k0`) are enumerated with the leaf `stLeaf`, which records the state
`(X, 2E + z)` instead of descending further (`front`); each recorded state starts one chunk, the enumeration of the
coordinates `k0-1, …, 0` from that state (`chunk`).  Kernel checks are then made chunk by chunk, so that no single
check holds the whole enumeration in memory.

`Valid.chunks_complete`: if neither the front nor any chunk records `bad`, then every `x` with `T_0 x ≤ c Λ` whose
highest nonzero coordinate is positive has its record in the chunk of its front state.  `Valid.chunks_sound`: every
record of a chunk is genuine.
-/

namespace KovalSRG69.Catalogue

open Finset

namespace Setup

variable {S : Setup}

/-- The state `(E, z)` of a front record. -/
def stE (r : ℕ × ℕ) : ℕ := r.2 / 2

/-- The flag `z` of a front record. -/
def stZ (r : ℕ × ℕ) : Bool := decide (r.2 % 2 = 1)

/-- The front: the states after the top levels `n-1, …, k0`. -/
noncomputable def front (S : Setup) (fuel k0 E0 : ℕ) : List (ℕ × ℕ) :=
  goL (S.consts fuel) stLeaf (S.levelsSeg k0 (S.n - k0)) 0 E0 true []

/-- The chunk of a front record: the enumeration of the coordinates `k0-1, …, 0` from its state. -/
noncomputable def chunk (S : Setup) (fuel k0 : ℕ) (st : ℕ × ℕ) : List (ℕ × ℕ) :=
  go (S.consts fuel) (S.levelsBelow k0) st.1 (stE st) (stZ st) []

theorem stLeaf_eq (X E : ℕ) (z : Bool) (acc : List (ℕ × ℕ)) :
    stLeaf X E z acc = (X, 2 * E + (if z then 1 else 0)) :: acc := by
  cases z
  · simp [stLeaf, Nat.mul_comm]
  · simp [stLeaf, Nat.mul_comm]

theorem stE_mk (X E : ℕ) (z : Bool) : stE (X, 2 * E + (if z then 1 else 0)) = E := by
  cases z
  · show (2 * E + 0) / 2 = E; omega
  · show (2 * E + 1) / 2 = E; omega

theorem stZ_mk (X E : ℕ) (z : Bool) : stZ (X, 2 * E + (if z then 1 else 0)) = z := by
  cases z
  · show decide ((2 * E + 0) % 2 = 1) = false; simp
  · show decide ((2 * E + 1) % 2 = 1) = true; simp

/-- The start: no coordinate fixed. -/
theorem start_ok (E0 : ℕ) (hE0 : (E0 : ℤ) * S.sc S.n = S.c * S.Λ) (y : ℕ → ℤ) :
    S.StateOK S.n 0 E0 true y := by
  refine ⟨fun j hj => by simp at hj, by simp [packFrom], ?_, by simp⟩
  simp [T, hE0]

/-- Every record of the front is a valid state. -/
theorem Valid.front_sound (hv : S.Valid) (fuel k0 E0 : ℕ) (hk0 : k0 ≤ S.n)
    (hE0 : (E0 : ℤ) * S.sc S.n = S.c * S.Λ) :
    ∀ st ∈ S.front fuel k0 E0, st = bad ∨ ∃ y, S.StateOK k0 st.1 (stE st) (stZ st) y := by
  intro st hst
  have := hv.goL_sound fuel k0 stLeaf (fun r => ∃ y, S.StateOK k0 r.1 (stE r) (stZ r) y)
    (fun X E z y hok acc r hr => by
      rw [stLeaf_eq] at hr
      rcases List.mem_cons.1 hr with h | h
      · subst h; right; right; exact ⟨y, by rw [stE_mk, stZ_mk]; exact hok⟩
      · exact Or.inl h)
    (S.n - k0) (by omega) 0 E0 true (fun _ => 0) (by rw [Nat.add_sub_cancel' hk0]; exact start_ok E0 hE0 _)
    [] st hst
  rcases this with h | h | h
  · exact absurd h (List.not_mem_nil)
  · exact Or.inl h
  · exact Or.inr h

/-- The front contains `bad` or the state of `x` (fixed coordinates `≥ k0` agreeing with `x`). -/
theorem Valid.front_complete (hv : S.Valid) (fuel : ℕ) (hfuel : 2 * S.OFF < fuel) (k0 E0 : ℕ) (hk0 : k0 ≤ S.n)
    (hE0 : (E0 : ℤ) * S.sc S.n = S.c * S.Λ) (x : ℕ → ℤ) (hshort : S.T 0 x ≤ S.c * S.Λ) (hpos : Pos S.n x) :
    bad ∈ S.front fuel k0 E0 ∨ ∃ st ∈ S.front fuel k0 E0, ∃ y, S.StateOK k0 st.1 (stE st) (stZ st) y ∧
      (∀ j ∈ Ico k0 S.n, x j = y j) ∧ (stZ st = true → Pos k0 x) := by
  let Good : List (ℕ × ℕ) → Prop := fun L => bad ∈ L ∨ ∃ st ∈ L, ∃ y, S.StateOK k0 st.1 (stE st) (stZ st) y ∧
      (∀ j ∈ Ico k0 S.n, x j = y j) ∧ (stZ st = true → Pos k0 x)
  have hGc : GoodClosed Good := by
    refine ⟨fun L h => Or.inl h, fun L L' h hsub => ?_⟩
    rcases h with h | ⟨st, hst, rest⟩
    · exact Or.inl (hsub _ h)
    · exact Or.inr ⟨st, hsub _ hst, rest⟩
  have hkeep : ∀ X E z acc, ∀ r ∈ acc, r ∈ stLeaf X E z acc := fun X E z acc r hr => by
    rw [stLeaf_eq]; exact List.mem_cons_of_mem _ hr
  have := hv.goL_complete fuel hfuel k0 stLeaf x Good hGc hkeep
    (fun X E z y hok hxy hp acc => by
      rw [stLeaf_eq]
      exact Or.inr ⟨_, List.mem_cons_self .., y, by rw [stE_mk, stZ_mk]; exact hok, hxy,
        by rw [stZ_mk]; exact hp⟩)
    (S.n - k0) (by omega) 0 E0 true x (by rw [Nat.add_sub_cancel' hk0]; exact start_ok E0 hE0 _)
    (fun j hj => rfl) hshort (fun _ => by rw [Nat.add_sub_cancel' hk0]; exact hpos) []
  exact this

/-- Completeness of the chunks. -/
theorem Valid.chunks_complete (hv : S.Valid) (fuel : ℕ) (hfuel : 2 * S.OFF < fuel) (k0 E0 : ℕ) (hk0 : k0 ≤ S.n)
    (hE0 : (E0 : ℤ) * S.sc S.n = S.c * S.Λ) (hbadF : bad ∉ S.front fuel k0 E0)
    (hbadC : ∀ st ∈ S.front fuel k0 E0, bad ∉ S.chunk fuel k0 st)
    (x : ℕ → ℤ) (hshort : S.T 0 x ≤ S.c * S.Λ) (hpos : Pos S.n x) :
    S.InRange 0 x ∧ ∃ st ∈ S.front fuel k0 E0, ∃ q : ℕ, (q : ℤ) * S.Λ = S.T 0 x ∧
      (S.packFrom 0 x, q) ∈ S.chunk fuel k0 st := by
  rcases hv.front_complete fuel hfuel k0 E0 hk0 hE0 x hshort hpos with h | ⟨st, hst, y, hok, hxy, hp⟩
  · exact absurd h hbadF
  · have := hv.go_complete fuel hfuel k0 hk0 st.1 (stE st) (stZ st) y hok x hxy hshort hp []
    rcases this with h | ⟨hin, q, hq, hm⟩
    · exact absurd h (hbadC st hst)
    · exact ⟨hin, st, hst, q, hq, hm⟩

/-- Soundness of the chunks. -/
theorem Valid.chunks_sound (hv : S.Valid) (fuel k0 E0 : ℕ) (hk0 : k0 ≤ S.n)
    (hE0 : (E0 : ℤ) * S.sc S.n = S.c * S.Λ) (hbadF : bad ∉ S.front fuel k0 E0) :
    ∀ st ∈ S.front fuel k0 E0, ∀ r ∈ S.chunk fuel k0 st, r = bad ∨ S.Genuine r := by
  intro st hst r hr
  rcases hv.front_sound fuel k0 E0 hk0 hE0 st hst with h | ⟨y, hok⟩
  · exact absurd (h ▸ hst) hbadF
  · rcases hv.go_sound fuel k0 hk0 st.1 (stE st) (stZ st) y hok [] r hr with h | h | h
    · exact absurd h (List.not_mem_nil)
    · exact Or.inl h
    · exact Or.inr h

/-- Of `x` and `-x`, one has a positive highest nonzero coordinate, unless `x = 0`. -/
theorem pos_or_neg (n : ℕ) (x : ℕ → ℤ) (hx : ∃ j < n, x j ≠ 0) : Pos n x ∨ Pos n (fun j => -x j) := by
  classical
  have hne : ((range n).filter fun j => x j ≠ 0).Nonempty := by
    obtain ⟨j, hj, hxj⟩ := hx; exact ⟨j, by simp [hj, hxj]⟩
  set m := ((range n).filter fun j => x j ≠ 0).max' hne with hm
  have hmem := max'_mem _ hne
  rw [← hm] at hmem
  simp only [mem_filter, mem_range] at hmem
  have hzero : ∀ j, m < j → j < n → x j = 0 := by
    intro j h1 h2
    by_contra hxj
    have : j ≤ m := le_max' _ j (by simp [h2, hxj])
    omega
  rcases lt_or_gt_of_ne hmem.2 with h | h
  · right; exact ⟨m, hmem.1, by simp; omega, fun j h1 h2 => by simp [hzero j h1 h2]⟩
  · left; exact ⟨m, hmem.1, h, hzero⟩

end Setup

end KovalSRG69.Catalogue
