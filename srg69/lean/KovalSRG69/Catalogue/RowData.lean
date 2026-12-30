import KovalSRG69.Catalogue.Aut

/-!
# The data of one lattice

`RowData` holds what the generator writes for one row of Borcherds' table: the Gram matrix, the certificate of the
enumeration (fraction-free Cholesky factor `L`, minors `d`, weights `w`, scales `sc`, `Λ`), the constants of the
packing, the base vectors with `G b_j`, and the certificate of their independence (`B * adjB = δ • 1`).
`toSetup` turns it into a `Setup`; `validB` checks `Setup.Valid` by computation (`validB_spec`).
-/

namespace KovalSRG69.Catalogue

open Finset

/-- Entry `(i, j)` of a list of rows (zero outside). -/
def lget (l : List (List ℤ)) (i j : ℕ) : ℤ := (l.getD i []).getD j 0

/-- Entry `i` of a list of naturals (zero outside). -/
def nget (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- The data of one row. -/
structure RowData where
  n : ℕ
  gram : List (List ℤ)
  L : List (List ℤ)
  d : List ℕ
  w : List ℕ
  sc : List ℕ
  Λ : ℕ
  c : ℕ
  F : ℕ
  OFF : ℕ
  Lmax : ℕ
  fuel : ℕ
  k0 : ℕ
  E0 : ℕ
  /-- the base vectors `b_j` (rows) -/
  base : List (List ℤ)
  /-- `G b_j` -/
  hvec : List (List ℤ)
  /-- the offset of the entries of `G b_j` in the packed products -/
  OFF2 : ℕ
  /-- `B * adjB = δ • 1` for the matrix `B` with the columns `b_j` -/
  adjB : List (List ℤ)
  δ : ℤ
  /-- the levels of all coordinates (checked against `mkLevel`) -/
  lv : List Level
  /-- the linear tests of all levels: `(q_i, [(M_j, cpos i j, cneg i j) | j < i])` (checked against `testsOf`) -/
  tests : List (ℕ × List (ℕ × ℕ × ℕ))
  /-- the packed all-ones vector (checked) -/
  ONESv : ℕ
  /-- the packed zero vector (checked) -/
  ZERO : ℕ
  /-- the refined levels: `(i, candidates, keys)`, the candidates packed as `packFrom 0 x`; the first is `b_i` -/
  refines : List (ℕ × List ℕ × List (List ℤ)) := []
  /-- the packed key tests: per refined level, per key: the packed base test and the packed condition of each
  candidate (checked against `refTestsOf`) -/
  rtests : List (List ((ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × ℕ × ℕ))) := []
  /-- integrality tests per level `i`: `(c_0, …, c_i)` and `d > 0` with `d ∣ ∑_j c_j b_j` (`Integral.lean`) -/
  ints : List (ℕ × List (List ℤ × ℕ)) := []
  /-- the invariant levels: `(q, candidates, keys)`, the candidates all vectors of norm `q` (packed), a key `[j, t]`
  counts the candidates `w` of level `j` with `Bf w x = t` (for isometry invariants, `InvRow.lean`) -/
  invs : List (ℕ × List ℕ × List (List ℤ)) := []

namespace RowData

variable (R : RowData)

/-- The Gram matrix. -/
def G : Matrix (Fin R.n) (Fin R.n) ℤ := Matrix.of fun i j => lget R.gram i j

/-- The certificate of the enumeration. -/
def toSetup : Setup where
  n := R.n
  F := R.F
  OFF := R.OFF
  c := R.c
  Λ := R.Λ
  L := lget R.L
  d := nget R.d
  w := nget R.w
  sc := nget R.sc
  Lmax := R.Lmax

@[simp] theorem toSetup_n : R.toSetup.n = R.n := rfl
@[simp] theorem toSetup_F : R.toSetup.F = R.F := rfl
@[simp] theorem toSetup_OFF : R.toSetup.OFF = R.OFF := rfl
@[simp] theorem toSetup_c : R.toSetup.c = R.c := rfl
@[simp] theorem toSetup_Λ : R.toSetup.Λ = R.Λ := rfl

/-- `Setup.Valid` as a computation. -/
def validB : Bool :=
  (List.range R.n).all (fun k => (List.range k).all fun j => decide (lget R.L k j = 0)) &&
  (List.range R.n).all (fun k => decide (lget R.L k k = nget R.d (k + 1))) &&
  (List.range (R.n + 1)).all (fun k => decide (0 < nget R.d k)) &&
  (List.range R.n).all (fun k => decide (nget R.w k * nget R.d k * nget R.d (k + 1) = R.Λ)) &&
  (List.range (R.n + 1)).all (fun k => decide (nget R.sc k * nget R.d k = R.Λ)) &&
  decide (nget R.d 0 = 1) &&
  (List.range R.n).all (fun k => (List.range R.n).all fun j => decide (|lget R.L k j| ≤ R.Lmax)) &&
  decide (R.n * (2 * R.OFF) * R.Lmax < 2 ^ R.F) &&
  decide (0 < R.n) && decide (0 < R.Λ)

theorem validB_spec (h : R.validB = true) : R.toSetup.Valid := by
  simp only [validB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨fun k hk j hjk => h1 k hk j hjk, fun k hk => h2 k hk, fun k hk => h3 k (Nat.lt_succ_of_le hk), fun k hk => h4 k hk,
    fun k hk => h5 k (Nat.lt_succ_of_le hk), h6, fun k hk j hj => h7 k hk j hj, h8, h9, h10⟩

end RowData

end KovalSRG69.Catalogue
