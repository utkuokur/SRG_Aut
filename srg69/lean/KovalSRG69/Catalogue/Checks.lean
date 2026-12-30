import KovalSRG69.Catalogue.Assemble

/-!
# The checks of one lattice, as computations

`staticB`, `baseB`, `enumB` are evaluated by the kernel (`decide +kernel`) once per lattice, `chunkB` once per
chunk; `staticB_spec`, `baseB_spec`, `enumB_spec` turn them into `StaticOK`, `BaseOK`, `EnumOK`.
-/

namespace KovalSRG69.Catalogue

open Finset

/-- `∑_{k<n} f k` as a list sum (for the kernel). -/
def lsum (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

theorem lsum_eq (n : ℕ) (f : ℕ → ℤ) : lsum n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lsum, List.range_succ, List.map_append, List.sum_append, ← lsum, ih, sum_range_succ]; simp

/-- The dot product of the first `n` entries of two lists (zero outside), by a plain recursion on `n` with the
integer operations named directly: the kernel evaluates this about twice as fast as a `zipWith`/`sum` form. -/
def dotN (n : ℕ) : List ℤ → List ℤ → ℤ :=
  Nat.rec (motive := fun _ => List ℤ → List ℤ → ℤ) (fun _ _ => 0)
    (fun _ ih u v => Int.add (Int.mul (u.headD 0) (v.headD 0)) (ih u.tail v.tail)) n

theorem dotN_eq (n : ℕ) (u v : List ℤ) : dotN n u v = lsum n fun a => u.getD a 0 * v.getD a 0 := by
  rw [lsum_eq]
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h : dotN (n + 1) u v = u.headD 0 * v.headD 0 + dotN n u.tail v.tail := rfl
    rw [h, ih, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      cases u <;> cases v <;> simp
    · cases u <;> cases v <;> simp

/-- Column `a` of a list of rows. -/
def col (l : List (List ℤ)) (a : ℕ) : List ℤ := l.map fun row => row.getD a 0

/-- Column `a` of a list of rows, weighted by `w`. -/
def wcol (l : List (List ℤ)) (w : List ℕ) (a : ℕ) : List ℤ := (l.zip w).map fun p => (p.2 : ℤ) * p.1.getD a 0

theorem getD_getD_eq_lget (l : List (List ℤ)) (i j : ℕ) : (l.getD i []).getD j 0 = lget l i j := rfl

theorem col_getD (l : List (List ℤ)) (a k : ℕ) : (col l a).getD k 0 = lget l k a := by
  unfold col lget
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      Option.getD_some, List.getD_eq_getElem?_getD (l := l), List.getElem?_eq_getElem hk, Option.getD_some]
  · push Not at hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hk, Option.map_none,
      Option.getD_none, List.getD_eq_getElem?_getD (l := l), List.getElem?_eq_none hk, Option.getD_none]
    rfl

theorem wcol_getD (l : List (List ℤ)) (w : List ℕ) (a k : ℕ) :
    (wcol l w a).getD k 0 = (nget w k : ℤ) * lget l k a := by
  unfold wcol nget lget
  by_cases hk : k < l.length ∧ k < w.length
  · have hz : k < (l.zip w).length := by rw [List.length_zip]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hz, Option.map_some,
      Option.getD_some, List.getElem_zip, List.getD_eq_getElem?_getD (l := w), List.getElem?_eq_getElem hk.2,
      Option.getD_some, List.getD_eq_getElem?_getD (l := l), List.getElem?_eq_getElem hk.1, Option.getD_some]
  · have hz : (l.zip w).length ≤ k := by rw [List.length_zip]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hz, Option.map_none, Option.getD_none]
    rcases Nat.lt_or_ge k l.length with h1 | h1
    · have h2 : w.length ≤ k := by omega
      rw [List.getD_eq_getElem?_getD (l := w), List.getElem?_eq_none h2, Option.getD_none]; simp
    · rw [List.getD_eq_getElem?_getD (l := l), List.getElem?_eq_none h1, Option.getD_none]; simp

namespace RowData

variable (R : RowData)

/-- The static checks. -/
def staticB : Bool :=
  R.validB &&
  (List.range R.n).all (fun a => (List.range R.n).all fun b =>
    decide ((R.Λ : ℤ) * lget R.gram a b = dotN R.n (wcol R.L R.w a) (col R.L b))) &&
  (List.range R.n).all (fun j => (List.range R.n).all fun a =>
    decide (lget R.hvec j a = dotN R.n (R.gram.getD a []) (R.base.getD j []))) &&
  (List.range R.n).all (fun j => (List.range R.n).all fun a =>
    decide (0 ≤ lget R.hvec j a + R.OFF2 ∧ lget R.hvec j a + R.OFF2 < 2 * R.OFF2)) &&
  decide (R.n * (2 * R.OFF) * (2 * R.OFF2) < 2 ^ R.F) && decide (0 < R.OFF)

/-- The checks of the base. -/
def baseB : Bool :=
  (List.range R.n).all (fun i => decide (1 ≤ dotN R.n (R.base.getD i []) (R.hvec.getD i []) ∧
    dotN R.n (R.base.getD i []) (R.hvec.getD i []) ≤ R.c)) &&
  (List.range R.n).all (fun i => (List.range R.n).all fun j =>
    decide (dotN R.n (col R.base i) (col R.adjB j) = if i = j then R.δ else 0)) &&
  decide (R.δ ≠ 0)

/-- The checks of the front (the chunk starts `front`). -/
def enumB (front : List (ℕ × ℕ)) : Bool :=
  decide (2 * R.OFF < R.fuel) && decide (R.k0 ≤ R.n) && decide ((R.E0 : ℤ) * nget R.sc R.n = R.c * R.Λ) &&
  decide (2 * R.OFF ≤ 2 ^ R.F) && front.all (fun st => decide (st ≠ bad))

/-- The linear tests of all levels, from the definitions. -/
def testsOf : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  (List.range R.n).map fun i => ((R.beta i i).toNat, (List.range i).map fun j => (R.Mvec j, R.cpos i j, R.cneg i j))

/-- `β i j` by a plain dot product (for the kernel). -/
def betaF (i j : ℕ) : ℤ := dotN R.n (R.base.getD i []) (R.hvec.getD j [])

/-- `H_j` by a plain dot product (for the kernel). -/
def HsumF (j : ℕ) : ℤ := dotN R.n (R.hvec.getD j []) (List.replicate R.n 1)

/-- The linear tests of all levels, as `testsOf` but with the plain dot products. -/
def testsFast : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  (List.range R.n).map fun i => ((R.betaF i i).toNat, (List.range i).map fun j =>
    (R.Mvec j, (R.betaF i j + R.OFF * R.HsumF j).toNat, (-(R.betaF i j + R.OFF * R.HsumF j)).toNat))

theorem betaF_eq (i j : ℕ) : R.betaF i j = R.beta i j := by
  rw [betaF, dotN_eq, lsum_eq]; rfl

theorem HsumF_eq (j : ℕ) : R.HsumF j = R.Hsum j := by
  rw [HsumF, dotN_eq, lsum_eq, Hsum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [List.getD_eq_getElem?_getD (l := List.replicate R.n (1 : ℤ)), List.getElem?_replicate, ite_eq_left ha,
    Option.getD_some, mul_one]; rfl

theorem testsFast_eq : R.testsFast = R.testsOf := by
  simp only [testsFast, testsOf, betaF_eq, HsumF_eq, cpos, cneg]

/-- The tables of the row are those of the definitions. -/
def tablesB : Bool :=
  decide (R.lv = (List.range R.n).map R.toSetup.mkLevel) && decide (R.tests = R.testsFast) &&
  decide (R.ONESv = R.ONES) && decide (R.ZERO = R.toSetup.zeroPack)

variable {R}

theorem staticB_spec (h : R.staticB = true) : R.StaticOK := by
  simp only [staticB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, dotN_eq, lsum_eq,
    col_getD, wcol_getD, getD_getD_eq_lget] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨R.validB_spec h1, fun a b => ?_, fun j hj a => ?_, fun j hj a ha => h4 j hj a ha, h5, h6⟩
  · exact h2 a a.2 b b.2
  · rw [h3 j hj a a.2]
    simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, b]
    rw [← Fin.sum_univ_eq_sum_range (fun c => lget R.gram a c * lget R.base j c)]

theorem baseB_spec (h : R.baseB = true) : R.BaseOK := by
  simp only [baseB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, dotN_eq, lsum_eq,
    col_getD, getD_getD_eq_lget] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2, fun i j => ?_, h3⟩
  have := h2 i i.2 j j.2
  rw [← Fin.sum_univ_eq_sum_range (fun k => lget R.base k i * lget R.adjB k j)] at this
  rw [this]
  simp [Fin.ext_iff]

end RowData

/-! ### The fast check of a chunk -/

/-- The conditions of one level on the packed vector `P` with digit sum `σ`. -/
def condsOK (SH MOD OFF2 P σ : ℕ) (cs : List (ℕ × ℕ × ℕ)) : Bool :=
  cs.all fun c => Nat.beq (Nat.add (Nat.mod (Nat.div (Nat.mul P c.1) SH) MOD) c.2.2) (Nat.add (Nat.mul OFF2 σ) c.2.1)

/-- The linear test of one level with its table `t`. -/
def linFast (SH MOD OFF2 ONES : ℕ) (t : ℕ × List (ℕ × ℕ × ℕ)) (P q : ℕ) : Bool :=
  Nat.beq q t.1 && condsOK SH MOD OFF2 P (Nat.mod (Nat.div (Nat.mul P ONES) SH) MOD) t.2

/-- The counts of a list of records (with both signs) for all levels. -/
def countsFast (SH MOD OFF2 ONES Z : ℕ) (tests : List (ℕ × List (ℕ × ℕ × ℕ))) (recs : List (ℕ × ℕ)) : List ℕ :=
  tests.map fun t => recs.countP (fun r => linFast SH MOD OFF2 ONES t r.1 r.2) +
    recs.countP (fun r => linFast SH MOD OFF2 ONES t (Nat.sub (Nat.mul 2 Z) r.1) r.2)

namespace RowData

variable (R : RowData)

/-- The check of a list of records: no `bad`, and the linear counts `cs`. -/
def recsOK (cs : List ℕ) (recs : List (ℕ × ℕ)) : Bool :=
  recs.all (fun r => decide (r ≠ bad)) &&
    decide (countsFast (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv R.ZERO R.tests recs = cs)

/-- The check of the chunk which starts at `st`, with the tables of the row. -/
noncomputable def chunkFast (st : ℕ × ℕ) (cs : List ℕ) : Bool :=
  R.recsOK cs (go (R.toSetup.consts R.fuel) (R.lv.take R.k0).reverse st.1 (Setup.stE st) (Setup.stZ st) [])

variable {R}

theorem tablesB_spec (h : R.tablesB = true) :
    R.lv = (List.range R.n).map R.toSetup.mkLevel ∧ R.tests = R.testsOf ∧ R.ONESv = R.ONES ∧
      R.ZERO = R.toSetup.zeroPack := by
  simp only [tablesB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2.trans R.testsFast_eq, h.1.2, h.2⟩

theorem levels_take (h : R.lv = (List.range R.n).map R.toSetup.mkLevel) (hk : R.k0 ≤ R.n) :
    (R.lv.take R.k0).reverse = R.toSetup.levelsBelow R.k0 := by
  rw [h, ← List.map_take, List.take_range, Nat.min_eq_left hk, ← List.map_reverse]; rfl

theorem linFast_eq (hO : R.ONESv = R.ONES) (i : ℕ) (hi : i < R.n) (P q : ℕ) :
    linFast (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv (R.testsOf.getD i (0, [])) P q = R.linOK i P q := by
  rw [hO]
  simp only [testsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, linFast, linOK, condsOK, List.all_map]
  rfl

theorem getD_map_lt {α β : Type*} (l : List α) (f : α → β) (i : ℕ) (hi : i < l.length) (d : β) (d' : α) :
    (l.map f).getD i d = f (l.getD i d') := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

theorem chunkFast_spec (hT : R.tablesB = true) (hk : R.k0 ≤ R.n) (st : ℕ × ℕ) (cs : List ℕ)
    (h : R.chunkFast st cs = true) :
    (∀ r ∈ R.toSetup.chunk R.fuel R.k0 st, r ≠ bad) ∧
      ∀ i < R.n, R.linCount i (R.toSetup.chunk R.fuel R.k0 st) = nget cs i := by
  obtain ⟨hlv, ht, hO, hZ⟩ := tablesB_spec hT
  have hch : go (R.toSetup.consts R.fuel) (R.lv.take R.k0).reverse st.1 (Setup.stE st) (Setup.stZ st) [] =
      R.toSetup.chunk R.fuel R.k0 st := by rw [levels_take hlv hk]; rfl
  simp only [chunkFast, recsOK, hch, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have hlen : i < R.testsOf.length := by simp [testsOf, hi]
  rw [← h.2, ht, nget, countsFast, getD_map_lt _ _ i hlen 0 (0, []), linCount,
    List.countP_eq_length_filter, List.countP_eq_length_filter]
  have e1 := linFast_eq hO i hi
  congr 1
  · exact congrArg List.length (List.filter_congr fun r _ => by rw [e1])
  · exact congrArg List.length (List.filter_congr fun r _ => by rw [e1, hZ]; rfl)

theorem sum_chunks {α : Type*} (front : List α) (counts : List (List ℕ)) (f : α → ℕ) (i : ℕ) (d : α)
    (hlen : counts.length = front.length)
    (h : ∀ j < front.length, f (front.getD j d) = nget (counts.getD j []) i) :
    (front.map f).sum = (counts.map fun c => nget c i).sum := by
  induction front generalizing counts with
  | nil => simp at hlen; subst hlen; rfl
  | cons st rest ih =>
    cases counts with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.map_cons, List.sum_cons]
      congr 1
      · exact h 0 (by simp)
      · exact ih cs (by simpa using hlen) (fun j hj => h (j + 1) (by simpa using hj))

theorem linCount_append (i : ℕ) (L1 L2 : List (ℕ × ℕ)) :
    R.linCount i (L1 ++ L2) = R.linCount i L1 + R.linCount i L2 := by
  simp only [linCount, List.filter_append, List.length_append]; omega

theorem linCount_flatMap (i : ℕ) (front : List (ℕ × ℕ)) (f : ℕ × ℕ → List (ℕ × ℕ)) :
    R.linCount i (front.flatMap f) = (front.map fun st => R.linCount i (f st)).sum := by
  induction front with
  | nil => rfl
  | cons st rest ih => rw [List.flatMap_cons, linCount_append, ih, List.map_cons, List.sum_cons]

end RowData

end KovalSRG69.Catalogue
