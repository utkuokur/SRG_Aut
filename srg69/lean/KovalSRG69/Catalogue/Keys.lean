import KovalSRG69.Catalogue.Exact

/-!
# Key tests

At a refined level `i`, the class of `b_i` is cut down further by keys `κ = [κ_q, κ_v, κ_0, …, κ_{i-1}]`: the number
`cntTrue i v κ` of short `w` with `Q w = κ_q`, `Bf w v = κ_v`, `Bf w b_j = κ_j` (`j < i`) is the same for `v` and
`b_i` (`keyClass`).  This number does not change when an automorphism fixing `b_0, …, b_{i-1}` is applied to `v`
(`cntTrue_smul`), so the orbit of `b_i` lies in `keyClass` (`smul_mem_keyClass`).  The key test is a generic test
(`keyTest`) whose packed form counts exactly `KeyHolds` on the records (`keyTest_iff`).
-/

namespace KovalSRG69.Catalogue

open Finset

namespace RowData

variable (R : RowData)

/-- The key `κ` holds for `w` relative to `v` at level `i`. -/
def KeyHolds (i : ℕ) (v : Fin R.n → ℤ) (κ : List ℤ) (w : Fin R.n → ℤ) : Prop :=
  Q R.G w = ((κ.getD 0 0).toNat : ℤ) ∧ Bf R.G w v = κ.getD 1 0 ∧ ∀ j < i, Bf R.G w (R.b j) = κ.getD (j + 2) 0

/-- The number of short vectors for which the key holds. -/
noncomputable def cntTrue (i : ℕ) (v : Fin R.n → ℤ) (κ : List ℤ) : ℕ := {w | w ∈ R.short ∧ R.KeyHolds i v κ w}.ncard

/-- The class of a refined level. -/
def keyClass (i : ℕ) (keys : List (List ℤ)) : Set (Fin R.n → ℤ) :=
  {v | v ∈ R.linClass i ∧ ∀ κ ∈ keys, R.cntTrue i v κ = R.cntTrue i (R.b i) κ}

/-- The part of the test of a key which does not depend on the candidate: the norm and `Bf w b_j = κ_j`. -/
def keyBase (i : ℕ) (κ : List ℤ) : ℕ × List (List ℤ × ℤ) :=
  ((κ.getD 0 0).toNat, (List.range i).map fun j => (R.hvec.getD j [], κ.getD (j + 2) 0))

/-- The test of a key for the candidate with `G v = gv`: the base part, then `Bf w v = κ_v`. -/
def keyTest (i : ℕ) (gv : List ℤ) (κ : List ℤ) : ℕ × List (List ℤ × ℤ) :=
  ((R.keyBase i κ).1, (R.keyBase i κ).2 ++ [(gv, κ.getD 1 0)])

variable {R}

theorem short_smul (g : autGroup R.G) (w : Fin R.n → ℤ) : g • w ∈ R.short ↔ w ∈ R.short := by
  simp only [short, Set.mem_ofPred_eq, aut_Q]
  constructor
  · rintro ⟨h0, hc⟩; exact ⟨fun h => h0 (by rw [h, smul_zero]), hc⟩
  · rintro ⟨h0, hc⟩; exact ⟨fun h => h0 (by simpa using congrArg (g⁻¹ • ·) h), hc⟩

theorem keyHolds_smul (i : ℕ) (g : autGroup R.G) (hg : g ∈ stabUpTo (G := autGroup R.G) R.b i)
    (v : Fin R.n → ℤ) (κ : List ℤ) (w : Fin R.n → ℤ) :
    R.KeyHolds i (g • v) κ (g • w) ↔ R.KeyHolds i v κ w := by
  simp only [KeyHolds, aut_Q, aut_Bf]
  have : ∀ j < i, Bf R.G (g • w) (R.b j) = Bf R.G w (R.b j) := fun j hj =>
    calc Bf R.G (g • w) (R.b j) = Bf R.G (g • w) (g • R.b j) := by rw [hg j hj]
      _ = Bf R.G w (R.b j) := aut_Bf g w (R.b j)
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun j hj => by rw [← this j hj]; exact h3 j hj⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun j hj => by rw [this j hj]; exact h3 j hj⟩

theorem cntTrue_smul (i : ℕ) (g : autGroup R.G) (hg : g ∈ stabUpTo (G := autGroup R.G) R.b i)
    (v : Fin R.n → ℤ) (κ : List ℤ) : R.cntTrue i (g • v) κ = R.cntTrue i v κ := by
  unfold cntTrue
  have : {w | w ∈ R.short ∧ R.KeyHolds i (g • v) κ w} = (g • ·) '' {w | w ∈ R.short ∧ R.KeyHolds i v κ w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨g⁻¹ • w, ⟨(short_smul g _).1 (by simpa using h1), ?_⟩, by simp⟩
      rw [← keyHolds_smul i g hg]; simpa using h2
    · rintro ⟨w', ⟨h1, h2⟩, rfl⟩
      exact ⟨(short_smul g w').2 h1, (keyHolds_smul i g hg v κ w').2 h2⟩
  rw [this, Set.ncard_image_of_injective _ (MulAction.injective g)]

theorem smul_mem_keyClass (hs : R.StaticOK) (hb : R.BaseOK) (i : ℕ) (hi : i < R.n) (keys : List (List ℤ))
    (g : autGroup R.G) (hg : g ∈ stabUpTo (G := autGroup R.G) R.b i) : g • R.b i ∈ R.keyClass i keys :=
  ⟨smul_mem_linClass hs hb i hi g hg, fun κ _ => cntTrue_smul i g hg (R.b i) κ⟩

/-- A test on a vector over `Fin n` (with its norm). -/
def TestSemV (R : RowData) (t : ℕ × List (List ℤ × ℤ)) (w : Fin R.n → ℤ) : Prop :=
  R.TestSem t (ext w) (Q R.G w).toNat

theorem condVal_congr (h : List ℤ) (x y : ℕ → ℤ) (hxy : ∀ a < R.n, x a = y a) :
    R.condVal h x = R.condVal h y :=
  Finset.sum_congr rfl fun a ha => by rw [hxy a (Finset.mem_range.1 ha)]

theorem ext_vecOf (x : ℕ → ℤ) : ∀ a < R.n, ext (R.vecOf x) a = x a := by
  intro a ha; simp [ext, vecOf, ha]

/-- The packed test on a record with a sign is the test on its decoded vector. -/
theorem linFast_pair (hs : R.StaticOK) (he : R.EnumOK) (hO : R.ONESv = R.ONES) {front : List (ℕ × ℕ)}
    (hfr : R.toSetup.front R.fuel R.k0 R.E0 = front) (t : ℕ × List (List ℤ × ℤ)) (ht : ∀ c ∈ t.2, R.CondBounded c)
    (p : (ℕ × ℕ) × Bool) (hp : p.1 ∈ R.allRecs front) :
    linFast (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv (R.packTest t) (R.packOf p.1 p.2) p.1.2 = true ↔
      R.TestSemV t (R.decode p) := by
  obtain ⟨r, s⟩ := p
  change r ∈ R.allRecs front at hp
  obtain ⟨x, hin, -, h1, h2⟩ := rec_genuine hs he hfr r hp
  cases s
  · obtain ⟨hn, hin'⟩ := Setup.negPack_packFrom (S := R.toSetup) x hin
    have hpk : R.packOf r false = R.toSetup.packFrom 0 (fun j => -x j) := by
      simp only [packOf, Bool.false_eq_true, ite_false, h1, hn]
    rw [hpk, linFast_iff hs hO _ hin' t ht, decode_false he x hin r h1, TestSemV, TestSem, TestSem, Q_neg, ← h2]
    simp only [Int.toNat_natCast]
    refine and_congr Iff.rfl (forall₂_congr fun c _ => ?_)
    rw [condVal_congr c.1 (fun j => -x j) (ext (-R.vecOf x)) fun a ha => by simp [ext, vecOf, ha]]
  · rw [show R.packOf r true = r.1 from rfl, h1, linFast_iff hs hO _ hin t ht, decode_true he x hin r h1, TestSemV,
      TestSem, TestSem, ← h2]
    simp only [Int.toNat_natCast]
    refine and_congr Iff.rfl (forall₂_congr fun c _ => ?_)
    rw [condVal_congr c.1 x (ext (R.vecOf x)) fun a ha => (ext_vecOf x a ha).symm]

/-- The count of a test over all records with signs is the number of short vectors which pass it. -/
theorem count_test (hs : R.StaticOK) (he : R.EnumOK) (hO : R.ONESv = R.ONES) (hZ : R.ZERO = R.toSetup.zeroPack)
    {front : List (ℕ × ℕ)} (hfr : R.toSetup.front R.fuel R.k0 R.E0 = front) (ho : R.AllOrder front)
    (t : ℕ × List (List ℤ × ℤ)) (ht : ∀ c ∈ t.2, R.CondBounded c) :
    ((signed (R.allRecs front)).filter fun p =>
        linFast (2 ^ (R.F * (R.n - 1))) (2 ^ R.F) R.OFF2 R.ONESv (R.packTest t) (R.packOf p.1 p.2) p.1.2).length =
      {w | w ∈ R.short ∧ R.TestSemV t w}.ncard := by
  classical
  rw [ncard_short_filter hs he hZ hfr ho]
  congr 1
  exact List.filter_congr fun p hp => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact linFast_pair hs he hO hfr t ht p (mem_signed.1 hp)

end RowData

end KovalSRG69.Catalogue
