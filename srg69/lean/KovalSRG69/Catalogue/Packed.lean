import KovalSRG69.Catalogue.Keys

/-!
# Packed candidates

A candidate vector `x` of a refined level is given by one natural number `X = packFrom 0 x` (the form of the records
of the enumeration).  The kernel reads its coordinates as digits (`candVec`) and computes `G x` by the same digit
arithmetic as the linear tests: with the packed reversed rows `GM a` of `G`, digit `n - 1` of `X * GM a` is
`(G x)_a + OFF2 σ + OFF ∑_c G_{ac}` (`fieldG_eq`), so `gd X a = (G x)_a + OFF2` (`gd_eq`) and `candG X` is the list of
`(G x)_a`.  The norm of `x` is then one more packed product (`normOK`), and the linear conditions with the base
are `condOK` as for the records.  This replaces integer arithmetic on lists, which the kernel evaluates slowly.
-/

namespace KovalSRG69.Catalogue

open Finset

/-- `∑_{k<m} f k 2^(F (n-1-k))`, by a plain recursion on `m` (for the kernel). -/
def packRevAux (n F : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (Nat.mul (f k) (2 ^ (F * (n - 1 - k))))) m

theorem packRevAux_eq (n F : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    packRevAux n F f m = ∑ k ∈ range m, f k * 2 ^ (F * (n - 1 - k)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- `∑_{k<m} f k`, by a plain recursion on `m` (for the kernel). -/
def sumAux (f : ℕ → ℕ) (m : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (f k)) m

theorem sumAux_eq (f : ℕ → ℕ) (m : ℕ) : sumAux f m = ∑ k ∈ range m, f k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- A number below `2^(F m)` is the sum of its first `m` digits. -/
theorem eq_sum_digits (F : ℕ) : ∀ (m X : ℕ), X < 2 ^ (F * m) →
    X = ∑ a ∈ range m, X / 2 ^ (F * a) % 2 ^ F * 2 ^ (F * a)
  | 0, X, h => by simp at h; simp [h]
  | m + 1, X, h => by
    have hq : X / 2 ^ F < 2 ^ (F * m) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos F), ← pow_add]
      calc X < 2 ^ (F * (m + 1)) := h
        _ = 2 ^ (F * m + F) := by ring_nf
    have ih := eq_sum_digits F m (X / 2 ^ F) hq
    rw [Finset.sum_range_succ']
    have htail : ∑ a ∈ range m, X / 2 ^ (F * (a + 1)) % 2 ^ F * 2 ^ (F * (a + 1)) =
        2 ^ F * ∑ a ∈ range m, X / 2 ^ F / 2 ^ (F * a) % 2 ^ F * 2 ^ (F * a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_add, show F * (a + 1) = F + F * a by ring, pow_add]
      ring
    rw [htail, ← ih]
    simp only [mul_zero, pow_zero, Nat.div_one, mul_one]
    have := Nat.mod_add_div X (2 ^ F)
    omega

namespace RowData

variable (R : RowData)

/-- `packRev` by a plain recursion (for the kernel). -/
def packRevF (f : ℕ → ℕ) : ℕ := packRevAux R.n R.F f R.n

theorem packRevF_eq (f : ℕ → ℕ) : R.packRevF f = R.toSetup.packRev f := by
  rw [packRevF, packRevAux_eq, Setup.packRev, Nat.Ico_zero_eq_range]; rfl

/-- Digit `a` of `X` (base `2^F`). -/
def dig (X a : ℕ) : ℕ := Nat.mod (Nat.div X (2 ^ (R.F * a))) (2 ^ R.F)

/-- The coordinates of the packed vector `X`. -/
def candVec (X : ℕ) : List ℤ := (List.range R.n).map fun a => ((R.dig X a : ℕ) : ℤ) - R.OFF

/-- `X` is the packed vector of a vector in range: below `2^(F n)`, all digits in `(0, 2 OFF)`. -/
def validX (X : ℕ) : Bool :=
  Nat.blt X (2 ^ (R.F * R.n)) && (List.range R.n).all fun a => Nat.blt 0 (R.dig X a) && Nat.blt (R.dig X a) (2 * R.OFF)

/-- The entries of `G` with the offset `OFF2` are in `[0, 2 OFF2)`. -/
def GramBound : Prop := ∀ a < R.n, ∀ c < R.n, 0 ≤ lget R.gram a c + R.OFF2 ∧ lget R.gram a c + R.OFF2 < 2 * R.OFF2

/-- The check of `GramBound`. -/
def gramB : Bool :=
  (List.range R.n).all fun a => (List.range R.n).all fun c =>
    decide (0 ≤ lget R.gram a c + R.OFF2 ∧ lget R.gram a c + R.OFF2 < 2 * R.OFF2)

/-- The packed reversed row `a` of `G`, with the offset `OFF2`. -/
def GM (a : ℕ) : ℕ := R.packRevF fun c => (lget R.gram a c + R.OFF2).toNat

/-- The sum of row `a` of `G`. -/
def rsum (a : ℕ) : ℤ := dotN R.n (R.gram.getD a []) (List.replicate R.n 1)

/-- `(G x)_a + OFF2` for the packed vector `X` of `x`, if the check `gOK` holds. -/
def gd (X a : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (R.fieldOf (R.GM a) X) R.OFF2) (Nat.mul R.OFF (-R.rsum a).toNat))
    (Nat.add (Nat.mul R.OFF2 (R.fieldOf R.ONESv X)) (Nat.mul R.OFF (R.rsum a).toNat))

/-- `(G x)_a + OFF2` lies in `[0, 2 OFF2)` for every `a`. -/
def gOK (X : ℕ) : Bool :=
  (List.range R.n).all fun a =>
    Nat.ble (Nat.add (Nat.mul R.OFF2 (R.fieldOf R.ONESv X)) (Nat.mul R.OFF (R.rsum a).toNat))
        (Nat.add (Nat.add (R.fieldOf (R.GM a) X) R.OFF2) (Nat.mul R.OFF (-R.rsum a).toNat)) &&
      Nat.blt (R.gd X a) (2 * R.OFF2)

/-- `G x` for the packed vector `X` of `x`. -/
def candG (X : ℕ) : List ℤ := (List.range R.n).map fun a => ((R.gd X a : ℕ) : ℤ) - R.OFF2

/-- The packed reversed `G x + OFF2`. -/
def YOf (X : ℕ) : ℕ := R.packRevF fun a => R.gd X a

/-- `∑_a ((G x)_a + OFF2)`. -/
def gdSum (X : ℕ) : ℕ := sumAux (fun a => R.gd X a) R.n

/-- `Q x = q`: digit `n - 1` of `X * YOf X` is `Q x + OFF2 σ + OFF ∑_a (G x)_a`. -/
def normOK (q X : ℕ) : Bool :=
  Nat.beq (Nat.add (R.fieldOf (R.YOf X) X) (Nat.mul R.OFF (Nat.mul R.n R.OFF2)))
    (Nat.add (Nat.add q (Nat.mul R.OFF2 (R.fieldOf R.ONESv X))) (Nat.mul R.OFF (R.gdSum X)))

/-- The check of a candidate: a vector in range, not zero, `G x` in range, `Q x = q` and `Bf x b_j = β i j` for
`j < i`. -/
def candP (q i X : ℕ) : Bool :=
  R.validX X && !Nat.beq X R.ZERO && R.gOK X && R.normOK q X &&
    (List.range i).all fun j => R.condOK i j X (R.fieldOf R.ONESv X)

/-- The packed condition `Bf w x = t` of a candidate (equal to `packCond (candG X, t)`, `packCondP_eq`). -/
def packCondP (X : ℕ) (t : ℤ) : ℕ × ℕ × ℕ :=
  (R.YOf X, (t + R.OFF * ((R.gdSum X : ℤ) - R.n * R.OFF2)).toNat,
    (-(t + R.OFF * ((R.gdSum X : ℤ) - R.n * R.OFF2))).toNat)

variable {R}

theorem gramB_spec (h : R.gramB = true) : R.GramBound := by
  simp only [gramB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact fun a ha c hc => h a ha c hc

theorem rsum_eq (a : ℕ) : R.rsum a = ∑ c ∈ range R.n, lget R.gram a c := by
  rw [rsum, dotN_eq, lsum_eq]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_range] at hc
  rw [List.getD_eq_getElem?_getD (l := List.replicate R.n (1 : ℤ)), List.getElem?_replicate,
    ite_eq_left hc, Option.getD_some, mul_one]; rfl

/-- The vector of a valid `X`. -/
theorem validX_spec {X : ℕ} (h : R.validX X = true) :
    R.toSetup.InRange 0 (R.toSetup.unpack X) ∧ R.toSetup.packFrom 0 (R.toSetup.unpack X) = X := by
  simp only [validX, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hX, hd⟩ := h
  have hun : ∀ a, R.toSetup.unpack X a + R.OFF = R.dig X a := fun a => by
    simp only [Setup.unpack, toSetup_F, toSetup_OFF, dig]; ring_nf; rfl
  refine ⟨fun a ha => ?_, ?_⟩
  · rw [Finset.mem_Ico] at ha
    simp only [toSetup_OFF]
    rw [hun a]
    have := hd a ha.2
    constructor <;> omega
  · unfold Setup.packFrom
    simp only [toSetup_n, toSetup_F, toSetup_OFF]
    rw [Nat.Ico_zero_eq_range]
    conv_rhs => rw [eq_sum_digits R.F R.n X hX]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hun a, Int.toNat_natCast]; rfl

/-- The packed field of row `a` of `G`. -/
theorem fieldG_eq (hs : R.StaticOK) (hg : R.GramBound) (x : ℕ → ℤ) (hx : R.toSetup.InRange 0 x) (a : ℕ)
    (ha : a < R.n) :
    ((R.fieldOf (R.GM a) (R.toSetup.packFrom 0 x) : ℕ) : ℤ) =
      ∑ c ∈ range R.n, lget R.gram a c * x c + R.OFF2 * ((R.fieldOf R.ONES (R.toSetup.packFrom 0 x) : ℕ) : ℤ) +
        R.OFF * R.rsum a := by
  have h := Setup.dot_packFrom (S := R.toSetup) x hx (fun c => (lget R.gram a c + R.OFF2).toNat) (2 * R.OFF2)
    (fun c hc => by have := hg a ha c hc; omega) hs.carry2
  simp only [toSetup_n, toSetup_F, toSetup_OFF] at h
  rw [fieldOf_eq, GM, packRevF_eq, h, sigma_eq hs x hx, rsum_eq]
  push_cast
  rw [Nat.Ico_zero_eq_range, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hb := hg a ha c (by simpa using hc)
  have hxc := (hx c (by simpa using hc)).1
  simp only [toSetup_OFF] at hxc
  rw [Int.toNat_of_nonneg hxc.le, Int.toNat_of_nonneg hb.1]
  ring

/-- `gd X a = (G x)_a + OFF2` when `gOK` holds. -/
theorem gd_eq (hs : R.StaticOK) (hg : R.GramBound) (hO : R.ONESv = R.ONES) (x : ℕ → ℤ)
    (hx : R.toSetup.InRange 0 x) (hok : R.gOK (R.toSetup.packFrom 0 x) = true) (a : ℕ) (ha : a < R.n) :
    ((R.gd (R.toSetup.packFrom 0 x) a : ℕ) : ℤ) = ∑ c ∈ range R.n, lget R.gram a c * x c + R.OFF2 ∧
      R.gd (R.toSetup.packFrom 0 x) a < 2 * R.OFF2 := by
  simp only [gOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
  obtain ⟨hle, hlt⟩ := hok a ha
  refine ⟨?_, hlt⟩
  have hf := fieldG_eq hs hg x hx a ha
  have hrs : ((R.rsum a).toNat : ℤ) - ((-R.rsum a).toNat : ℤ) = R.rsum a := Int.toNat_sub_toNat_neg _
  rw [hO] at hle
  unfold gd
  rw [hO]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hle ⊢
  rw [Nat.cast_sub hle]
  push_cast
  rw [hf]
  linear_combination (-(R.OFF : ℤ)) * hrs

theorem candG_getD (X a : ℕ) (ha : a < R.n) : (R.candG X).getD a 0 = ((R.gd X a : ℕ) : ℤ) - R.OFF2 := by
  rw [candG, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha, Option.map_some,
    Option.getD_some]

theorem candVec_getD (X a : ℕ) (ha : a < R.n) : (R.candVec X).getD a 0 = R.toSetup.unpack X a := by
  rw [candVec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha, Option.map_some,
    Option.getD_some]
  rfl

theorem mulVec_vecOf (x : ℕ → ℤ) (a : Fin R.n) :
    (R.G.mulVec (R.vecOf x)) a = ∑ c ∈ range R.n, lget R.gram a c * x c := by
  simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, vecOf]
  exact Fin.sum_univ_eq_sum_range (fun c => lget R.gram a c * x c) R.n

/-- For a valid `X` which passes `gOK`: `candG X` is `G x`, in range. -/
theorem candG_spec (hs : R.StaticOK) (hg : R.GramBound) (hO : R.ONESv = R.ONES) {X : ℕ}
    (hv : R.validX X = true) (hok : R.gOK X = true) :
    (∀ a : Fin R.n, (R.candG X).getD a 0 = (R.G.mulVec (R.vecOf (R.toSetup.unpack X))) a) ∧
      R.CondBounded (R.candG X, 0) ∧ ∀ a < R.n, (R.candG X).getD a 0 + R.OFF2 = R.gd X a := by
  obtain ⟨hin, hpk⟩ := validX_spec hv
  have hgd := gd_eq hs hg hO (R.toSetup.unpack X) hin (by rw [hpk]; exact hok)
  rw [hpk] at hgd
  refine ⟨fun a => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [candG_getD X a a.2, (hgd a a.2).1, mulVec_vecOf]; ring
  · have := hgd a ha
    rw [candG_getD X a ha]
    constructor <;> omega
  · rw [candG_getD X a ha]; ring

/-- The packed condition of a candidate is `packCond (candG X, t)`. -/
theorem packCondP_eq (hs : R.StaticOK) (hg : R.GramBound) (hO : R.ONESv = R.ONES) {X : ℕ}
    (hv : R.validX X = true) (hok : R.gOK X = true) (t : ℤ) :
    R.packCondP X t = R.packCond (R.candG X, t) := by
  obtain ⟨-, -, hgd⟩ := candG_spec hs hg hO hv hok
  have hsum : ∑ a ∈ range R.n, (R.candG X).getD a 0 = (R.gdSum X : ℤ) - R.n * R.OFF2 := by
    rw [gdSum, sumAux_eq]
    push_cast
    rw [Finset.sum_congr rfl fun a ha => candG_getD X a (Finset.mem_range.1 ha), Finset.sum_sub_distrib]
    simp
  unfold packCondP packCond
  rw [hsum]
  congr 1
  rw [YOf, packRevF_eq]
  unfold Setup.packRev
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Ico] at ha
  simp only [toSetup_n] at ha
  dsimp only
  rw [hgd a ha.2]
  simp

/-- The semantics of a candidate. -/
theorem candP_spec (hs : R.StaticOK) (hg : R.GramBound) (hO : R.ONESv = R.ONES) (hZ : R.ZERO = R.toSetup.zeroPack)
    (q i X : ℕ) (hi : i ≤ R.n) (h : R.candP q i X = true) :
    R.toSetup.InRange 0 (R.toSetup.unpack X) ∧ R.toSetup.packFrom 0 (R.toSetup.unpack X) = X ∧
      R.vecOf (R.toSetup.unpack X) ≠ 0 ∧
      (∀ a : Fin R.n, (R.candG X).getD a 0 = (R.G.mulVec (R.vecOf (R.toSetup.unpack X))) a) ∧
      R.CondBounded (R.candG X, 0) ∧ Q R.G (R.vecOf (R.toSetup.unpack X)) = q ∧
      ∀ j < i, Bf R.G (R.vecOf (R.toSetup.unpack X)) (R.b j) = R.beta i j := by
  simp only [candP, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hv, hz⟩, hok⟩, hn⟩, hc⟩ := h
  have hz : X ≠ R.ZERO := by intro h; rw [h, Nat.beq_refl] at hz; exact absurd hz (by decide)
  obtain ⟨hin, hpk⟩ := validX_spec hv
  obtain ⟨hG, hB, hgd⟩ := candG_spec hs hg hO hv hok
  set x := R.toSetup.unpack X with hxdef
  refine ⟨hin, hpk, ?_, hG, hB, ?_, fun j hj => ?_⟩
  · intro h0
    apply hz
    rw [hZ, ← hpk]
    have hx0 : ∀ a < R.n, x a = 0 := fun a ha => by have := congrFun h0 ⟨a, ha⟩; simpa [vecOf] using this
    unfold Setup.packFrom Setup.zeroPack
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    simp only [toSetup_n] at ha
    rw [hx0 a ha.2]; simp
  · have hfc := fieldCond_eq hs x hin (R.candG X, (q : ℤ)) hB
    have hY : (R.packCond (R.candG X, (q : ℤ))).1 = R.YOf X := by
      rw [← packCondP_eq hs hg hO hv hok]; rfl
    have hsum : ∑ a ∈ range R.n, (R.candG X).getD a 0 = (R.gdSum X : ℤ) - R.n * R.OFF2 := by
      rw [gdSum, sumAux_eq]
      push_cast
      rw [Finset.sum_congr rfl fun a ha => candG_getD X a (Finset.mem_range.1 ha), Finset.sum_sub_distrib]
      simp
    have hcv : R.condVal (R.candG X) x = Q R.G (R.vecOf x) := by
      unfold condVal Q
      simp only [dotProduct]
      rw [← Fin.sum_univ_eq_sum_range (fun a => x a * (R.candG X).getD a 0)]
      exact Finset.sum_congr rfl fun a _ => by rw [hG a]; rfl
    rw [hY, hpk, hsum, hcv] at hfc
    simp only [normOK, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hn
    rw [hO] at hn
    have hn' : ((R.fieldOf (R.YOf X) X : ℕ) : ℤ) + R.OFF * (R.n * R.OFF2) =
        q + R.OFF2 * ((R.fieldOf R.ONES X : ℕ) : ℤ) + R.OFF * (R.gdSum X : ℤ) := by exact_mod_cast hn
    rw [hfc] at hn'
    linarith
  · have hc' := hc j hj
    rw [hO, ← hpk] at hc'
    exact (condOK_iff hs x hin i j (by omega)).1 hc'

end RowData

end KovalSRG69.Catalogue
