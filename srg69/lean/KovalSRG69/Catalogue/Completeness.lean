import KovalSRG69.Catalogue.Invariants
import KovalSRG69.Catalogue.TypeI
import Solution

/-!
# Completeness of a list of lattices from the mass formula

The SMS library (`SMSFormulaProject`, `import Solution`) proves the mass formula for the odd unimodular lattices of
every rank `n`: they have finitely many isometry classes, and `∑ 1/|O(L)|` over the classes is `typeIConstant n`
(`SMSFormula.Challenge.mass_typeI`; the definitions are in `SMSFormula/Statements.lean`).  Here:

* `natCard_isometryGroup`: the library's `IsometryGroup G` (the invertible integer matrices `U` with `Uᵀ G U = G`)
  has as many elements as `autGroup G`; `finite_autGroup`: it is finite for a positive definite `G` (the library's
  `isometryGroup_finite`); `natCard_autGroup_eq_of_isometric`: isometric Gram matrices have groups of the same order
  (so groups of different orders separate lattices).
* `complete_of_mass`: let `G_k` (`k` in a finite type `ι`) be pairwise non-isometric lattices of a family `P` with
  finitely many classes, with `|Aut G_k| ≤ N_k` and `mass P = ∑_k 1/N_k`.  Then every lattice of `P` is isometric to
  some `G_k`, and `|Aut G_k| = N_k`.  For the classes `C` of the `G_k` are distinct and
  `mass P = ∑_C 1/|Aut C| ≥ ∑_k 1/|Aut G_k| ≥ ∑_k 1/N_k = mass P`, so there is no other class (its term would
  be positive) and no strict inequality `|Aut G_k| < N_k`.
* `typeI_complete`: the same for the odd unimodular lattices of rank `n` and `∑_k 1/N_k = typeIConstant n`.
* `RowData.gramAt R m`: the Gram matrix of a row as a matrix of size `m`; for `R.n = m` every statement about `R.G`
  carries over (`gramAt_transport`): the bound `aut_le` of a row file (`card_aut_gramAt_le`), positive definiteness
  and type I from the certificate (`gramAt_isTypeI`, `TypeI.lean`), the isometry invariants.
-/

namespace KovalSRG69.Catalogue

open Matrix

variable {n : ℕ}

/-! ### The isometry group of the SMS library and `autGroup` -/

/-- The isometry group of the SMS library is `autGroup` (an invertible matrix is a unit). -/
noncomputable def isometryGroupEquiv (G : Matrix (Fin n) (Fin n) ℤ) :
    SMSFormula.Statements.IsometryGroup G ≃ autGroup G where
  toFun U := ⟨U.2.1.unit, U.2.2⟩
  invFun V := ⟨((V : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ), Units.isUnit _, V.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Units.ext rfl)

theorem natCard_isometryGroup (G : Matrix (Fin n) (Fin n) ℤ) :
    Nat.card (SMSFormula.Statements.IsometryGroup G) = Nat.card (autGroup G) :=
  Nat.card_congr (isometryGroupEquiv G)

/-- The isometry group of a positive definite Gram matrix is finite (SMS library: `isometryGroup_finite`). -/
theorem finite_isometryGroup {G : Matrix (Fin n) (Fin n) ℤ} (hG : SMSFormula.Statements.IsPosDefGram G) :
    Finite (SMSFormula.Statements.IsometryGroup G) :=
  PositiveDefiniteIntegralLattice.isometryGroup_finite (PositiveDefiniteIntegralLattice.ofGram G hG)

theorem finite_autGroup {G : Matrix (Fin n) (Fin n) ℤ} (hG : SMSFormula.Statements.IsPosDefGram G) :
    Finite (autGroup G) :=
  haveI := finite_isometryGroup hG
  Finite.of_equiv _ (isometryGroupEquiv G)

theorem natCard_autGroup_pos {G : Matrix (Fin n) (Fin n) ℤ} (hG : SMSFormula.Statements.IsPosDefGram G) :
    0 < Nat.card (autGroup G) :=
  haveI := finite_autGroup hG
  Nat.card_pos

/-- The catalogue's `Isometric` (`Invariants.lean`) is the SMS library's. -/
theorem isometric_iff_statements {G G' : Matrix (Fin n) (Fin n) ℤ} :
    Isometric G G' ↔ SMSFormula.Statements.Isometric G G' :=
  Iff.rfl

/-- Isometric Gram matrices have automorphism groups of the same order: if `Uᵀ G' U = G`, then `V ↦ U V U⁻¹` maps
`autGroup G` onto `autGroup G'`. -/
theorem natCard_autGroup_eq_of_isometric {G G' : Matrix (Fin n) (Fin n) ℤ}
    (h : SMSFormula.Statements.Isometric G G') : Nat.card (autGroup G) = Nat.card (autGroup G') := by
  obtain ⟨U, hU, hUG⟩ := h
  set u : GL (Fin n) ℤ := hU.unit
  set A : Matrix (Fin n) (Fin n) ℤ := (u : Matrix (Fin n) (Fin n) ℤ)
  set B : Matrix (Fin n) (Fin n) ℤ := ((u⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
  have hA : Aᵀ * G' * A = G := hUG
  have hAB : A * B = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hB : Bᵀ * G * B = G' := by
    calc Bᵀ * G * B = Bᵀ * (Aᵀ * G' * A) * B := by rw [hA]
      _ = (A * B)ᵀ * G' * (A * B) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = G' := by rw [hAB, transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine Nat.card_congr
    { toFun := fun V => ⟨u * V * u⁻¹, ?_⟩
      invFun := fun W => ⟨u⁻¹ * W * u, ?_⟩
      left_inv := fun V => Subtype.ext (by simp [mul_assoc])
      right_inv := fun W => Subtype.ext (by simp [mul_assoc]) }
  · set C : Matrix (Fin n) (Fin n) ℤ := ((V : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
    have hV : Cᵀ * G * C = G := V.2
    show ((u * V * u⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)ᵀ * G' *
      ((u * V * u⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = G'
    rw [Units.val_mul, Units.val_mul]
    calc (A * C * B)ᵀ * G' * (A * C * B) = Bᵀ * (Cᵀ * (Aᵀ * G' * A) * C) * B := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = G' := by rw [hA, hV, hB]
  · set D : Matrix (Fin n) (Fin n) ℤ := ((W : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)
    have hW : Dᵀ * G' * D = G' := W.2
    show ((u⁻¹ * W * u : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ)ᵀ * G *
      ((u⁻¹ * W * u : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) = G
    rw [Units.val_mul, Units.val_mul]
    calc (B * D * A)ᵀ * G * (B * D * A) = Aᵀ * (Dᵀ * (Bᵀ * G * B) * D) * A := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = G := by rw [hB, hW, hA]

/-! ### Completeness from the mass -/

/-- **Completeness from the mass.**  Pairwise non-isometric lattices `G_k` of a family `P` with finitely many
classes, with `|Aut G_k| ≤ N_k` and `mass P = ∑_k 1/N_k`, represent every class of `P`, and `|Aut G_k| = N_k`. -/
theorem complete_of_mass {P : Matrix (Fin n) (Fin n) ℤ → Prop}
    (hfin : Finite (SMSFormula.Statements.IsometryClasses P)) {ι : Type*} [Fintype ι]
    (G : ι → Matrix (Fin n) (Fin n) ℤ) (N : ι → ℕ)
    (hG : ∀ k, SMSFormula.Statements.IsPosDefGram (G k) ∧ P (G k))
    (hinj : ∀ i j, SMSFormula.Statements.Isometric (G i) (G j) → i = j)
    (hle : ∀ k, Nat.card (autGroup (G k)) ≤ N k)
    (hmass : SMSFormula.Statements.mass P = ∑ k, ((N k : ℚ))⁻¹) :
    (∀ H, SMSFormula.Statements.IsPosDefGram H → P H → ∃ k, SMSFormula.Statements.Isometric H (G k)) ∧
      ∀ k, Nat.card (autGroup (G k)) = N k := by
  classical
  have : Fintype (SMSFormula.Statements.IsometryClasses P) := Fintype.ofFinite _
  -- the setoid of `IsometryClasses P`
  let s : Setoid {H // SMSFormula.Statements.IsPosDefGram H ∧ P H} :=
    Setoid.comap (fun H => H.1) ⟨SMSFormula.Statements.Isometric, SMSFormula.Statements.isometric_equivalence⟩
  let mk : {H // SMSFormula.Statements.IsPosDefGram H ∧ P H} → SMSFormula.Statements.IsometryClasses P :=
    fun H => Quotient.mk s H
  have mk_eq : ∀ H H', mk H = mk H' → SMSFormula.Statements.Isometric H.1 H'.1 := fun _ _ h => Quotient.exact h
  -- the summand of the mass
  let f : SMSFormula.Statements.IsometryClasses P → ℚ :=
    fun C => ((Nat.card (SMSFormula.Statements.IsometryGroup (Quotient.out C).1) : ℚ))⁻¹
  have hf : ∀ H, f (mk H) = ((Nat.card (autGroup H.1) : ℚ))⁻¹ := by
    intro H
    have hout : SMSFormula.Statements.Isometric (Quotient.out (mk H)).1 H.1 := Quotient.mk_out (s := s) H
    simp only [f, natCard_isometryGroup, natCard_autGroup_eq_of_isometric hout]
  have hfpos : ∀ C, 0 < f C := fun C => inv_pos.2 (by
    rw [natCard_isometryGroup]; exact_mod_cast natCard_autGroup_pos (Quotient.out C).2.1)
  have hsum : ∑ C, f C = ∑ k, ((N k : ℚ))⁻¹ := by
    rw [← hmass, SMSFormula.Statements.mass, finsum_eq_sum_of_fintype]
  have hsub : ∀ s : Finset (SMSFormula.Statements.IsometryClasses P),
      ∑ C ∈ s, f C ≤ ∑ k, ((N k : ℚ))⁻¹ :=
    fun s => hsum ▸ Finset.sum_le_univ_sum_of_nonneg fun C => (hfpos C).le
  -- the classes of the `G_k`
  let cls : ι → SMSFormula.Statements.IsometryClasses P := fun k => mk ⟨G k, hG k⟩
  have himg : ∑ C ∈ Finset.univ.image cls, f C = ∑ k, f (cls k) :=
    Finset.sum_image fun i _ j _ h => hinj i j (mk_eq _ _ h)
  have hb : ∀ k, ((N k : ℚ))⁻¹ ≤ f (cls k) := fun k => by
    rw [hf]; exact inv_anti₀ (by exact_mod_cast natCard_autGroup_pos (hG k).1) (by exact_mod_cast hle k)
  refine ⟨fun H hH hPH => ?_, fun k => ?_⟩
  · by_contra hno
    let C := mk ⟨H, hH, hPH⟩
    have hC : C ∉ Finset.univ.image cls := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun k hk => hno ⟨k, mk_eq _ _ hk.symm⟩
    have h1 := hsub (insert C (Finset.univ.image cls))
    rw [Finset.sum_insert hC, himg] at h1
    have h2 : ∑ k, ((N k : ℚ))⁻¹ ≤ ∑ k, f (cls k) := Finset.sum_le_sum fun k _ => hb k
    linarith [hfpos C]
  · by_contra hne
    have hlt : Nat.card (autGroup (G k)) < N k := lt_of_le_of_ne (hle k) hne
    have h1 : ∑ k, ((N k : ℚ))⁻¹ < ∑ k, f (cls k) :=
      Finset.sum_lt_sum (fun k _ => hb k) ⟨k, Finset.mem_univ _, by
        rw [hf]; exact inv_strictAnti₀ (by exact_mod_cast natCard_autGroup_pos (hG k).1) (by exact_mod_cast hlt)⟩
    have h2 := hsub (Finset.univ.image cls)
    rw [himg] at h2
    linarith

/-- **Completeness of a list of odd unimodular lattices from the mass formula** (`mass_typeI` of the SMS library):
pairwise non-isometric odd unimodular lattices `G_k` of rank `n` with `|Aut G_k| ≤ N_k` and
`∑_k 1/N_k = typeIConstant n` represent every odd unimodular lattice of rank `n`, and `|Aut G_k| = N_k`. -/
theorem typeI_complete {ι : Type*} [Fintype ι] (G : ι → Matrix (Fin n) (Fin n) ℤ) (N : ι → ℕ)
    (hG : ∀ k, SMSFormula.Statements.IsPosDefGram (G k) ∧ SMSFormula.Statements.IsTypeI (G k))
    (hinj : ∀ i j, SMSFormula.Statements.Isometric (G i) (G j) → i = j)
    (hle : ∀ k, Nat.card (autGroup (G k)) ≤ N k)
    (hsum : ∑ k, ((N k : ℚ))⁻¹ = SMSFormula.Statements.typeIConstant n) :
    (∀ H, SMSFormula.Statements.IsPosDefGram H → SMSFormula.Statements.IsTypeI H →
        ∃ k, SMSFormula.Statements.Isometric H (G k)) ∧
      ∀ k, Nat.card (autGroup (G k)) = N k :=
  complete_of_mass (SMSFormula.Challenge.mass_typeI n).1 G N hG hinj hle
    ((SMSFormula.Challenge.mass_typeI n).2.trans hsum.symm)

/-! ### The Gram matrix of a row at a given size -/

namespace RowData

/-- The Gram matrix of a row as a matrix of size `m`; for `m = R.n` it is `R.G`. -/
def gramAt (R : RowData) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => lget R.gram i j

/-- What holds for `R.G` holds for `R.gramAt m` when `R.n = m`: `F` is any function of a size `k` and a Gram matrix
of size `k` (for instance `fun _ G => Nat.card (autGroup G)`, or a `Prop` such as positive definiteness). -/
theorem gramAt_transport {α : Sort*} (R : RowData) {m : ℕ} (h : R.n = m)
    (F : ∀ k : ℕ, Matrix (Fin k) (Fin k) ℤ → α) : F m (R.gramAt m) = F R.n R.G := by
  subst h; rfl

theorem card_aut_gramAt (R : RowData) {m : ℕ} (h : R.n = m) :
    Nat.card (autGroup (R.gramAt m)) = Nat.card (autGroup R.G) :=
  R.gramAt_transport h fun _ G => Nat.card (autGroup G)

/-- The bound `aut_le` of a row file for the Gram matrix of size `m = R.n` (e.g. `card_aut_gramAt_le rfl aut_le`
for `m = 25`). -/
theorem card_aut_gramAt_le {R : RowData} {m N : ℕ} (h : R.n = m) (hle : Nat.card (autGroup R.G) ≤ N) :
    Nat.card (autGroup (R.gramAt m)) ≤ N :=
  (R.card_aut_gramAt h).trans_le hle

/-- The Gram matrix of size `m = R.n` of a row with a valid certificate (`staticB_spec static_ok` of a row file),
`d_n = 1` and an odd diagonal entry (both by `decide +kernel`) is positive definite and odd unimodular
(`TypeI.lean`). -/
theorem gramAt_isTypeI {R : RowData} {m : ℕ} (h : R.n = m) (hs : R.StaticOK) (hd : nget R.d R.n = 1)
    (hodd : ∃ i < R.n, lget R.gram i i % 2 = 1) :
    SMSFormula.Statements.IsPosDefGram (R.gramAt m) ∧ SMSFormula.Statements.IsTypeI (R.gramAt m) := by
  subst h
  exact ⟨isPosDefGram hs, isTypeI hs hd hodd⟩

end RowData

end KovalSRG69.Catalogue
