import SRG88K.JointK
import SRG88O5O11.Enum16
import SRG88O5O11.JointMatrix

/-!
# The search with residuals and the joint bound: completeness

`mem_enumJ`: the depth-first search `SRG88K.enumJ` finds every list `Y` of `n` integers of the
given parity with sum of squares `rest`, when it is started with the residuals
`c_k = ⟨Y, f_k⟩` of the rows `f_k` and the data of the joint test are certified (`CertChain`: at
every depth, `cᵀ M c ≤ D |y|²` for all tails `y`, `JCert`).

The separate tests hold by the Cauchy–Schwarz inequality (`sepOK_map`).  `mem_enumP`: the same for
the search below a prefix (`SRG88K.enumP`).
-/

namespace SRG88O5O11.Census

open SRG88K

/-- The data `md = (M, D)` of a depth are valid for the rows `rows` (without the coordinates
already chosen): `cᵀ M c ≤ D |y|²` for every tail `y` with residuals `c_k = ⟨y, f_k⟩`. -/
def JCert (rows : List (List ℤ)) (md : List (List ℤ) × ℕ) : Prop :=
  ∀ y : List ℤ, quadL md.1 (rows.map fun f => dotI y f) ≤ Int.ofNat (Nat.mul md.2 (sqI y))

/-- The data of all depths are valid. -/
def CertChain : ℕ → List (List ℤ) → List (List (List ℤ) × ℕ) → Prop
  | 0, _, _ => True
  | n + 1, rows, cert =>
    JCert (rows.map List.tail) (cert.tail.headD ([], 0)) ∧
      CertChain n (rows.map List.tail) cert.tail

/-- The residuals after one coordinate. -/
theorem subMulL_rows (x : ℤ) (ys : List ℤ) : ∀ rows : List (List ℤ),
    subMulL x (rows.map fun f => dotI (x :: ys) f) (rows.map fun f => f.headD 0) =
      (rows.map List.tail).map fun f => dotI ys f
  | [] => rfl
  | f :: rows => by
    have ih := subMulL_rows x ys rows
    have hhead : dotI (x :: ys) f - x * f.headD 0 = dotI ys f.tail := by
      cases f with
      | nil =>
        change dotI (x :: ys) [] - x * 0 = dotI ys []
        rw [dotI_nil_right, dotI_nil_right]
        simp
      | cons y fs =>
        change x * y + dotI ys fs - x * y = dotI ys fs
        ring
    change (dotI (x :: ys) f - x * f.headD 0) :: subMulL x _ _ = dotI ys f.tail :: _
    rw [hhead, ih]

/-- The separate tests hold for the residuals of a tail (Cauchy–Schwarz). -/
theorem sepOK_map (ys : List ℤ) : ∀ rows : List (List ℤ),
    sepOK (rows.map fun f => dotI ys f) (rows.map sqI) (sqI ys) = true
  | [] => rfl
  | f :: rows => by
    have ih := sepOK_map ys rows
    have hc := cauchyI ys f
    change (decide (dotI ys f * dotI ys f ≤ ((sqI f * sqI ys : ℕ) : ℤ)) && sepOK _ _ _) = true
    rw [ih, Bool.and_true, decide_eq_true_eq, Nat.mul_comm]
    exact hc

/-- **Completeness of the search with residuals.** -/
theorem mem_enumJ (par : ℕ) (hpar : par < 2) :
    ∀ (n : ℕ) (rows : List (List ℤ)) (cert : List (List (List ℤ) × ℕ)) (rest : ℕ)
      (pre Y : List ℤ), Y.length = n → (∀ x ∈ Y, x.natAbs % 2 = par) → sqI Y = rest →
      CertChain n rows cert →
      pre ++ Y ∈ enumJ par n rows cert rest (rows.map fun f => dotI Y f) pre
  | 0, rows, cert, rest, pre, Y, hlen, _, hsq, _ => by
    obtain rfl := List.length_eq_zero_iff.mp hlen
    have h0 : rest = 0 := hsq.symm
    subst h0
    simp [enumJ]
  | n + 1, rows, cert, rest, pre, Y, hlen, hp, hsq, hcert => by
    match Y, hlen, hp, hsq with
    | [], hlen, _, _ => simp at hlen
    | x :: ys, hlen, hp, hsq =>
      have hsq' : x.natAbs * x.natAbs + sqI ys = rest := hsq
      obtain ⟨hj, hchain⟩ := hcert
      have hrest : Nat.sub rest (Nat.mul x.natAbs x.natAbs) = sqI ys := by
        change rest - x.natAbs * x.natAbs = sqI ys
        omega
      rw [enumJ, List.mem_flatMap]
      refine ⟨x, mem_sqRange rest par x hpar (hp x List.mem_cons_self) (by omega), ?_⟩
      rw [subMulL_rows, hrest]
      have hstep : stepOK (rows.map List.tail) (cert.tail.headD ([], 0)) (sqI ys)
          ((rows.map List.tail).map fun f => dotI ys f) = true := by
        rw [stepOK, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨sepOK_map ys _, hj ys⟩
      rw [hstep, Bool.cond_true]
      have hrec := mem_enumJ par hpar n (rows.map List.tail) cert.tail (sqI ys) (pre ++ [x]) ys
        (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)) rfl hchain
      simpa using hrec

/-- **Completeness of the search below a prefix.** -/
theorem mem_enumP (par : ℕ) (hpar : par < 2) :
    ∀ (p : List ℤ) (n : ℕ) (rows : List (List ℤ)) (cert : List (List (List ℤ) × ℕ)) (rest : ℕ)
      (pre ys : List ℤ), (p ++ ys).length = n → (∀ x ∈ p ++ ys, x.natAbs % 2 = par) →
      sqI (p ++ ys) = rest → CertChain n rows cert →
      pre ++ (p ++ ys) ∈ enumP par p n rows cert rest (rows.map fun f => dotI (p ++ ys) f) pre
  | [], n, rows, cert, rest, pre, ys, hlen, hp, hsq, hcert => by
    rw [enumP]
    exact mem_enumJ par hpar n rows cert rest pre ys hlen hp hsq hcert
  | x :: p, 0, rows, cert, rest, pre, ys, hlen, _, _, _ => by simp at hlen
  | x :: p, n + 1, rows, cert, rest, pre, ys, hlen, hp, hsq, hcert => by
    have hsq' : x.natAbs * x.natAbs + sqI (p ++ ys) = rest := hsq
    obtain ⟨hj, hchain⟩ := hcert
    have hrest : Nat.sub rest (Nat.mul x.natAbs x.natAbs) = sqI (p ++ ys) := by
      change rest - x.natAbs * x.natAbs = sqI (p ++ ys)
      omega
    rw [List.cons_append, enumP, subMulL_rows, hrest]
    have hstep : stepOK (rows.map List.tail) (cert.tail.headD ([], 0)) (sqI (p ++ ys))
        ((rows.map List.tail).map fun f => dotI (p ++ ys) f) = true := by
      rw [stepOK, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨sepOK_map _ _, hj _⟩
    rw [hstep, Bool.cond_true]
    have hrec := mem_enumP par hpar p n (rows.map List.tail) cert.tail (sqI (p ++ ys))
      (pre ++ [x]) ys (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)) rfl
      hchain
    simpa using hrec

/-! ### The data of the joint test: certificate -/

theorem dotI_comm' : ∀ a b : List ℤ, dotI a b = dotI b a
  | [], b => by rw [dotI_nil_left, dotI_nil_right]
  | x :: xs, [] => by rw [dotI_nil_left, dotI_nil_right]
  | x :: xs, y :: ys => by
    have ih := dotI_comm' xs ys
    change x * y + dotI xs ys = y * x + dotI ys xs
    rw [ih, mul_comm]

/-- The dot product of lists as a sum over `Fin n`. -/
theorem dotI_eq_sum : ∀ (n : ℕ) (a b : List ℤ), b.length ≤ n →
    dotI a b = ∑ i : Fin n, a.getD i 0 * b.getD i 0
  | 0, a, b, h => by
    obtain rfl : b = [] := List.length_eq_zero_iff.mp (by omega)
    rw [dotI_nil_right]
    simp
  | n + 1, [], b, _ => by
    rw [dotI_nil_left]
    simp
  | n + 1, x :: xs, [], _ => by
    rw [dotI_nil_right]
    simp
  | n + 1, x :: xs, y :: ys, h => by
    have ih := dotI_eq_sum n xs ys (by simpa using h)
    rw [Fin.sum_univ_succ]
    change x * y + dotI xs ys = _
    rw [ih]
    simp

theorem dotI_replicate : ∀ (d : ℕ) (a b : List ℤ),
    dotI (List.replicate d 0 ++ a) (List.replicate d 0 ++ b) = dotI a b
  | 0, a, b => by simp
  | d + 1, a, b => by
    have ih := dotI_replicate d a b
    change (0 : ℤ) * 0 + dotI (List.replicate d 0 ++ a) (List.replicate d 0 ++ b) = dotI a b
    rw [ih]
    ring

theorem sqI_replicate : ∀ (d : ℕ) (a : List ℤ), sqI (List.replicate d 0 ++ a) = sqI a
  | 0, a => by simp
  | d + 1, a => by
    have ih := sqI_replicate d a
    change (0 : ℤ).natAbs * (0 : ℤ).natAbs + sqI (List.replicate d 0 ++ a) = sqI a
    rw [ih]
    simp

theorem sum_sq_le : ∀ (n : ℕ) (l : List ℤ), ∑ i : Fin n, l.getD i 0 * l.getD i 0 ≤ (sqI l : ℤ)
  | 0, l => by simp
  | n + 1, [] => by simp [sqI]
  | n + 1, x :: xs => by
    have ih := sum_sq_le n xs
    have hA : (sqI (x :: xs) : ℤ) = x * x + sqI xs := by
      change ((x.natAbs * x.natAbs + sqI xs : ℕ) : ℤ) = _
      push_cast
      rw [abs_mul_abs_self]
    rw [Fin.sum_univ_succ, hA]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    linarith

/-- The sum of five terms, written out (for the kernel). -/
def sum5 (f : Fin 5 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4

/-- The sum of eight terms, written out (for the kernel). -/
def sum8 (f : Fin 8 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem sum5_eq (f : Fin 5 → ℤ) : sum5 f = ∑ k, f k := (Fin.sum_univ_five f).symm

theorem sum8_eq (f : Fin 8 → ℤ) : sum8 f = ∑ j, f j := (Fin.sum_univ_eight f).symm

/-- The rows with the first `d` entries set to 0, as a matrix. -/
def Fmat (rows : List (List ℤ)) (d : ℕ) (k : Fin 5) (j : Fin 8) : ℤ :=
  (maskL d (rows.getD k [])).getD j 0

/-- The matrix `M` of the data. -/
def Mmat (M : List (List ℤ)) (k l : Fin 5) : ℤ := (M.getD k []).getD l 0

/-- `E = D · 1 − Fᵀ M F`. -/
def Emat (rows : List (List ℤ)) (d : ℕ) (md : List (List ℤ) × ℕ) (i j : Fin 8) : ℤ :=
  (if i = j then (md.2 : ℤ) else 0) -
    sum5 fun k => sum5 fun l => Fmat rows d k i * Mmat md.1 k l * Fmat rows d l j

/-- **The certificate of the data of depth `d`**: `D > 0` and `Eᵀ E = D E`. -/
def CertM (rows : List (List ℤ)) (d : ℕ) (md : List (List ℤ) × ℕ) : Prop :=
  0 < md.2 ∧ ∀ i j : Fin 8,
    sum8 (fun t => Emat rows d md t i * Emat rows d md t j) = (md.2 : ℤ) * Emat rows d md i j

instance (rows : List (List ℤ)) (d : ℕ) (md : List (List ℤ) × ℕ) : Decidable (CertM rows d md) := by
  unfold CertM
  infer_instance

open Matrix in
/-- **A certificate makes the data valid.** -/
theorem jcert_of_certM (rows : List (List ℤ)) (hrows : rows.length = 5)
    (hlen : ∀ f ∈ rows, f.length = 8) (d : ℕ) (hd : d ≤ 8) (md : List (List ℤ) × ℕ)
    (h : CertM rows d md) : JCert (rows.map (List.drop d)) md := by
  intro y
  obtain ⟨hD, hEE⟩ := h
  set y8 : Fin 8 → ℤ := fun j => (List.replicate d 0 ++ y).getD j 0 with hy8
  set F : Matrix (Fin 5) (Fin 8) ℤ := Matrix.of (Fmat rows d) with hF
  set M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (Mmat md.1) with hM
  set E : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of (Emat rows d md) with hEdef
  have hE : E = (md.2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) - Fᵀ * M * F := by
    ext i j
    simp only [hEdef, hF, hM, Matrix.of_apply, Emat, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, sum5_eq, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
  have hEE' : Eᵀ * E = (md.2 : ℤ) • E := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hEdef,
      Matrix.of_apply]
    rw [← hEE i j, sum8_eq]
  have hjm := joint_matrix F M md.2 (by exact_mod_cast hD) E hE hEE' y8
  -- the residuals as a function
  set cl := (rows.map (List.drop d)).map fun f => dotI y f with hcl
  have hcl_len : cl.length ≤ 5 := by simp [hcl, hrows]
  have hc : ∀ k : Fin 5, cl.getD k 0 = (F *ᵥ y8) k := by
    intro k
    have hk : (k : ℕ) < rows.length := by rw [hrows]; exact k.isLt
    have h1 : cl.getD k 0 = dotI y ((rows.getD k []).drop d) := by
      simp [hcl, hk]
    have hfl : (rows.getD k []).length = 8 := by
      rw [List.getD_eq_getElem _ _ hk]
      exact hlen _ (List.getElem_mem hk)
    have hml : (maskL d (rows.getD k [])).length ≤ 8 := by
      simp only [maskL, List.length_append, List.length_replicate, List.length_drop, hfl]
      omega
    have h2 : dotI y ((rows.getD k []).drop d) =
        dotI (List.replicate d 0 ++ y) (maskL d (rows.getD k [])) := (dotI_replicate d _ _).symm
    rw [h1, h2, dotI_eq_sum 8 _ _ hml]
    simp only [Matrix.mulVec, dotProduct, hF, Matrix.of_apply, Fmat, hy8, maskL]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hquad : quadL md.1 cl = (F *ᵥ y8) ⬝ᵥ (M *ᵥ (F *ᵥ y8)) := by
    have hrow : ∀ row : List ℤ, dotI row cl = ∑ l : Fin 5, row.getD l 0 * (F *ᵥ y8) l := by
      intro row
      rw [dotI_eq_sum 5 row cl hcl_len]
      exact Finset.sum_congr rfl fun l _ => by rw [hc l]
    have hmapget : ∀ k : Fin 5, (md.1.map fun row => dotI row cl).getD k 0 =
        ∑ l : Fin 5, Mmat md.1 k l * (F *ᵥ y8) l := by
      intro k
      have h0 : (0 : ℤ) = (fun row => dotI row cl) [] := (dotI_nil_left cl).symm
      rw [h0, List.getD_map, hrow]
      rfl
    rw [quadL, dotI_comm', dotI_eq_sum 5 _ cl hcl_len]
    simp only [hmapget, hc, dotProduct, Matrix.mulVec, hM, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hy : y8 ⬝ᵥ y8 ≤ (sqI y : ℤ) := by
    have h1 := sum_sq_le 8 (List.replicate d 0 ++ y)
    rw [sqI_replicate] at h1
    exact h1
  rw [hquad]
  have hD0 : (0 : ℤ) ≤ md.2 := Int.natCast_nonneg _
  calc (F *ᵥ y8) ⬝ᵥ (M *ᵥ (F *ᵥ y8)) ≤ (md.2 : ℤ) * (y8 ⬝ᵥ y8) := hjm
    _ ≤ (md.2 : ℤ) * (sqI y : ℤ) := mul_le_mul_of_nonneg_left hy hD0
    _ = Int.ofNat (Nat.mul md.2 (sqI y)) := by
      change _ = ((md.2 * sqI y : ℕ) : ℤ)
      push_cast
      rfl

/-- The data of all depths are valid if each has a certificate. -/
theorem certChain_aux (rows : List (List ℤ)) (cert : List (List (List ℤ) × ℕ)) :
    ∀ (n j : ℕ), (∀ i, i < n → JCert (rows.map (List.drop (j + i + 1)))
        (cert.getD (j + i + 1) ([], 0))) →
      CertChain n (rows.map (List.drop j)) (cert.drop j)
  | 0, _, _ => trivial
  | n + 1, j, h => by
    have hrows : (rows.map (List.drop j)).map List.tail = rows.map (List.drop (j + 1)) := by
      rw [List.map_map]
      exact List.map_congr_left fun f _ => by simp [List.tail_drop]
    have hcert : (cert.drop j).tail = cert.drop (j + 1) := by simp [List.tail_drop]
    have hhead : (cert.drop (j + 1)).headD ([], 0) = cert.getD (j + 1) ([], 0) := by
      simp [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD]
    refine ⟨?_, ?_⟩
    · rw [hrows, hcert, hhead]
      exact h 0 (by omega)
    · rw [hrows, hcert]
      exact certChain_aux rows cert n (j + 1) fun i hi => by
        have := h (i + 1) (by omega)
        have e : j + (i + 1) + 1 = j + 1 + i + 1 := by omega
        rw [e] at this
        exact this

theorem certChain_of (rows : List (List ℤ)) (hrows : rows.length = 5)
    (hlen : ∀ f ∈ rows, f.length = 8) (cert : List (List (List ℤ) × ℕ))
    (h : ∀ d, 1 ≤ d → d ≤ 8 → CertM rows d (cert.getD d ([], 0))) : CertChain 8 rows cert := by
  have h1 := certChain_aux rows cert 8 0 fun i hi => by
    have hd : 0 + i + 1 ≤ 8 := by omega
    exact jcert_of_certM rows hrows hlen _ hd _ (h _ (by omega) hd)
  have e : rows.map (List.drop 0) = rows := by
    conv_rhs => rw [← List.map_id rows]
    exact List.map_congr_left fun f _ => rfl
  rw [e, List.drop_zero] at h1
  exact h1

end SRG88O5O11.Census
