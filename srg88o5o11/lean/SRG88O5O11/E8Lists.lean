import SRG88K.EnumK
import IntegralLattices.E8Automorphisms

/-!
# Vectors of `E₈` as lists of integers, and the fundamental chamber

Tools for normal forms and candidate lists in `E₈` that the kernel can evaluate.

* `vec2 l`: the vector of `ℚ⁸` with the doubled coordinates `l` (a list of eight integers);
  `exists_of_mem`: every vector of `E₈` is `vec2 (toL F)` with integers `F i` of one parity whose
  sum is divisible by 4; `vec2_mem` is the converse.
* `mem_enumI`, `mem_enum8`: the lists of `SRG88K.enumI` are complete.
* `chamber`: for roots `r` with `⟨w, r⟩ > 0` for a fixed lattice vector `w`, every lattice vector
  `y` is moved by a product of reflections in these roots to a vector with `⟨·, r⟩ ≥ 0` for all of
  them (each reflection in a root with `⟨y, r⟩ < 0` increases the integer `⟨w, y⟩`, which is
  bounded by the Cauchy–Schwarz inequality).  The product fixes every vector orthogonal to the
  roots.  `chamberL` is the version for roots given as lists.

So a normal form under a reflection group needs no enumeration of orbits: it is enough to list the
vectors of the fundamental chamber, which `enumI` does.
-/

namespace SRG88O5O11

open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms SRG88K

/-! ### Completeness of the enumeration -/

theorem mem_sqRange_aux (s2 : ℕ) (x : ℤ) (hx : x.natAbs * x.natAbs ≤ s2) :
    ∀ fuel x0 : ℕ, x0 ≤ x.natAbs → x.natAbs % 2 = x0 % 2 → x.natAbs < x0 + 2 * fuel →
      x ∈ sqRange s2 fuel x0
  | 0, x0, h1, _, h3 => by omega
  | fuel + 1, x0, h1, h2, h3 => by
    have hle : x0 * x0 ≤ s2 := le_trans (Nat.mul_le_mul h1 h1) hx
    have hb : Nat.ble (Nat.mul x0 x0) s2 = true := Nat.ble_eq_true_of_le hle
    rw [sqRange, hb, Bool.cond_true, List.mem_append]
    by_cases hx0 : x0 = x.natAbs
    · left
      by_cases h0 : x0 = 0
      · have hx' : x = 0 := by omega
        subst h0
        simp [hx']
      · have hb0 : Nat.beq x0 0 = false := by
          cases x0 with
          | zero => exact absurd rfl h0
          | succ k => rfl
        rw [hb0, Bool.cond_false]
        rcases Int.natAbs_eq x with h | h
        · rw [h, ← hx0]
          exact List.mem_cons_self
        · rw [h, ← hx0]
          exact List.mem_cons_of_mem _ List.mem_cons_self
    · right
      exact mem_sqRange_aux s2 x hx fuel (x0 + 2) (by omega) (by omega) (by omega)

theorem mem_sqRange (s2 par : ℕ) (x : ℤ) (hpar : par < 2) (hx : x.natAbs % 2 = par)
    (hsq : x.natAbs * x.natAbs ≤ s2) : x ∈ sqRange s2 (Nat.add s2 1) par := by
  have h1 : x.natAbs ≤ x.natAbs * x.natAbs := Nat.le_mul_self _
  exact mem_sqRange_aux s2 x hsq _ _ (by omega) (by omega) (by change _ < par + 2 * (s2 + 1); omega)

/-- **Completeness of `enumI`.** -/
theorem mem_enumI (keep : List ℤ → Bool) (par : ℕ) (hpar : par < 2) :
    ∀ (n s2 : ℕ) (pre rest : List ℤ), rest.length = n → (∀ x ∈ rest, x.natAbs % 2 = par) →
      sqI rest = s2 → (∀ k, 1 ≤ k → k ≤ n → keep (pre ++ rest.take k) = true) →
      pre ++ rest ∈ enumI keep par n s2 pre
  | 0, s2, pre, rest, hlen, _, hsq, _ => by
    obtain rfl := List.length_eq_zero_iff.mp hlen
    have h0 : s2 = 0 := hsq.symm
    subst h0
    simp [enumI]
  | n + 1, s2, pre, rest, hlen, hp, hsq, hkeep => by
    match rest, hlen, hp, hsq, hkeep with
    | [], hlen, _, _, _ => simp at hlen
    | x :: r, hlen, hp, hsq, hkeep =>
      have hsq' : x.natAbs * x.natAbs + sqI r = s2 := hsq
      rw [enumI, List.mem_flatMap]
      refine ⟨x, mem_sqRange s2 par x hpar (hp x List.mem_cons_self) (by omega), ?_⟩
      have hk1 : keep (pre ++ [x]) = true := by
        have := hkeep 1 le_rfl (by omega)
        simpa using this
      rw [hk1, Bool.cond_true]
      have hrec := mem_enumI keep par hpar n (s2 - x.natAbs * x.natAbs) (pre ++ [x]) r
        (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy))
        (by omega) (fun k hk1 hk2 => by
          have := hkeep (k + 1) (by omega) (by omega)
          simpa using this)
      simpa using hrec

/-! ### Lists and vectors -/

/-- The list of the eight values of a function. -/
def toL (F : Fin 8 → ℤ) : List ℤ := [F 0, F 1, F 2, F 3, F 4, F 5, F 6, F 7]

/-- The vector with the doubled coordinates `l`. -/
def vec2 (l : List ℤ) : E 8 := fun i => (l.getD i 0 : ℚ) / 2

theorem vec2_toL (F : Fin 8 → ℤ) (i : Fin 8) : vec2 (toL F) i = (F i : ℚ) / 2 := by
  fin_cases i <;> rfl

theorem vec2_toL_eq (F : Fin 8 → ℤ) : vec2 (toL F) = ofDoubled F := funext (vec2_toL F)

theorem exists_toL : ∀ l : List ℤ, l.length = 8 → ∃ F : Fin 8 → ℤ, l = toL F
  | [a, b, c, d, e, f, g, h], _ => ⟨![a, b, c, d, e, f, g, h], rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp at h

theorem dotI_toL (F G : Fin 8 → ℤ) : dotI (toL F) (toL G) = ∑ i, F i * G i := by
  rw [Fin.sum_univ_eight]
  simp only [toL, dotI, Int.add_def, Int.mul_def]
  ring

theorem sumI_toL (F : Fin 8 → ℤ) : sumI (toL F) = ∑ i, F i := by
  rw [Fin.sum_univ_eight]
  simp only [toL, sumI, Int.add_def]
  ring

theorem sqI_cast (l : List ℤ) : (sqI l : ℤ) = dotI l l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change ((x.natAbs * x.natAbs + sqI xs : ℕ) : ℤ) = x * x + dotI xs xs
    rw [← ih]
    push_cast
    rw [abs_mul_abs_self]

theorem dotForm_vec2 (F G : Fin 8 → ℤ) :
    dotForm 8 (vec2 (toL F)) (vec2 (toL G)) = (dotI (toL F) (toL G) : ℚ) / 4 := by
  rw [vec2_toL_eq, vec2_toL_eq, dotForm_ofDoubled, dotI_toL]

theorem dotForm_vec2L {a b : List ℤ} (ha : a.length = 8) (hb : b.length = 8) :
    dotForm 8 (vec2 a) (vec2 b) = (dotI a b : ℚ) / 4 := by
  obtain ⟨F, rfl⟩ := exists_toL a ha
  obtain ⟨G, rfl⟩ := exists_toL b hb
  exact dotForm_vec2 F G

theorem isLatL_toL (F : Fin 8 → ℤ) : isLatL (toL F) = true ↔
    (∀ i, (F i).natAbs % 2 = (F 0).natAbs % 2) ∧ (∑ i, F i) % 4 = 0 := by
  rw [← sumI_toL]
  constructor
  · intro h
    simp only [isLatL, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨fun i => ?_, h.2.2⟩
    have h2 := h.2.1
    simp only [toL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      List.headD_cons] at h2
    fin_cases i
    · rfl
    · exact Nat.eq_of_beq_eq_true h2.2.1
    · exact Nat.eq_of_beq_eq_true h2.2.2.1
    · exact Nat.eq_of_beq_eq_true h2.2.2.2.1
    · exact Nat.eq_of_beq_eq_true h2.2.2.2.2.1
    · exact Nat.eq_of_beq_eq_true h2.2.2.2.2.2.1
    · exact Nat.eq_of_beq_eq_true h2.2.2.2.2.2.2.1
    · exact Nat.eq_of_beq_eq_true h2.2.2.2.2.2.2.2
  · rintro ⟨h1, h2⟩
    simp only [isLatL, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨rfl, ?_, h2⟩
    have hb : ∀ i, Nat.beq ((F i).natAbs % 2) ((F 0).natAbs % 2) = true := fun i => by
      rw [h1 i]
      exact Nat.beq_refl _
    simp only [toL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      List.headD_cons]
    exact ⟨hb 0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7⟩

theorem isLatL_length {l : List ℤ} (h : isLatL l = true) : l.length = 8 := by
  simp only [isLatL, Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1

/-- Every vector of `E₈` has doubled coordinates: eight integers of one parity with sum divisible
by 4. -/
theorem exists_of_mem {y : E 8} (hy : y ∈ e8Lattice) :
    ∃ F : Fin 8 → ℤ, y = vec2 (toL F) ∧ isLatL (toL F) = true := by
  obtain ⟨F, rfl⟩ := exists_ofDoubled hy
  obtain ⟨hp, hs⟩ := (ofDoubled_mem_iff F).mp hy
  exact ⟨F, (vec2_toL_eq F).symm, (isLatL_toL F).mpr ⟨fun i => by have := hp i; omega, hs⟩⟩

/-- Eight integers of one parity with sum divisible by 4 are the doubled coordinates of a vector
of `E₈`. -/
theorem vec2_mem {l : List ℤ} (h : isLatL l = true) : vec2 l ∈ e8Lattice := by
  obtain ⟨F, rfl⟩ := exists_toL l (isLatL_length h)
  obtain ⟨hp, hs⟩ := (isLatL_toL F).mp h
  rw [vec2_toL_eq]
  exact (ofDoubled_mem_iff F).mpr ⟨fun i => by have := hp i; omega, hs⟩

theorem isRootL_spec {l : List ℤ} (h : isRootL l = true) :
    vec2 l ∈ e8Lattice ∧ dotForm 8 (vec2 l) (vec2 l) = 2 := by
  simp only [isRootL, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨vec2_mem h.1, ?_⟩
  rw [dotForm_vec2L (isLatL_length h.1) (isLatL_length h.1), h.2]
  norm_num

/-- **Completeness of the enumeration of the vectors with a given first coordinate**: a list of
eight integers of parity `par` with sum of squares `F 0² + s2` that passes the test `final` is in
`enumI (keepAt 8 final) par 7 s2 [F 0]`. -/
theorem mem_enum8 (final : List ℤ → Bool) (par s2 : ℕ) (hpar : par < 2) (F : Fin 8 → ℤ)
    (hp : ∀ i, (F i).natAbs % 2 = par) (hsq : dotI (toL F) (toL F) = F 0 * F 0 + s2)
    (hfinal : final (toL F) = true) : toL F ∈ enumI (keepAt 8 final) par 7 s2 [F 0] := by
  have hsplit : toL F = [F 0] ++ [F 1, F 2, F 3, F 4, F 5, F 6, F 7] := rfl
  rw [hsplit]
  apply mem_enumI _ par hpar 7 s2 [F 0] [F 1, F 2, F 3, F 4, F 5, F 6, F 7] rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hp _
  · have h1 : dotI (toL F) (toL F) =
        F 0 * F 0 + dotI [F 1, F 2, F 3, F 4, F 5, F 6, F 7] [F 1, F 2, F 3, F 4, F 5, F 6, F 7] :=
      rfl
    rw [h1, ← sqI_cast] at hsq
    have h2 : (sqI [F 1, F 2, F 3, F 4, F 5, F 6, F 7] : ℤ) = (s2 : ℤ) := by linarith
    exact_mod_cast h2
  · intro k hk1 hk2
    rcases Nat.lt_or_eq_of_le hk2 with hlt | rfl
    · have hlen : ([F 0] ++ List.take k [F 1, F 2, F 3, F 4, F 5, F 6, F 7]).length ≠ 8 := by
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_take]
        omega
      have hb : Nat.beq ([F 0] ++ List.take k [F 1, F 2, F 3, F 4, F 5, F 6, F 7]).length 8 =
          false := by
        cases hbeq : Nat.beq ([F 0] ++ List.take k [F 1, F 2, F 3, F 4, F 5, F 6, F 7]).length 8
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hbeq) hlen
      rw [keepAt, hb, Bool.cond_false]
    · exact hfinal

/-! ### The fundamental chamber -/

theorem dotForm_sq_le (x y : E 8) : (dotForm 8 x y) ^ 2 ≤ dotForm 8 x x * dotForm 8 y y := by
  simp only [dotForm_apply]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  simpa [sq] using h

/-- One step: a reflection in a root with `⟨y, r⟩ < 0` and `⟨w, r⟩ > 0` increases `⟨w, y⟩` by at
least 1. -/
theorem chamber_step {w y r : E 8} (hw : w ∈ e8Lattice) (hy : y ∈ e8Lattice) (hr : r ∈ e8Lattice)
    (hpos : 0 < dotForm 8 w r) (hneg : dotForm 8 y r < 0) :
    dotForm 8 w y + 1 ≤ dotForm 8 w (reflect r y) := by
  obtain ⟨a, ha⟩ := dotForm_int hy hr
  obtain ⟨b, hb⟩ := dotForm_int hw hr
  rw [reflect, map_sub, map_smul, smul_eq_mul, ha, hb]
  rw [ha] at hneg
  rw [hb] at hpos
  have ha' : a ≤ -1 := by
    have : a < 0 := by exact_mod_cast hneg
    omega
  have hb' : 1 ≤ b := by
    have : 0 < b := by exact_mod_cast hpos
    omega
  have h1 : (1 : ℤ) ≤ -a * b := by nlinarith
  have h2 : ((1 : ℤ) : ℚ) ≤ ((-a * b : ℤ) : ℚ) := by exact_mod_cast h1
  push_cast at h2
  linarith

/-- **The fundamental chamber.**  Let `R` be a set of roots of `E₈` with `⟨w, r⟩ > 0` for a lattice
vector `w`.  Every lattice vector is moved by an automorphism that fixes all vectors orthogonal to
`R` (a product of reflections in roots of `R`) to a vector `y'` with `⟨y', r⟩ ≥ 0` for all `r ∈ R`. -/
theorem chamber (R : E 8 → Prop) (hR : ∀ r, R r → r ∈ e8Lattice ∧ dotForm 8 r r = 2) (w : E 8)
    (hw : w ∈ e8Lattice) (hpos : ∀ r, R r → 0 < dotForm 8 w r) (y : E 8) (hy : y ∈ e8Lattice) :
    ∃ φ : Aut8, (∀ x, (∀ r, R r → dotForm 8 x r = 0) → φ.1 x = x) ∧
      ∀ r, R r → 0 ≤ dotForm 8 (φ.1 y) r := by
  have key : ∀ n : ℕ, ∀ y ∈ e8Lattice,
      dotForm 8 w w * dotForm 8 y y - dotForm 8 w y ≤ n →
      ∃ φ : Aut8, (∀ x, (∀ r, R r → dotForm 8 x r = 0) → φ.1 x = x) ∧
        ∀ r, R r → 0 ≤ dotForm 8 (φ.1 y) r := by
    intro n
    induction n with
    | zero =>
      intro y hy hn
      by_cases hdom : ∀ r, R r → 0 ≤ dotForm 8 y r
      · exact ⟨LatticeAut.refl, fun x _ => rfl, hdom⟩
      · exfalso
        push Not at hdom
        obtain ⟨r, hr, hneg⟩ := hdom
        have hstep := chamber_step hw hy (hR r hr).1 (hpos r hr) hneg
        have hy' : reflect r y ∈ e8Lattice := reflect_mem r (hR r hr).1 y hy
        obtain ⟨k, hk⟩ := dotForm_int hw hy'
        have hcs := dotForm_sq_le w (reflect r y)
        rw [reflect_isometry r (hR r hr).2, hk] at hcs
        have hk2 : (k : ℚ) ≤ (k : ℚ) ^ 2 := by exact_mod_cast Int.le_self_sq k
        rw [hk] at hstep
        push_cast at hn
        linarith
    | succ n ih =>
      intro y hy hn
      by_cases hdom : ∀ r, R r → 0 ≤ dotForm 8 y r
      · exact ⟨LatticeAut.refl, fun x _ => rfl, hdom⟩
      · push Not at hdom
        obtain ⟨r, hr, hneg⟩ := hdom
        have hstep := chamber_step hw hy (hR r hr).1 (hpos r hr) hneg
        have hy' : reflect r y ∈ e8Lattice := reflect_mem r (hR r hr).1 y hy
        obtain ⟨φ, hφ1, hφ2⟩ := ih (reflect r y) hy' (by
          rw [reflect_isometry r (hR r hr).2]
          push_cast at hn
          linarith)
        refine ⟨LatticeAut.comp φ (reflectAut r (hR r hr).1 (hR r hr).2), fun x hx => ?_, ?_⟩
        · rw [LatticeAut.comp_apply, reflectAut_apply, reflect_of_orthogonal r x (hx r hr)]
          exact hφ1 x hx
        · intro r' hr'
          rw [LatticeAut.comp_apply, reflectAut_apply]
          exact hφ2 r' hr'
  obtain ⟨n, hn⟩ := exists_nat_ge (dotForm 8 w w * dotForm 8 y y - dotForm 8 w y)
  exact key n y hy hn

/-- The fundamental chamber for roots given as lists (doubled coordinates): the result is a list
`toL F` with `nonnegAll R (toL F)`. -/
theorem chamberL (R : List (List ℤ)) (W : List ℤ) (hR : R.all isRootL = true)
    (hW : isLatL W = true) (hpos : (R.all fun r => decide (0 < dotI W r)) = true) (y : E 8)
    (hy : y ∈ e8Lattice) :
    ∃ φ : Aut8, (∀ x, (∀ r ∈ R, dotForm 8 x (vec2 r) = 0) → φ.1 x = x) ∧
      ∃ F : Fin 8 → ℤ, φ.1 y = vec2 (toL F) ∧ isLatL (toL F) = true ∧
        nonnegAll R (toL F) = true := by
  rw [List.all_eq_true] at hR hpos
  have hlen : ∀ r ∈ R, r.length = 8 := fun r hr => by
    have h := hR r hr
    simp only [isRootL, Bool.and_eq_true] at h
    exact isLatL_length h.1
  obtain ⟨φ, hφ1, hφ2⟩ := chamber (fun r => ∃ l ∈ R, r = vec2 l)
    (by
      rintro r ⟨l, hl, rfl⟩
      exact isRootL_spec (hR l hl))
    (vec2 W) (vec2_mem hW)
    (by
      rintro r ⟨l, hl, rfl⟩
      rw [dotForm_vec2L (isLatL_length hW) (hlen l hl)]
      have h := hpos l hl
      rw [decide_eq_true_eq] at h
      have h' : (0 : ℚ) < (dotI W l : ℚ) := by exact_mod_cast h
      linarith)
    y hy
  refine ⟨φ, fun x hx => hφ1 x (by
    rintro r ⟨l, hl, rfl⟩
    exact hx l hl), ?_⟩
  obtain ⟨F, hF, hlat⟩ := exists_of_mem ((φ.mem_iff y).mpr hy)
  refine ⟨F, hF, hlat, ?_⟩
  rw [nonnegAll, List.all_eq_true]
  intro l hl
  rw [decide_eq_true_eq]
  have h := hφ2 (vec2 l) ⟨l, hl, rfl⟩
  rw [hF, dotForm_vec2L (isLatL_length hlat) (hlen l hl)] at h
  have h' : (0 : ℚ) ≤ (dotI (toL F) l : ℚ) := by linarith
  exact_mod_cast h'

end SRG88O5O11
