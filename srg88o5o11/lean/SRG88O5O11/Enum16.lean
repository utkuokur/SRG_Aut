import SRG88K.Enum16K
import SRG88O5O11.CensusCandI

/-!
# Completeness of the enumeration `SRG88K.enum16`

`mem_enum16`: a list `toL F ++ toL G` of 16 integers with `F = (0, 0, 0, 0, 0, P, Q, −P − Q)`, `P`,
`Q` even, `toL G` a lattice vector, sum of squares `S`, in the chamber of the roots `R1`, `R2`,
with `⟨·, f⟩ ∈ vals` for the constraints of `cs` and passing `final`, is in
`enum16 R1 R2 cs final S`.

The tools: the dot product and the sum of squares split at a position (`dotI_split`, `sqI_split`),
the Cauchy–Schwarz inequality for lists (`cauchyI`), and `keepG_take` (every prefix of such a
vector passes the test `keepG`).
-/

namespace SRG88O5O11

open SRG88K

theorem dotI_nil_left (b : List ℤ) : dotI [] b = 0 := by cases b <;> rfl

theorem dotI_nil_right (a : List ℤ) : dotI a [] = 0 := by cases a <;> rfl

theorem dotI_split : ∀ (d : ℕ) (a b : List ℤ),
    dotI a b = dotI (a.take d) b + dotI (a.drop d) (b.drop d)
  | 0, a, b => by simp [dotI_nil_left]
  | d + 1, [], b => by simp [dotI_nil_left]
  | d + 1, x :: xs, [] => by simp [dotI_nil_right]
  | d + 1, x :: xs, y :: ys => by
    have ih := dotI_split d xs ys
    change x * y + dotI xs ys = x * y + dotI (xs.take d) ys + dotI (xs.drop d) (ys.drop d)
    rw [ih]
    ring

theorem sqI_split : ∀ (d : ℕ) (a : List ℤ), sqI a = sqI (a.take d) + sqI (a.drop d)
  | 0, a => by simp [sqI]
  | d + 1, [] => by simp [sqI]
  | d + 1, x :: xs => by
    have ih := sqI_split d xs
    change x.natAbs * x.natAbs + sqI xs = x.natAbs * x.natAbs + sqI (xs.take d) + sqI (xs.drop d)
    rw [ih]
    ring

/-- The Cauchy–Schwarz inequality for lists of integers. -/
theorem cauchyI : ∀ a b : List ℤ, dotI a b * dotI a b ≤ ((sqI a * sqI b : ℕ) : ℤ)
  | [], b => by
    rw [dotI_nil_left]
    positivity
  | x :: xs, [] => by
    rw [dotI_nil_right]
    positivity
  | x :: xs, y :: ys => by
    have ih := cauchyI xs ys
    have hA : (sqI (x :: xs) : ℤ) = x * x + sqI xs := by
      change ((x.natAbs * x.natAbs + sqI xs : ℕ) : ℤ) = _
      push_cast
      rw [abs_mul_abs_self]
    have hB : (sqI (y :: ys) : ℤ) = y * y + sqI ys := by
      change ((y.natAbs * y.natAbs + sqI ys : ℕ) : ℤ) = _
      push_cast
      rw [abs_mul_abs_self]
    have hd : dotI (x :: xs) (y :: ys) = x * y + dotI xs ys := rfl
    push_cast at ih ⊢
    rw [hA, hB, hd]
    have ha0 : (0 : ℤ) ≤ sqI xs := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ sqI ys := Int.natCast_nonneg _
    generalize dotI xs ys = s at ih ⊢
    generalize (sqI xs : ℤ) = A at ih ha0 ⊢
    generalize (sqI ys : ℤ) = B at ih hb0 ⊢
    -- (x y + s)² ≤ (x² + A)(y² + B) from s² ≤ A B
    have key : 2 * (x * y * s) ≤ x * x * B + y * y * A := by
      by_cases hB0 : B = 0
      · have hs : s = 0 := by
          have : s * s ≤ 0 := by rw [hB0, mul_zero] at ih; exact ih
          nlinarith [sq_nonneg s]
        rw [hs, hB0]
        nlinarith [mul_self_nonneg y]
      · have hBpos : 0 < B := lt_of_le_of_ne hb0 (Ne.symm hB0)
        have h1 : 2 * (x * y * s) * B ≤ (x * x * B + y * y * A) * B := by
          nlinarith [sq_nonneg (x * B - y * s), mul_nonneg (mul_self_nonneg y) (sub_nonneg.mpr ih)]
        exact le_of_mul_le_mul_right h1 hBpos
    nlinarith

theorem take_length_cases (L : List ℤ) (d : ℕ) :
    (d ≤ L.length ∧ (L.take d).length = d) ∨ (L.drop d = [] ∧ L.take d = L) := by
  by_cases h : d ≤ L.length
  · exact Or.inl ⟨h, by rw [List.length_take]; exact min_eq_left h⟩
  · exact Or.inr ⟨List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega)⟩

/-- **Every prefix of a vector with the constraints passes the test `keepG`.** -/
theorem keepG_take (R : List (List ℤ)) (cg : List (List ℤ × ℕ × List ℤ))
    (cs : List (List ℤ × List ℤ)) (S : ℕ) (L : List ℤ)
    (hS : sqI L = S) (hR : nonnegAll R L = true)
    (hcg : ∀ c ∈ cg, Int.emod (dotI L c.1) (Int.ofNat c.2.1) ∈ c.2.2)
    (hcs : ∀ c ∈ cs, dotI L c.1 ∈ c.2) (d : ℕ) :
    keepG R cg cs S (L.take d) = true := by
  rw [keepG, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true,
    List.all_eq_true]
  rw [nonnegAll, List.all_eq_true] at hR
  -- a vector that ends at the prefix sees only the prefix
  have hend : ∀ r : List ℤ, endsAt r (L.take d).length = true →
      dotI (L.take d) r = dotI L r := by
    intro r hr
    rw [endsAt, Bool.and_eq_true] at hr
    have hsup := hr.1
    have hsplit := dotI_split d L r
    have hz : dotI (L.drop d) (r.drop d) = 0 := by
      rcases take_length_cases L d with ⟨-, hlen⟩ | ⟨hnil, -⟩
      · rw [hlen] at hsup
        rw [supportWithin, List.all_eq_true] at hsup
        exact dotI_zero_right _ _ fun x hx => by simpa using hsup x hx
      · rw [hnil, dotI_nil_left]
    rw [hsplit, hz, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [Bool.or_eq_true]
    by_cases hsup : endsAt r (L.take d).length = true
    · right
      rw [decide_eq_true_eq, hend r hsup]
      have h0 := hR r hr
      rw [decide_eq_true_eq] at h0
      exact h0
    · left
      simpa using hsup
  · intro c hc
    rw [Bool.or_eq_true]
    by_cases hsup : endsAt c.1 (L.take d).length = true
    · right
      rw [List.any_eq_true]
      exact ⟨_, hcg c hc, by rw [decide_eq_true_eq, hend c.1 hsup]⟩
    · left
      simpa using hsup
  · intro c hc
    rw [List.any_eq_true]
    refine ⟨dotI L c.1, hcs c hc, ?_⟩
    rw [decide_eq_true_eq]
    have hsplit := dotI_split d L c.1
    have hdiff : dotI L c.1 - dotI (L.take d) c.1 = dotI (L.drop d) (c.1.drop d) := by
      rw [hsplit]
      ring
    rw [hdiff]
    rcases take_length_cases L d with ⟨-, hlen⟩ | ⟨hnil, -⟩
    · have hcs2 := cauchyI (L.drop d) (c.1.drop d)
      have hsq : S - sqI (L.take d) = sqI (L.drop d) := by
        have := sqI_split d L
        omega
      rw [hlen, tailSq, hsq, Nat.mul_comm]
      exact hcs2
    · rw [hnil, dotI_nil_left]
      exact Int.natCast_nonneg _

theorem mem_firstHalves (S : ℕ) (F : Fin 8 → ℤ)
    (h6 : F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0 ∧ F 3 = 0 ∧ F 4 = 0 ∧ F 5 + F 6 + F 7 = 0)
    (hev : ∀ i, (F i).natAbs % 2 = 0) (hS : sqI (toL F) ≤ S) : toL F ∈ firstHalves S := by
  obtain ⟨h0, h1, h2, h3, h4, h7⟩ := h6
  have hsq : sqI (toL F) = (F 0).natAbs * (F 0).natAbs + ((F 1).natAbs * (F 1).natAbs +
      ((F 2).natAbs * (F 2).natAbs + ((F 3).natAbs * (F 3).natAbs + ((F 4).natAbs * (F 4).natAbs +
      ((F 5).natAbs * (F 5).natAbs + ((F 6).natAbs * (F 6).natAbs +
      ((F 7).natAbs * (F 7).natAbs + 0))))))) := rfl
  rw [firstHalves, List.mem_flatMap]
  refine ⟨F 5, mem_sqRange S 0 (F 5) (by norm_num) (hev 5) (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨F 6, mem_sqRange S 0 (F 6) (by norm_num) (hev 6) (by omega), ?_⟩
  have h7' : F 7 = Int.neg (Int.add (F 5) (F 6)) := by
    change F 7 = -(F 5 + F 6)
    omega
  rw [toL, h0, h1, h2, h3, h4, h7']

theorem toL_append_take (F G : Fin 8 → ℤ) : (toL F ++ toL G).take 8 = toL F := rfl

theorem toL_append_drop (F G : Fin 8 → ℤ) : (toL F ++ toL G).drop 8 = toL G := rfl

theorem dotI_append_right : ∀ (a b c : List ℤ), a.length ≤ b.length → dotI a (b ++ c) = dotI a b
  | [], b, c, _ => by rw [dotI_nil_left, dotI_nil_left]
  | x :: xs, [], c, h => by simp at h
  | x :: xs, y :: ys, c, h => by
    have ih := dotI_append_right xs ys c (by simpa using h)
    change x * y + dotI xs (ys ++ c) = x * y + dotI xs ys
    rw [ih]

/-- The inner product with a vector of the first factor. -/
theorem dotI_left16 (F G : Fin 8 → ℤ) (r z : List ℤ) (hr : r.length = 8) (hz : ∀ x ∈ z, x = 0) :
    dotI (toL F ++ toL G) (r ++ z) = dotI (toL F) r := by
  have hd : (r ++ z).drop 8 = z := by
    rw [← hr]
    exact List.drop_left
  rw [dotI_split 8, toL_append_take, toL_append_drop, hd, dotI_zero_right _ _ hz, add_zero,
    dotI_append_right _ _ _ (by rw [hr]; rfl)]

/-- The inner product with a vector of the second factor. -/
theorem dotI_right16 (F G : Fin 8 → ℤ) (r z : List ℤ) (hzl : z.length = 8) (hz : ∀ x ∈ z, x = 0) :
    dotI (toL F ++ toL G) (z ++ r) = dotI (toL G) r := by
  have hd : (z ++ r).drop 8 = r := by
    rw [← hzl]
    exact List.drop_left
  rw [dotI_split 8, toL_append_take, toL_append_drop, hd,
    dotI_append_right _ _ _ (by rw [hzl]; rfl), dotI_zero_right _ _ hz, zero_add]

/-- **Completeness of `enum16`.** -/
theorem mem_enum16 (R1 R2 : List (List ℤ)) (cg1 cg2 : List (List ℤ × ℕ × List ℤ))
    (cs : List (List ℤ × List ℤ)) (final : List ℤ → Bool)
    (S : ℕ) (F G : Fin 8 → ℤ)
    (h6 : F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0 ∧ F 3 = 0 ∧ F 4 = 0 ∧ F 5 + F 6 + F 7 = 0)
    (hev : ∀ i, (F i).natAbs % 2 = 0) (hlatG : isLatL (toL G) = true)
    (hS : sqI (toL F ++ toL G) = S) (hR1 : nonnegAll R1 (toL F) = true)
    (hR2 : nonnegAll R2 (toL G) = true)
    (hcg1 : ∀ c ∈ cg1, Int.emod (dotI (toL F) c.1) (Int.ofNat c.2.1) ∈ c.2.2)
    (hcg2 : ∀ c ∈ cg2, Int.emod (dotI (toL G) c.1) (Int.ofNat c.2.1) ∈ c.2.2)
    (hcs : ∀ c ∈ cs, dotI (toL F ++ toL G) c.1 ∈ c.2)
    (hfinal : final (toL F ++ toL G) = true) :
    toL F ++ toL G ∈ enum16 R1 R2 cg1 cg2 cs final S := by
  have hsplit := sqI_split 8 (toL F ++ toL G)
  rw [toL_append_take, toL_append_drop, hS] at hsplit
  obtain ⟨hparG, hsumG⟩ := (isLatL_toL G).mp hlatG
  have hpar2 : (G 0).natAbs % 2 = 0 ∨ (G 0).natAbs % 2 = 1 := by omega
  rw [enum16, List.mem_flatMap]
  refine ⟨toL F, ?_, ?_⟩
  · rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨mem_firstHalves S F h6 hev (by omega), Nat.ble_eq_true_of_le (by omega), hR1, ?_, ?_⟩
    · rw [List.all_eq_true]
      intro c hc
      rw [congOK, List.any_eq_true]
      exact ⟨_, hcg1 c hc, by rw [decide_eq_true_eq]⟩
    · have h := keepG_take [] [] cs S (toL F ++ toL G) hS (by simp [nonnegAll]) (by simp) hcs 8
      rw [toL_append_take] at h
      exact h
  · rw [List.mem_flatMap]
    refine ⟨(G 0).natAbs % 2, by rcases hpar2 with h | h <;> rw [h] <;> simp, ?_⟩
    rw [List.mem_filter]
    refine ⟨?_, hfinal⟩
    rw [List.mem_map]
    refine ⟨toL G, ?_, rfl⟩
    rw [List.mem_filter, decide_eq_true_eq, sumI_toL]
    refine ⟨?_, hsumG⟩
    have hmem := mem_enumI (keepG R2 cg2 (halves cs (toL F)) (S - sqI (toL F)))
      ((G 0).natAbs % 2) (by omega) 8 (S - sqI (toL F)) [] (toL G) rfl
      (by
        intro x hx
        simp only [toL, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hparG _)
      (by omega)
      (by
        intro k _ _
        rw [List.nil_append]
        apply keepG_take R2 cg2 _ _ (toL G) (by omega) hR2 hcg2
        intro c' hc'
        rw [halves, List.mem_map] at hc'
        obtain ⟨c, hc, rfl⟩ := hc'
        have hc0 := hcs c (List.mem_filter.mp hc).1
        have hsp := dotI_split 8 (toL F ++ toL G) c.1
        rw [toL_append_take, toL_append_drop] at hsp
        rw [List.mem_map]
        refine ⟨dotI (toL F ++ toL G) c.1, hc0, ?_⟩
        rw [hsp]
        ring)
    rw [List.nil_append] at hmem
    exact hmem

end SRG88O5O11
