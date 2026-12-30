import SRG88O5O11.CensusNormalII

/-!
# The census in `⟨6⟩ ⊕ E₈`: the candidates for the orbit vectors

For `m = (v₆, 4e₀)` and fixed-vertex vectors `a_i = (0, vec2 (T i))` every orbit vector is
`u_t = (k v₆, y)` with `k ∈ {0, 1, 2}` (`u_shape`).  In doubled coordinates `y = vec2 L` with
`L(0) = 10 − 3k`, `Σ L(i)² = 4 (⟨u_t, u_t⟩ − 6k²)` and `⟨L, T i⟩ ∈ {0, 20}`.

`cand_complete`: `(k, ⟨u_t, u_t⟩, L)` is in the list `SRG88K.candList cs`, which the kernel
evaluates (`cs` lists the vectors `T i` with a position after which they vanish, so that the test
is made as early as possible in the depth-first search).  The lists have 481, 505 and 517 entries
for the three triples.
-/

namespace SRG88O5O11

open SRG88K

/-- A vector that vanishes after position `d` only sees the first `d` entries. -/
theorem dotI_zero_right : ∀ (p T : List ℤ), (∀ x ∈ T, x = 0) → dotI p T = 0
  | [], _, _ => by cases ‹List ℤ› <;> rfl
  | _ :: _, [], _ => rfl
  | x :: xs, t :: ts, h => by
    have ht : t = 0 := h t List.mem_cons_self
    have ih := dotI_zero_right xs ts fun y hy => h y (List.mem_cons_of_mem _ hy)
    change x * t + dotI xs ts = 0
    rw [ht, ih]
    ring

theorem dotI_take : ∀ (d : ℕ) (p T : List ℤ), (∀ x ∈ T.drop d, x = 0) →
    dotI (p.take d) T = dotI p T
  | 0, p, T, h => by
    rw [List.take_zero, dotI_zero_right p T (by simpa using h)]
    cases T <;> rfl
  | d + 1, [], T, _ => rfl
  | d + 1, x :: xs, [], _ => rfl
  | d + 1, x :: xs, t :: ts, h => by
    have ih := dotI_take d xs ts (by simpa using h)
    change x * t + dotI (xs.take d) ts = x * t + dotI xs ts
    rw [ih]

/-- Completeness of the enumeration with a test on every prefix. -/
theorem mem_enum8' (keep : List ℤ → Bool) (par s2 : ℕ) (hpar : par < 2) (F : Fin 8 → ℤ)
    (hp : ∀ i, (F i).natAbs % 2 = par) (hsq : dotI (toL F) (toL F) = F 0 * F 0 + s2)
    (hkeep : ∀ j, 2 ≤ j → j ≤ 8 → keep ((toL F).take j) = true) :
    toL F ∈ enumI keep par 7 s2 [F 0] := by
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
    have h := hkeep (k + 1) (by omega) (by omega)
    rw [hsplit] at h
    exact h

end SRG88O5O11

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-- One family of the table. -/
theorem cand_mem (cs : List (ℕ × List ℤ)) (e : ℕ × ℕ × ℕ × ℕ × ℤ) (he : e ∈ candTab)
    (hpar : e.2.2.1 < 2) (F : Fin 8 → ℤ) (hF0 : F 0 = e.2.2.2.2)
    (hp : ∀ i, (F i).natAbs % 2 = e.2.2.1)
    (hsq : dotI (toL F) (toL F) = F 0 * F 0 + e.2.2.2.1)
    (hkeep : ∀ j, 2 ≤ j → j ≤ 8 → keepC cs ((toL F).take j) = true) :
    (e.1, e.2.1, toL F) ∈ candList cs := by
  have h := mem_enum8' (keepC cs) e.2.2.1 e.2.2.2.1 hpar F hp hsq hkeep
  rw [hF0] at h
  exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨toL F, h, rfl⟩⟩

/-- **The candidates are complete**: every orbit vector of a configuration with `m = (v₆, 4e₀)`
and `a_i = (0, vec2 (T i))` is `(k v₆, vec2 L)` for an entry `(k, ⟨u_t, u_t⟩, L)` of
`candList cs` (and `L` has 8 entries). -/
theorem cand_complete (cs : List (ℕ × List ℤ)) (T : Fin 3 → List ℤ) (hT : ∀ i, (T i).length = 8)
    (hcs : ∀ c ∈ cs, ∃ i, c.2 = T i ∧ ∀ x ∈ (T i).drop c.1, x = 0)
    {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) (ha : ∀ i, a i = (0, vec2 (T i))) (t : Fin 17) :
    ∃ c ∈ candList cs, u t = ((c.1 : ℚ) • v6, vec2 c.2.2) ∧
      e8e8Form (u t) (u t) = (c.2.1 : ℚ) ∧ c.2.2.length = 8 := by
  obtain ⟨k, hk, h1, hy, hy0, hnorm⟩ := u_shape h t
  obtain ⟨F, hF, hlat⟩ := exists_of_mem hy
  obtain ⟨hpar, hsum⟩ := (isLatL_toL F).mp hlat
  have hF0 : F 0 = 10 - 3 * k := by
    rw [hF, vec2_toL] at hy0
    have h2 : (F 0 : ℚ) = ((10 - 3 * k : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h2
  rw [hF, dotForm_vec2] at hnorm
  -- the tests on the prefixes
  have hkeep : ∀ j, 2 ≤ j → j ≤ 8 → keepC cs ((toL F).take j) = true := by
    intro j hj2 hj8
    have hlen : ((toL F).take j).length = j := by
      rw [List.length_take]
      exact min_eq_left hj8
    rw [keepC, Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro c hc
      by_cases hjc : j = c.1
      · have hb : Nat.beq ((toL F).take j).length c.1 = true := by
          rw [hlen, hjc]
          exact Nat.beq_refl _
        rw [hb, Bool.cond_true]
        obtain ⟨i, hci, hzero⟩ := hcs c hc
        have hdot : dotI ((toL F).take j) c.2 = dotI (toL F) (T i) := by
          rw [hci, hjc]
          exact dotI_take c.1 (toL F) (T i) hzero
        have hval : (dotI (toL F) (T i) : ℚ) / 4 = e8e8Form (a i) (u t) := by
          rw [ha i, e8e8Form_apply]
          simp only [map_zero, LinearMap.zero_apply, zero_add]
          rw [(dotForm_isSymm 8).eq (vec2 (T i)) (u t).2]
          rw [hF, dotForm_vec2L rfl (hT i)]
        rw [hdot, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        rcases h.a_u i t with h0 | h5
        · left
          rw [h0] at hval
          have h2 : (dotI (toL F) (T i) : ℚ) = ((0 : ℤ) : ℚ) := by
            push_cast
            linarith
          exact_mod_cast h2
        · right
          rw [h5] at hval
          have h2 : (dotI (toL F) (T i) : ℚ) = ((20 : ℤ) : ℚ) := by
            push_cast
            linarith
          exact_mod_cast h2
      · have hb : Nat.beq ((toL F).take j).length c.1 = false := by
          rw [hlen]
          cases hbeq : Nat.beq j c.1
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hbeq) hjc
        rw [hb, Bool.cond_false]
    · by_cases hj : j = 8
      · subst hj
        have hfull : (toL F).take 8 = toL F := rfl
        rw [hfull]
        have hb : Nat.beq (toL F).length 8 = true := rfl
        rw [hb, Bool.cond_true, decide_eq_true_eq, sumI_toL]
        exact hsum
      · have hb : Nat.beq ((toL F).take j).length 8 = false := by
          rw [hlen]
          cases hbeq : Nat.beq j 8
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hbeq) hj
        rw [hb, Bool.cond_false]
  -- the six families
  have hfin : ∀ (e : ℕ × ℕ × ℕ × ℕ × ℤ), e ∈ candTab → e.2.2.1 < 2 → (k : ℤ) = (e.1 : ℤ) →
      e8e8Form (u t) (u t) = (e.2.1 : ℚ) → F 0 = e.2.2.2.2 → (F 0).natAbs % 2 = e.2.2.1 →
      (4 * ((e.2.1 : ℤ) - 6 * k ^ 2) = F 0 * F 0 + (e.2.2.2.1 : ℤ)) →
      ∃ c ∈ candList cs, u t = ((c.1 : ℚ) • v6, vec2 c.2.2) ∧
        e8e8Form (u t) (u t) = (c.2.1 : ℚ) ∧ c.2.2.length = 8 := by
    intro e he hpar2 hke hN hF0e hpe hsqe
    refine ⟨(e.1, e.2.1, toL F), cand_mem cs e he hpar2 F hF0e (fun i => by rw [hpar i, hpe]) ?_
      hkeep, ?_, hN, rfl⟩
    · rw [hN] at hnorm
      have h2 : (dotI (toL F) (toL F) : ℚ) = ((4 * ((e.2.1 : ℤ) - 6 * k ^ 2) : ℤ) : ℚ) := by
        push_cast
        linarith
      have h3 : dotI (toL F) (toL F) = 4 * ((e.2.1 : ℤ) - 6 * k ^ 2) := by exact_mod_cast h2
      rw [h3, hsqe]
    · refine Prod.ext ?_ hF
      change (u t).1 = ((e.1 : ℕ) : ℚ) • v6
      rw [h1]
      have h4 : (k : ℚ) = ((e.1 : ℕ) : ℚ) := by exact_mod_cast hke
      rw [h4]
  rcases hk with rfl | rfl | rfl
  · rcases h.u_self t with hN | hN
    · exact hfin (0, 40, 0, 60, 10) (by simp [candTab]) (by norm_num) rfl (by rw [hN]; norm_num)
        (by rw [hF0]; norm_num) (by rw [hF0]; rfl) (by rw [hF0]; norm_num)
    · exact hfin (0, 30, 0, 20, 10) (by simp [candTab]) (by norm_num) rfl (by rw [hN]; norm_num)
        (by rw [hF0]; norm_num) (by rw [hF0]; rfl) (by rw [hF0]; norm_num)
  · rcases h.u_self t with hN | hN
    · exact hfin (1, 40, 1, 87, 7) (by simp [candTab]) (by norm_num) rfl (by rw [hN]; norm_num)
        (by rw [hF0]; norm_num) (by rw [hF0]; rfl) (by rw [hF0]; norm_num)
    · exact hfin (1, 30, 1, 47, 7) (by simp [candTab]) (by norm_num) rfl (by rw [hN]; norm_num)
        (by rw [hF0]; norm_num) (by rw [hF0]; rfl) (by rw [hF0]; norm_num)
  · rcases h.u_self t with hN | hN
    · exact hfin (2, 40, 0, 48, 4) (by simp [candTab]) (by norm_num) rfl (by rw [hN]; norm_num)
        (by rw [hF0]; norm_num) (by rw [hF0]; rfl) (by rw [hF0]; norm_num)
    · exact hfin (2, 30, 0, 8, 4) (by simp [candTab]) (by norm_num) rfl (by rw [hN]; norm_num)
        (by rw [hF0]; norm_num) (by rw [hF0]; rfl) (by rw [hF0]; norm_num)

/-! ### The three triples -/

/-- The tests for `tripleI`: the three vectors vanish after position 4. -/
def csI : List (ℕ × List ℤ) := [(4, t1), (4, t2a), (4, t3i)]
/-- The tests for `tripleII`. -/
def csII : List (ℕ × List ℤ) := [(4, t1), (4, t2a), (6, t3ii)]
/-- The tests for `tripleIII`. -/
def csIII : List (ℕ × List ℤ) := [(4, t1), (6, t2b), (7, t3iii)]

theorem tripleIII_length (i : Fin 3) : (tripleIII i).length = 8 := by fin_cases i <;> rfl

theorem csIII_spec : ∀ c ∈ csIII, ∃ i, c.2 = tripleIII i ∧ ∀ x ∈ (tripleIII i).drop c.1, x = 0 := by
  decide

end SRG88O5O11.Census
