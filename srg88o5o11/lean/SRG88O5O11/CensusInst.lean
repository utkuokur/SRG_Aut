import SRG88K.InstK
import SRG88O5O11.CensusLines

/-!
# The pseudo-Boolean instance of a piece: soundness

`mkInst_sound`: let `m`, `a i`, `u t` be a census configuration given by lists (`mL`, `aL i`), let
`pc` be a list of candidates `(norm, vector)` and `idx t` the position in `pc` of the candidate of
the orbit vector `u t`.  Then the assignment `assign pc.length idx` (the positions `idx t` are 1,
the others 0) satisfies every constraint of `SRG88K.mkInst mL [aL 0, aL 1, aL 2] tests pc`, for
test vectors that pass `testOK` (lattice vectors orthogonal to the standard roots).

The constraints are the counts (from `IsConfig.u_norms`), the frame identity on the test vectors,
the sum, and the pair conflicts.  The positions `idx t` are different for different `t`
(`idx_injective`), so no assumption on repetitions in `pc` is needed.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K

/-! ### Sums over the selected positions -/

/-- The assignment that selects the positions `idx t`. -/
def assign (n : ℕ) (idx : Fin 17 → ℕ) : List Bool :=
  (List.range n).map fun j => decide (∃ t, idx t = j)

theorem lhsPB_map (l : List ℕ) (g : ℕ → ℤ) (x : List Bool) :
    lhsPB (l.map fun j => (g j, j)) x = (l.map fun j => if x.getD j false then g j else 0).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ← ih]
    change (bif x.getD j false then g j else 0) + lhsPB _ x = _
    rw [Bool.cond_eq_ite]

theorem sum_range_list (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem assign_getD (n : ℕ) (idx : Fin 17 → ℕ) (j : ℕ) (hj : j < n) :
    (assign n idx).getD j false = decide (∃ t, idx t = j) := by
  simp [assign, hj]

/-- The left side of a constraint with the terms `g j · x_j`, for the selected positions. -/
theorem lhs_terms (n : ℕ) (g : ℕ → ℤ) (idx : Fin 17 → ℕ) (hinj : Function.Injective idx)
    (hlt : ∀ t, idx t < n) :
    lhsPB ((List.range n).map fun j => (g j, j)) (assign n idx) = ∑ t, g (idx t) := by
  rw [lhsPB_map, sum_range_list]
  have h1 : ∀ j ∈ Finset.range n, (if (assign n idx).getD j false then g j else 0) =
      if j ∈ Finset.univ.image idx then g j else 0 := by
    intro j hj
    rw [assign_getD _ _ _ (Finset.mem_range.mp hj)]
    simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have h2 : (Finset.range n).filter (fun j => j ∈ Finset.univ.image idx) = Finset.univ.image idx := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    rintro ⟨t, rfl⟩
    exact hlt t
  rw [h2, Finset.sum_image fun s _ t _ hst => hinj hst]

/-! ### Inner products of lists -/

theorem e8e8Form_fn16 (x y : List ℤ) (lx : x.length = 16) (ly : y.length = 16) :
    e8e8Form (vec16 (fn16 x)) (vec16 (fn16 y)) = (dotI x y : ℚ) / 4 := by
  obtain ⟨F, G, rfl⟩ := exists16 x lx
  obtain ⟨F', G', rfl⟩ := exists16 y ly
  rw [fn16_append, fn16_append, e8e8Form_vec16, dotI_append]

/-- For lattice vectors `ipL` is the inner product. -/
theorem ipL_eq (x y : List ℤ) (lx : x.length = 16) (ly : y.length = 16)
    (hx : vec16 (fn16 x) ∈ e8e8) (hy : vec16 (fn16 y) ∈ e8e8) :
    ((ipL x y : ℤ) : ℚ) = e8e8Form (vec16 (fn16 x)) (vec16 (fn16 y)) := by
  obtain ⟨n, hn⟩ := e8e8Form_int hx hy
  rw [hn]
  rw [e8e8Form_fn16 x y lx ly] at hn
  have h1 : (dotI x y : ℚ) = ((4 * n : ℤ) : ℚ) := by
    push_cast
    linarith
  have h2 : dotI x y = 4 * n := by exact_mod_cast h1
  have h3 : ipL x y = n := by
    rw [ipL, h2]
    exact Int.mul_ediv_cancel_left n (by norm_num)
  rw [h3]

/-- A test vector is a lattice vector orthogonal to the standard roots. -/
theorem testOK_spec {second : Bool} {b : List ℤ} (hb : testOK second b = true) :
    b.length = 16 ∧ vec16 (fn16 b) ∈ e8e8 ∧
      ∀ j, e8e8Form (vec16 (fn16 b)) (stdRoot second j) = 0 := by
  simp only [testOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hlen, h1, h2, h3⟩ := hb
  have lb : b.length = 16 := Nat.eq_of_beq_eq_true hlen
  refine ⟨lb, ?_, ?_⟩
  · obtain ⟨F, G, rfl⟩ := exists16 b lb
    have ht : (toL F ++ toL G).take 8 = toL F := rfl
    have hd : (toL F ++ toL G).drop 8 = toL G := rfl
    rw [ht] at h1
    rw [hd] at h2
    rw [fn16_append, mem_e8e8, vec16_apply]
    exact ⟨vec2_mem h1, vec2_mem h2⟩
  · intro j
    obtain ⟨hmem, hl, hfn⟩ := prL_spec second j
    rw [stdRoot_eq, ← hfn, e8e8Form_fn16 b _ lb hl, h3 _ hmem]
    norm_num

/-! ### Soundness -/

section

variable {second : Bool} {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
  (h : IsConfig second m a u) (mL : List ℤ) (aL : Fin 3 → List ℤ) (hmL : mL.length = 16)
  (haL : ∀ i, (aL i).length = 16) (hm : m = vec16 (fn16 mL))
  (ha : ∀ i, a i = vec16 (fn16 (aL i))) (pc : List (ℕ × List ℤ)) (idx : Fin 17 → ℕ)
  (hlt : ∀ t, idx t < pc.length) (hlen : ∀ t, (pc.getD (idx t) (0, [])).2.length = 16)
  (hu : ∀ t, u t = vec16 (fn16 (pc.getD (idx t) (0, [])).2))
  (hn : ∀ t, e8e8Form (u t) (u t) = ((pc.getD (idx t) (0, [])).1 : ℚ))

include h hu in
/-- Different orbit vectors have different positions. -/
theorem idx_injective : Function.Injective idx := by
  intro s t hst
  by_contra hne
  obtain ⟨k, hk, hkk⟩ := h.u_u s t hne
  have h1 : u s = u t := by rw [hu s, hu t, hst]
  rw [h1] at hkk
  have hk' : (k : ℚ) ≤ 5 := by exact_mod_cast hk
  rcases h.u_self t with h40 | h30
  · rw [h40] at hkk
    linarith
  · rw [h30] at hkk
    linarith

include h hn in
/-- The norms of the selected candidates. -/
theorem norm_cases (t : Fin 17) :
    (pc.getD (idx t) (0, [])).1 = 30 ∨ (pc.getD (idx t) (0, [])).1 = 40 := by
  rcases h.u_self t with h40 | h30
  · right
    rw [hn t] at h40
    exact_mod_cast h40
  · left
    rw [hn t] at h30
    exact_mod_cast h30

include h hn in
/-- Six selected candidates have norm 30 and eleven have norm 40. -/
theorem counts :
    (∑ t, (bif Nat.beq (pc.getD (idx t) (0, [])).1 30 then (1 : ℤ) else 0)) = 6 ∧
      (∑ t, (bif Nat.beq (pc.getD (idx t) (0, [])).1 40 then (1 : ℤ) else 0)) = 11 := by
  have hsum : ∑ t, ((pc.getD (idx t) (0, [])).1 : ℤ) = 620 := by
    have h1 := h.u_norms
    simp only [hn] at h1
    have h2 : ((∑ t, ((pc.getD (idx t) (0, [])).1 : ℤ) : ℤ) : ℚ) = ((620 : ℤ) : ℚ) := by
      push_cast
      exact h1
    exact_mod_cast h2
  have hpt : ∀ t, ((pc.getD (idx t) (0, [])).1 : ℤ) =
      30 * (bif Nat.beq (pc.getD (idx t) (0, [])).1 30 then (1 : ℤ) else 0) +
        40 * (bif Nat.beq (pc.getD (idx t) (0, [])).1 40 then (1 : ℤ) else 0) ∧
      (bif Nat.beq (pc.getD (idx t) (0, [])).1 30 then (1 : ℤ) else 0) +
        (bif Nat.beq (pc.getD (idx t) (0, [])).1 40 then (1 : ℤ) else 0) = 1 := by
    intro t
    rcases norm_cases h pc idx hn t with h30 | h40
    · rw [h30]
      exact ⟨rfl, rfl⟩
    · rw [h40]
      exact ⟨rfl, rfl⟩
  have h1 : ∑ t, ((pc.getD (idx t) (0, [])).1 : ℤ) =
      30 * ∑ t, (bif Nat.beq (pc.getD (idx t) (0, [])).1 30 then (1 : ℤ) else 0) +
        40 * ∑ t, (bif Nat.beq (pc.getD (idx t) (0, [])).1 40 then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => (hpt t).1
  have h2 : (∑ t, (bif Nat.beq (pc.getD (idx t) (0, [])).1 30 then (1 : ℤ) else 0)) +
      ∑ t, (bif Nat.beq (pc.getD (idx t) (0, [])).1 40 then (1 : ℤ) else 0) = 17 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun t _ => (hpt t).2]
    simp
  rw [hsum] at h1
  constructor <;> omega

include h hmL haL hm ha hlen hu in
/-- The frame identity on a test vector. -/
theorem frame_test (b : List ℤ) (hb : testOK second b = true) :
    ∑ t, ipL (pc.getD (idx t) (0, [])).2 b * ipL (pc.getD (idx t) (0, [])).2 b =
      frameRhs mL [aL 0, aL 1, aL 2] b := by
  obtain ⟨lb, hbm, hbo⟩ := testOK_spec hb
  have hU : ∀ t, ((ipL (pc.getD (idx t) (0, [])).2 b : ℤ) : ℚ) = e8e8Form (u t) (vec16 (fn16 b)) := by
    intro t
    rw [ipL_eq _ b (hlen t) lb (by rw [← hu t]; exact h.u_mem t) hbm, ← hu t]
  have hA : ∀ i, ((ipL (aL i) b : ℤ) : ℚ) = e8e8Form (a i) (vec16 (fn16 b)) := by
    intro i
    rw [ipL_eq _ b (haL i) lb (by rw [← ha i]; exact h.a_mem i) hbm, ← ha i]
  have hM : ((ipL mL b : ℤ) : ℚ) = e8e8Form m (vec16 (fn16 b)) := by
    rw [ipL_eq _ b hmL lb (by rw [← hm]; exact h.m_mem) hbm, ← hm]
  have hB : ((ipL b b : ℤ) : ℚ) = e8e8Form (vec16 (fn16 b)) (vec16 (fn16 b)) :=
    ipL_eq b b lb lb hbm hbm
  obtain ⟨n, hn2⟩ := h.m_even _ hbm hbo
  have hMn : ipL mL b = 2 * n := by
    rw [hn2] at hM
    exact_mod_cast hM
  have hfr := h.frame _ hbo
  simp only [← hU, ← hA, ← hB, ← hM, Fin.sum_univ_three] at hfr
  rw [hMn] at hfr
  have hgoal : ((∑ t, ipL (pc.getD (idx t) (0, [])).2 b * ipL (pc.getD (idx t) (0, [])).2 b : ℤ) : ℚ) =
      ((45 * ipL b b + 50 * (n * n) -
        5 * (ipL (aL 0) b * ipL (aL 0) b + (ipL (aL 1) b * ipL (aL 1) b +
          (ipL (aL 2) b * ipL (aL 2) b + 0))) : ℤ) : ℚ) := by
    push_cast
    have e : ∑ t, ((ipL (pc.getD (idx t) (0, [])).2 b : ℤ) : ℚ) ^ 2 =
        ∑ t, ((ipL (pc.getD (idx t) (0, [])).2 b : ℤ) : ℚ) *
          ((ipL (pc.getD (idx t) (0, [])).2 b : ℤ) : ℚ) :=
      Finset.sum_congr rfl fun t _ => by ring
    rw [e] at hfr
    push_cast at hfr
    linarith
  have hgoal' := Int.cast_injective hgoal
  rw [hgoal', frameRhs, hMn]
  have hdiv : Int.ediv (2 * n) 2 = n := Int.mul_ediv_cancel_left n (by norm_num)
  rw [hdiv]
  rfl

include h hm ha hu in
/-- The sum, coordinate by coordinate. -/
theorem sum_coord (j : ℕ) (hj : j < 16) :
    ∑ t, (pc.getD (idx t) (0, [])).2.getD j 0 = sumRhs mL [aL 0, aL 1, aL 2] j := by
  have hsum := sum_PU h (fn16 mL) hm (fun i => fn16 (aL i)) ha
    (fun t => fn16 (pc.getD (idx t) (0, [])).2) hu
  rw [Fin.sum_univ_three] at hsum
  have hR : sumRhs mL [aL 0, aL 1, aL 2] j =
      16 * mL.getD j 0 - ((aL 0).getD j 0 + ((aL 1).getD j 0 + ((aL 2).getD j 0 + 0))) := rfl
  rw [hR]
  by_cases h8 : j < 8
  · have h1 := congrArg (fun P : Z16 => P.1 ⟨j, h8⟩) hsum
    simp only [Prod.fst_sum, Finset.sum_apply, fn16, Prod.fst_sub, Prod.smul_fst, Prod.fst_add,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    ring
  · have hj8 : j - 8 < 8 := by omega
    have h1 := congrArg (fun P : Z16 => P.2 ⟨j - 8, hj8⟩) hsum
    simp only [Prod.snd_sum, Finset.sum_apply, fn16, Prod.snd_sub, Prod.smul_snd, Prod.snd_add,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hj' : j - 8 + 8 = j := by omega
    simp only [hj'] at h1
    rw [h1]
    ring

include h hlen hu in
/-- Two selected candidates have an allowed inner product. -/
theorem allowed_pair (s t : Fin 17) (hst : s ≠ t) :
    allowedIP (ipL (pc.getD (idx s) (0, [])).2 (pc.getD (idx t) (0, [])).2) = true := by
  obtain ⟨k, hk, hkk⟩ := h.u_u s t hst
  have h1 := ipL_eq _ _ (hlen s) (hlen t) (by rw [← hu s]; exact h.u_mem s)
    (by rw [← hu t]; exact h.u_mem t)
  rw [← hu s, ← hu t, hkk] at h1
  have h2 : ipL (pc.getD (idx s) (0, [])).2 (pc.getD (idx t) (0, [])).2 = 5 * (k : ℤ) := by
    exact_mod_cast h1
  rw [h2]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

include h hmL haL hm ha hlt hlen hu hn in
/-- **Soundness of the instance of a piece.** -/
theorem mkInst_sound (tests : List (List ℤ)) (htests : ∀ b ∈ tests, testOK second b = true) :
    ∀ cn ∈ mkInst mL [aL 0, aL 1, aL 2] tests pc,
      cn.holds (assign pc.length idx) = true := by
  have hinj := idx_injective h pc idx hu
  have hterms : ∀ f : ℕ × List ℤ → ℤ, lhsPB (termsOf pc f) (assign pc.length idx) =
      ∑ t, f (pc.getD (idx t) (0, [])) := fun f =>
    lhs_terms pc.length (fun j => f (pc.getD j (0, []))) idx hinj hlt
  intro cn hcn
  simp only [mkInst, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false,
    List.mem_range] at hcn
  rcases hcn with ((((rfl | rfl) | ⟨b, hb, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨p, hp, rfl⟩)
  · simp only [PBC.holds, Bool.cond_true, decide_eq_true_eq]
    rw [hterms]
    exact (counts h pc idx hn).1
  · simp only [PBC.holds, Bool.cond_true, decide_eq_true_eq]
    rw [hterms]
    exact (counts h pc idx hn).2
  · simp only [PBC.holds, Bool.cond_true, decide_eq_true_eq]
    rw [hterms]
    exact frame_test h mL aL hmL haL hm ha pc idx hlen hu b (htests b hb)
  · simp only [PBC.holds, Bool.cond_true, decide_eq_true_eq]
    rw [hterms]
    exact sum_coord h mL aL hm ha pc idx hu j hj
  · -- a pair conflict
    simp only [conflicts, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hp
    obtain ⟨i, hi, j, ⟨⟨hj, hij, hbad⟩, rfl⟩⟩ := hp
    change decide ((-1 : ℤ) ≤ lhsPB [(-1, i), (-1, j)] (assign pc.length idx)) = true
    rw [decide_eq_true_eq]
    have hl : lhsPB [(-1, i), (-1, j)] (assign pc.length idx) =
        (if (assign pc.length idx).getD i false then (-1 : ℤ) else 0) +
          ((if (assign pc.length idx).getD j false then (-1 : ℤ) else 0) + 0) := by
      simp only [lhsPB, Bool.cond_eq_ite]
      rfl
    rw [hl, assign_getD _ _ _ hi, assign_getD _ _ _ hj]
    by_cases h1 : ∃ t, idx t = i
    · by_cases h2 : ∃ t, idx t = j
      · exfalso
        obtain ⟨s, rfl⟩ := h1
        obtain ⟨t, rfl⟩ := h2
        have hst : s ≠ t := fun hst => by
          rw [hst] at hij
          exact lt_irrefl _ hij
        have hal := allowed_pair h pc idx hlen hu s t hst
        rw [hal] at hbad
        exact Bool.noConfusion hbad
      · simp [h1, h2]
    · by_cases h2 : ∃ t, idx t = j
      · simp [h1, h2]
      · simp [h1, h2]

end

end SRG88O5O11.Census
