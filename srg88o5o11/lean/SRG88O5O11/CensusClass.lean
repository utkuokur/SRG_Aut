import SRG88K.ClassK
import SRG88O5O11.CensusSol
import SRG88O5O11.CensusMoves

/-!
# The orbit matrix of a listed solution

`class_sound`: if the tables `T`, `A` of the piece `pc` are checked (`SRG88K.gramTableOK`,
`fixedTableOK`) and `SRG88K.classOK T A om s d = true` for a listed solution `s`, then the vectors
of the solution, in a suitable order, have the inner products of the orbit matrix
`Q = om.getD d.1 []`: `⟨u_t, u_t'⟩ = 15 [t = t'] + 25 − 5 Q (3+t) (3+t')` for `t ≤ t'` and
`⟨a_i, u_t⟩ = 5 − Q i (3+t)`.

`exists_of_bins`: the check of a long list in bins (one kernel evaluation per bin).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K

/-! ### Lists -/

theorem getD_map_lt {α β : Type} (f : α → β) (l : List α) (i : ℕ) (h : i < l.length) (d : β)
    (d' : α) : (l.map f).getD i d = f (l.getD i d') := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map,
    List.getD_eq_getElem _ _ h]

theorem zipAllOK_mem {α β : Type} (f : α → β → Bool) :
    ∀ (l1 : List α) (l2 : List β), zipAllOK f l1 l2 = true → ∀ a ∈ l1, ∃ b, f a b = true
  | [], [], _, a, ha => by simp at ha
  | a0 :: l1, b0 :: l2, h, a, ha => by
    rw [zipAllOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b0, h.1⟩
    · exact zipAllOK_mem f l1 l2 h.2 a ha
  | [], _ :: _, h, _, _ => by simp [zipAllOK] at h
  | _ :: _, [], h, _, _ => by simp [zipAllOK] at h

/-- **A check in bins**: if every bin of `B` entries passes, every entry of the list passes. -/
theorem exists_of_bins {α β : Type} (f : α → β → Bool) (l1 : List α) (l2 : List β) (B nb : ℕ)
    (hB : 0 < B) (hcov : l1.length ≤ nb * B)
    (h : ∀ j < nb, zipAllOK f ((l1.drop (j * B)).take B) ((l2.drop (j * B)).take B) = true) :
    ∀ a ∈ l1, ∃ b, f a b = true := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have h1 := Nat.div_mul_le_self i B
  have hmod := Nat.div_add_mod i B
  have hlt := Nat.mod_lt i hB
  have hcomm : i / B * B = B * (i / B) := Nat.mul_comm _ _
  have hj : i / B < nb := by
    by_contra hge
    have h2 := Nat.mul_le_mul_right B (not_lt.mp hge)
    omega
  refine zipAllOK_mem f _ _ (h (i / B) hj) _ ?_
  rw [List.mem_iff_getElem]
  refine ⟨i % B, by rw [List.length_take, List.length_drop]; omega, ?_⟩
  rw [List.getElem_take, List.getElem_drop]
  congr 1
  omega

/-! ### The entries of the tables -/

theorem getD_drop' {α : Type} (l : List α) (n k : ℕ) (d : α) :
    (l.drop n).getD k d = l.getD (n + k) d := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_take' {α : Type} (l : List α) (n k : ℕ) (hk : k < n) (d : α) :
    (l.take n).getD k d = l.getD k d := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem rowOK_entry (base : ℕ → ℤ) (mult : ℤ) (v : List ℤ) (row : ℕ) :
    ∀ (cs : List (ℕ × List ℤ)) (j0 : ℕ), rowOK base mult v row cs j0 = true →
      ∀ k, k < cs.length → digit row (j0 + k) ≠ 7 →
        dotI v (cs.getD k (0, [])).2 = base (j0 + k) - mult * ((digit row (j0 + k) : ℕ) : ℤ)
  | [], _, _, k, hk, _ => by simp at hk
  | c :: cs, j0, h, 0, _, h7 => by
    rw [rowOK, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.1 with h1 | h1
    · exact absurd (Nat.eq_of_beq_eq_true h1) h7
    · exact of_decide_eq_true h1
  | c :: cs, j0, h, k + 1, hk, h7 => by
    rw [rowOK, Bool.and_eq_true] at h
    have e : j0 + (k + 1) = Nat.succ j0 + k := by omega
    rw [e] at h7 ⊢
    exact rowOK_entry base mult v row cs (Nat.succ j0) h.2 k (by simpa using hk) h7

theorem gramTable_entry (pc : List (ℕ × List ℤ)) :
    ∀ (cs : List (ℕ × List ℤ)) (rs : List ℕ) (i0 : ℕ), gramTableOK pc cs rs i0 = true →
      cs.length = rs.length ∧ ∀ k, k < cs.length → ((cs.getD k (0, [])).2.length = 16 ∧
        ∀ j, j < pc.length → digit (rs.getD k 0) j ≠ 7 →
          dotI (cs.getD k (0, [])).2 (pc.getD j (0, [])).2 =
            (if i0 + k = j then 160 else 100) - 20 * ((digit (rs.getD k 0) j : ℕ) : ℤ))
  | [], [], _, _ => ⟨rfl, fun k hk => by simp at hk⟩
  | [], _ :: _, _, h => by simp [gramTableOK] at h
  | _ :: _, [], _, h => by simp [gramTableOK] at h
  | c :: cs, r :: rs, i0, h => by
    rw [gramTableOK, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨hl, hrow, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := gramTable_entry pc cs rs (Nat.succ i0) hrest
    refine ⟨by simp [ih1], fun k hk => ?_⟩
    cases k with
    | zero =>
      refine ⟨Nat.eq_of_beq_eq_true hl, fun j hj h7 => ?_⟩
      have h1 := rowOK_entry _ 20 c.2 r pc 0 hrow j hj (by rwa [Nat.zero_add])
      rw [Nat.zero_add] at h1
      change dotI c.2 (pc.getD j (0, [])).2 = _
      rw [h1]
      by_cases hij : i0 = j
      · subst hij
        simp
      · cases hb : Nat.beq i0 j with
        | false => simp [hij]
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) hij
    | succ k =>
      obtain ⟨h16, hent⟩ := ih2 k (by simpa using hk)
      refine ⟨h16, fun j hj h7 => ?_⟩
      have e : i0 + (k + 1) = Nat.succ i0 + k := by omega
      rw [e]
      exact hent j hj h7

theorem fixedTable_entry (pc : List (ℕ × List ℤ)) :
    ∀ (as : List (List ℤ)) (rs : List ℕ), fixedTableOK pc as rs = true →
      as.length = rs.length ∧ ∀ k, k < as.length → ((as.getD k []).length = 16 ∧
        ∀ j, j < pc.length → digit (rs.getD k 0) j ≠ 7 →
          dotI (as.getD k []) (pc.getD j (0, [])).2 = 20 - 4 * ((digit (rs.getD k 0) j : ℕ) : ℤ))
  | [], [], _ => ⟨rfl, fun k hk => by simp at hk⟩
  | [], _ :: _, h => by simp [fixedTableOK] at h
  | _ :: _, [], h => by simp [fixedTableOK] at h
  | a :: as, r :: rs, h => by
    rw [fixedTableOK, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨hl, hrow, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := fixedTable_entry pc as rs hrest
    refine ⟨by simp [ih1], fun k hk => ?_⟩
    cases k with
    | zero =>
      refine ⟨Nat.eq_of_beq_eq_true hl, fun j hj h7 => ?_⟩
      have h1 := rowOK_entry _ 4 a r pc 0 hrow j hj (by rwa [Nat.zero_add])
      rw [Nat.zero_add] at h1
      exact h1
    | succ k => exact ih2 k (by simpa using hk)

theorem digitsOK_entry (row : ℕ) : ∀ (qs es : List ℕ), digitsOK row qs es = true →
    qs.length = es.length ∧ ∀ k, k < qs.length → digit row (qs.getD k 0) = es.getD k 0
  | [], [], _ => ⟨rfl, fun k hk => by simp at hk⟩
  | [], _ :: _, h => by simp [digitsOK] at h
  | _ :: _, [], h => by simp [digitsOK] at h
  | q :: qs, e :: es, h => by
    rw [digitsOK, Bool.and_eq_true] at h
    obtain ⟨ih1, ih2⟩ := digitsOK_entry row qs es h.2
    refine ⟨by simp [ih1], fun k hk => ?_⟩
    cases k with
    | zero => exact Nat.eq_of_beq_eq_true h.1
    | succ k => exact ih2 k (by simpa using hk)

theorem upperOK_entry (T : List ℕ) : ∀ (ps : List ℕ) (rs : List (List ℕ)) (i0 : ℕ),
    upperOK T ps rs i0 = true → ps.length = rs.length ∧ ∀ a b, a ≤ b → b < ps.length →
      digit (T.getD (ps.getD a 0) 0) (ps.getD b 0) = (rs.getD a []).getD (i0 + b) 0
  | [], [], _, _ => ⟨rfl, fun a b _ hb => by simp at hb⟩
  | [], _ :: _, _, h => by simp [upperOK] at h
  | _ :: _, [], _, h => by simp [upperOK] at h
  | p :: ps, r :: rs, i0, h => by
    rw [upperOK, Bool.and_eq_true] at h
    obtain ⟨hd1, hd2⟩ := digitsOK_entry _ _ _ h.1
    obtain ⟨ih1, ih2⟩ := upperOK_entry T ps rs (Nat.succ i0) h.2
    refine ⟨by simp [ih1], fun a b hab hb => ?_⟩
    cases a with
    | zero =>
      have h1 := hd2 b hb
      rw [getD_drop'] at h1
      exact h1
    | succ a =>
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have h1 := ih2 a b' (by omega) (by simpa using hb)
      have e : i0 + (b' + 1) = Nat.succ i0 + b' := by omega
      rw [e]
      exact h1

theorem crossOK_entry (A ps : List ℕ) : ∀ (is : List ℕ) (rs : List (List ℕ)),
    crossOK A ps is rs = true → is.length = rs.length ∧ ∀ i, i < is.length → ∀ t, t < ps.length →
      digit (A.getD (is.getD i 0) 0) (ps.getD t 0) = (rs.getD i []).getD t 0
  | [], [], _ => ⟨rfl, fun i hi => by simp at hi⟩
  | [], _ :: _, h => by simp [crossOK] at h
  | _ :: _, [], h => by simp [crossOK] at h
  | i0 :: is, r :: rs, h => by
    rw [crossOK, Bool.and_eq_true] at h
    obtain ⟨-, hd2⟩ := digitsOK_entry _ _ _ h.1
    obtain ⟨ih1, ih2⟩ := crossOK_entry A ps is rs h.2
    refine ⟨by simp [ih1], fun i hi t ht => ?_⟩
    cases i with
    | zero => exact hd2 t ht
    | succ i => exact ih2 i (by simpa using hi) t ht

/-! ### Soundness -/

/-- The two lists of 17 positions differ by a reordering. -/
theorem exists_reorder (s s' : List ℕ) (hs : solOK s = true) (hlen : s'.length = 17)
    (hsub : ∀ j ∈ s, j ∈ s') : ∃ ρ : Fin 17 ≃ Fin 17, (∀ t : Fin 17, s'.getD t 0 = s.getD (ρ t) 0) ∧
      ∀ t t' : Fin 17, s'.getD t 0 = s'.getD t' 0 → t = t' := by
  rw [solOK, Bool.and_eq_true] at hs
  have hl : s.length = 17 := Nat.eq_of_beq_eq_true hs.1
  have hnd : s.Nodup := (incL_pairwise s hs.2).imp fun h => ne_of_lt h
  have hget : ∀ i : Fin 17, s.getD i 0 = s[(i : ℕ)]'(by rw [hl]; exact i.2) := fun i =>
    List.getD_eq_getElem s 0 (by rw [hl]; exact i.2)
  have hget' : ∀ i : Fin 17, s'.getD i 0 = s'[(i : ℕ)]'(by rw [hlen]; exact i.2) := fun i =>
    List.getD_eq_getElem s' 0 (by rw [hlen]; exact i.2)
  have hsinj : ∀ i j : Fin 17, s.getD i 0 = s.getD j 0 → i = j := by
    intro i j h1
    rw [hget i, hget j] at h1
    exact Fin.ext ((hnd.getElem_inj_iff).mp h1)
  have hex : ∀ j : Fin 17, ∃ i : Fin 17, s'.getD i 0 = s.getD j 0 := by
    intro j
    obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.mp
      (hsub (s.getD j 0) (by rw [hget j]; exact List.getElem_mem _))
    exact ⟨⟨i, by rw [← hlen]; exact hi⟩, by rw [hget' ⟨i, _⟩]; exact hij⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    exact hsinj i j (by rw [← hf i, ← hf j, hij])
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hρ : ∀ t : Fin 17, s'.getD t 0 = s.getD (e.symm t) 0 := by
    intro t
    have h2 := hf (e.symm t)
    have h3 : f (e.symm t) = t := e.apply_symm_apply t
    rw [h3] at h2
    exact h2
  refine ⟨e.symm, hρ, fun t t' h => ?_⟩
  rw [hρ t, hρ t'] at h
  exact e.symm.injective (hsinj _ _ h)

/-- The vectors of the listed solution `s` of the piece `pc` have, in a suitable order, the inner
products of an orbit matrix of the list `om`. -/
def HasClass (pc : List (ℕ × List ℤ)) (as : List (List ℤ)) (om : List (List (List ℕ)))
    (s : List ℕ) : Prop :=
  ∃ (c : ℕ) (ρ : Fin 17 ≃ Fin 17) (π : Equiv.Perm (Fin 3)), c < om.length ∧
    (∀ t t' : Fin 17, t ≤ t' →
      e8e8Form (vec16 (fn16 (pc.getD (s.getD (ρ t) 0) (0, [])).2))
          (vec16 (fn16 (pc.getD (s.getD (ρ t') 0) (0, [])).2)) =
        (if t = t' then 40 else 25) -
          5 * ((((om.getD c []).getD (3 + t) []).getD (3 + t') 0 : ℕ) : ℚ)) ∧
    ∀ (i : Fin 3) (t : Fin 17),
      e8e8Form (vec16 (fn16 (as.getD (π i) [])))
          (vec16 (fn16 (pc.getD (s.getD (ρ t) 0) (0, [])).2)) =
        5 - ((((om.getD c []).getD i []).getD (3 + t) 0 : ℕ) : ℚ)

/-- **The inner products of a listed solution are those of its orbit matrix.** -/
theorem class_sound (pc : List (ℕ × List ℤ)) (as : List (List ℤ)) (has : as.length = 3)
    (T A : List ℕ) (htab : gramTableOK pc pc T 0 = true) (hfix : fixedTableOK pc as A = true)
    (om : List (List (List ℕ))) (hom : ∀ Q ∈ om, ∀ r ∈ Q, ∀ e ∈ r, e < 7)
    (s : List ℕ) (hs : solOK s = true) (d : ℕ × List ℕ × List ℕ)
    (hok : classOK T A om s d = true) : HasClass pc as om s := by
  obtain ⟨c, s', p⟩ := d
  simp only [classOK, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hlen, hsub, hbd, hp, hU, hC⟩ := hok
  have hlen' : s'.length = 17 := Nat.eq_of_beq_eq_true hlen
  obtain ⟨ρ, hρ, hinj⟩ := exists_reorder s s' hs hlen' fun j hj =>
    List.contains_iff_mem.mp (hsub j hj)
  obtain ⟨π, hπ⟩ := perm_of_list p (List.contains_iff_mem.mp hp)
  have hp3 : p.length = 3 := by
    have := List.contains_iff_mem.mp hp
    revert this
    simp only [perms3, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
  obtain ⟨hTl, hT⟩ := gramTable_entry pc pc T 0 htab
  obtain ⟨hAl, hA⟩ := fixedTable_entry pc as A hfix
  obtain ⟨hUl, hUe⟩ := upperOK_entry T s' _ 0 hU
  obtain ⟨hCl, hCe⟩ := crossOK_entry A s' p _ hC
  set Q := om.getD c [] with hQ
  -- the entries of the orbit matrix are small
  have hsmall : ∀ i j, (Q.getD i []).getD j 0 < 7 := by
    intro i j
    by_cases hc : c < om.length
    · have hQm : Q ∈ om := by
        rw [hQ, List.getD_eq_getElem _ _ hc]
        exact List.getElem_mem _
      by_cases hi : i < Q.length
      · have hr : Q.getD i [] ∈ Q := by
          rw [List.getD_eq_getElem _ _ hi]
          exact List.getElem_mem _
        by_cases hj : j < (Q.getD i []).length
        · exact hom Q hQm _ hr _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
        · rw [List.getD_eq_default _ _ (by omega)]
          norm_num
      · rw [List.getD_eq_default Q _ (by omega)]
        simp
    · rw [hQ, List.getD_eq_default om _ (by omega)]
      simp
  -- the positions
  have hpos : ∀ t : Fin 17, s'.getD t 0 < pc.length := by
    intro t
    have hmem : s'.getD t 0 ∈ s' := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen']; exact t.2)]
      exact List.getElem_mem _
    have := hbd _ hmem
    rw [hTl]
    simpa [Nat.blt] using this
  have hdrop : (Q.drop 3).length = 17 := by
    rw [← hlen', hUl, List.length_map]
  have htake : (Q.take 3).length = 3 := by
    have h := hCl
    rw [List.length_map, hp3] at h
    exact h.symm
  have hc : c < om.length := by
    by_contra hge
    have h0 : Q = [] := by rw [hQ, List.getD_eq_default om _ (by omega)]
    rw [h0] at hdrop
    simp at hdrop
  refine ⟨c, ρ, π, hc, fun t t' htt => ?_, fun i t => ?_⟩
  · have h1 := hUe t t' htt (by rw [hlen']; exact t'.2)
    rw [Nat.zero_add, getD_map_lt _ _ t (by rw [hdrop]; exact t.2) [] [], getD_drop', getD_drop'] at h1
    obtain ⟨h16, hent⟩ := hT _ (hpos t)
    obtain ⟨h16', -⟩ := hT _ (hpos t')
    have h2 := hent _ (hpos t') (by rw [h1]; exact (hsmall _ _).ne)
    rw [h1, Nat.zero_add] at h2
    rw [← hρ t, ← hρ t', e8e8Form_fn16 _ _ h16 h16', h2]
    by_cases h : t = t'
    · subst h
      simp only [ite_true]
      push_cast
      ring
    · have hne : s'.getD t 0 ≠ s'.getD t' 0 := fun h' => h (hinj t t' h')
      simp only [hne, h, ite_false]
      push_cast
      ring
  · have h1 := hCe i (by rw [hp3]; exact i.2) t (by rw [hlen']; exact t.2)
    rw [getD_map_lt _ _ i (by rw [htake]; exact i.2) [] [], getD_drop', getD_take' _ _ _ i.2,
      ← hπ i] at h1
    obtain ⟨h16, hent⟩ := hA (π i) (by rw [has]; exact (π i).2)
    obtain ⟨h16', -⟩ := hT _ (hpos t)
    have h2 := hent _ (hpos t) (by rw [h1]; exact (hsmall _ _).ne)
    rw [h1] at h2
    rw [← hρ t, e8e8Form_fn16 _ _ h16 h16', h2]
    push_cast
    ring

/-- **All listed solutions of a piece have orbit matrices of the list**, from the kernel checks:
the piece as a literal list, its two tables, and the data of the solutions. -/
theorem class_of_piece (pc pcL : List (ℕ × List ℤ)) (hpc : (pc == pcL) = true)
    (as : List (List ℤ)) (has : as.length = 3) (T A : List ℕ)
    (htab : gramTableOK pcL pcL T 0 = true) (hfix : fixedTableOK pcL as A = true)
    (om : List (List (List ℕ))) (hom : ∀ Q ∈ om, ∀ r ∈ Q, ∀ e ∈ r, e < 7)
    (sols : List (List ℕ)) (hsols : sols.all solOK = true) (cls : List (ℕ × List ℕ × List ℕ))
    (hcls : zipAllOK (classOK T A om) sols cls = true) : ∀ s ∈ sols, HasClass pc as om s := by
  intro s hs
  obtain rfl : pc = pcL := eq_of_beq hpc
  obtain ⟨d, hd⟩ := zipAllOK_mem _ _ _ hcls s hs
  exact class_sound pc as has T A htab hfix om hom s (List.all_eq_true.mp hsols s hs) d hd

/-- The same with the solutions checked in bins (`exists_of_bins`). -/
theorem class_of_piece' (pc pcL : List (ℕ × List ℤ)) (hpc : (pc == pcL) = true)
    (as : List (List ℤ)) (has : as.length = 3) (T A : List ℕ)
    (htab : gramTableOK pcL pcL T 0 = true) (hfix : fixedTableOK pcL as A = true)
    (om : List (List (List ℕ))) (hom : ∀ Q ∈ om, ∀ r ∈ Q, ∀ e ∈ r, e < 7)
    (sols : List (List ℕ)) (hsols : sols.all solOK = true)
    (hcls : ∀ s ∈ sols, ∃ d, classOK T A om s d = true) : ∀ s ∈ sols, HasClass pc as om s := by
  intro s hs
  obtain rfl : pc = pcL := eq_of_beq hpc
  obtain ⟨d, hd⟩ := hcls s hs
  exact class_sound pc as has T A htab hfix om hom s (List.all_eq_true.mp hsols s hs) d hd

end SRG88O5O11.Census
