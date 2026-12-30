import SRG88K.MovesK
import SRG88O5O11.CensusTriples2
import SRG88O5O11.CensusTied

/-!
# Explicit symmetries on lists: soundness

* `Sym.comp`, `Sym.one`, `negFirstT`: composition, identity, and `−1` on the first factor for
  `second = true`.
* `exists_reflSym`: a root of one factor that is orthogonal to the standard roots (`rootOK16`)
  gives a symmetry that acts on lattice vectors given by lists as `SRG88K.reflL`.
* `exists_sym_moves`: a list of moves gives a symmetry that acts as `SRG88K.applyMoves`.
* `tiedL_spec`: the test of a tied pair.
* `rep_of_leaf`: a configuration whose fixed-vertex vectors form the triple `t`, with a table
  entry that passes `leafOK`, is equivalent to one whose fixed-vertex vectors form the
  representative (after reordering); a triple with a tied pair does not occur.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-! ### Symmetries -/

/-- The composition of two symmetries. -/
def Sym.comp {second : Bool} (T₁ T₂ : Sym second) : Sym second :=
  Sym.ofAut (LatticeAut.comp T₂.aut T₁.aut) fun b => by
    change (∀ j, e8e8Form (T₂.map (T₁.map b)) (stdRoot second j) = 0) ↔ _
    rw [T₂.orth, T₁.orth]

theorem Sym.comp_apply {second : Bool} (T₁ T₂ : Sym second) (x : E 8 × E 8) :
    (T₁.comp T₂).map x = T₂.map (T₁.map x) := rfl

/-- The identity. -/
def Sym.one (second : Bool) : Sym second := Sym.ofAut LatticeAut.refl fun _ => Iff.rfl

theorem stdRoot_true_castSucc (k : Fin 6) : stdRoot true k.castSucc = (stdE6 k, 0) := by
  rw [stdRoot, Fin.lastCases_castSucc]

theorem stdRoot_true_last : stdRoot true (Fin.last 6) = (0, e 0 + e 1) := by
  rw [stdRoot, Fin.lastCases_last]
  rfl

/-- `−1` on the first factor, for `second = true`. -/
def negFirstT : Sym true :=
  Sym.ofAut (AutProd.ofPair LatticeAut.neg LatticeAut.refl) fun b => by
    have key : ∀ j, e8e8Form ((-b.1, b.2) : E 8 × E 8) (stdRoot true j) = 0 ↔
        e8e8Form b (stdRoot true j) = 0 := by
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [stdRoot_true_last, e8e8Form_apply, e8e8Form_apply]
        simp
      · rw [stdRoot_true_castSucc, e8e8Form_apply, e8e8Form_apply]
        simp
    exact forall_congr' key

theorem negFirstT_apply (x : E 8 × E 8) : negFirstT.map x = (-x.1, x.2) := rfl

/-! ### Reflections on lists -/

theorem vec2_toL_sub_smul (n : ℤ) (F R : Fin 8 → ℤ) :
    vec2 (toL (fun i => F i - n * R i)) = vec2 (toL F) - (n : ℚ) • vec2 (toL R) := by
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, vec2_toL, smul_eq_mul]
  push_cast
  ring

theorem subMulL_append (n : ℤ) (F G R1 R2 : Fin 8 → ℤ) :
    subMulL n (toL F ++ toL G) (toL R1 ++ toL R2) =
      toL (fun i => F i - n * R1 i) ++ toL (fun i => G i - n * R2 i) := rfl

theorem isZeroL_toL {R : Fin 8 → ℤ} (h : isZeroL (toL R) = true) : R = 0 := by
  simp only [isZeroL, toL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

theorem dotI_toL_zero (F : Fin 8 → ℤ) : dotI (toL F) (toL 0) = 0 := by
  rw [dotI_toL]
  simp

/-- A root of the first factor: the symmetry and its action on lists. -/
theorem exists_reflSym_first (R1 : Fin 8 → ℤ) (hroot : isRootL (toL R1) = true)
    (hstd : ∀ s ∈ prL true, dotI (toL R1 ++ toL 0) s = 0) :
    ∃ T : Sym true, ∀ F G : Fin 8 → ℤ, vec16 (F, G) ∈ e8e8 →
      T.map (vec16 (F, G)) = vec16 (fn16 (reflL (toL R1 ++ toL 0) (toL F ++ toL G))) ∧
        (reflL (toL R1 ++ toL 0) (toL F ++ toL G)).length = 16 := by
  obtain ⟨hmem, hnorm⟩ := isRootL_spec hroot
  have hfix : ∀ j, (((reflectAut (vec2 (toL R1)) hmem hnorm).1 (stdRoot true j).1,
      (LatticeAut.refl : Aut8).1 (stdRoot true j).2) : E 8 × E 8) = stdRoot true j := by
    intro j
    obtain ⟨hm, hl, hfn⟩ := prL_spec true j
    obtain ⟨A, B, hAB⟩ := exists16 _ hl
    have hPR : PR true j = (A, B) := by rw [← hfn, hAB, fn16_append]
    have hstdj : stdRoot true j = (vec2 (toL A), vec2 (toL B)) := by
      rw [stdRoot_eq, hPR, vec16_apply]
    have h0 := hstd _ hm
    rw [hAB, dotI_append, dotZ_comm, ← dotI_append, dotI_append, dotZ_apply] at h0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    rw [hstdj]
    refine Prod.ext ?_ rfl
    change reflect (vec2 (toL R1)) (vec2 (toL A)) = vec2 (toL A)
    apply reflect_of_orthogonal
    rw [dotForm_vec2, dotI_toL]
    have h1 : ∑ i, A i * R1 i = 0 := by
      rw [← h0]
    rw [h1]
    norm_num
  refine ⟨Sym.ofPair true _ _ hfix, fun F G hFG => ?_⟩
  have hFm : vec2 (toL F) ∈ e8Lattice := ((mem_e8e8 _).mp hFG).1
  obtain ⟨n, hn⟩ := dotForm_int hFm hmem
  have hd : dotI (toL F) (toL R1) = 4 * n := by
    rw [dotForm_vec2] at hn
    have h1 : (dotI (toL F) (toL R1) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h1
  have hdot : dotI (toL F ++ toL G) (toL R1 ++ toL 0) = 4 * n := by
    rw [dotI_append, dotZ_eq, hd, dotI_toL_zero, add_zero]
  have hzero : (fun i => G i - n * (0 : Fin 8 → ℤ) i) = G := by
    funext i
    simp
  have hrefl : reflL (toL R1 ++ toL 0) (toL F ++ toL G) =
      toL (fun i => F i - n * R1 i) ++ toL G := by
    rw [reflL, hdot]
    have hdiv : Int.ediv (4 * n) 4 = n := Int.mul_ediv_cancel_left n (by norm_num)
    rw [hdiv, subMulL_append, hzero]
  rw [hrefl, fn16_append, Sym.ofPair_apply, vec16_apply, vec16_apply]
  refine ⟨Prod.ext ?_ rfl, rfl⟩
  change reflect (vec2 (toL R1)) (vec2 (toL F)) = vec2 (toL fun i => F i - n * R1 i)
  rw [reflect, hn, vec2_toL_sub_smul]

/-- A root of the second factor: the symmetry and its action on lists. -/
theorem exists_reflSym_second (R2 : Fin 8 → ℤ) (hroot : isRootL (toL R2) = true)
    (hstd : ∀ s ∈ prL true, dotI (toL 0 ++ toL R2) s = 0) :
    ∃ T : Sym true, ∀ F G : Fin 8 → ℤ, vec16 (F, G) ∈ e8e8 →
      T.map (vec16 (F, G)) = vec16 (fn16 (reflL (toL 0 ++ toL R2) (toL F ++ toL G))) ∧
        (reflL (toL 0 ++ toL R2) (toL F ++ toL G)).length = 16 := by
  obtain ⟨hmem, hnorm⟩ := isRootL_spec hroot
  have hfix : ∀ j, (((LatticeAut.refl : Aut8).1 (stdRoot true j).1,
      (reflectAut (vec2 (toL R2)) hmem hnorm).1 (stdRoot true j).2) : E 8 × E 8) =
        stdRoot true j := by
    intro j
    obtain ⟨hm, hl, hfn⟩ := prL_spec true j
    obtain ⟨A, B, hAB⟩ := exists16 _ hl
    have hPR : PR true j = (A, B) := by rw [← hfn, hAB, fn16_append]
    have hstdj : stdRoot true j = (vec2 (toL A), vec2 (toL B)) := by
      rw [stdRoot_eq, hPR, vec16_apply]
    have h0 := hstd _ hm
    rw [hAB, dotI_append, dotZ_comm, dotZ_apply] at h0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h0
    rw [hstdj]
    refine Prod.ext rfl ?_
    change reflect (vec2 (toL R2)) (vec2 (toL B)) = vec2 (toL B)
    apply reflect_of_orthogonal
    rw [dotForm_vec2, dotI_toL, h0]
    norm_num
  refine ⟨Sym.ofPair true _ _ hfix, fun F G hFG => ?_⟩
  have hGm : vec2 (toL G) ∈ e8Lattice := ((mem_e8e8 _).mp hFG).2
  obtain ⟨n, hn⟩ := dotForm_int hGm hmem
  have hd : dotI (toL G) (toL R2) = 4 * n := by
    rw [dotForm_vec2] at hn
    have h1 : (dotI (toL G) (toL R2) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h1
  have hdot : dotI (toL F ++ toL G) (toL 0 ++ toL R2) = 4 * n := by
    rw [dotI_append, dotZ_eq, hd, dotI_toL_zero, zero_add]
  have hzero : (fun i => F i - n * (0 : Fin 8 → ℤ) i) = F := by
    funext i
    simp
  have hrefl : reflL (toL 0 ++ toL R2) (toL F ++ toL G) =
      toL F ++ toL (fun i => G i - n * R2 i) := by
    rw [reflL, hdot]
    have hdiv : Int.ediv (4 * n) 4 = n := Int.mul_ediv_cancel_left n (by norm_num)
    rw [hdiv, subMulL_append, hzero]
  rw [hrefl, fn16_append, Sym.ofPair_apply, vec16_apply, vec16_apply]
  refine ⟨Prod.ext rfl ?_, rfl⟩
  change reflect (vec2 (toL R2)) (vec2 (toL G)) = vec2 (toL fun i => G i - n * R2 i)
  rw [reflect, hn, vec2_toL_sub_smul]

/-! ### Moves -/

/-- One move as a symmetry. -/
theorem exists_sym_move (mv : List ℤ) (h : moveOK true mv = true) :
    ∃ T : Sym true, ∀ L : List ℤ, L.length = 16 → vec16 (fn16 L) ∈ e8e8 →
      T.map (vec16 (fn16 L)) = vec16 (fn16 (applyMove mv L)) ∧ (applyMove mv L).length = 16 := by
  cases mv with
  | nil =>
    refine ⟨negFirstT, fun L hL _ => ?_⟩
    obtain ⟨F, G, rfl⟩ := exists16 L hL
    have h1 : applyMove [] (toL F ++ toL G) = toL (fun i => -F i) ++ toL G := rfl
    rw [h1, fn16_append, fn16_append, negFirstT_apply, vec16_apply, vec16_apply]
    refine ⟨Prod.ext ?_ rfl, rfl⟩
    funext i
    change -(vec2 (toL F) i) = vec2 (toL fun i => -F i) i
    rw [vec2_toL, vec2_toL]
    push_cast
    ring
  | cons x xs =>
    have hr : rootOK16 true (x :: xs) = true := h
    simp only [rootOK16, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hr
    obtain ⟨hcase, hstd⟩ := hr
    have hlen : (x :: xs).length = 16 := by
      rcases hcase with ⟨hroot, -, hzl⟩ | ⟨-, hzl, hroot⟩
      · have h1 := isRootL_length hroot
        have h2 := Nat.eq_of_beq_eq_true hzl
        rw [List.length_take] at h1
        rw [List.length_drop] at h2
        omega
      · have h1 := isRootL_length hroot
        have h2 := Nat.eq_of_beq_eq_true hzl
        rw [List.length_take] at h2
        rw [List.length_drop] at h1
        omega
    obtain ⟨R1, R2, hR⟩ := exists16 _ hlen
    rw [hR] at hcase hstd
    rw [toL_append_take, toL_append_drop] at hcase
    rcases hcase with ⟨hroot, hz, -⟩ | ⟨hz, -, hroot⟩
    · have hR2 := isZeroL_toL hz
      subst hR2
      obtain ⟨T, hT⟩ := exists_reflSym_first R1 hroot hstd
      refine ⟨T, fun L hL hmem => ?_⟩
      obtain ⟨F, G, rfl⟩ := exists16 L hL
      rw [fn16_append] at hmem ⊢
      have happ : applyMove (x :: xs) (toL F ++ toL G) =
          reflL (toL R1 ++ toL 0) (toL F ++ toL G) := by rw [hR]; rfl
      rw [happ]
      exact hT F G hmem
    · have hR1 := isZeroL_toL hz
      subst hR1
      obtain ⟨T, hT⟩ := exists_reflSym_second R2 hroot hstd
      refine ⟨T, fun L hL hmem => ?_⟩
      obtain ⟨F, G, rfl⟩ := exists16 L hL
      rw [fn16_append] at hmem ⊢
      have happ : applyMove (x :: xs) (toL F ++ toL G) =
          reflL (toL 0 ++ toL R2) (toL F ++ toL G) := by rw [hR]; rfl
      rw [happ]
      exact hT F G hmem

/-- **A list of moves as a symmetry.** -/
theorem exists_sym_moves : ∀ (mvs : List (List ℤ)), mvs.all (moveOK true) = true →
    ∃ T : Sym true, ∀ L : List ℤ, L.length = 16 → vec16 (fn16 L) ∈ e8e8 →
      T.map (vec16 (fn16 L)) = vec16 (fn16 (applyMoves mvs L)) ∧ (applyMoves mvs L).length = 16
  | [], _ => ⟨Sym.one true, fun _ hL _ => ⟨rfl, hL⟩⟩
  | mv :: rest, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨T1, hT1⟩ := exists_sym_move mv h.1
    obtain ⟨T2, hT2⟩ := exists_sym_moves rest h.2
    refine ⟨T1.comp T2, fun L hL hmem => ?_⟩
    obtain ⟨h1, hl1⟩ := hT1 L hL hmem
    have hmem1 : vec16 (fn16 (applyMove mv L)) ∈ e8e8 := by
      rw [← h1]
      exact (T1.mem _).mpr hmem
    obtain ⟨h2, hl2⟩ := hT2 _ hl1 hmem1
    exact ⟨by rw [Sym.comp_apply, h1, h2]; rfl, hl2⟩

/-! ### Tied pairs -/

theorem toL_mem (F : Fin 8 → ℤ) (i : Fin 8) : F i ∈ toL F := by
  fin_cases i <;> simp [toL]

theorem tiedL_spec (a b : List ℤ) (ha : a.length = 16) (hb : b.length = 16)
    (h : tiedL a b = true) : (1 / 2 : ℚ) • (vec16 (fn16 a) - vec16 (fn16 b)) ∈ e8e8 := by
  obtain ⟨A1, A2, rfl⟩ := exists16 a ha
  obtain ⟨B1, B2, rfl⟩ := exists16 b hb
  simp only [tiedL, subL_append, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hev, hl1, hl2⟩ := h
  rw [toL_append_take] at hl1
  rw [toL_append_drop] at hl2
  have hmap : ∀ D : Fin 8 → ℤ, (toL D).map (fun x => Int.ediv x 2) = toL fun i => D i / 2 :=
    fun _ => rfl
  rw [hmap] at hl1 hl2
  have hhalf : ∀ (X Y : Fin 8 → ℤ), (∀ i, (X i - Y i) % 2 = 0) →
      (1 / 2 : ℚ) • (vec2 (toL X) - vec2 (toL Y)) = vec2 (toL fun i => (X - Y) i / 2) := by
    intro X Y hXY
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, vec2_toL, smul_eq_mul]
    have h2 : X i - Y i = 2 * ((X i - Y i) / 2) := by
      have := hXY i
      omega
    have h3 : (X i : ℚ) - Y i = 2 * (((X i - Y i) / 2 : ℤ) : ℚ) := by exact_mod_cast h2
    linear_combination (1 / 4 : ℚ) * h3
  have he1 : ∀ i, (A1 i - B1 i) % 2 = 0 := fun i =>
    hev _ (List.mem_append_left _ (toL_mem (A1 - B1) i))
  have he2 : ∀ i, (A2 i - B2 i) % 2 = 0 := fun i =>
    hev _ (List.mem_append_right _ (toL_mem (A2 - B2) i))
  rw [fn16_append, fn16_append, mem_e8e8]
  constructor
  · change (1 / 2 : ℚ) • (vec2 (toL A1) - vec2 (toL B1)) ∈ e8Lattice
    rw [hhalf A1 B1 he1]
    exact vec2_mem hl1
  · change (1 / 2 : ℚ) • (vec2 (toL A2) - vec2 (toL B2)) ∈ e8Lattice
    rw [hhalf A2 B2 he2]
    exact vec2_mem hl2

/-! ### From a triple to its representative -/

theorem perm_of_list : ∀ p ∈ perms3, ∃ π : Equiv.Perm (Fin 3), ∀ i : Fin 3, (π i : ℕ) = p.getD i 0 := by
  decide

/-- **A triple with a table entry is equivalent to its representative; a triple with a tied pair
does not occur.** -/
theorem rep_of_leaf (mL : List ℤ) (hmL : mL.length = 16) (reps : List (List (List ℤ)))
    (L : Fin 3 → List ℤ) (hl : ∀ i, (L i).length = 16) (e : List (List ℤ) × List ℕ × ℕ)
    (hok : (tiedTriple [L 0, L 1, L 2] || leafOK true mL reps [L 0, L 1, L 2] e) = true)
    {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig true (vec16 (fn16 mL)) a u) (ha : ∀ i, a i = vec16 (fn16 (L i))) :
    ∃ (π : Equiv.Perm (Fin 3)) (a' : Fin 3 → E 8 × E 8) (u' : Fin 17 → E 8 × E 8)
      (r : Fin 3 → List ℤ), [r 0, r 1, r 2] ∈ reps ∧ (∀ i, (r i).length = 16) ∧
      IsConfig true (vec16 (fn16 mL)) a' u' ∧
      (∀ i j, e8e8Form (a' i) (a' j) = e8e8Form (a (π i)) (a (π j))) ∧
      (∀ i t, e8e8Form (a' i) (u' t) = e8e8Form (a (π i)) (u t)) ∧
      (∀ s t, e8e8Form (u' s) (u' t) = e8e8Form (u s) (u t)) ∧
      ∀ i, a' i = vec16 (fn16 (r i)) := by
  rw [Bool.or_eq_true] at hok
  rcases hok with htied | hleaf
  · exfalso
    have hpair : ∀ i j : Fin 3, i ≠ j → tiedL (L i) (L j) = true → False := by
      intro i j hij ht
      apply h.not_tied i j hij
      rw [ha i, ha j]
      exact tiedL_spec _ _ (hl i) (hl j) ht
    simp only [tiedTriple, Bool.or_eq_true] at htied
    rcases htied with ht | ht | ht
    · exact hpair 0 1 (by decide) ht
    · exact hpair 0 2 (by decide) ht
    · exact hpair 1 2 (by decide) ht
  · simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at hleaf
    obtain ⟨hmoves, hm, hperm, htriple⟩ := hleaf
    obtain ⟨T, hT⟩ := exists_sym_moves e.1 hmoves
    obtain ⟨π, hπ⟩ := perm_of_list e.2.1 (List.contains_iff_mem.mp hperm)
    have hTm : T.map (vec16 (fn16 mL)) = vec16 (fn16 mL) := by
      rw [(hT mL hmL h.m_mem).1, hm]
    have hget : ∀ j : Fin 3, [L 0, L 1, L 2].getD (j : ℕ) [] = L j := by
      intro j
      fin_cases j <;> rfl
    have h' := (h.map T).perm π
    rw [hTm] at h'
    have hamem : ∀ j, vec16 (fn16 (L j)) ∈ e8e8 := fun j => by
      rw [← ha j]
      exact h.a_mem j
    have hTa : ∀ i, T.map (a (π i)) = vec16 (fn16 (applyMoves e.1 (L (π i)))) := fun i => by
      rw [ha (π i)]
      exact (hT _ (hl _) (hamem _)).1
    have hlen : ∀ i, (applyMoves e.1 (L (π i))).length = 16 := fun i =>
      (hT _ (hl _) (hamem _)).2
    have hp0 : e.2.1.getD 0 0 = (π 0 : ℕ) := (hπ 0).symm
    have hp1 : e.2.1.getD 1 0 = (π 1 : ℕ) := (hπ 1).symm
    have hp2 : e.2.1.getD 2 0 = (π 2 : ℕ) := (hπ 2).symm
    rw [hp0, hp1, hp2, hget, hget, hget] at htriple
    refine ⟨π, _, _, fun i => applyMoves e.1 (L (π i)), ?_, hlen, h', fun i j => T.iso _ _,
      fun i t => T.iso _ _, fun s t => T.iso _ _, hTa⟩
    rw [htriple]
    by_cases hk : e.2.2 < reps.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    · exfalso
      rw [List.getD_eq_default _ _ (by omega)] at htriple
      have h0 := hlen 0
      have h1 : applyMoves e.1 (L (π 0)) = [] := by
        have := congrArg (fun l => l.getD 0 []) htriple
        simpa using this
      rw [h1] at h0
      simp at h0

end SRG88O5O11.Census
