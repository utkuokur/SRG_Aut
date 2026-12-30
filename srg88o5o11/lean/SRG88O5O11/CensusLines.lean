import SRG88K.PieceK
import SRG88O5O11.CensusRuling

/-!
# The twelve pieces of the census, for lists

The bridge between the lists of the kernel (`SRG88K.hypOK`, `ptL`, `onLine`) and the theorem
`Census.ruling`.

`lines_cover`: let `m`, `a i`, `u t` be a configuration given by lists of 16 doubled coordinates
(`mL`, `aL i`, `uL t`), and `e1, e2, f1, f2` hyperbolic pairs that pass `hypOK`.  Then one of the
12 lines of `SRG88K.lines` contains the points `ptL e1 e2 f1 f2 (uL t)` of all 17 orbit vectors.
-/

namespace SRG88O5O11.Census

open Module
open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD SRG88K Ruling

/-! ### Lists of 16 integers -/

/-- The two halves of a list of 16 integers as functions. -/
def fn16 (l : List ℤ) : Z16 := (fun i => l.getD i 0, fun i => l.getD (i + 8) 0)

/-- The reduction modulo 5 of a list. -/
def rv (l : List ℤ) : V5 := red (fn16 l)

theorem fn16_append (F G : Fin 8 → ℤ) : fn16 (toL F ++ toL G) = (F, G) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl

theorem exists16 (l : List ℤ) (h : l.length = 16) : ∃ F G : Fin 8 → ℤ, l = toL F ++ toL G := by
  obtain ⟨F, hF⟩ := exists_toL (l.take 8) (by rw [List.length_take, h]; rfl)
  obtain ⟨G, hG⟩ := exists_toL (l.drop 8) (by rw [List.length_drop, h])
  exact ⟨F, G, by rw [← hF, ← hG, List.take_append_drop]⟩

theorem dotI_append (F G F' G' : Fin 8 → ℤ) :
    dotI (toL F ++ toL G) (toL F' ++ toL G') = dotZ (F, G) (F', G') := by
  rw [dotZ_eq]
  simp only [toL, List.cons_append, List.nil_append, dotI, Int.add_def, Int.mul_def]
  ring

theorem cast_emod (n : ℤ) : ((n % 5 : ℤ) : ZMod 5) = (n : ZMod 5) := by
  rw [ZMod.intCast_eq_intCast_iff']
  exact Int.emod_emod_of_dvd n (dvd_refl 5)

/-- The dot product of the kernel is the dot product modulo 5. -/
theorem dot5_rv (a b : List ℤ) (ha : a.length = 16) (hb : b.length = 16) :
    dot5 (rv a) (rv b) = ((dot5L a b : ℤ) : ZMod 5) := by
  obtain ⟨F, G, rfl⟩ := exists16 a ha
  obtain ⟨F', G', rfl⟩ := exists16 b hb
  rw [rv, rv, fn16_append, fn16_append, dot5_red, dot5L, dotI_append]
  exact (cast_emod _).symm

theorem dot5_of (a b : List ℤ) (ha : a.length = 16) (hb : b.length = 16) (c : ℤ)
    (h : dot5L a b = c) : dot5 (rv a) (rv b) = (c : ZMod 5) := by
  rw [dot5_rv a b ha hb, h]

theorem subL_append (F G F' G' : Fin 8 → ℤ) :
    subL (toL F ++ toL G) (toL F' ++ toL G') = toL (F - F') ++ toL (G - G') := rfl

theorem fn16_subL (a b : List ℤ) (ha : a.length = 16) (hb : b.length = 16) :
    fn16 (subL a b) = fn16 a - fn16 b ∧ (subL a b).length = 16 := by
  obtain ⟨F, G, rfl⟩ := exists16 a ha
  obtain ⟨F', G', rfl⟩ := exists16 b hb
  rw [subL_append, fn16_append, fn16_append, fn16_append]
  exact ⟨rfl, rfl⟩

theorem fn16_pL (m : List ℤ) (aL : Fin 3 → List ℤ) (hm : m.length = 16)
    (ha : ∀ i, (aL i).length = 16) :
    fn16 (pL m (aL 0) (aL 1) (aL 2)) = fn16 m - ∑ i, fn16 (aL i) ∧
      (pL m (aL 0) (aL 1) (aL 2)).length = 16 := by
  obtain ⟨h1, l1⟩ := fn16_subL m (aL 0) hm (ha 0)
  obtain ⟨h2, l2⟩ := fn16_subL _ (aL 1) l1 (ha 1)
  obtain ⟨h3, l3⟩ := fn16_subL _ (aL 2) l2 (ha 2)
  refine ⟨?_, l3⟩
  rw [pL, h3, h2, h1, Fin.sum_univ_three]
  abel

/-- The standard roots as lists. -/
theorem prL_spec (second : Bool) (j : Fin 7) :
    (prL second).getD j [] ∈ prL second ∧ ((prL second).getD j []).length = 16 ∧
      fn16 ((prL second).getD j []) = PR second j := by
  cases second <;> fin_cases j <;>
    refine ⟨by decide, rfl, Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩ <;>
      fin_cases i <;> rfl

/-! ### The hyperbolic pairs -/

theorem orthOK_spec {p : List ℤ} {gs : List (List ℤ)} {v : List ℤ} (h : orthOK p gs v = true) :
    v.length = 16 ∧ dot5L p v = 0 ∧ ∀ g ∈ gs, dot5L g v = 0 := by
  simp only [orthOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, h.2.1, h.2.2⟩

/-- **The check `hypOK` gives hyperbolic pairs** in the sense of `Hyp`. -/
theorem hyp_of_ok (second : Bool) (mL : List ℤ) (aL : Fin 3 → List ℤ) (hmL : mL.length = 16)
    (haL : ∀ i, (aL i).length = 16) (e1 e2 f1 f2 : List ℤ)
    (hok : hypOK second mL (aL 0) (aL 1) (aL 2) e1 e2 f1 f2 = true) :
    Hyp second (fn16 mL) (fun i => fn16 (aL i)) ![rv e1, rv e2] ![rv f1, rv f2] ∧
      e1.length = 16 ∧ e2.length = 16 ∧ f1.length = 16 ∧ f2.length = 16 := by
  simp only [hypOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨he1, he2, hf1, hf2, h11, h12, h22, g11, g12, g22, ef11, ef12, ef21, ef22⟩ := hok
  obtain ⟨le1, pe1, ge1⟩ := orthOK_spec he1
  obtain ⟨le2, pe2, ge2⟩ := orthOK_spec he2
  obtain ⟨lf1, pf1, gf1⟩ := orthOK_spec hf1
  obtain ⟨lf2, pf2, gf2⟩ := orthOK_spec hf2
  obtain ⟨hp, lp⟩ := fn16_pL mL aL hmL haL
  have hpv : red (fn16 mL - ∑ i, fn16 (aL i)) = rv (pL mL (aL 0) (aL 1) (aL 2)) := by
    rw [rv, hp]
  -- the generators as lists
  have hgen : ∀ x : Fin 3 ⊕ Fin 7, ∃ g ∈ [aL 0, aL 1, aL 2] ++ prL second,
      g.length = 16 ∧ gens second (fun i => fn16 (aL i)) x = rv g := by
    intro x
    rcases x with i | j
    · refine ⟨aL i, ?_, haL i, rfl⟩
      fin_cases i <;> simp
    · obtain ⟨hmem, hlen, hfn⟩ := prL_spec second j
      refine ⟨_, List.mem_append_right _ hmem, hlen, ?_⟩
      change red (PR second j) = rv _
      rw [rv, hfn]
  have hg : ∀ (v : List ℤ), v.length = 16 →
      (∀ g ∈ [aL 0, aL 1, aL 2] ++ prL second, dot5L g v = 0) →
      ∀ x, dot5 (gens second (fun i => fn16 (aL i)) x) (rv v) = 0 := by
    intro v lv hv x
    obtain ⟨g, hgm, hgl, hgx⟩ := hgen x
    rw [hgx, dot5_of g v hgl lv 0 (hv g hgm)]
    rfl
  have hpz : ∀ (v : List ℤ), v.length = 16 → dot5L (pL mL (aL 0) (aL 1) (aL 2)) v = 0 →
      dot5 (red (fn16 mL - ∑ i, fn16 (aL i))) (rv v) = 0 := by
    intro v lv hv
    rw [hpv, dot5_of _ v lp lv 0 hv]
    rfl
  have h21 : dot5 (rv e2) (rv e1) = 0 := by
    rw [dot5_comm, dot5_of e1 e2 le1 le2 0 h12]
    rfl
  have g21 : dot5 (rv f2) (rv f1) = 0 := by
    rw [dot5_comm, dot5_of f1 f2 lf1 lf2 0 g12]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, le1, le2, lf1, lf2⟩
  · intro x k
    fin_cases k
    · exact hg e1 le1 ge1 x
    · exact hg e2 le2 ge2 x
  · intro x k
    fin_cases k
    · exact hg f1 lf1 gf1 x
    · exact hg f2 lf2 gf2 x
  · intro k
    fin_cases k
    · exact hpz e1 le1 pe1
    · exact hpz e2 le2 pe2
  · intro k
    fin_cases k
    · exact hpz f1 lf1 pf1
    · exact hpz f2 lf2 pf2
  · intro k l
    fin_cases k <;> fin_cases l
    · change dot5 (rv e1) (rv e1) = 0
      rw [dot5_of e1 e1 le1 le1 0 h11]
      rfl
    · change dot5 (rv e1) (rv e2) = 0
      rw [dot5_of e1 e2 le1 le2 0 h12]
      rfl
    · exact h21
    · change dot5 (rv e2) (rv e2) = 0
      rw [dot5_of e2 e2 le2 le2 0 h22]
      rfl
  · intro k l
    fin_cases k <;> fin_cases l
    · change dot5 (rv f1) (rv f1) = 0
      rw [dot5_of f1 f1 lf1 lf1 0 g11]
      rfl
    · change dot5 (rv f1) (rv f2) = 0
      rw [dot5_of f1 f2 lf1 lf2 0 g12]
      rfl
    · exact g21
    · change dot5 (rv f2) (rv f2) = 0
      rw [dot5_of f2 f2 lf2 lf2 0 g22]
      rfl
  · intro k l
    fin_cases k <;> fin_cases l
    · change dot5 (rv e1) (rv f1) = _
      rw [dot5_of e1 f1 le1 lf1 1 ef11]
      rfl
    · change dot5 (rv e1) (rv f2) = _
      rw [dot5_of e1 f2 le1 lf2 0 ef12]
      rfl
    · change dot5 (rv e2) (rv f1) = _
      rw [dot5_of e2 f1 le2 lf1 0 ef21]
      rfl
    · change dot5 (rv e2) (rv f2) = _
      rw [dot5_of e2 f2 le2 lf2 1 ef22]
      rfl

/-! ### The lines -/

theorem dir_eq (k : Fin 6) :
    dir k = (((dirL.getD k (0, 0)).1 : ZMod 5), ((dirL.getD k (0, 0)).2 : ZMod 5)) := by
  fin_cases k <;> rfl

theorem line_mem (side : Bool) (k : Fin 6) : (side, dirL.getD k (0, 0)) ∈ lines := by
  cases side <;> fin_cases k <;> decide

theorem dvd_of_cast {n : ℤ} (h : (n : ZMod 5) = 0) : Int.emod n 5 = 0 :=
  Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n 5).mp h)

theorem leftL_of (k : ℤ × ℤ) (v : ℤ × ℤ × ℤ × ℤ)
    (h : LeftP ((k.1 : ZMod 5), (k.2 : ZMod 5))
      ⟨(v.1 : ZMod 5), (v.2.1 : ZMod 5), (v.2.2.1 : ZMod 5), (v.2.2.2 : ZMod 5)⟩) :
    leftL k v = true := by
  obtain ⟨h1, h2⟩ := h
  rw [leftL, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨dvd_of_cast (by push_cast; exact h1), dvd_of_cast (by push_cast; exact h2)⟩

theorem rightL_of (k : ℤ × ℤ) (v : ℤ × ℤ × ℤ × ℤ)
    (h : RightP ((k.1 : ZMod 5), (k.2 : ZMod 5))
      ⟨(v.1 : ZMod 5), (v.2.1 : ZMod 5), (v.2.2.1 : ZMod 5), (v.2.2.2 : ZMod 5)⟩) :
    rightL k v = true := by
  obtain ⟨h1, h2⟩ := h
  rw [rightL, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨dvd_of_cast (by push_cast; exact h1), dvd_of_cast (by push_cast; exact h2)⟩

theorem pt_rv (e1 e2 f1 f2 c : List ℤ) (le1 : e1.length = 16) (le2 : e2.length = 16)
    (lf1 : f1.length = 16) (lf2 : f2.length = 16) (lc : c.length = 16) :
    pt ![rv e1, rv e2] ![rv f1, rv f2] (rv c) =
      ⟨((ptL e1 e2 f1 f2 c).1 : ZMod 5), ((ptL e1 e2 f1 f2 c).2.1 : ZMod 5),
        ((ptL e1 e2 f1 f2 c).2.2.1 : ZMod 5), ((ptL e1 e2 f1 f2 c).2.2.2 : ZMod 5)⟩ := by
  simp only [pt, ptL, Matrix.cons_val_zero, Matrix.cons_val_one, dot5_rv c f1 lc lf1,
    dot5_rv c f2 lc lf2, dot5_rv c e1 lc le1, dot5_rv c e2 lc le2]

variable {second : Bool} {m : E 8 × E 8} {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}

/-- **The twelve pieces, for lists**: one line of `lines` contains the points of all 17 orbit
vectors. -/
theorem lines_cover (h : IsConfig second m a u) (mL : List ℤ) (aL : Fin 3 → List ℤ)
    (hmL : mL.length = 16) (haL : ∀ i, (aL i).length = 16) (hm : m = vec16 (fn16 mL))
    (ha : ∀ i, a i = vec16 (fn16 (aL i))) (e1 e2 f1 f2 : List ℤ)
    (hok : hypOK second mL (aL 0) (aL 1) (aL 2) e1 e2 f1 f2 = true) (uL : Fin 17 → List ℤ)
    (huL : ∀ t, (uL t).length = 16) (hu : ∀ t, u t = vec16 (fn16 (uL t))) :
    ∃ ln ∈ lines, ∀ t, onLine ln (ptL e1 e2 f1 f2 (uL t)) = true := by
  obtain ⟨hH, le1, le2, lf1, lf2⟩ := hyp_of_ok second mL aL hmL haL e1 e2 f1 f2 hok
  rcases ruling h (fn16 mL) hm (fun i => fn16 (aL i)) ha _ _ hH (fun t => fn16 (uL t)) hu with
    ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨(false, dirL.getD k (0, 0)), line_mem false k, fun t => ?_⟩
    have h1 := hk t
    rw [dir_eq] at h1
    change LeftP _ (pt _ _ (rv (uL t))) at h1
    rw [pt_rv e1 e2 f1 f2 (uL t) le1 le2 lf1 lf2 (huL t)] at h1
    exact leftL_of _ _ h1
  · refine ⟨(true, dirL.getD k (0, 0)), line_mem true k, fun t => ?_⟩
    have h1 := hk t
    rw [dir_eq] at h1
    change RightP _ (pt _ _ (rv (uL t))) at h1
    rw [pt_rv e1 e2 f1 f2 (uL t) le1 le2 lf1 lf2 (huL t)] at h1
    exact rightL_of _ _ h1

end SRG88O5O11.Census
