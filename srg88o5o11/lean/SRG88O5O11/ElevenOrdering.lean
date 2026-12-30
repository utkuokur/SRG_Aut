import SRG88O5O11.CensusSound
import SRG88O5O11.StandardForm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fin.Tuple.Sort

/-!
# No graph in standard form: orbit matrix and ordering

* `orbitMatrix_of`: the block sizes of a graph in standard form satisfy the equations of an orbit
  matrix (the two ordering rules are hypotheses);
* `exists_perm_ordering`: a relabelling of the orbits achieves the ordering rules.

The final statements, with the search checked by the kernel, are in `ElevenAssembly`
(`noStandardGraph_of_kchecks`, `eleven_not_dvd_card_aut_of_kchecks`).
-/

namespace SRG88O5O11

open SRG88Check Finset

section Graph

variable {G : SimpleGraph (Fin 8 × ZMod 11)} [DecidableRel G.Adj]

/-- The orbit matrix of `G`: the sizes of its blocks. -/
def qf (G : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel G.Adj] (a b : ℕ) : ℕ :=
  (blk G (fin8 a) (fin8 b)).card

theorem card_blk_comm (hG : ShiftInvariant G) (x y : Fin 8) :
    (blk G x y).card = (blk G y x).card := by
  refine Finset.card_nbij' (fun d => -d) (fun d => -d) ?_ ?_ ?_ ?_
  · intro d hd
    exact (neg_mem_blk hG).2 hd
  · intro d hd
    exact (neg_mem_blk hG).2 hd
  · intro d _
    exact neg_neg d
  · intro d _
    exact neg_neg d

/-- A symmetric set without 0 has an even number of elements, at most 10. -/
theorem sym_even : ∀ m, m < 2048 → isSym m = true → popcount m ∈ [0, 2, 4, 6, 8, 10] := by
  decide +kernel

theorem orbitMatrix_of (hG : ShiftInvariant G) (hsrg : G.IsSRGWith 88 27 6 9)
    (hfirst : ∀ t, 1 ≤ t → t < 8 → qf G t t ≤ qf G 0 0)
    (hkey : ∀ t, 2 ≤ t → t < 8 →
      16 * qf G 0 (t - 1) + qf G (t - 1) (t - 1) ≤ 16 * qf G 0 t + qf G t t) :
    OrbitMatrix (qf G) := by
  have e0 : fin8 0 = 0 := rfl
  have e1 : fin8 1 = 1 := rfl
  have e2 : fin8 2 = 2 := rfl
  have e3 : fin8 3 = 3 := rfl
  have e4 : fin8 4 = 4 := rfl
  have e5 : fin8 5 = 5 := rfl
  have e6 : fin8 6 = 6 := rfl
  have e7 : fin8 7 = 7 := rfl
  refine ⟨fun a b _ _ => card_blk_comm hG _ _, fun a b _ _ => ?_, fun a _ => ?_, fun a _ => ?_,
    fun a b ha hb => ?_, hfirst, hkey⟩
  · have h := card_blk_lt (H := G) (fin8 a) (fin8 b)
    unfold qf
    omega
  · unfold qf
    rw [← popcount_bm]
    exact sym_even _ (bm_lt _ _) (isSym_bm hG _)
  · have h := sum_card_blk hsrg (fin8 a)
    rw [Fin.sum_univ_eight] at h
    simp only [rowL, range8, List.map, sumL, qf]
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    omega
  · have h := orbit_eq hG hsrg (fin8 a) (fin8 b)
    rw [Fin.sum_univ_eight] at h
    have hif : (if fin8 a = fin8 b then 18 else 0) = (if a = b then 18 else 0) := by
      by_cases hab : a = b
      · subst hab
        simp
      · rw [ite_eq_right (fin8_ne ha hb hab), ite_eq_right hab]
    rw [hif] at h
    simp only [rowL, range8, List.map, SRG88Check.dot, qf]
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    omega

theorem trace_of (hG : ShiftInvariant G) (hsrg : G.IsSRGWith 88 27 6 9) :
    qf G 0 0 + qf G 1 1 + qf G 2 2 + qf G 3 3 + qf G 4 4 + qf G 5 5 + qf G 6 6 + qf G 7 7 = 30 := by
  have h := sum_card_blk_diag hG hsrg
  rw [Fin.sum_univ_eight] at h
  exact h

end Graph

/-- A relabelling of the orbits puts a largest diagonal entry first and sorts the other orbits
by the key `16 Q_0t + Q_tt`. -/
theorem exists_perm_ordering (Q : Fin 8 → Fin 8 → ℕ) :
    ∃ π : Equiv.Perm (Fin 8), (∀ t : Fin 8, Q (π t) (π t) ≤ Q (π 0) (π 0)) ∧
      ∀ s s' : Fin 7, s ≤ s' →
        16 * Q (π 0) (π s.succ) + Q (π s.succ) (π s.succ) ≤
          16 * Q (π 0) (π s'.succ) + Q (π s'.succ) (π s'.succ) := by
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => Q i i)
    ⟨0, Finset.mem_univ 0⟩
  let σ1 : Equiv.Perm (Fin 8) := Equiv.swap 0 i0
  let key : Fin 7 → ℕ := fun t => 16 * Q i0 (σ1 t.succ) + Q (σ1 t.succ) (σ1 t.succ)
  let σ := Tuple.sort key
  have hmono : Monotone (key ∘ σ) := Tuple.monotone_sort key
  let σ2 : Equiv.Perm (Fin 8) := Equiv.Perm.decomposeFin.symm (0, σ)
  have h0 : σ2 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 σ
  have hs : ∀ t : Fin 7, σ2 t.succ = (σ t).succ := by
    intro t
    show Equiv.Perm.decomposeFin.symm (0, σ) t.succ = _
    rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    simp
  have h10 : σ1 0 = i0 := Equiv.swap_apply_left 0 i0
  refine ⟨σ1 * σ2, ?_, ?_⟩
  · intro t
    simp only [Equiv.Perm.mul_apply, h0, h10]
    exact hmax _ (Finset.mem_univ _)
  · intro s s' hss
    simp only [Equiv.Perm.mul_apply, h0, hs, h10]
    exact hmono hss

theorem fin8_eq_succ {t : ℕ} (h1 : 1 ≤ t) (h8 : t < 8) :
    fin8 t = Fin.succ (⟨t - 1, by omega⟩ : Fin 7) := by
  apply Fin.ext
  show t % 8 = t - 1 + 1
  rw [Nat.mod_eq_of_lt h8]
  omega

theorem fin8_val (v : Fin 8) : fin8 v.val = v := by
  apply Fin.ext
  show v.val % 8 = v.val
  exact Nat.mod_eq_of_lt v.isLt

theorem val_fin8 {x : ℕ} (hx : x < 8) : (fin8 x).val = x := Nat.mod_eq_of_lt hx

theorem base3 : Base spec3 := ⟨by decide, by decide, by decide, by decide, by decide⟩

end SRG88O5O11
