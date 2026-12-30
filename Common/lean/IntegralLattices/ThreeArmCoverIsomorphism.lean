import IntegralLattices.ThreeArmDiagram
import IntegralLattices.TreeDiagramIsomorphism
import IntegralLattices.TreePathCover

/-! Explicit coordinates on the three-arm cover, with adjacency and
bijection checked before passing to an induced diagram isomorphism. -/

namespace IntegralLattices.ThreeArmCartan

open SimpleGraph

theorem graph_adj_center (len : Fin 3 → ℕ) (r : Fin 3) (i : Fin (len r)) :
    (graph len).Adj none (some ⟨r, i⟩) ↔ i.val = 0 := by
  change (if i.val = 0 then (-1 : ℚ) else 0) = -1 ↔ _
  split_ifs <;> simp_all

theorem graph_adj_same_arm (len : Fin 3 → ℕ) (r : Fin 3) (i j : Fin (len r)) :
    (graph len).Adj (some ⟨r, i⟩) (some ⟨r, j⟩) ↔
      i.val+1 = j.val ∨ j.val+1 = i.val := by
  change matrix len (some ⟨r, i⟩) (some ⟨r, j⟩) = -1 ↔ _
  simp only [matrix]
  split_ifs <;> norm_num <;> omega

theorem graph_preconnected (len : Fin 3 → ℕ) : (graph len).Preconnected := by
  have hr (r : Fin 3) : ∀ k (hk : k < len r),
      (graph len).Reachable none (some ⟨r, ⟨k, hk⟩⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact (graph_adj_center len r ⟨0, hk⟩ |>.mpr rfl).reachable
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans ((graph_adj_same_arm len r ⟨k, by omega⟩
        ⟨k+1, hk⟩ |>.mpr (Or.inl rfl)).reachable)
  have hroot (x : Vertex len) : (graph len).Reachable none x := by
    cases x with
    | none => exact Reachable.rfl
    | some a => exact hr a.1 a.2.val a.2.isLt
  exact fun x y => (hroot x).symm.trans (hroot y)

end IntegralLattices.ThreeArmCartan

namespace IntegralLattices.TreePathCover

open SimpleGraph ThreeArmCartan

variable {V : Type*} {G : SimpleGraph V} (C : ThreeArmCover G)

def ThreeArmCover.lengths : Fin 3 → ℕ := fun r => (C.arms r).walk.length

theorem ThreeArmCover.lengths_pos (r : Fin 3) : 0 < C.lengths r :=
  Walk.not_nil_iff_lt_length.mp (C.arms r).not_nil

def ThreeArmCover.armVertex (r : Fin 3) (i : Fin (C.lengths r)) : V :=
  (C.arms r).walk.getVert (i.val+1)

theorem ThreeArmCover.armVertex_ne_center (r : Fin 3) (i : Fin (C.lengths r)) :
    C.armVertex r i ≠ C.center := by
  intro he
  have hi : i.val+1 ≤ (C.arms r).walk.length := by have := i.isLt; exact this
  have hz := ((C.arms r).isPath.getVert_eq_start_iff hi).mp he
  omega

def ThreeArmCover.vertexMap : Vertex C.lengths → V
  | none => C.center
  | some ⟨r, i⟩ => C.armVertex r i

theorem ThreeArmCover.vertexMap_injective : Function.Injective C.vertexMap := by
  intro x y he
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some a => exact (C.armVertex_ne_center a.1 a.2 he.symm).elim
  | some a =>
    cases y with
    | none => exact (C.armVertex_ne_center a.1 a.2 he).elim
    | some b =>
      obtain ⟨r, i⟩ := a
      obtain ⟨s, j⟩ := b
      by_cases hrs : r = s
      · subst s
        have hi : i.val+1 ≤ (C.arms r).walk.length := i.isLt
        have hj : j.val+1 ≤ (C.arms r).walk.length := j.isLt
        have hv := (C.arms r).isPath.getVert_injOn hi hj he
        have hij : i = j := Fin.ext (by omega)
        subst j
        rfl
      · have hm : C.armVertex r i ∈ (C.arms s).walk.support := by
          change C.armVertex r i = C.armVertex s j at he
          rw [he]
          exact (C.arms s).walk.getVert_mem_support _
        have hc := C.separated r s hrs (C.armVertex r i)
          ((C.arms r).walk.getVert_mem_support _) hm
        exact (C.armVertex_ne_center r i hc).elim

theorem ThreeArmCover.vertexMap_surjective : Function.Surjective C.vertexMap := by
  intro x
  rcases C.covers x with hx | ⟨r, hr⟩
  · exact ⟨none, hx.symm⟩
  · by_cases hxc : x = C.center
    · exact ⟨none, hxc.symm⟩
    obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hr
    have hk0 : k ≠ 0 := by
      intro he
      subst k
      simp only [Walk.getVert_zero] at hk
      exact hxc hk.symm
    refine ⟨some ⟨r, ⟨k-1, by change k-1 < (C.arms r).walk.length; omega⟩⟩, ?_⟩
    change (C.arms r).walk.getVert (k-1+1) = x
    simpa only [show k-1+1 = k by omega] using hk

def ThreeArmCover.hom : graph C.lengths →g G where
  toFun := C.vertexMap
  map_rel' {x y} h := by
    have hroot (r : Fin 3) (i : Fin (C.lengths r)) (hi : i.val = 0) :
        G.Adj C.center (C.armVertex r i) := by
      simpa only [armVertex, hi, zero_add] using (C.arms r).walk.adj_snd (C.arms r).not_nil
    have hsame (r : Fin 3) (i j : Fin (C.lengths r))
        (hij : i.val+1 = j.val ∨ j.val+1 = i.val) :
        G.Adj (C.armVertex r i) (C.armVertex r j) := by
      rcases hij with hij | hji
      · have ht := (C.arms r).walk.adj_getVert_succ (i := i.val+1)
          (by have := j.isLt; change j.val < (C.arms r).walk.length at this; omega)
        simpa only [armVertex, hij] using ht
      · have ht := ((C.arms r).walk.adj_getVert_succ (i := j.val+1)
          (by have := i.isLt; change i.val < (C.arms r).walk.length at this; omega)).symm
        simpa only [armVertex, hji] using ht
    cases x with
    | none =>
      cases y with
      | none => exact (h.ne rfl).elim
      | some a => exact hroot a.1 a.2 ((graph_adj_center _ _ _).mp h)
    | some a =>
      cases y with
      | none => exact (hroot a.1 a.2 ((graph_adj_center _ _ _).mp h.symm)).symm
      | some b =>
        obtain ⟨r, i⟩ := a
        obtain ⟨s, j⟩ := b
        by_cases hrs : r = s
        · subst s
          exact hsame r i j ((graph_adj_same_arm _ _ _ _).mp h)
        · change matrix C.lengths (some ⟨r, i⟩) (some ⟨s, j⟩) = -1 at h
          rw [matrix_different_arm _ hrs] at h
          norm_num at h

noncomputable def ThreeArmCover.iso (ha : G.IsAcyclic) : graph C.lengths ≃g G :=
  TreeDiagramIsomorphism.isoOfBijectiveHom (graph_preconnected _) ha C.hom
    ⟨C.vertexMap_injective, C.vertexMap_surjective⟩

end IntegralLattices.TreePathCover
