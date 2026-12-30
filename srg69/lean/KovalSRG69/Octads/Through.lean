import KovalSRG69.Octads.Steps

/-!
# The octads through a tetrad

Exactly five octads contain a given tetrad `x`: `O ↦ O ∖ x` is a bijection onto the five tetrads of the sextet of
`x` other than `x` (`card_octads_through`).
-/

namespace KovalSRG69.Octads

open Finset

theorem card_octads_through {x : Finset (Fin 24)} (hx : x.card = 4) :
    (univ.filter fun O => IsOctad O ∧ x ⊆ O).card = 5 := by
  classical
  have hnot : x ∉ (univ.filter fun O => IsOctad O ∧ x ⊆ O).image fun O => O \ x := by
    intro h
    obtain ⟨O, hO, hOx⟩ := Finset.mem_image.1 h
    have : x ∩ (O \ x) = x := by rw [hOx, Finset.inter_self]
    rw [Finset.inter_sdiff_self] at this
    rw [← this] at hx
    simp at hx
  have hinj : Set.InjOn (fun O => O \ x) (univ.filter fun O => IsOctad O ∧ x ⊆ O : Finset (Finset (Fin 24))) := by
    intro O hO O' hO' h
    have h1 := (Finset.mem_filter.1 hO).2.2
    have h2 := (Finset.mem_filter.1 hO').2.2
    simp only at h
    rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h]
  have h6 := card_sextet hx
  rw [sextet, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj] at h6
  omega

end KovalSRG69.Octads
