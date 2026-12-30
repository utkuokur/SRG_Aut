import SRG88O5O11.ConfSearchAlg

/-!
# The configuration search: transformations of configurations

* `pat5_aut`, `pat5_rot_right`, `pat5_rot_both`, `pat5_rot_left`: the patterns under automorphisms
  and rotations;
* `conf_word`: applying a word of checked automorphisms to all vectors keeps a configuration;
* `conf_rot`: rotating every vector by its own power of `ζ` keeps a configuration.
-/

namespace SRG88O5O11.ConfSearch

variable (C : Cls) (hC : ClsOK C)
include hC

theorem pat5_aut (g : List (List ℤ)) (hg : IsAut C g) (x y : List ℤ) (hx : V24 x) (hy : V24 y) :
    pat5 C (vm x g) (vm y g) = pat5 C x y := by
  rw [pat5_eq C hC _ _ (vm_V24 _ _ hg.wf) (vm_V24 _ _ hg.wf), pat5_eq C hC x y hx hy]
  refine List.map_congr_left fun d _ => ?_
  rw [zpow_vm C hC g hg y hy, bil_aut C hC g hg _ _ hx (zpow_V24 C hC y hy d)]

theorem pat5_rot_right (x y : List ℤ) (hx : V24 x) (hy : V24 y) (r : ℕ) :
    pat5 C x (zpow C y r) = rot (pat5 C x y) r := by
  rw [pat5_eq C hC _ _ hx (zpow_V24 C hC y hy r), pat5_eq C hC x y hx hy, rot]
  refine List.map_congr_left fun d hd => ?_
  have hd5 := List.mem_range.mp hd
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.mod_lt _ (by norm_num))]
  simp only [Option.map_some, Option.getD_some]
  rw [zpow_add C hC y hy, Nat.add_comm, zpow_mod C hC y hy (d + r)]

theorem pat5_rot_both (x y : List ℤ) (hx : V24 x) (hy : V24 y) (r : ℕ) :
    pat5 C (zpow C x r) (zpow C y r) = pat5 C x y := by
  rw [pat5_eq C hC _ _ (zpow_V24 C hC x hx r) (zpow_V24 C hC y hy r), pat5_eq C hC x y hx hy]
  refine List.map_congr_left fun d _ => ?_
  rw [zpow_add C hC y hy, Nat.add_comm, ← zpow_add C hC y hy,
    bil_zpow C hC x _ hx (zpow_V24 C hC y hy d) r]

theorem pat5_rot_left (x y : List ℤ) (hx : V24 x) (hy : V24 y) (r : ℕ) :
    pat5 C (zpow C x r) y = rot (pat5 C x y) (4 * r) := by
  have e : y = zpow C (zpow C y (4 * r)) r := by
    rw [zpow_add C hC y hy, zpow_mod C hC y hy]
    have : (4 * r + r) % 5 = 0 := by omega
    rw [this]; rfl
  conv_lhs => rw [e]
  rw [pat5_rot_both C hC x _ hx (zpow_V24 C hC y hy _) r, pat5_rot_right C hC x y hx hy]

theorem selfPat_rot (x : List ℤ) (hx : V24 x) (r : ℕ) : selfPat C (zpow C x r) = selfPat C x := by
  rw [selfPat, selfPat, pat5_rot_both C hC x x hx hx r]

omit hC in
theorem rot_mod (L : List ℤ) (r : ℕ) : rot L r = rot L (r % 5) := by
  unfold rot
  refine List.map_congr_left fun d _ => ?_
  rw [Nat.add_mod d r, Nat.add_mod d (r % 5), Nat.mod_mod]

omit hC in
theorem mem_allowed_lt (q : ℕ) (L : List ℤ) (h : L ∈ allowed q) : q < 6 := by
  unfold allowed blocks at h
  rw [List.mem_map] at h
  obtain ⟨D, hD, -⟩ := h
  rw [List.mem_filterMap] at hD
  obtain ⟨mask, -, hm⟩ := hD
  dsimp only at hm
  split_ifs at hm with hq
  have : (List.filter (fun e => mask.testBit e) (List.range 5)).length ≤ 5 :=
    (List.length_filter_le _ _).trans (by simp)
  omega

omit hC in
theorem allowed_rot' (q : ℕ) (L : List ℤ) (h : L ∈ allowed q) (r : ℕ) : rot L r ∈ allowed q := by
  rw [rot_mod]
  exact allowed_rot q (mem_allowed_lt q L h) L h (r % 5) (Nat.mod_lt _ (by norm_num))

/-- **Rotations keep configurations.** -/
theorem conf_rot (Q : Fin 17 → Fin 17 → ℕ) (v : Fin 17 → List ℤ) (hv : IsConf C Q v)
    (r : Fin 17 → ℕ) : IsConf C Q (fun t => zpow C (v t) (r t)) := by
  refine ⟨fun t => ⟨zpow_V24 C hC _ (hv.1 t).1 _, ?_⟩, fun s t hst => ?_⟩
  · rw [selfPat_rot C hC _ (hv.1 t).1]
    exact (hv.1 t).2
  · have hs := (hv.1 s).1
    have ht := (hv.1 t).1
    rw [pat5_rot_left C hC _ _ hs (zpow_V24 C hC _ ht _), pat5_rot_right C hC _ _ hs ht]
    exact allowed_rot' _ _ (allowed_rot' _ _ (hv.2 s t hst) _) _

end SRG88O5O11.ConfSearch
