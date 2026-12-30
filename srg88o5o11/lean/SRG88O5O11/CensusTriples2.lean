import SRG88O5O11.CensusNormalM2

/-!
# The census in `A₂ ⊕ E₇`: the fixed-vertex vectors in the chambers

`stage_a`: a lattice vector `y` orthogonal to the standard roots, with given norm and given inner
products with the vectors of a list `Fx`, is moved by a symmetry that fixes the vectors of `Fx`
into `SRG88K.stageList` (the chamber of the roots of `W(A₂) × W(E₇)` that fix `Fx`).

`triples_true`: for a configuration with `m = vec16 (fn16 mL)`, after a symmetry the three
fixed-vertex vectors form one of the triples of `SRG88K.triplesOf … mL` (three stages; the first
vector in the chamber of the stabiliser of `m`, the second in that of `m` and the first, …).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-- **One stage**: into the chamber of the roots that fix the vectors of `Fx`. -/
theorem stage_a (Fx : List (List ℤ × List ℤ)) (hFx : ∀ f ∈ Fx, f.1.length = 16) (S : ℕ)
    (y : E 8 × E 8) (hy : y ∈ e8e8) (hyo : ∀ j, e8e8Form y (stdRoot true j) = 0)
    (hn : e8e8Form y y = (S : ℚ) / 4)
    (hip : ∀ f ∈ Fx, ∃ v ∈ f.2, e8e8Form (vec16 (fn16 f.1)) y = (v : ℚ) / 4) :
    ∃ T : Sym true, (∀ f ∈ Fx, T.map (vec16 (fn16 f.1)) = vec16 (fn16 f.1)) ∧
      ∃ F G : Fin 8 → ℤ, T.map y = vec16 (F, G) ∧
        toL F ++ toL G ∈ stageList rootsA2 rootsE7 (stdC true) Fx S := by
  obtain ⟨T, hTfix, F, G, hT, hlatF, hlatG, hnn1, hnn2⟩ := stage16 true rootsA2 rootsE7 wA2 wE7
    rootsA2_root rootsE7_root wA2_lat wE7_lat rootsA2_pos rootsE7_pos roots_std_true
    (Fx.map Prod.fst) (by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact hFx g hg) y hy
  rw [List.map_map] at hnn1 hnn2
  have hfix : ∀ f ∈ Fx, T.map (vec16 (fn16 f.1)) = vec16 (fn16 f.1) := fun f hf =>
    hTfix f.1 (List.mem_map.mpr ⟨f, hf, rfl⟩)
  refine ⟨T, hfix, F, G, hT, ?_⟩
  have hyo' : ∀ j, e8e8Form (vec16 (F, G)) (stdRoot true j) = 0 := by
    rw [← hT]
    exact (T.orth y).mpr hyo
  have horth := orth_lists true F G hyo'
  have h6 := shape6 true F G horth
  have hev : ∀ i, (F i).natAbs % 2 = 0 := fun i => by
    rw [((isLatL_toL F).mp hlatF).1 i, h6.1]
    rfl
  have hS : sqI (toL F ++ toL G) = S := by
    have h1 : e8e8Form (vec16 (F, G)) (vec16 (F, G)) = (S : ℚ) / 4 := by
      rw [← hT, T.iso]
      exact hn
    have h2 := e8e8Form_pair F G (toL F ++ toL G) rfl
    rw [fn16_append, h1] at h2
    have h3 : (dotI (toL F ++ toL G) (toL F ++ toL G) : ℚ) = ((S : ℤ) : ℚ) := by
      push_cast
      linarith
    have h4 : dotI (toL F ++ toL G) (toL F ++ toL G) = (S : ℤ) := by exact_mod_cast h3
    rw [← sqI_cast] at h4
    exact_mod_cast h4
  have hcs : ∀ c ∈ stdC true ++ Fx, dotI (toL F ++ toL G) c.1 ∈ c.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [stdC, List.mem_map] at hc
      obtain ⟨s, hs, rfl⟩ := hc
      rw [horth s hs]
      simp
    · obtain ⟨v, hv, hval⟩ := hip c hc
      have h1 : e8e8Form (vec16 (F, G)) (vec16 (fn16 c.1)) = (v : ℚ) / 4 := by
        rw [← hT, ← hfix c hc, T.iso, e8e8Form_comm]
        exact hval
      rw [e8e8Form_pair F G c.1 (hFx c hc)] at h1
      have h2 : (dotI (toL F ++ toL G) c.1 : ℚ) = (v : ℚ) := by linarith
      have h3 : dotI (toL F ++ toL G) c.1 = v := by exact_mod_cast h2
      rw [h3]
      exact hv
  exact mem_enum16 _ _ [] [] (stdC true ++ Fx) (fun _ => true) S F G h6 hev hlatG hS hnn1 hnn2
    (by simp) (by simp) hcs rfl

theorem mem_triplesOf {R1 R2 : List (List ℤ)} {std : List (List ℤ × List ℤ)}
    {m a1 a2 a3 : List ℤ} (h1 : a1 ∈ stageList R1 R2 std [(m, [16])] 16)
    (h2 : a2 ∈ stageList R1 R2 std [(m, [16]), (a1, [0])] 16)
    (h3 : a3 ∈ stageList R1 R2 std [(m, [16]), (a1, [0]), (a2, [0])] 16) :
    [a1, a2, a3] ∈ triplesOf R1 R2 std m := by
  rw [triplesOf]
  exact List.mem_flatMap.mpr ⟨a1, h1, List.mem_flatMap.mpr ⟨a2, h2, List.mem_map.mpr ⟨a3, h3, rfl⟩⟩⟩

/-- `stage_a` with the result as a list. -/
theorem stage_a' (Fx : List (List ℤ × List ℤ)) (hFx : ∀ f ∈ Fx, f.1.length = 16) (S : ℕ)
    (y : E 8 × E 8) (hy : y ∈ e8e8) (hyo : ∀ j, e8e8Form y (stdRoot true j) = 0)
    (hn : e8e8Form y y = (S : ℚ) / 4)
    (hip : ∀ f ∈ Fx, ∃ v ∈ f.2, e8e8Form (vec16 (fn16 f.1)) y = (v : ℚ) / 4) :
    ∃ T : Sym true, (∀ f ∈ Fx, T.map (vec16 (fn16 f.1)) = vec16 (fn16 f.1)) ∧
      ∃ L : List ℤ, L.length = 16 ∧ T.map y = vec16 (fn16 L) ∧
        L ∈ stageList rootsA2 rootsE7 (stdC true) Fx S := by
  obtain ⟨T, hT, F, G, hy', hmem⟩ := stage_a Fx hFx S y hy hyo hn hip
  exact ⟨T, hT, toL F ++ toL G, rfl, by rw [hy', fn16_append], hmem⟩

attribute [local irreducible] SRG88K.stageList SRG88K.triplesOf SRG88K.enum16

/-- **The fixed-vertex vectors in the chambers**: after a symmetry they form a triple of
`triplesOf`. -/
theorem triples_true (mL : List ℤ) (hmL : mL.length = 16) {a : Fin 3 → E 8 × E 8}
    {u : Fin 17 → E 8 × E 8} (h : IsConfig true (vec16 (fn16 mL)) a u) :
    ∃ (a' : Fin 3 → E 8 × E 8) (u' : Fin 17 → E 8 × E 8),
      IsConfig true (vec16 (fn16 mL)) a' u' ∧
      (∀ i j, e8e8Form (a' i) (a' j) = e8e8Form (a i) (a j)) ∧
      (∀ i t, e8e8Form (a' i) (u' t) = e8e8Form (a i) (u t)) ∧
      (∀ s t, e8e8Form (u' s) (u' t) = e8e8Form (u s) (u t)) ∧
      ∃ L0 L1 L2 : List ℤ, [L0, L1, L2] ∈ triplesOf rootsA2 rootsE7 (stdC true) mL ∧
        L0.length = 16 ∧ L1.length = 16 ∧ L2.length = 16 ∧
        a' 0 = vec16 (fn16 L0) ∧ a' 1 = vec16 (fn16 L1) ∧ a' 2 = vec16 (fn16 L2) := by
  have hn4 : ∀ {m' : E 8 × E 8} {b : Fin 3 → E 8 × E 8} {w : Fin 17 → E 8 × E 8},
      IsConfig true m' b w → ∀ i, e8e8Form (b i) (b i) = ((16 : ℕ) : ℚ) / 4 := by
    intro m' b w hb i
    rw [hb.a_a i i, ite_eq_left rfl]
    norm_num
  have h16 : ((16 : ℤ) : ℚ) / 4 = 4 := by norm_num
  have h00 : ((0 : ℤ) : ℚ) / 4 = 0 := by norm_num
  -- first vector
  obtain ⟨T0, hT0, L0, hl0, ha0, hmem0⟩ := stage_a' [(mL, [16])]
    (by intro f hf; rw [List.mem_singleton] at hf; rw [hf]; exact hmL) 16 (a 0) (h.a_mem 0)
    (h.a_orth 0) (hn4 h 0) (by
      intro f hf
      rw [List.mem_singleton] at hf
      rw [hf]
      exact ⟨16, List.mem_singleton.mpr rfl, by rw [h.m_a 0, h16]⟩)
  have hm0 : T0.map (vec16 (fn16 mL)) = vec16 (fn16 mL) := hT0 (mL, [16]) (List.mem_singleton.mpr rfl)
  have h0 := h.map T0
  rw [hm0] at h0
  -- second vector
  obtain ⟨T1, hT1, L1, hl1, ha1, hmem1⟩ := stage_a' [(mL, [16]), (L0, [0])]
    (by
      intro f hf
      rcases List.mem_cons.mp hf with hf | hf
      · rw [hf]; exact hmL
      · rw [List.mem_singleton] at hf; rw [hf]; exact hl0) 16
    (T0.map (a 1)) (h0.a_mem 1) (h0.a_orth 1) (hn4 h0 1) (by
      intro f hf
      rcases List.mem_cons.mp hf with hf | hf
      · rw [hf]
        exact ⟨16, List.mem_singleton.mpr rfl, by rw [h0.m_a 1, h16]⟩
      · rw [List.mem_singleton] at hf
        rw [hf]
        refine ⟨0, List.mem_singleton.mpr rfl, ?_⟩
        rw [← ha0, h0.a_a 0 1, ite_eq_right (by decide), h00])
  have hm1 : T1.map (vec16 (fn16 mL)) = vec16 (fn16 mL) := hT1 (mL, [16]) List.mem_cons_self
  have ha01 : T1.map (vec16 (fn16 L0)) = vec16 (fn16 L0) :=
    hT1 (L0, [0]) (List.mem_cons_of_mem _ List.mem_cons_self)
  have h1 := h0.map T1
  rw [hm1] at h1
  have ha0' : T1.map (T0.map (a 0)) = vec16 (fn16 L0) := by rw [ha0, ha01]
  -- third vector
  obtain ⟨T2, hT2, L2, hl2, ha2, hmem2⟩ := stage_a' [(mL, [16]), (L0, [0]), (L1, [0])]
    (by
      intro f hf
      rcases List.mem_cons.mp hf with hf | hf
      · rw [hf]; exact hmL
      · rcases List.mem_cons.mp hf with hf | hf
        · rw [hf]; exact hl0
        · rw [List.mem_singleton] at hf; rw [hf]; exact hl1) 16
    (T1.map (T0.map (a 2))) (h1.a_mem 2) (h1.a_orth 2) (hn4 h1 2) (by
      intro f hf
      rcases List.mem_cons.mp hf with hf | hf
      · rw [hf]
        exact ⟨16, List.mem_singleton.mpr rfl, by rw [h1.m_a 2, h16]⟩
      · rcases List.mem_cons.mp hf with hf | hf
        · rw [hf]
          refine ⟨0, List.mem_singleton.mpr rfl, ?_⟩
          rw [← ha0', h1.a_a 0 2, ite_eq_right (by decide), h00]
        · rw [List.mem_singleton] at hf
          rw [hf]
          refine ⟨0, List.mem_singleton.mpr rfl, ?_⟩
          rw [← ha1, h1.a_a 1 2, ite_eq_right (by decide), h00])
  have hm2 : T2.map (vec16 (fn16 mL)) = vec16 (fn16 mL) := hT2 (mL, [16]) List.mem_cons_self
  have ha02 : T2.map (vec16 (fn16 L0)) = vec16 (fn16 L0) :=
    hT2 (L0, [0]) (List.mem_cons_of_mem _ List.mem_cons_self)
  have ha12 : T2.map (vec16 (fn16 L1)) = vec16 (fn16 L1) :=
    hT2 (L1, [0]) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h2 := h1.map T2
  rw [hm2] at h2
  refine ⟨_, _, h2, fun i j => ?_, fun i t => ?_, fun s t => ?_, L0, L1, L2,
    mem_triplesOf hmem0 hmem1 hmem2, hl0, hl1, hl2, ?_, ?_, ha2⟩
  · rw [T2.iso, T1.iso, T0.iso]
  · rw [T2.iso, T1.iso, T0.iso]
  · rw [T2.iso, T1.iso, T0.iso]
  · rw [ha0', ha02]
  · rw [ha1, ha12]

end SRG88O5O11.Census
