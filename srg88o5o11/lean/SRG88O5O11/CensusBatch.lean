import SRG88O5O11.CensusJoint
import SRG88O5O11.CensusNormalM2

/-!
# The candidates of the orbit vectors in `A₂ ⊕ E₇`: batches

`mem_batch`: a lattice vector orthogonal to the standard roots with sum of squares `S`,
`⟨u, m⟩ = 80` and `⟨u, a_i⟩ = e_i` (doubled units) for a pattern `e` lies in a batch
`SRG88K.batchP … k` for a key `k` of `SRG88K.keysK` (pattern, first half, parity, prefix of the
second half), if the data of the joint test are valid; this holds for all data `splits` on the
prefixes that are split further (`mem_expand`).

`cand_of_bins`: if the bins are the list of the keys cut into pieces (`coverOK`) and all vectors
of all batches of all bins are in a list `cands` (`batchOK`, one kernel evaluation per bin), every
such vector is in `cands`.

`cand_complete2`: for a configuration with `m = vec16 (fn16 mL)` and `a i = vec16 (fn16 (r i))`
every orbit vector is `vec16 (fn16 L)` for a list `L` of the candidate list of its norm.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K

theorem sqI_append : ∀ a b : List ℤ, sqI (a ++ b) = sqI a + sqI b
  | [], b => by simp [sqI]
  | x :: a, b => by
    have ih := sqI_append a b
    change x.natAbs * x.natAbs + sqI (a ++ b) = x.natAbs * x.natAbs + sqI a + sqI b
    rw [ih, Nat.add_assoc]

/-- **A prefix of the second half is a key**, whatever the list `splits`. -/
theorem mem_expand (S : ℕ) (splits : List (List ℤ)) (e A : List ℤ) (par : ℕ) (hpar : par < 2) :
    ∀ (fuel : ℕ) (p ys : List ℤ), fuel ≤ ys.length → (∀ x ∈ ys, x.natAbs % 2 = par) →
      sqI A + sqI (p ++ ys) = S →
      ∃ p' ys', p ++ ys = p' ++ ys' ∧ (e, A, par, p') ∈ expandK S splits fuel (e, A, par, p)
  | 0, p, ys, _, _, _ => ⟨p, ys, rfl, by simp [expandK]⟩
  | fuel + 1, p, ys, hlen, hp, hS => by
    rw [expandK]
    cases hc : splits.contains (e, A, par, p).2.2.2 with
    | false => exact ⟨p, ys, rfl, by simp⟩
    | true =>
      match ys, hlen, hp, hS with
      | [], hlen, _, _ => simp at hlen
      | x :: ys, hlen, hp, hS =>
        obtain ⟨p', ys', heq, hmem⟩ := mem_expand S splits e A par hpar fuel (p ++ [x]) ys
          (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (by simpa using hS)
        refine ⟨p', ys', by simpa using heq, ?_⟩
        rw [Bool.cond_true, List.mem_flatMap]
        refine ⟨(e, A, par, p ++ [x]), ?_, hmem⟩
        rw [childrenK, List.mem_map]
        have h1 : sqI (p ++ x :: ys) = sqI p + (x.natAbs * x.natAbs + sqI ys) := sqI_append p _
        exact ⟨x, mem_sqRange _ par x hpar (hp x List.mem_cons_self) (by
          change x.natAbs * x.natAbs ≤ S - sqI A - sqI p
          omega), rfl⟩

theorem mem_zipD : ∀ (ks : List KeyJ) (sps : List (List (List ℤ))) (k : KeyJ), k ∈ ks →
    ∃ sp, (k, sp) ∈ zipD ks sps
  | [], _, k, h => by simp at h
  | k0 :: ks, [], k, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], by simp [zipD]⟩
    · obtain ⟨sp, hsp⟩ := mem_zipD ks [] k h
      exact ⟨sp, by simp [zipD, hsp]⟩
  | k0 :: ks, sp0 :: sps, k, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨sp0, by simp [zipD]⟩
    · obtain ⟨sp, hsp⟩ := mem_zipD ks sps k h
      exact ⟨sp, by simp [zipD, hsp]⟩

/-- **Every candidate is in a batch.** -/
theorem mem_batch (m a1 a2 a3 : List ℤ) (cert : List (List (List ℤ) × ℕ)) (S : ℕ)
    (splits : List (List (List ℤ))) (e : List ℤ) (he : e ∈ patterns) (F G : Fin 8 → ℤ)
    (h6 : F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0 ∧ F 3 = 0 ∧ F 4 = 0 ∧ F 5 + F 6 + F 7 = 0)
    (hev : ∀ i, (F i).natAbs % 2 = 0) (hlatG : isLatL (toL G) = true)
    (hS : sqI (toL F ++ toL G) = S) (hstd : ∀ s ∈ prL true, dotI (toL F ++ toL G) s = 0)
    (hm : dotI (toL F ++ toL G) m = 80) (ha1 : dotI (toL F ++ toL G) a1 = e.getD 0 0)
    (ha2 : dotI (toL F ++ toL G) a2 = e.getD 1 0) (ha3 : dotI (toL F ++ toL G) a3 = e.getD 2 0)
    (hcert : CertChain 8 (rowsJ m a1 a2 a3) cert) :
    ∃ k ∈ keysK (stdC true) m a1 a2 a3 S splits, toL F ++ toL G ∈ batchP m a1 a2 a3 cert S k := by
  have hsplit := sqI_split 8 (toL F ++ toL G)
  rw [toL_append_take, toL_append_drop, hS] at hsplit
  obtain ⟨hparG, hsumG⟩ := (isLatL_toL G).mp hlatG
  have hpar2 : (G 0).natAbs % 2 = 0 ∨ (G 0).natAbs % 2 = 1 := by omega
  have hall : ∀ x ∈ toL G, x.natAbs % 2 = (G 0).natAbs % 2 := by
    intro x hx
    simp only [toL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hparG _
  -- the constraints
  have hcs : ∀ c ∈ csJ (stdC true) m a1 a2 a3 e, dotI (toL F ++ toL G) c.1 ∈ c.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [stdC, List.mem_map] at hc
      obtain ⟨s, hs, rfl⟩ := hc
      rw [hstd s hs]
      simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · rw [hm]; simp
      · rw [ha1]; simp
      · rw [ha2]; simp
      · rw [ha3]; simp
  -- the residuals of the second half
  have hres : ∀ f : List ℤ, dotI (toL G) (f.drop 8) = dotI (toL F ++ toL G) f - dotI (toL F) f := by
    intro f
    have h := dotI_split 8 (toL F ++ toL G) f
    rw [toL_append_take, toL_append_drop] at h
    rw [h]
    ring
  have hrow0 : dotI (toL G) [2, 2, 0, 0, 0, 0, 0, 0] = 0 := by
    have h := hstd ([0, 0, 0, 0, 0, 0, 0, 0] ++ [2, 2, 0, 0, 0, 0, 0, 0]) (by simp [prL])
    rw [dotI_right16 F G _ _ rfl (by simp)] at h
    exact h
  have hvals : (rowsJ m a1 a2 a3).map (fun f => dotI (toL G) f) = valsJ m a1 a2 a3 e (toL F) := by
    change [dotI (toL G) [2, 2, 0, 0, 0, 0, 0, 0], dotI (toL G) (m.drop 8),
      dotI (toL G) (a1.drop 8), dotI (toL G) (a2.drop 8), dotI (toL G) (a3.drop 8)] =
      [0, 80 - dotI (toL F) m, e.getD 0 0 - dotI (toL F) a1, e.getD 1 0 - dotI (toL F) a2,
        e.getD 2 0 - dotI (toL F) a3]
    rw [hrow0, hres m, hres a1, hres a2, hres a3, hm, ha1, ha2, ha3]
  -- the key
  have hk0 : (e, toL F, (G 0).natAbs % 2, []) ∈ keys0 (stdC true) m a1 a2 a3 S := by
    rw [keys0, List.mem_flatMap]
    refine ⟨e, he, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨toL F, ?_, by rcases hpar2 with h | h <;> rw [h] <;> simp⟩
    rw [List.mem_filter, Bool.and_eq_true]
    refine ⟨mem_firstHalves S F h6 hev (by omega), Nat.ble_eq_true_of_le (by omega), ?_⟩
    have h := keepG_take [] [] (csJ (stdC true) m a1 a2 a3 e) S (toL F ++ toL G) hS
      (by simp [nonnegAll]) (by simp) hcs 8
    rw [toL_append_take] at h
    exact h
  obtain ⟨sp, hsp⟩ := mem_zipD _ splits _ hk0
  obtain ⟨p', ys', heq, hkey⟩ := mem_expand S sp e (toL F) ((G 0).natAbs % 2) (by omega) 8 []
    (toL G) (Nat.le_refl 8) hall (by
      change sqI (toL F) + sqI (toL G) = S
      omega)
  have hG : toL G = p' ++ ys' := heq
  refine ⟨(e, toL F, (G 0).natAbs % 2, p'), ?_, ?_⟩
  · rw [keysK, List.mem_flatMap]
    exact ⟨_, hsp, hkey⟩
  · rw [batchP, List.mem_map]
    refine ⟨toL G, ?_, rfl⟩
    rw [List.mem_filter, decide_eq_true_eq, sumI_toL]
    refine ⟨?_, hsumG⟩
    have hmem := mem_enumP ((G 0).natAbs % 2) (by omega) p' 8 (rowsJ m a1 a2 a3) cert
      (sqI (toL G)) [] ys' (by rw [← hG]; rfl) (by rw [← hG]; exact hall) (by rw [← hG]) hcert
    rw [← hG, List.nil_append, hvals] at hmem
    have hbud : S - sqI (toL F) = sqI (toL G) := by omega
    change toL G ∈ enumP ((G 0).natAbs % 2) p' 8 (rowsJ m a1 a2 a3) cert (S - sqI (toL F))
      (valsJ m a1 a2 a3 e (toL F)) []
    rw [hbud]
    exact hmem

/-- **From the bins to the candidate list.** -/
theorem cand_of_bins (m a1 a2 a3 : List ℤ) (cert : List (List (List ℤ) × ℕ)) (S : ℕ)
    (cands : List (List ℤ)) (splits : List (List (List ℤ))) (bins : List (List KeyJ))
    (hcover : coverOK (stdC true) m a1 a2 a3 S splits bins = true)
    (hbins : ∀ bin ∈ bins, bin.all (batchOK m a1 a2 a3 cert S cands) = true)
    (k : KeyJ) (hk : k ∈ keysK (stdC true) m a1 a2 a3 S splits) (u : List ℤ)
    (hu : u ∈ batchP m a1 a2 a3 cert S k) : u ∈ cands := by
  rw [coverOK, beq_iff_eq] at hcover
  rw [hcover, List.mem_flatten] at hk
  obtain ⟨bin, hbin, hmem⟩ := hk
  have h1 := List.all_eq_true.mp (hbins bin hbin) k hmem
  rw [batchOK, List.all_eq_true] at h1
  exact List.contains_iff_mem.mp (h1 u hu)

theorem rowsJ_shape (m a1 a2 a3 : List ℤ) (hm : m.length = 16) (h1 : a1.length = 16)
    (h2 : a2.length = 16) (h3 : a3.length = 16) :
    (rowsJ m a1 a2 a3).length = 5 ∧ ∀ f ∈ rowsJ m a1 a2 a3, f.length = 8 := by
  refine ⟨rfl, fun f hf => ?_⟩
  simp only [rowsJ, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [List.length_drop, hm]
  · rw [List.length_drop, h1]
  · rw [List.length_drop, h2]
  · rw [List.length_drop, h3]

/-- **The candidates are complete** for a representative of `A₂ ⊕ E₇`. -/
theorem cand_complete2 (mL : List ℤ) (r : Fin 3 → List ℤ) (hmL : mL.length = 16)
    (hrl : ∀ i, (r i).length = 16) (cert : List (List (List ℤ) × ℕ))
    (hcert : ∀ d, 1 ≤ d → d ≤ 8 → CertM (rowsJ mL (r 0) (r 1) (r 2)) d (cert.getD d ([], 0)))
    (c40 c30 : List (List ℤ)) (splits40 splits30 : List (List (List ℤ)))
    (bins40 bins30 : List (List KeyJ))
    (hcover40 : coverOK (stdC true) mL (r 0) (r 1) (r 2) 160 splits40 bins40 = true)
    (hbins40 : ∀ bin ∈ bins40, bin.all (batchOK mL (r 0) (r 1) (r 2) cert 160 c40) = true)
    (hcover30 : coverOK (stdC true) mL (r 0) (r 1) (r 2) 120 splits30 bins30 = true)
    (hbins30 : ∀ bin ∈ bins30, bin.all (batchOK mL (r 0) (r 1) (r 2) cert 120 c30) = true)
    {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig true (vec16 (fn16 mL)) a u) (ha : ∀ i, a i = vec16 (fn16 (r i))) (t : Fin 17) :
    ∃ L : List ℤ, L.length = 16 ∧ u t = vec16 (fn16 L) ∧
      ((e8e8Form (u t) (u t) = 40 ∧ L ∈ c40) ∨ (e8e8Form (u t) (u t) = 30 ∧ L ∈ c30)) := by
  obtain ⟨F, hF, hlatF⟩ := exists_of_mem ((mem_e8e8 _).mp (h.u_mem t)).1
  obtain ⟨G, hG, hlatG⟩ := exists_of_mem ((mem_e8e8 _).mp (h.u_mem t)).2
  have hu : u t = vec16 (F, G) := Prod.ext hF hG
  have hstd := orth_lists true F G (by rw [← hu]; exact h.u_orth t)
  have h6 := shape6 true F G hstd
  have hev : ∀ i, (F i).natAbs % 2 = 0 := fun i => by
    rw [((isLatL_toL F).mp hlatF).1 i, h6.1]
    rfl
  have hdot : ∀ (b : List ℤ) (lb : b.length = 16) (q : ℤ),
      e8e8Form (vec16 (fn16 b)) (u t) = (q : ℚ) → dotI (toL F ++ toL G) b = 4 * q := by
    intro b lb q hq
    rw [hu, e8e8Form_comm, e8e8Form_pair F G b lb] at hq
    have h1 : (dotI (toL F ++ toL G) b : ℚ) = ((4 * q : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h1
  have hm : dotI (toL F ++ toL G) mL = 80 := by
    have h1 := hdot mL hmL 20 (by rw [h.m_u t]; norm_num)
    rw [h1]
    norm_num
  have hai : ∀ i, dotI (toL F ++ toL G) (r i) = 0 ∨ dotI (toL F ++ toL G) (r i) = 20 := by
    intro i
    rcases h.a_u i t with h0 | h5
    · left
      have h1 := hdot (r i) (hrl i) 0 (by rw [← ha i, h0]; norm_num)
      rw [h1]
      norm_num
    · right
      have h1 := hdot (r i) (hrl i) 5 (by rw [← ha i, h5]; norm_num)
      rw [h1]
      norm_num
  have hpat : [dotI (toL F ++ toL G) (r 0), dotI (toL F ++ toL G) (r 1),
      dotI (toL F ++ toL G) (r 2)] ∈ patterns := by
    rcases hai 0 with h0 | h0 <;> rcases hai 1 with h1 | h1 <;> rcases hai 2 with h2 | h2 <;>
      rw [h0, h1, h2] <;> decide
  obtain ⟨hr5, hr8⟩ := rowsJ_shape mL (r 0) (r 1) (r 2) hmL (hrl 0) (hrl 1) (hrl 2)
  have hchain := certChain_of _ hr5 hr8 cert hcert
  have hnormS : ∀ N : ℕ, e8e8Form (u t) (u t) = (N : ℚ) → sqI (toL F ++ toL G) = 4 * N := by
    intro N hN
    have h2 := e8e8Form_pair F G (toL F ++ toL G) rfl
    rw [fn16_append, ← hu, hN] at h2
    have h3 : (dotI (toL F ++ toL G) (toL F ++ toL G) : ℚ) = ((4 * N : ℕ) : ℚ) := by
      push_cast
      linarith
    have h4 : dotI (toL F ++ toL G) (toL F ++ toL G) = ((4 * N : ℕ) : ℤ) := by exact_mod_cast h3
    rw [← sqI_cast] at h4
    exact_mod_cast h4
  refine ⟨toL F ++ toL G, rfl, by rw [hu, fn16_append], ?_⟩
  rcases h.u_self t with h40 | h30
  · left
    refine ⟨h40, ?_⟩
    have hS : sqI (toL F ++ toL G) = 160 := by
      rw [hnormS 40 (by rw [h40]; norm_num)]
    obtain ⟨b, hb, hub⟩ := mem_batch mL (r 0) (r 1) (r 2) cert 160 splits40 _ hpat F G h6 hev
      hlatG hS hstd hm rfl rfl rfl hchain
    exact cand_of_bins _ _ _ _ cert 160 c40 splits40 bins40 hcover40 hbins40 b hb _ hub
  · right
    refine ⟨h30, ?_⟩
    have hS : sqI (toL F ++ toL G) = 120 := by
      rw [hnormS 30 (by rw [h30]; norm_num)]
    obtain ⟨b, hb, hub⟩ := mem_batch mL (r 0) (r 1) (r 2) cert 120 splits30 _ hpat F G h6 hev
      hlatG hS hstd hm rfl rfl rfl hchain
    exact cand_of_bins _ _ _ _ cert 120 c30 splits30 bins30 hcover30 hbins30 b hb _ hub

end SRG88O5O11.Census
