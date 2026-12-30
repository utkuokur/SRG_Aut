import SRG88O5O11.ConfSearchAlg
import SRG88O5O11.RepCoords
import SRG88O5O11.ModelWord
import SRG88O5O11.ConfGraph
import SRG88O5O11.ConfSearchWit

/-!
# The vertex vectors in class coordinates (lattice side)

* `pat5_class`: for class coordinates `d` with N-coordinates `d K` (`K G Kᵀ = G_C`, `Z_C K = K Z`), the patterns
  of `ConfSearch` are the forms `(c G) · (c' Zᵉ)` in N-coordinates;
* `form_word`: a word `Lw` of letters preserving `G` and commuting with `Z` does not change these forms;
* `form_bE`: on `N`, `(ic x G) · (ic y Zᵉ) = b(x, ζᵉ y)`.
-/

namespace SRG88O5O11.ConfLink

open SRG88O5O11.ConfSearch SRG88O5O11.RepCoords SRG88O5O11.ModelLink SRG88O5O11.ModelCoords SRG88O5O11.ModelLagr
  SRG88O5O11.ModelWord SRG88O5O11.Struct IntegralLattices.EvenUnimodular SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.BlockGlue
open scoped Matrix

theorem V24_ofFn (d : Fin 24 → ℤ) : V24 (List.ofFn d) := by simp [V24]

theorem toF_ofFn (d : Fin 24 → ℤ) : toF (List.ofFn d) = d := by
  funext i
  simp only [toF, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

/-- **Class patterns in N-coordinates.** -/
theorem pat5_class (C : Cls) (hC : ClsOK C) (K G Z : Matrix (Fin 24) (Fin 24) ℤ) (hK : K * G * Kᵀ = toM C.G)
    (hZ : toM C.Z * K = K * Z) (d d' : Fin 24 → ℤ) :
    pat5 C (List.ofFn d) (List.ofFn d') =
      (List.range 5).map fun e => ((d ᵥ* K) ᵥ* G) ⬝ᵥ ((d' ᵥ* K) ᵥ* Z ^ e) := by
  rw [pat5_eq C hC _ _ (V24_ofFn d) (V24_ofFn d')]
  refine List.map_congr_left fun e _ => ?_
  rw [bil_eq C.G hC.wfG _ _ (V24_ofFn d) (zpow_V24 C hC _ (V24_ofFn d') e), toF_zpow C hC _ (V24_ofFn d') e,
    toF_ofFn, toF_ofFn]
  exact form_class K G (toM C.G) Z (toM C.Z) hK hZ d d' e

/-- **Words do not change the forms.** -/
theorem form_word (letter : ℕ → Matrix (Fin 24) (Fin 24) ℤ) (G Z : Matrix (Fin 24) (Fin 24) ℤ)
    (hG : ∀ k, letter k * G * (letter k)ᵀ = G) (hZ : ∀ k, letter k * Z = Z * letter k) (u : ℕ)
    (c c' : Fin 24 → ℤ) (e : ℕ) :
    ((c ᵥ* intWord letter 16 u) ᵥ* G) ⬝ᵥ ((c' ᵥ* intWord letter 16 u) ᵥ* Z ^ e) = (c ᵥ* G) ⬝ᵥ (c' ᵥ* Z ^ e) :=
  (form_class (intWord letter 16 u) G G Z Z (intWord_G letter G hG 16 u)
    (intWord_Z letter Z hZ 16 u).symm c c' e).symm

theorem cast_form (a b : Fin 24 → ℤ) (A B : Matrix (Fin 24) (Fin 24) ℤ) :
    ((((a ᵥ* A) ⬝ᵥ (b ᵥ* B) : ℤ)) : ℚ) =
      ((fun i => (a i : ℚ)) ᵥ* A.map (Int.cast : ℤ → ℚ)) ⬝ᵥ ((fun i => (b i : ℚ)) ᵥ* B.map (Int.cast : ℤ → ℚ)) := by
  simp [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul]

section
variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj] {σ : G ≃g G} {hσ5 : σ ^ 5 = 1}
  {N N₀ : Submodule ℤ (Esp σ)} {D : Data} (hD : D.OK)
  (hN₀ : PositiveEvenUnimodular (bE σ hσ5) N₀ 24) (hz₀ : IsZeta (bE σ hσ5) N₀ (zetaE σ hσ5))
  {r : Fin 6 → Esp σ} (hr : ∀ a, IsBlock (bE σ hσ5) N₀ (zetaE σ hσ5) (r a)) (ho : Orth (bE σ hσ5) (zetaE σ hσ5) r)
  (hNint : N ≤ (bE σ hσ5).dualSubmodule N) (hb : ∀ i, bv (zetaE σ hσ5) r D i ∈ N)
include hD hN₀ hz₀ hr ho

theorem cq_iter (y : Esp σ) (e : ℕ) :
    cq (bE σ hσ5) (zetaE σ hσ5) r D ((⇑(zetaE σ hσ5))^[e] y) =
      cq (bE σ hσ5) (zetaE σ hσ5) r D y ᵥ* D.Z.map (Int.cast : ℤ → ℚ) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply', cq_zeta hD hN₀ hz₀ hr ho, ih, Matrix.vecMul_vecMul, pow_succ]

include hNint hb in
/-- **The forms in N-coordinates are the trace form.** -/
theorem form_bE {x y : Esp σ} (hx : x ∈ N) (hy : y ∈ N) (e : ℕ) :
    ((((ic (bE σ hσ5) (zetaE σ hσ5) r D x ᵥ* D.G) ⬝ᵥ (ic (bE σ hσ5) (zetaE σ hσ5) r D y ᵥ* D.Z ^ e) : ℤ)) : ℚ) =
      bE σ hσ5 x ((⇑(zetaE σ hσ5))^[e] y) := by
  rw [B_vec hD hN₀ hz₀ hr ho, cq_iter hD hN₀ hz₀ hr ho, cq_icv hNint hb hx, cq_icv hNint hb hy, cast_form]
  congr 2
  exact Matrix.map_pow (f := Int.castRingHom ℚ) D.Z e

end

/-! ### The configuration -/

theorem cnt_neg : ∀ f : ZMod 5 → Bool, ConfGraph.cnt (fun x => f (-x)) = ConfGraph.cnt f := by decide

theorem qsym : ∀ c < 138, ∀ s t : Fin 17, Qof c s t = Qof c t s := by decide +kernel

theorem qdiag : ∀ c < 138, ∀ t : Fin 17, Qof c t t = 0 ∨ Qof c t t = 2 := by decide +kernel

theorem zeta_iter_wv {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj] (σ : G ≃g G) (hσ5 : σ ^ 5 = 1)
    (L : Census.Labelling σ) (t : Fin 17) (e : ℕ) :
    (⇑(zetaE σ hσ5))^[e] (wv σ hσ5 (L.pt t 0)) = wv σ hσ5 (L.pt t (e : ZMod 5)) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih, zeta_wv, L.apply_pt]
    push_cast; rfl

section
variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj] (hG : IsSRG88 G) {σ : G ≃g G} (hσ5 : σ ^ 5 = 1)
  {N N₀ : Submodule ℤ (Esp σ)} {D : Data} (hD : D.OK)
  (hN₀ : PositiveEvenUnimodular (bE σ hσ5) N₀ 24) (hz₀ : IsZeta (bE σ hσ5) N₀ (zetaE σ hσ5))
  {r : Fin 6 → Esp σ} (hr : ∀ a, IsBlock (bE σ hσ5) N₀ (zetaE σ hσ5) (r a)) (ho : Orth (bE σ hσ5) (zetaE σ hσ5) r)
  (hNint : N ≤ (bE σ hσ5).dualSubmodule N) (hb : ∀ i, bv (zetaE σ hσ5) r D i ∈ N)
  (hNζ : ∀ x ∈ N, zetaE σ hσ5 x ∈ N) (hL0N : L0 σ hσ5 ≤ N)
include hG hD hN₀ hz₀ hr ho hNint hb hNζ hL0N

/-- **The vertex vectors form a configuration in the class.** -/
theorem isConf_of (L : Census.Labelling σ) {c : ℕ} (hc : c < 138) {τ : Fin 17 ≃ Fin 17}
    (hU : ∀ t t' : Fin 17, t ≤ t' → nbrIn G (L.orbS (τ t')) (L.pt (τ t) 0) = Qof c t t')
    (letter : ℕ → Matrix (Fin 24) (Fin 24) ℤ) (hlG : ∀ k, letter k * D.G * (letter k)ᵀ = D.G)
    (hlZ : ∀ k, letter k * D.Z = D.Z * letter k) (u : ℕ) {rc : RepCert} {R : Fin 3 → Fin 6 → ZMod 5}
    {C : Cls} (hC : ClsOK C) (hrc : rc.OK D.PT R D.G D.Z C)
    (htr : ∀ x ∈ Lag σ hσ5 N, ∀ j, LagrChart.J ((fun i => (((ic (bE σ hσ5) (zetaE σ hσ5) r D x ᵥ*
      intWord letter 16 u) i : ℤ) : ZMod 5)) ᵥ* D.PT) (R j) = 0) :
    ∃ v : Fin 17 → List ℤ, IsConf C (Qof c) v := by
  set x : Fin 17 → Esp σ := fun t => wv σ hσ5 (L.pt (τ t) 0) with hx
  have hxL : ∀ t, x t ∈ Lag σ hσ5 N := fun t =>
    le_sup_left (a := L0 σ hσ5) (Submodule.subset_span ⟨_, rfl⟩)
  have hxN : ∀ t, x t ∈ N := fun t => Lag_le σ hσ5 N hL0N hNζ (hxL t)
  have hd : ∀ t, ∃ d : Fin 24 → ℤ,
      ic (bE σ hσ5) (zetaE σ hσ5) r D (x t) ᵥ* intWord letter 16 u = d ᵥ* (rc.U * rc.H) := fun t =>
    RepCert.coords hrc _ (htr _ (hxL t))
  choose d hdK using hd
  refine ⟨fun t => List.ofFn (d t), ?_⟩
  -- the patterns as trace forms
  have hpat : ∀ s t, pat5 C (List.ofFn (d s)) (List.ofFn (d t)) =
      (List.range 5).map fun e => (((ic (bE σ hσ5) (zetaE σ hσ5) r D (x s) ᵥ* D.G) ⬝ᵥ
        (ic (bE σ hσ5) (zetaE σ hσ5) r D (x t) ᵥ* D.Z ^ e) : ℤ)) := by
    intro s t
    rw [pat5_class C hC (rc.U * rc.H) D.G D.Z hrc.gram hrc.zeta, ← hdK, ← hdK]
    exact List.map_congr_left fun e _ => form_word letter D.G D.Z hlG hlZ u _ _ e
  have hval : ∀ s t (e : ℕ), (((ic (bE σ hσ5) (zetaE σ hσ5) r D (x s) ᵥ* D.G) ⬝ᵥ
      (ic (bE σ hσ5) (zetaE σ hσ5) r D (x t) ᵥ* D.Z ^ e) : ℤ) : ℚ) =
      bE σ hσ5 (wv σ hσ5 (L.pt (τ s) 0)) (wv σ hσ5 (L.pt (τ t) (e : ZMod 5))) := by
    intro s t e
    rw [form_bE hD hN₀ hz₀ hr ho hNint hb (hxN s) (hxN t), hx]
    simp only
    rw [zeta_iter_wv]
  refine ⟨fun t => ⟨List.length_ofFn, ?_⟩, fun s t hst => ?_⟩
  · -- self patterns
    have hτ : nbrIn G (L.orbS (τ t)) (L.pt (τ t) 0) = Qof c t t := hU t t le_rfl
    rw [ConfGraph.nbrIn_cnt] at hτ
    have hl : pat5 C (List.ofFn (d t)) (List.ofFn (d t)) =
        (List.range 5).map fun (e : ℕ) => ConfGraph.selfVal (ConfGraph.fP L (τ t) (τ t)) (e : ZMod 5) := by
      rw [hpat]
      refine List.map_congr_left fun e _ => ?_
      exact_mod_cast (hval t t e).trans (ConfGraph.bE_self L hG hσ5 (τ t) e)
    show (pat5 C (List.ofFn (d t)) (List.ofFn (d t))).take 3 ∈ allowedSelf (Qof c t t)
    rw [hl, ← hτ]
    exact ConfGraph.self_allowed _ (ConfGraph.fP_self_zero L _) (ConfGraph.fP_self_neg L _)
      (hτ ▸ qdiag c hc t)
  · -- pair patterns
    have hτ : τ s ≠ τ t := fun h => hst (τ.injective h)
    have hl : pat5 C (List.ofFn (d s)) (List.ofFn (d t)) =
        (List.range 5).map fun (e : ℕ) => ConfGraph.pairVal (ConfGraph.fP L (τ s) (τ t)) (e : ZMod 5) := by
      rw [hpat]
      refine List.map_congr_left fun e _ => ?_
      exact_mod_cast (hval s t e).trans (ConfGraph.bE_pair L hG hσ5 hτ e)
    have hq : ConfGraph.cnt (ConfGraph.fP L (τ s) (τ t)) = Qof c s t := by
      rcases le_or_gt s t with h | h
      · rw [← ConfGraph.nbrIn_cnt]; exact hU s t h
      · rw [qsym c hc s t, ← hU t s h.le, ConfGraph.nbrIn_cnt]
        have : ConfGraph.fP L (τ t) (τ s) = fun y => ConfGraph.fP L (τ s) (τ t) (-y) :=
          funext fun y => ConfGraph.fP_swap L _ _ y
        rw [this, cnt_neg]
    rw [hl, ← hq]
    exact ConfGraph.pair_allowed _

end

end SRG88O5O11.ConfLink
