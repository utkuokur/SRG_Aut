import SRG88O5O11.StructLagr
import SRG88O5O11.ConfSearchCore

/-!
# The patterns of the vertex vectors (graph side)

For a labelling of an automorphism `σ` of order 5 and orbits `s, t`, let `f d = [pt s 0 ~ pt t d]`.  By the
explicit trace form (`bE_wv_eq`), `b(w_{pt s 0}, w_{pt t e})` is `pairVal f e` (`s ≠ t`) or `selfVal f e`
(`s = t`), finite expressions in `f`.  Finite checks over all `f : ZMod 5 → Bool`: the pair patterns are the
allowed block patterns of size `|f|` (`pair_allowed`), the self patterns the allowed self patterns
(`self_allowed`, for `f 0 = false`, `f` symmetric, `|f| ∈ {0, 2}`).
-/

namespace SRG88O5O11.ConfGraph

open Finset SRG88O5O11.Census SRG88O5O11.Struct SRG88O5O11.ConfSearch

variable {G : SimpleGraph (Fin 88)}

variable [DecidableRel G.Adj] in
/-- **The trace form of two vertex vectors**, explicitly. -/
theorem bE_wv_eq (hG : IsSRG88 G) (σ : G ≃g G) (hσ5 : σ ^ 5 = 1) (x y : Fin 88) :
    bE σ hσ5 (wv σ hσ5 x) (wv σ hσ5 y) =
      (((5 * censusForm G y x - ∑ j ∈ range 5, censusForm G y ((σ ^ j) x)) -
        (censusForm G y x - censusForm G (σ y) x) - (censusForm G x y - censusForm G (σ x) y) : ℤ) : ℚ) := by
  have h1 := five_wv hG σ hσ5 x y
  have h2 := herm_wv hG σ hσ5 x y
  have h3 := herm_wv hG σ hσ5 y x
  rw [(B0_symm σ).eq (wv σ hσ5 y) (wv σ hσ5 x)] at h3
  have h4 : B0 σ (wv σ hσ5 x) ((zetaE σ hσ5).symm (wv σ hσ5 y)) =
      B0 σ (wv σ hσ5 y) (zetaE σ hσ5 (wv σ hσ5 x)) := by
    rw [B0_zeta_symm, (B0_symm σ).eq]
  rw [bE_apply, h4]
  push_cast at h1 h2 h3 ⊢
  linarith

/-! ### Finite patterns -/

def tq (b : Bool) : ℤ := if b then 0 else 1

/-- `b(w_{pt s 0}, w_{pt t e})` for `s ≠ t`. -/
def pairVal (f : ZMod 5 → Bool) (e : ZMod 5) : ℤ :=
  (5 * tq (f e) - (tq (f e) + tq (f (e - 1)) + tq (f (e - 2)) + tq (f (e - 3)) + tq (f (e - 4)))) -
    (tq (f e) - tq (f (e + 1))) - (tq (f e) - tq (f (e - 1)))

/-- The census form on one orbit. -/
def Tself (f : ZMod 5 → Bool) (a b : ZMod 5) : ℤ := if a = b then 4 else tq (f (b - a))

/-- `b(w_{pt t 0}, w_{pt t e})`. -/
def selfVal (f : ZMod 5 → Bool) (e : ZMod 5) : ℤ :=
  (5 * Tself f e 0 - (Tself f e 0 + Tself f e 1 + Tself f e 2 + Tself f e 3 + Tself f e 4)) -
    (Tself f e 0 - Tself f (e + 1) 0) - (Tself f 0 e - Tself f 1 e)

def cnt (f : ZMod 5 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) + (if f 3 then 1 else 0) +
    (if f 4 then 1 else 0)

theorem pair_allowed : ∀ f : ZMod 5 → Bool,
    (List.range 5).map (fun (e : ℕ) => pairVal f (e : ZMod 5)) ∈ allowed (cnt f) := by decide

theorem self_allowed : ∀ f : ZMod 5 → Bool, f 0 = false → (∀ d, f (-d) = f d) → (cnt f = 0 ∨ cnt f = 2) →
    ((List.range 5).map (fun (e : ℕ) => selfVal f (e : ZMod 5))).take 3 ∈ allowedSelf (cnt f) := by
  have key : ∀ f : ZMod 5 → Bool, (f 0 = false ∧ (∀ d, f (-d) = f d) ∧ (cnt f = 0 ∨ cnt f = 2)) →
      ((List.range 5).map (fun (e : ℕ) => selfVal f (e : ZMod 5))).take 3 ∈ allowedSelf (cnt f) := by
    decide
  exact fun f h0 hs hc => key f ⟨h0, hs, hc⟩

/-! ### The labelling -/

section Lab
variable {σ : G ≃g G} (L : Labelling σ)

theorem pow_pt (j : ℕ) (t : Fin 17) (a : ZMod 5) : (σ ^ j) (L.pt t a) = L.pt t (a + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ_apply, ih, L.apply_pt]; push_cast; ring_nf

theorem adj_shift (s t : Fin 17) (a b : ZMod 5) :
    G.Adj (L.pt s a) (L.pt t b) ↔ G.Adj (L.pt s 0) (L.pt t (b - a)) := by
  have h1 : L.pt s a = (σ ^ a.val) (L.pt s 0) := by rw [pow_pt]; simp
  have h2 : L.pt t b = (σ ^ a.val) (L.pt t (b - a)) := by rw [pow_pt]; simp
  rw [h1, h2]
  exact (σ ^ a.val).map_adj_iff

theorem pt_ne {s t : Fin 17} (hst : s ≠ t) (a b : ZMod 5) : L.pt s a ≠ L.pt t b := by
  intro h
  have := L.e.injective h
  simp only [Sum.inr.injEq, Prod.mk.injEq] at this
  exact hst this.1

theorem pt_eq_iff (t : Fin 17) (a b : ZMod 5) : L.pt t a = L.pt t b ↔ a = b :=
  (L.pt_injective t).eq_iff

variable [DecidableRel G.Adj]

/-- The adjacency pattern of `pt s 0` on the orbit `t`. -/
def fP (s t : Fin 17) (d : ZMod 5) : Bool := decide (G.Adj (L.pt s 0) (L.pt t d))

theorem cf_pt (s t : Fin 17) (a b : ZMod 5) :
    censusForm G (L.pt s a) (L.pt t b) =
      if L.pt s a = L.pt t b then 4 else tq (fP L s t (b - a)) := by
  have h3 : fP L s t (b - a) = decide (G.Adj (L.pt s a) (L.pt t b)) := by
    simp only [fP, decide_eq_decide]; exact (adj_shift L s t a b).symm
  rw [censusForm_apply, h3]
  by_cases h2 : G.Adj (L.pt s a) (L.pt t b) <;> simp [h2, tq]

theorem fP_swap (s t : Fin 17) (x : ZMod 5) : fP L t s x = fP L s t (-x) := by
  simp only [fP, decide_eq_decide]
  rw [G.adj_comm, adj_shift L s t x 0, zero_sub]

theorem bE_pair (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) {s t : Fin 17} (hst : s ≠ t) (e : ZMod 5) :
    bE σ hσ5 (wv σ hσ5 (L.pt s 0)) (wv σ hσ5 (L.pt t e)) = pairVal (fP L s t) e := by
  rw [bE_wv_eq hG σ hσ5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_pt, L.apply_pt, zero_add]
  rw [cf_pt, cf_pt, cf_pt, cf_pt, cf_pt, cf_pt, cf_pt, cf_pt, cf_pt]
  simp only [ite_eq_right (pt_ne L hst _ _), ite_eq_right (pt_ne L (Ne.symm hst) _ _), fP_swap L t s, neg_sub,
    zero_sub, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, pairVal]

theorem bE_self (hG : IsSRG88 G) (hσ5 : σ ^ 5 = 1) (t : Fin 17) (e : ZMod 5) :
    bE σ hσ5 (wv σ hσ5 (L.pt t 0)) (wv σ hσ5 (L.pt t e)) = selfVal (fP L t t) e := by
  rw [bE_wv_eq hG σ hσ5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_pt, L.apply_pt, zero_add]
  rw [cf_pt, cf_pt, cf_pt, cf_pt, cf_pt, cf_pt, cf_pt, cf_pt, cf_pt]
  simp only [pt_eq_iff, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, selfVal, Tself]

theorem fP_self_zero (t : Fin 17) : fP L t t 0 = false := by
  simp [fP]

theorem fP_self_neg (t : Fin 17) (d : ZMod 5) : fP L t t (-d) = fP L t t d := by
  rw [← fP_swap]

theorem nbrIn_cnt (s t : Fin 17) : nbrIn G (L.orbS t) (L.pt s 0) = cnt (fP L s t) := by
  unfold nbrIn Labelling.orbS
  rw [Finset.sum_image fun a _ b _ h => L.pt_injective t h]
  rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [cnt, fP, decide_eq_true_eq]
  ring

end Lab

end SRG88O5O11.ConfGraph
