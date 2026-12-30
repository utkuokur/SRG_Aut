import SRG88K.Data.HypI
import SRG88O5O11.CensusLines
import SRG88O5O11.CensusCandI

/-!
# The census in `⟨6⟩ ⊕ E₈`: the twelve pieces of a case

For `m = (v₆, 4e₀)` and the fixed-vertex vectors `a_i = (0, vec2 (T i))` of a triple `T`:
`lines_of`: there is one of the 12 lines of `SRG88K.lines` such that every
orbit vector is the vector `cand16 c` of a candidate `c` of `candList cs` whose point
`ptL … (cand16 c)` is on that line (`OnPiece`).

So a case splits into 12 pieces of about 85 candidates.  The hyperbolic pairs of a case are data
checked by the kernel (`hypOK`; `hypIII_ok` for the third triple).
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

/-- `m = (v₆, 4e₀)` in doubled coordinates. -/
def mL : List ℤ := [0, 0, 0, 0, 0, 2, 2, -4, 8, 0, 0, 0, 0, 0, 0, 0]

/-- `(0, z)` in doubled coordinates. -/
def aL16 (z : List ℤ) : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0] ++ z

theorem vec16_mL : (v6, (4 : ℚ) • e 0) = vec16 (fn16 mL) := by
  have h : mL = toL ![0, 0, 0, 0, 0, 2, 2, -4] ++ toL ![8, 0, 0, 0, 0, 0, 0, 0] := rfl
  rw [h, fn16_append, vec16_apply]
  refine Prod.ext ?_ ?_
  · apply vec2_eq_of
    intro i
    fin_cases i <;> simp [v6_0, v6_1, v6_2, v6_3, v6_4, v6_5, v6_6, v6_7]
    norm_num
  · apply vec2_eq_of
    intro i
    fin_cases i <;> simp [e_apply]
    norm_num

theorem vec16_aL (z : List ℤ) (hz : z.length = 8) :
    ((0 : E 8), vec2 z) = vec16 (fn16 (aL16 z)) ∧ (aL16 z).length = 16 := by
  obtain ⟨G, rfl⟩ := exists_toL z hz
  have h : aL16 (toL G) = toL 0 ++ toL G := rfl
  rw [h, fn16_append, vec16_apply, vec2_toL_zero]
  exact ⟨rfl, rfl⟩

theorem vec16_cand (c : ℕ × ℕ × List ℤ) (hc : c.2.2.length = 8) :
    (((c.1 : ℚ) • v6, vec2 c.2.2) : E 8 × E 8) = vec16 (fn16 (cand16 c)) ∧
      (cand16 c).length = 16 := by
  obtain ⟨k, N, L⟩ := c
  obtain ⟨G, rfl⟩ := exists_toL L hc
  have h : cand16 (k, N, toL G) =
      toL ![0, 0, 0, 0, 0, ((2 * k : ℕ) : ℤ), ((2 * k : ℕ) : ℤ), -((4 * k : ℕ) : ℤ)] ++ toL G := rfl
  rw [h, fn16_append, vec16_apply]
  refine ⟨Prod.ext ?_ rfl, rfl⟩
  apply vec2_eq_of
  intro i
  fin_cases i <;> simp [v6_0, v6_1, v6_2, v6_3, v6_4, v6_5, v6_6, v6_7]
  ring

/-- Every orbit vector is a candidate of `candList cs` on the line `ln`. -/
def OnPiece (cs : List (ℕ × List ℤ)) (e1 e2 f1 f2 : List ℤ) (ln : Bool × (ℤ × ℤ))
    (u : Fin 17 → E 8 × E 8) : Prop :=
  ∀ t, ∃ c ∈ candList cs, onLine ln (ptL e1 e2 f1 f2 (cand16 c)) = true ∧
    u t = vec16 (fn16 (cand16 c)) ∧ (cand16 c).length = 16 ∧
    e8e8Form (u t) (u t) = (c.2.1 : ℚ)

/-- **The twelve pieces of a case** given by a triple `T`, tests `cs` and hyperbolic pairs. -/
theorem lines_of (cs : List (ℕ × List ℤ)) (T : Fin 3 → List ℤ) (hT : ∀ i, (T i).length = 8)
    (hcs : ∀ c ∈ cs, ∃ i, c.2 = T i ∧ ∀ x ∈ (T i).drop c.1, x = 0) (e1 e2 f1 f2 : List ℤ)
    (hok : hypOK false mL (aL16 (T 0)) (aL16 (T 1)) (aL16 (T 2)) e1 e2 f1 f2 = true)
    {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig false (v6, (4 : ℚ) • e 0) a u) (ha : ∀ i, a i = (0, vec2 (T i))) :
    ∃ ln ∈ lines, OnPiece cs e1 e2 f1 f2 ln u := by
  choose c hc hu hn hlen using fun t => cand_complete cs T hT hcs h ha t
  have hu16 : ∀ t, u t = vec16 (fn16 (cand16 (c t))) := fun t => by
    rw [hu t]
    exact (vec16_cand (c t) (hlen t)).1
  obtain ⟨ln, hln, hline⟩ := lines_cover h mL (fun i => aL16 (T i)) rfl
    (fun i => (vec16_aL (T i) (hT i)).2) vec16_mL
    (fun i => by rw [ha i]; exact (vec16_aL (T i) (hT i)).1) e1 e2 f1 f2 hok
    (fun t => cand16 (c t)) (fun t => (vec16_cand (c t) (hlen t)).2) hu16
  exact ⟨ln, hln, fun t => ⟨c t, hc t, hline t, hu16 t, (vec16_cand (c t) (hlen t)).2, hn t⟩⟩

theorem hypIII_ok : hypOK false mL (aL16 (tripleIII 0)) (aL16 (tripleIII 1)) (aL16 (tripleIII 2))
    hypIII.1 hypIII.2.1 hypIII.2.2.1 hypIII.2.2.2 = true := by
  decide +kernel

end SRG88O5O11.Census
