import SRG88O5O11.OrbitForm
import SRG88O5O11.BlockForm
import GraphCert.StronglyRegular

/-!
# Standard form of an automorphism of order 11

An automorphism `σ` of order 11 of a graph on 88 vertices without fixed vertices has 8 orbits of
length 11.  Choosing a base point in every orbit gives a bijection `Fin 8 × ZMod 11 ≃ Fin 88`,
`(i, a) ↦ σ^a (base i)`, under which `σ` is the shift `(i, a) ↦ (i, a + 1)`.  The graph, pulled
back along this bijection, is invariant under the shifts (`ShiftInvariant`) and has the same
parameters.

* `exists_equiv`: the bijection;
* `NoStandardGraph`: the statement left for the search — no shift-invariant strongly regular
  graph with parameters `(88, 27, 6, 9)` on `Fin 8 × ZMod 11`;
* `excludesStratum_eleven_zero`, `eleven_not_dvd_card_aut_of_noStandardGraph`: the reduction of
  `11 ∤ |Aut G|` to `NoStandardGraph`.
-/

namespace SRG88O5O11

open SimpleGraph

variable {G : SimpleGraph (Fin 88)}

/-! ### The standard form -/

/-- **Standard form.**  A bijection `Fin 8 × ZMod 11 ≃ Fin 88` under which the powers of `σ` are
the shifts of the second coordinate (`OrbitForm.exists_equiv` without fixed vertices). -/
theorem exists_equiv (σ : G ≃g G) (hord : orderOf σ = 11) (hphi : phi σ = 0) :
    ∃ e : Fin 8 × ZMod 11 ≃ Fin 88, ∀ i a c, e (i, a + c) = OrbitForm.act σ c (e (i, a)) := by
  obtain ⟨e, -, he⟩ := OrbitForm.exists_equiv σ (by decide : Nat.Prime 11) hord hphi
    (by norm_num : 0 + 8 * 11 = 88)
  refine ⟨(Equiv.emptySum (Fin 0) _).symm.trans e, fun i a c => ?_⟩
  have key : ∀ k : ℕ, e (Sum.inr (i, a + k)) = (σ ^ k) (e (Sum.inr (i, a))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, ← he, ih, pow_succ', RelIso.coe_mul, Function.comp_apply]
  simp only [Equiv.trans_apply, Equiv.emptySum_symm_apply]
  unfold OrbitForm.act
  rw [← key, ZMod.natCast_zmod_val]

/-! ### The reduction -/

/-- What the search has to establish: no strongly regular graph with parameters `(88, 27, 6, 9)`
on `Fin 8 × ZMod 11` is invariant under the shifts of the second coordinate. -/
def NoStandardGraph : Prop :=
  ∀ (H : SimpleGraph (Fin 8 × ZMod 11)) [DecidableRel H.Adj],
    ShiftInvariant H → H.IsSRGWith 88 27 6 9 → False

variable [DecidableRel G.Adj]

/-- An automorphism of order 11 without fixed vertices gives a graph in standard form. -/
theorem excludesStratum_eleven_zero (hno : NoStandardGraph) (hG : IsSRG88 G) :
    ExcludesStratum G 11 0 := by
  intro σ hord hphi
  obtain ⟨e, he⟩ := exists_equiv σ hord hphi
  classical
  refine hno (G.comap e.toEmbedding) ?_ ?_
  · intro i j a b c
    simp only [SimpleGraph.comap_adj, Equiv.coe_toEmbedding]
    rw [he, he]
    exact OrbitForm.act_adj σ c
  · exact GraphCert.isSRGWith_of_iso (SimpleGraph.Iso.comap e G).symm hG

/-- **Reduction of the prime 11 to the standard form.** -/
theorem eleven_not_dvd_card_aut_of_noStandardGraph (hno : NoStandardGraph) (hG : IsSRG88 G) :
    ¬ 11 ∣ Nat.card (G ≃g G) :=
  eleven_not_dvd_card_aut_of_excludes hG (excludesStratum_eleven_zero hno hG)

end SRG88O5O11
