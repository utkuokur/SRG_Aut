import SRG88O5O11.FixedPoints
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Standard form of an automorphism of prime order

An automorphism `σ` of prime order `p` of a graph on 88 vertices with `f` fixed vertices has
`m = (88 - f) / p` orbits of length `p`.  Choosing a base point in every orbit gives a bijection

  `e : Fin f ⊕ (Fin m × ZMod p) ≃ Fin 88`

under which `σ` fixes the first summand and is the shift `(t, a) ↦ (t, a + 1)` on the second
(`exists_equiv`).  It labels the vertices for the census of orbit matrices (`p = 5`, `f = 3`,
`m = 17`) and for the search of the prime 11 (`p = 11`, `f = 0`, `m = 8`, `StandardForm`).
-/

namespace SRG88O5O11.OrbitForm

open SimpleGraph

variable {G : SimpleGraph (Fin 88)} {p : ℕ}

/-- `act σ a x = σ^a x` for `a : ZMod p`. -/
def act (σ : G ≃g G) (a : ZMod p) (x : Fin 88) : Fin 88 := (σ ^ a.val) x

theorem act_zero (σ : G ≃g G) (x : Fin 88) : act σ (0 : ZMod p) x = x := by simp [act]

theorem act_one (σ : G ≃g G) (hp : p.Prime) (x : Fin 88) : act σ (1 : ZMod p) x = σ x := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  simp [act, ZMod.val_one]

theorem act_add {σ : G ≃g G} (hp : p.Prime) (hord : orderOf σ = p) (a b : ZMod p) (x : Fin 88) :
    act σ (a + b) x = act σ a (act σ b x) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hσp : σ ^ p = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  unfold act
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hσp, pow_add, RelIso.coe_mul, Function.comp_apply]

theorem act_adj (σ : G ≃g G) (c : ZMod p) {x y : Fin 88} :
    G.Adj (act σ c x) (act σ c y) ↔ G.Adj x y :=
  (σ ^ c.val).map_rel_iff

/-- The action is free on the moved vertices. -/
theorem act_eq_self {σ : G ≃g G} (hp : p.Prime) (hord : orderOf σ = p) {a : ZMod p} {x : Fin 88}
    (hx : σ x ≠ x) (h : act σ a x = x) : a = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj := pow_apply_injOn σ hp hord hx
  have ha : a.val ∈ (Finset.range p : Set ℕ) := by
    simpa using ZMod.val_lt a
  have h0 : (0 : ℕ) ∈ (Finset.range p : Set ℕ) := by simpa using hp.pos
  have hval : a.val = 0 := hinj ha h0 (by simpa [act] using h)
  exact (ZMod.val_eq_zero a).1 hval

/-- The moved vertices. -/
abbrev Moved (σ : G ≃g G) := {x : Fin 88 // σ x ≠ x}

/-- The action on the moved vertices. -/
def actM (σ : G ≃g G) (a : ZMod p) (x : Moved σ) : Moved σ :=
  ⟨act σ a x.val, pow_apply_moved σ x.property _⟩

theorem actM_zero (σ : G ≃g G) (x : Moved σ) : actM σ (0 : ZMod p) x = x :=
  Subtype.ext (act_zero σ x.val)

theorem actM_add {σ : G ≃g G} (hp : p.Prime) (hord : orderOf σ = p) (a b : ZMod p) (x : Moved σ) :
    actM σ (a + b) x = actM σ a (actM σ b x) :=
  Subtype.ext (act_add hp hord a b x.val)

/-- Two moved vertices are related if a power of `σ` maps one to the other. -/
def orbSetoid (σ : G ≃g G) (hp : p.Prime) (hord : orderOf σ = p) : Setoid (Moved σ) where
  r x y := ∃ a : ZMod p, actM σ a x = y
  iseqv :=
    ⟨fun x => ⟨0, actM_zero σ x⟩,
      fun {x y} ⟨a, h⟩ => ⟨-a, by rw [← h, ← actM_add hp hord, neg_add_cancel, actM_zero]⟩,
      fun {x y z} ⟨a, h⟩ ⟨b, h'⟩ => ⟨b + a, by rw [actM_add hp hord, h, h']⟩⟩

theorem orbSetoid_r {σ : G ≃g G} (hp : p.Prime) (hord : orderOf σ = p) (x y : Moved σ) :
    (orbSetoid σ hp hord).r x y ↔ ∃ a : ZMod p, actM σ a x = y := Iff.rfl

/-- `(q, a) ↦ σ^a (base q)`, with the base point of the orbit `q` chosen by `Quotient.out`. -/
noncomputable def orbMap (σ : G ≃g G) (hp : p.Prime) (hord : orderOf σ = p) :
    Quotient (orbSetoid σ hp hord) × ZMod p → Moved σ := fun q => actM σ q.2 q.1.out

theorem orbMap_bijective (σ : G ≃g G) (hp : p.Prime) (hord : orderOf σ = p) :
    Function.Bijective (orbMap σ hp hord) := by
  constructor
  · rintro ⟨q, a⟩ ⟨q', b⟩ h
    simp only [orbMap] at h
    have hq : q = q' := by
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      apply Quotient.sound
      refine (orbSetoid_r hp hord _ _).2 ⟨-b + a, ?_⟩
      rw [actM_add hp hord, h, ← actM_add hp hord, neg_add_cancel, actM_zero]
    subst hq
    have hab : -b + a = 0 := by
      apply act_eq_self hp hord q.out.property
      have h2 : actM σ (-b + a) q.out = q.out := by
        rw [actM_add hp hord, h, ← actM_add hp hord, neg_add_cancel, actM_zero]
      exact congrArg Subtype.val h2
    have hab' : a = b := (neg_add_eq_zero.1 hab).symm
    rw [hab']
  · intro x
    obtain ⟨a, ha⟩ := (orbSetoid_r hp hord _ _).1 (Quotient.mk_out (s := orbSetoid σ hp hord) x)
    exact ⟨(Quotient.mk (orbSetoid σ hp hord) x, a), ha⟩

/-- **Standard form.**  A bijection `Fin f ⊕ (Fin m × ZMod p) ≃ Fin 88` under which `σ` fixes the
`f` vertices of the first summand and shifts the second coordinate of the second. -/
theorem exists_equiv (σ : G ≃g G) (hp : p.Prime) (hord : orderOf σ = p) {f m : ℕ}
    (hphi : phi σ = f) (hcard : f + m * p = 88) :
    ∃ e : Fin f ⊕ (Fin m × ZMod p) ≃ Fin 88,
      (∀ i, σ (e (Sum.inl i)) = e (Sum.inl i)) ∧
      ∀ t a, σ (e (Sum.inr (t, a))) = e (Sum.inr (t, a + 1)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have hf := orbMap_bijective σ hp hord
  have hfix : Fintype.card {x : Fin 88 // σ x = x} = f := by
    rw [Fintype.card_subtype]
    exact hphi
  have hmoved : Fintype.card (Moved σ) = 88 - f := by
    have h := Fintype.card_subtype_compl (fun x : Fin 88 => σ x = x)
    rw [hfix, Fintype.card_fin] at h
    exact h
  have hcardQ : Fintype.card (Quotient (orbSetoid σ hp hord)) = m := by
    have h := Fintype.card_of_bijective hf
    rw [Fintype.card_prod, ZMod.card, hmoved] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by omega)
  obtain ⟨eQ⟩ : Nonempty (Fin m ≃ Quotient (orbSetoid σ hp hord)) :=
    ⟨(Fintype.equivFinOfCardEq hcardQ).symm⟩
  obtain ⟨eF⟩ : Nonempty (Fin f ≃ {x : Fin 88 // σ x = x}) :=
    ⟨(Fintype.equivFinOfCardEq hfix).symm⟩
  refine ⟨(Equiv.sumCongr eF ((Equiv.prodCongr eQ (Equiv.refl _)).trans
    (Equiv.ofBijective _ hf))).trans (Equiv.sumCompl (fun x : Fin 88 => σ x = x)), ?_, ?_⟩
  · intro i
    exact (eF i).property
  · intro t a
    change σ (act σ a (eQ t).out.val) = act σ (a + 1) (eQ t).out.val
    rw [← act_one σ hp, ← act_add hp hord, add_comm]

end SRG88O5O11.OrbitForm
