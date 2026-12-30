import GraphCert.Automorphism

/-!
# Automorphisms of prime order and their fixed vertices

An automorphism `σ` of a graph on a finite vertex type is classified by the number `phi σ` of its
fixed vertices:

* `perm σ` is the permutation of the vertices underlying `σ`;
* `card_filter_fixed_modEq`: a finite set mapped into itself by a permutation `π` with `π ^ p = 1`,
  `p` prime, has as many elements as fixed points, modulo `p`;
* `adjCount σ`: the number of vertices adjacent to their image;
* `phi_modEq_card`: if `σ ^ p = 1` for a prime `p`, then `phi σ ≡ |V| (mod p)`
  (`phi_modEq` is the same statement for the vertex type `Fin n`, the one of the encoders);
* `perm_pow_of_orderOf_eq`: an automorphism of order `p` satisfies `perm σ ^ p = 1`;
* `ExcludesStratum G p n` is the statement that no automorphism of `G` of order `p` has exactly `n`
  fixed vertices.  This is what a proof for one case, by hand or by a certificate, establishes.

Together with Cauchy's theorem (`exists_graphAut_orderOf_eq_prime`), the prime `p` does not divide
the order of the automorphism group as soon as every `n ≡ |V| (mod p)` is excluded.
-/

namespace GraphCert

open SimpleGraph Equiv

variable {V : Type*} {G : SimpleGraph V}

/-- The permutation of the vertices underlying a graph automorphism. -/
def perm (σ : G ≃g G) : Equiv.Perm V := σ.toEquiv

/-- An automorphism of order `p` satisfies `perm σ ^ p = 1`. -/
theorem perm_pow_of_orderOf_eq (p : ℕ) (σ : G ≃g G) (hord : orderOf σ = p) : perm σ ^ p = 1 := by
  have hσ : σ ^ p = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one σ
  have h := congrArg (autToPerm G) hσ
  rw [map_pow, map_one] at h
  exact h

variable [Fintype V] [DecidableEq V]

/-- `phi σ`: the number of vertices fixed by the automorphism `σ`. -/
def phi (σ : G ≃g G) : ℕ := ({v | σ v = v} : Finset V).card

omit [DecidableEq V] in
/-- `adjCount σ`: the number of vertices adjacent to their image under `σ`. -/
def adjCount [DecidableRel G.Adj] (σ : G ≃g G) : ℕ := ({v | G.Adj v (σ v)} : Finset V).card

omit [DecidableEq V] in
/-- Replacing an automorphism by its inverse does not change `adjCount`. -/
theorem adjCount_inv [DecidableRel G.Adj] (σ : G ≃g G) : adjCount σ⁻¹ = adjCount σ := by
  unfold adjCount
  apply Finset.card_bij (fun x _ => σ⁻¹ x)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [RelIso.apply_inv_self]
    exact hx.symm
  · intro a _ b _ h
    exact σ⁻¹.injective h
  · intro y hy
    refine ⟨σ y, ?_, RelIso.inv_apply_self σ y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [RelIso.inv_apply_self]
    exact hy.symm

omit [DecidableEq V] in
theorem adjCount_one [DecidableRel G.Adj] : adjCount (1 : G ≃g G) = 0 := by
  unfold adjCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  exact G.irrefl

/-- The fixed vertices of `σ` are exactly the complement of the support of its underlying
permutation. -/
lemma phi_eq_card_compl_support (σ : G ≃g G) : phi σ = (perm σ).supportᶜ.card := by
  unfold phi
  congr 1
  ext v
  simp [perm, Equiv.Perm.mem_support]

/-- **Fixed points in an invariant set.**  If `π ^ p = 1` for a prime `p` and `π` maps the finite
set `s` into itself, then `s` has as many elements as fixed points, modulo `p`. -/
theorem card_filter_fixed_modEq {α : Type*} [DecidableEq α] (π : Equiv.Perm α) {p : ℕ}
    (hp : p.Prime) (hπ : π ^ p = 1) (s : Finset α) (hs : ∀ a ∈ s, π a ∈ s) :
    (s.filter fun a ↦ π a = a).card ≡ s.card [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  -- `π` maps `s` onto itself
  have himg : s.image (fun a ↦ π a) = s :=
    Finset.eq_of_subset_of_card_le
      (fun b hb ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact hs a ha)
      (le_of_eq (Finset.card_image_of_injective s π.injective).symm)
  have hmem : ∀ a, π a ∈ s ↔ a ∈ s := by
    intro a
    refine ⟨fun h ↦ ?_, hs a⟩
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp (himg ▸ h)
    exact π.injective hba ▸ hb
  -- the restriction of `π` to `s`
  let τ : Equiv.Perm {a // a ∈ s} := π.subtypePerm hmem
  have hτ : τ ^ p = 1 := by
    ext a
    simp only [τ, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply, hπ,
      Equiv.Perm.coe_one, id]
  have h := Equiv.Perm.card_compl_support_modEq (p := p) (n := 1) (σ := τ) (by simpa using hτ)
  rw [Fintype.card_coe] at h
  have hcard : τ.supportᶜ.card = (s.filter fun a ↦ π a = a).card := by
    refine Finset.card_bij (fun a _ ↦ a.val) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at ha
      exact Finset.mem_filter.mpr ⟨a.2, congrArg Subtype.val ha⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨⟨b, hb.1⟩, ?_, rfl⟩
      rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]
      exact Subtype.ext hb.2
  rw [← hcard]
  exact h

/-- **The congruence for the number of fixed vertices.**  If `σ ^ p = 1` for a prime `p`, then
`phi σ ≡ |V| (mod p)`. -/
theorem phi_modEq_card (p : ℕ) [Fact p.Prime] (σ : G ≃g G) (hp : perm σ ^ p = 1) :
    phi σ ≡ Fintype.card V [MOD p] := by
  have h := card_filter_fixed_modEq (perm σ) Fact.out hp Finset.univ fun _ _ ↦ Finset.mem_univ _
  rw [Finset.card_univ] at h
  exact h

/-- The congruence for a graph on `Fin n`: if `σ ^ p = 1` for a prime `p`, then
`phi σ ≡ n (mod p)`. -/
theorem phi_modEq {n : ℕ} {G : SimpleGraph (Fin n)} (p : ℕ) [Fact p.Prime] (σ : G ≃g G)
    (hp : perm σ ^ p = 1) : phi σ ≡ n [MOD p] := by
  have h := phi_modEq_card p σ hp
  rwa [Fintype.card_fin] at h

/-- No automorphism of `G` of order `p` has exactly `fixed` fixed vertices. -/
def ExcludesStratum (G : SimpleGraph V) (p fixed : ℕ) : Prop :=
  ∀ σ : G ≃g G, orderOf σ = p → phi σ = fixed → False

end GraphCert
