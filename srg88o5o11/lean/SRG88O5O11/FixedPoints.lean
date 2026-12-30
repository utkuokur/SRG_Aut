import SRG88O5O11.Basic
import GraphCert.StronglyRegular
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.End
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Fixed vertices of an automorphism of prime order `p > 9`

Let `σ` be an automorphism of prime order `p > 9 = max(λ, μ)` of an `srg(88, 27, 6, 9)`.

* Two fixed vertices adjacent to a moved vertex `x` are adjacent to its whole orbit, `p` common
  neighbours, more than `λ` or `μ`: a moved vertex has at most one fixed neighbour
  (`fixed_neighbor_unique`).
* A fixed vertex `u` without moved neighbours and a moved vertex `x` are non-adjacent, so they have
  `μ = 9` common neighbours, all fixed neighbours of `x`: impossible.  So every fixed vertex has a
  moved neighbour, hence at least `p` of them (`exists_moved_neighbor`).
* Counting the edges between fixed and moved vertices: `p · phi σ ≤ 88 − phi σ`
  (`prime_mul_phi_add_phi_le`), and `p ≤ 27` as soon as a vertex is fixed
  (`prime_le_degree_of_fixed`).

With `phi σ ≡ 88 (mod p)` this leaves `p = 11, phi σ = 0` and `p = 17, phi σ = 3` (`order_cases`).
Consequences for the automorphism group, with no computation: a prime `p ≥ 11` other than `11` and
`17` does not divide its order (`prime_dvd_card_aut_cases`); `11` (resp. `17`) does not divide it
once the stratum "order 11, no fixed vertex" (resp. "order 17, three fixed vertices") is excluded.
(This is Behbahani's bound `phi < v / (p + 1)` for `p > max(λ, μ)`; no fixed-point bound from
positive semidefiniteness is needed for these primes.)
-/

namespace SRG88O5O11

open SimpleGraph Equiv

variable {G : SimpleGraph (Fin 88)}

/-! ### Powers of an automorphism -/

/-- A power of an automorphism fixes what the automorphism fixes. -/
theorem pow_apply_eq_self (σ : G ≃g G) {u : Fin 88} (hu : σ u = u) (i : ℕ) : (σ ^ i) u = u := by
  induction i with
  | zero => simp
  | succ n ih => rw [pow_succ, RelIso.coe_mul, Function.comp_apply, hu, ih]

/-- An automorphism commutes with its powers on vertices. -/
theorem apply_pow_apply (σ : G ≃g G) (i : ℕ) (x : Fin 88) : σ ((σ ^ i) x) = (σ ^ i) (σ x) := by
  have h := congrArg (fun τ : G ≃g G => τ x) (Commute.self_pow σ i).eq
  simpa only [RelIso.coe_mul, Function.comp_apply] using h

/-- The images of a moved vertex under the powers of `σ` are moved. -/
theorem pow_apply_moved (σ : G ≃g G) {x : Fin 88} (hx : σ x ≠ x) (i : ℕ) :
    σ ((σ ^ i) x) ≠ (σ ^ i) x := by
  rw [apply_pow_apply]
  exact fun h => hx ((σ ^ i).injective h)

/-- A fixed vertex adjacent to `x` is adjacent to every `σ^i x`. -/
theorem adj_pow_apply (σ : G ≃g G) {u x : Fin 88} (hu : σ u = u) (h : G.Adj u x) (i : ℕ) :
    G.Adj u ((σ ^ i) x) := by
  have h' := ((σ ^ i).map_rel_iff (a := u) (b := x)).2 h
  rwa [pow_apply_eq_self σ hu i] at h'

/-- The points `σ^i x`, `i < p`, are distinct when `x` is moved and `σ` has prime order `p`. -/
theorem pow_apply_injOn (σ : G ≃g G) {p : ℕ} (hp : p.Prime) (hord : orderOf σ = p) {x : Fin 88}
    (hx : σ x ≠ x) : Set.InjOn (fun i : ℕ => (σ ^ i) x) (Finset.range p : Set ℕ) := by
  have key : ∀ i j, i < j → j < p → (σ ^ i) x = (σ ^ j) x → False := by
    intro i j hij hj h
    have hd : (σ ^ (j - i)) x = x := by
      have hsplit : σ ^ j = σ ^ i * σ ^ (j - i) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit, RelIso.coe_mul, Function.comp_apply] at h
      exact ((σ ^ i).injective h).symm
    have hcop : Nat.Coprime (j - i) p :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
    have h1 : (σ ^ ((j - i) * t)) x = x := by
      rw [pow_mul]; exact pow_apply_eq_self (σ ^ (j - i)) hd t
    have h2 : σ ^ ((j - i) * t) = σ := by
      rw [← pow_mod_orderOf, hord, ht, pow_one]
    rw [h2] at h1
    exact hx h1
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj hij).elim
  · exact h
  · exact (key j i h hi hij.symm).elim

/-- The orbit of `x` under `σ`, as the finset of the first `p` images. -/
abbrev orb (σ : G ≃g G) (p : ℕ) (x : Fin 88) : Finset (Fin 88) :=
  (Finset.range p).image fun i : ℕ => (σ ^ i) x

theorem card_orb (σ : G ≃g G) {p : ℕ} (hp : p.Prime) (hord : orderOf σ = p) {x : Fin 88}
    (hx : σ x ≠ x) : (orb σ p x).card = p := by
  rw [Finset.card_image_of_injOn (pow_apply_injOn σ hp hord hx), Finset.card_range]

/-- An automorphism of prime order moves some vertex. -/
theorem exists_moved (σ : G ≃g G) {p : ℕ} (hp : p.Prime) (hord : orderOf σ = p) :
    ∃ x, σ x ≠ x := by
  by_contra hall
  push Not at hall
  have h1 : σ = 1 := RelIso.ext fun v => by rw [RelIso.one_apply]; exact hall v
  rw [h1, orderOf_one] at hord
  exact hp.one_lt.ne hord

/-! ### The counting argument -/

section Counting

variable [DecidableRel G.Adj]

/-- A moved vertex has at most one fixed neighbour. -/
theorem fixed_neighbor_unique (hG : IsSRG88 G) (σ : G ≃g G) {p : ℕ} (hp : p.Prime) (h9 : 9 < p)
    (hord : orderOf σ = p) {x u v : Fin 88} (hx : σ x ≠ x) (hu : σ u = u) (hv : σ v = v)
    (hux : G.Adj u x) (hvx : G.Adj v x) : u = v := by
  by_contra hne
  have hsub : orb σ p x ⊆ (G.commonNeighbors u v).toFinset := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
    exact ⟨adj_pow_apply σ hu hux i, adj_pow_apply σ hv hvx i⟩
  have h1 := Finset.card_le_card hsub
  rw [card_orb σ hp hord hx, Set.toFinset_card] at h1
  have h2 := (GraphCert.card_commonNeighbors_le_max hG hne).trans (by decide : max 6 9 ≤ 9)
  omega

/-- Every fixed vertex has a moved neighbour. -/
theorem exists_moved_neighbor (hG : IsSRG88 G) (σ : G ≃g G) {p : ℕ} (hp : p.Prime) (h9 : 9 < p)
    (hord : orderOf σ = p) {u : Fin 88} (hu : σ u = u) : ∃ x, G.Adj u x ∧ σ x ≠ x := by
  obtain ⟨x0, hx0⟩ := exists_moved σ hp hord
  by_contra hno
  push Not at hno
  have hne : u ≠ x0 := by
    rintro rfl
    exact hx0 hu
  have hna : ¬ G.Adj u x0 := fun h => hx0 (hno x0 h)
  have hcard : Fintype.card (G.commonNeighbors u x0) = 9 := hG.of_not_adj hne hna
  have hlt : 1 < (G.commonNeighbors u x0).toFinset.card := by
    rw [Set.toFinset_card, hcard]; norm_num
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hlt
  rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors] at ha hb
  exact hab (fixed_neighbor_unique hG σ hp h9 hord hx0 (hno a ha.1) (hno b hb.1)
    ha.2.symm hb.2.symm)

/-- **Edge count between fixed and moved vertices:** `p · phi σ + phi σ ≤ 88`. -/
theorem prime_mul_phi_add_phi_le (hG : IsSRG88 G) (σ : G ≃g G) {p : ℕ} (hp : p.Prime) (h9 : 9 < p)
    (hord : orderOf σ = p) : p * phi σ + phi σ ≤ 88 := by
  set F : Finset (Fin 88) := Finset.univ.filter fun v => σ v = v with hF
  set Mv : Finset (Fin 88) := Finset.univ.filter fun v => ¬ σ v = v with hMv
  have hphi : phi σ = F.card := rfl
  have hsum : F.card + Mv.card = 88 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 88)))
      (fun v => σ v = v)
    simpa using h
  have hlow : ∀ u ∈ F, p ≤ (Mv.bipartiteAbove G.Adj u).card := by
    intro u hu
    have hu' : σ u = u := (Finset.mem_filter.1 hu).2
    obtain ⟨x, hux, hx⟩ := exists_moved_neighbor hG σ hp h9 hord hu'
    have hsub : orb σ p x ⊆ Mv.bipartiteAbove G.Adj u := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_bipartiteAbove]
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, pow_apply_moved σ hx i⟩,
        adj_pow_apply σ hu' hux i⟩
    calc p = (orb σ p x).card := (card_orb σ hp hord hx).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hup : ∀ x ∈ Mv, (F.bipartiteBelow G.Adj x).card ≤ 1 := by
    intro x hx
    have hx' : σ x ≠ x := (Finset.mem_filter.1 hx).2
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_bipartiteBelow] at ha hb
    exact fixed_neighbor_unique hG σ hp h9 hord hx' (Finset.mem_filter.1 ha.1).2
      (Finset.mem_filter.1 hb.1).2 ha.2 hb.2
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := Mv) G.Adj
  have h1 : F.card * p ≤ ∑ u ∈ F, (Mv.bipartiteAbove G.Adj u).card := by
    simpa using Finset.card_nsmul_le_sum F _ p hlow
  have h2 : ∑ x ∈ Mv, (F.bipartiteBelow G.Adj x).card ≤ Mv.card := by
    simpa using Finset.sum_le_card_nsmul Mv _ 1 hup
  rw [hphi]
  linarith

/-- If some vertex is fixed, its `p` moved neighbours fit into its degree: `p ≤ 27`. -/
theorem prime_le_degree_of_fixed (hG : IsSRG88 G) (σ : G ≃g G) {p : ℕ} (hp : p.Prime) (h9 : 9 < p)
    (hord : orderOf σ = p) (hpos : 0 < phi σ) : p ≤ 27 := by
  have hpos' : 0 < (Finset.univ.filter fun v : Fin 88 => σ v = v).card := hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos'
  have hu' : σ u = u := (Finset.mem_filter.1 hu).2
  obtain ⟨x, hux, hx⟩ := exists_moved_neighbor hG σ hp h9 hord hu'
  have hsub : orb σ p x ⊆ G.neighborFinset u := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    rw [SimpleGraph.mem_neighborFinset]
    exact adj_pow_apply σ hu' hux i
  have h1 := Finset.card_le_card hsub
  rw [card_orb σ hp hord hx, SimpleGraph.card_neighborFinset_eq_degree, hG.regular.degree_eq u] at h1
  exact h1

end Counting

/-! ### Arithmetic and consequences -/

/-- The arithmetic of the three constraints. -/
theorem order_arith (p f : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (h1 : p * f + f ≤ 88)
    (h2 : f % p = 88 % p) (h3 : 0 < f → p ≤ 27) : (p = 11 ∧ f = 0) ∨ (p = 17 ∧ f = 3) := by
  have hf : f ≤ 7 := by nlinarith
  rcases Nat.eq_zero_or_pos f with rfl | hpos
  · left
    refine ⟨?_, rfl⟩
    have hdvd : p ∣ 8 * 11 := Nat.dvd_of_mod_eq_zero (by simpa using h2.symm)
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).1 h
  · have hp27 := h3 hpos
    right
    interval_cases f <;> interval_cases p <;> first | omega | exact absurd hp (by decide)

variable [DecidableRel G.Adj]

/-- **An automorphism of prime order `p ≥ 11`** has order 11 and no fixed vertex, or order 17 and
three fixed vertices. -/
theorem order_cases (hG : IsSRG88 G) (σ : G ≃g G) {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p)
    (hord : orderOf σ = p) : (p = 11 ∧ phi σ = 0) ∨ (p = 17 ∧ phi σ = 3) := by
  have h9 : 9 < p := by omega
  have : Fact p.Prime := ⟨hp⟩
  have h2 : phi σ % p = 88 % p := phi_modEq p σ (perm_pow_of_orderOf_eq p σ hord)
  exact order_arith p (phi σ) hp h11 (prime_mul_phi_add_phi_le hG σ hp h9 hord) h2
    (prime_le_degree_of_fixed hG σ hp h9 hord)

/-- A prime `p ≥ 11` dividing the order of the automorphism group is 11, with an automorphism of
order 11 without fixed vertices, or 17, with one of order 17 fixing three vertices. -/
theorem prime_dvd_card_aut_cases (hG : IsSRG88 G) {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p)
    (h : p ∣ Nat.card (G ≃g G)) :
    (p = 11 ∧ ∃ σ : G ≃g G, orderOf σ = 11 ∧ phi σ = 0) ∨
      (p = 17 ∧ ∃ σ : G ≃g G, orderOf σ = 17 ∧ phi σ = 3) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hord⟩ := GraphCert.exists_graphAut_orderOf_eq_prime G p h
  rcases order_cases hG σ hp h11 hord with ⟨rfl, hphi⟩ | ⟨rfl, hphi⟩
  · exact Or.inl ⟨rfl, σ, hord, hphi⟩
  · exact Or.inr ⟨rfl, σ, hord, hphi⟩

/-- **The prime eleven:** it is enough to exclude the automorphisms of order 11 without fixed
vertices. -/
theorem eleven_not_dvd_card_aut_of_excludes (hG : IsSRG88 G) (h0 : ExcludesStratum G 11 0) :
    ¬ 11 ∣ Nat.card (G ≃g G) := by
  intro hdvd
  rcases prime_dvd_card_aut_cases hG (by decide : Nat.Prime 11) le_rfl hdvd with
    ⟨-, σ, hord, hphi⟩ | ⟨h, -⟩
  · exact h0 σ hord hphi
  · omega

end SRG88O5O11
