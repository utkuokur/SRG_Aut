import KovalSRG69.Det8.ZLemmas
import KovalSRG69.Det8.Bijection

/-!
# The reduction `u = 2z`

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Lemma 7.3 (`lem:2neigh`): a
configuration in an odd unimodular lattice `U` of rank 25, orthogonal to a root `t ∈ U`, lies in an odd unimodular
lattice `U'` containing `t` and `z = u/2` (`exists_half_host`).  If `⟨x, u⟩` is even for every `x ∈ U`, then
`u/2 ∈ U^# = U` and `U' = U`.  Otherwise `U' = U₀ + ℤ u/2` with `U₀ = {x ∈ U : ⟨x, u⟩ ∈ 2ℤ}` (`neighbour`), the
neighbour of `U` at `u/2`.

The neighbour construction is proved for any integral unimodular `U` and `u ∈ U` with `⟨u, u⟩ ∈ 4ℤ` and some
`x₁ ∈ U` with `⟨x₁, u⟩` odd: `U'` is integral (`neighbour_integral`, as `|u/2|² ∈ ℤ` and `⟨u/2, U₀⟩ ⊆ ℤ`), unimodular
(`neighbour_unimodular`: a vector `y` pairing integrally with `U'` lies in `U₀`, or `y − u/2` does, according to
the parity of `2⟨y, x₁⟩`; Kovaľ argues with `[U' : U₀] = 2`), odd if `⟨u, u⟩ ≡ 4 (mod 8)`,
finitely generated and of full rank, and it contains every `x ∈ U` with `⟨x, u⟩` even, in particular the vertices
(`⟨v_k, u⟩ = 4`) and `t` (`⟨t, u⟩ = 0`).

`exists_half_host` is stated for `OddUnimodular` lattices (`Bijection.lean`) and gives the hypotheses of
`HalfHost` (`ZLemmas.lean`) for `U'` and `z = u/2`; `exists_half_host_of_g8` starts from a lattice `N` of `G8` with
Lemma 7.1 (`exists_glue`: `U ⊇ N ⊕ ℤt` in `E × ℚ`).  Kovaľ continues: `(U', t)` is isometric to a catalogue pair
(Proposition 7.2), and the Weyl group moves `t` to the chosen root of its component; these steps are not part of
this file (`HalfHost.map` in `Transport.lean` moves the conclusion along an isometry).
-/

namespace KovalSRG69.Det8

open Finset Module
open LinearMap (BilinForm)
open IntegralLattices EvenExtension DiscriminantQuadratic ElementaryModels CyclicModels

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

section Neighbour

variable (B : BilinForm ℚ E) (U : Submodule ℤ E) (u : E)

/-- `U₀ = {x ∈ U : ⟨x, u⟩ ∈ 2ℤ}`. -/
def evenPair : Submodule ℤ E where
  carrier := {x | x ∈ U ∧ ∃ m : ℤ, B x u = 2 * m}
  add_mem' := by
    rintro x y ⟨hx, m, hm⟩ ⟨hy, n, hn⟩
    exact ⟨U.add_mem hx hy, m + n, by rw [map_add, LinearMap.add_apply, hm, hn]; push_cast; ring⟩
  zero_mem' := ⟨U.zero_mem, 0, by simp⟩
  smul_mem' := by
    rintro c x ⟨hx, m, hm⟩
    refine ⟨U.smul_mem c hx, c * m, ?_⟩
    rw [bilin_zsmul_left B, hm]
    push_cast
    ring

/-- The **neighbour** `U' = U₀ + ℤ u/2`. -/
def neighbour : Submodule ℤ E := extension (evenPair B U u) ((1 / 2 : ℚ) • u)

variable {B U u}

theorem evenPair_le_neighbour : evenPair B U u ≤ neighbour B U u := le_extension _ _

theorem mem_neighbour_of {x : E} (hx : x ∈ U) (hev : ∃ m : ℤ, B x u = 2 * m) : x ∈ neighbour B U u :=
  evenPair_le_neighbour ⟨hx, hev⟩

theorem half_mem_neighbour : (1 / 2 : ℚ) • u ∈ neighbour B U u := mem_extension _ _

theorem form_half_right (x : E) : B x ((1 / 2 : ℚ) • u) = B x u / 2 := by
  rw [map_smul, smul_eq_mul]; ring

theorem half_norm : B ((1 / 2 : ℚ) • u) ((1 / 2 : ℚ) • u) = B u u / 4 := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- **`U'` is integral** if `⟨u, u⟩ ∈ 4ℤ`. -/
theorem neighbour_integral (hsymm : B.IsSymm) (hint : U ≤ B.dualSubmodule U) (hu4 : ∃ n : ℤ, B u u = 4 * n) :
    neighbour B U u ≤ B.dualSubmodule (neighbour B U u) := by
  obtain ⟨n, hn⟩ := hu4
  apply extension_integral B hsymm
  · exact fun x hx y hy => hint hx.1 y hy.1
  · intro y hy
    obtain ⟨m, hm⟩ := hy.2
    refine mem_one_of_int m ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hsymm.eq u y, hm]
    ring
  · exact ⟨n, by rw [half_norm, hn]; ring⟩

/-- **`U'` is unimodular** if `U` is and some `x₁ ∈ U` pairs oddly with `u`. -/
theorem neighbour_unimodular (hsymm : B.IsSymm) (hint : U ≤ B.dualSubmodule U)
    (huni : B.dualSubmodule U ≤ U) (hu : u ∈ U) (hu4 : ∃ n : ℤ, B u u = 4 * n) {x₁ : E} (hx₁ : x₁ ∈ U)
    (hodd : ∃ m : ℤ, B x₁ u = 2 * m + 1) : B.dualSubmodule (neighbour B U u) ≤ neighbour B U u := by
  obtain ⟨m₁, hm₁⟩ := hodd
  -- a vector pairing integrally with `U'` and with `x₁` lies in `U₀`
  have step : ∀ y ∈ B.dualSubmodule (neighbour B U u), (∃ n : ℤ, B y x₁ = n) → y ∈ evenPair B U u := by
    rintro y hy ⟨n₁, hn₁⟩
    have hpair : ∀ x ∈ neighbour B U u, ∃ n : ℤ, B y x = n := fun x hx => int_of_mem_one (hy x hx)
    have hyU : y ∈ U := by
      apply huni
      intro x hx
      obtain ⟨e, he⟩ := int_of_mem_one (hint hx u hu)
      rcases Int.even_or_odd e with ⟨m, hm⟩ | ⟨m, hm⟩
      · obtain ⟨n, hn⟩ := hpair x (mem_neighbour_of hx ⟨m, by rw [he, hm]; push_cast; ring⟩)
        exact mem_one_of_int n hn
      · have hmem : x - x₁ ∈ evenPair B U u :=
          ⟨U.sub_mem hx hx₁, m - m₁, by rw [map_sub, LinearMap.sub_apply, he, hm₁, hm]; push_cast; ring⟩
        obtain ⟨n, hn⟩ := hpair _ (evenPair_le_neighbour hmem)
        refine mem_one_of_int (n + n₁) ?_
        rw [map_sub] at hn
        push_cast
        linarith
    obtain ⟨n, hn⟩ := hpair _ half_mem_neighbour
    refine ⟨hyU, n, ?_⟩
    rw [form_half_right] at hn
    linarith
  intro y hy
  have h2x : x₁ + x₁ ∈ neighbour B U u :=
    mem_neighbour_of (U.add_mem hx₁ hx₁) ⟨2 * m₁ + 1, by rw [map_add, LinearMap.add_apply, hm₁]; push_cast; ring⟩
  obtain ⟨m, hm⟩ := int_of_mem_one (hy _ h2x)
  rw [map_add] at hm
  rcases Int.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine evenPair_le_neighbour (step y hy ⟨j, ?_⟩)
    rw [hj] at hm
    push_cast at hm
    linarith
  · have hy' : y - (1 / 2 : ℚ) • u ∈ B.dualSubmodule (neighbour B U u) :=
      (B.dualSubmodule _).sub_mem hy (neighbour_integral hsymm hint hu4 half_mem_neighbour)
    have hyx : B y x₁ = j + 1 / 2 := by
      rw [hj] at hm
      push_cast at hm
      linarith
    have hstep := step _ hy' ⟨j - m₁, by
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hsymm.eq u x₁, hm₁, hyx]
      push_cast
      ring⟩
    have := (neighbour B U u).add_mem (evenPair_le_neighbour hstep) half_mem_neighbour
    rwa [sub_add_cancel] at this

theorem neighbour_fg (hfg : U.FG) : (neighbour B U u).FG := by
  apply Submodule.FG.of_le (hfg.sup (Submodule.fg_span_singleton ((1 / 2 : ℚ) • u)))
  rw [neighbour, extension, Submodule.span_union, Submodule.span_eq]
  exact sup_le_sup_right (fun y hy => hy.1) _

theorem neighbour_span (hint : U ≤ B.dualSubmodule U) (hu : u ∈ U)
    (hspan : Submodule.span ℚ (U : Set E) = ⊤) : Submodule.span ℚ (neighbour B U u : Set E) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  intro y hy
  have h2 : y + y ∈ neighbour B U u := by
    refine mem_neighbour_of (U.add_mem hy hy) ?_
    obtain ⟨e, he⟩ := int_of_mem_one (hint hy u hu)
    exact ⟨e, by rw [map_add, LinearMap.add_apply, he]; ring⟩
  have : y = (1 / 2 : ℚ) • (y + y) := by rw [← two_smul ℚ y, smul_smul]; norm_num
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h2)

end Neighbour

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {B : BilinForm ℚ E} {v : V → E}

/-- `z = u/2` is orthogonal to every vector orthogonal to the vertices. -/
theorem half_u_orth (H : SpaceConfig B Γ v) {t : E} (htv : ∀ k, B (v k) t = 0) : B ((1 / 2 : ℚ) • uOf v) t = 0 := by
  have e := sum_coord B v t
  simp only [fun k => (H.comm t (v k)).trans (htv k), sum_const_zero] at e
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, H.comm, (by linarith : B t (uOf v) = 0), mul_zero]

/-- **Lemma 7.3 (`lem:2neigh`)**: a configuration in an odd unimodular lattice `U` (`OddUnimodular`, as in
Lemma 7.1, `exists_glue`), orthogonal to a vector `t ∈ U`, lies in an odd unimodular lattice `U'` of the same rank
which contains `t` and `z = u/2`: `U' = U` if `⟨x, u⟩` is even on `U`, else the neighbour `U₀ + ℤ u/2`.  The
conclusion `HalfHost B Γ v U' z` is the setting of `ZLemmas.lean`; `z` is orthogonal to `t` (`half_u_orth`) and
has norm 3 (`HalfHost.z_z`). -/
theorem exists_half_host {n : ℕ} {U : Submodule ℤ E} (hU : OddUnimodular B U n) (hconf : IsConfiguration B U Γ v)
    {t : E} (ht : t ∈ U) (htv : ∀ k, B (v k) t = 0) :
    ∃ U' : Submodule ℤ E, OddUnimodular B U' n ∧ t ∈ U' ∧ HalfHost B Γ v U' ((1 / 2 : ℚ) • uOf v) := by
  have H := SpaceConfig.of_isConfiguration hconf hU.symm hU.pos
  have hv := hconf.2.1
  have hu := H.u_mem hv
  have hueq : uOf v = (2 : ℚ) • ((1 / 2 : ℚ) • uOf v) := by rw [smul_smul]; norm_num
  have htu : B t (uOf v) = 0 := by
    have e := half_u_orth H htv
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, H.comm] at e
    linarith
  by_cases hall : ∀ x ∈ U, ∃ m : ℤ, B x (uOf v) = 2 * m
  · -- `u/2 ∈ U^# = U`
    have hz : (1 / 2 : ℚ) • uOf v ∈ U := by
      apply hU.unimodular
      intro y hy
      obtain ⟨m, hm⟩ := hall y hy
      refine mem_one_of_int m ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, H.comm, hm]
      ring
    exact ⟨U, hU, ht, ⟨H, hU.integral, hv, hz, hueq⟩⟩
  · push Not at hall
    obtain ⟨x₁, hx₁, hne⟩ := hall
    obtain ⟨e, he⟩ := int_of_mem_one (hU.integral hx₁ _ hu)
    have hodd₁ : ∃ m : ℤ, B x₁ (uOf v) = 2 * m + 1 := by
      rcases Int.even_or_odd e with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact absurd (by rw [he, hm]; push_cast; ring) (hne m)
      · exact ⟨m, by rw [he, hm]; push_cast; ring⟩
    have hu4 : ∃ n : ℤ, B (uOf v) (uOf v) = 4 * n := ⟨3, by rw [H.u_u]; norm_num⟩
    have hint' := neighbour_integral H.symm hU.integral hu4
    refine ⟨neighbour B U (uOf v), ⟨hU.symm, hU.pos, hU.rank, neighbour_fg hU.fg,
      neighbour_span hU.integral hu hU.span, hint',
      neighbour_unimodular H.symm hU.integral hU.unimodular hu hu4 hx₁ hodd₁,
      ⟨_, half_mem_neighbour, 1, by rw [half_norm, H.u_u]; norm_num⟩⟩,
      mem_neighbour_of ht ⟨0, by rw [htu]; norm_num⟩, ⟨H, hint', fun k => ?_, half_mem_neighbour, hueq⟩⟩
    exact mem_neighbour_of (hv k) ⟨2, by rw [H.vertex_u]; norm_num⟩

/-- The configuration of a lattice `N ⊆ E` as a configuration in `E × ℚ` with the form `B ⊕ ⟨2⟩` of Lemma 7.1
(`sumForm`), orthogonal to `t = (0, 1)`. -/
theorem isConfiguration_inl {N : Submodule ℤ E} (hconf : IsConfiguration B N Γ v) {U : Submodule ℤ (E × ℚ)}
    (hNU : ∀ x ∈ N, ((x, 0) : E × ℚ) ∈ U) :
    IsConfiguration (sumForm B) U Γ (fun k => ((v k, 0) : E × ℚ)) ∧
      ∀ k, sumForm B ((v k, 0) : E × ℚ) ((0 : E), (1 : ℚ)) = 0 := by
  refine ⟨⟨hconf.1, fun k => hNU _ (hconf.2.1 k), fun k l => ?_⟩, fun k => ?_⟩
  · rw [sumForm_inl]; exact hconf.2.2 k l
  · rw [sumForm_apply]; simp

/-- **Lemma 7.3 (`lem:2neigh`) up to the catalogue**: if a lattice `N` of `G8` contains a configuration, then the
configuration `(v_k, 0)` of `E × ℚ` (with the form `B ⊕ ⟨2⟩` of Lemma 7.1, `exists_glue`) is orthogonal to the root
`t = (0, 1)` and lies, with `t` and `z = u/2`, in an odd unimodular lattice `U'` of rank 25.  Kovaľ continues with
an isometry of `(U', t)` to a catalogue pair (Proposition 7.2), along which `HalfHost.map` (`Transport.lean`) moves
the conclusion. -/
theorem exists_half_host_of_g8 [FiniteDimensional ℚ E] {N : Submodule ℤ E} (hN : EvenLattice24 B N)
    (hq : Realizes (quadratic B hN.symm N hN.even) (pairNorm 3 0)) (hconf : IsConfiguration B N Γ v) :
    ∃ U' : Submodule ℤ (E × ℚ), OddUnimodular (sumForm B) U' 25 ∧ ((0 : E), (1 : ℚ)) ∈ U' ∧
      (∀ k, sumForm B ((v k, 0) : E × ℚ) ((0 : E), (1 : ℚ)) = 0) ∧
      HalfHost (sumForm B) Γ (fun k => ((v k, 0) : E × ℚ)) U'
        ((1 / 2 : ℚ) • uOf fun k => ((v k, 0) : E × ℚ)) := by
  obtain ⟨U, hU, hNU, ht, -⟩ := exists_glue hN hq
  obtain ⟨hconf', htv⟩ := isConfiguration_inl hconf hNU
  obtain ⟨U', hU', ht', hH⟩ := exists_half_host hU hconf' ht htv
  exact ⟨U', hU', ht', htv, hH⟩

end KovalSRG69.Det8
