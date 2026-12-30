import KovalSRG69.Det8.Neighbour
import KovalSRG69.Det8.Gram
import KovalSRG69.Det8.HostCheck
import KovalSRG69.Det8.Pool
import KovalSRG69.Det8.PoolData
import KovalSRG69.Catalogue.Completeness
import KovalSRG69.Catalogue.Orders
import KovalSRG69.Catalogue.InvRow

/-!
# The assembly of `NoG8Configuration` from the facts of the catalogue rows

A. Kovaľ, *There is no strongly regular graph with parameters (69, 20, 7, 5)*, Sections 7 and 8, the last step:
`noG8Configuration_of_facts : CatalogueFacts T → NoG8Configuration`.

**The glue** (Lemma 7.3 to the catalogue).  For `N ∈ G8` with a configuration, `exists_half_host_of_g8` gives an odd
unimodular `U' ⊆ E × ℚ` of rank 25 with `t = (0, 1)` and a host with `u = 2z` in `U'`.  If the rows `G_k` are
complete (`typeI_complete`), `U'` has coordinates `ψ : U' ≃ ℤ²⁵` with the Gram matrix of a row (`exists_row_coords`);
they extend to a linear isometry `φ : E × ℚ ≃ (ℚ²⁵, formG G_k)` mapping `U'` onto `latZ 25`
(`exists_isometry_of_coords`), and `HalfHost.map` moves the host there, with the root `ψ(t)`
(`exists_coord_host`, `exists_catalogue_host`).  The hosts file of the row moves `t` to a representative by
reflections (`orbit_rep` in `rowHostsOK`) and `z` to a candidate; every candidate is excluded or survives.

**The interface.**  `RowFacts G N lo f`: what the generated files prove for one row with Gram matrix `G`
(in the block files `G = R.gramAt 25` of the row data `R`):

* `posDef`, `typeI`: `RowData.gramAt_isTypeI` with `static_ok` of `RowNNN.lean` (`rowFacts_of_row`);
* `aut_le : |Aut G| ≤ N` (`N = autOrder k`): `aut_le` of `RowNNN.lean`;
* `aut_ge : lo ≤ |Aut G|`: `aut_ge` of `AutLowerNNN.lean` for the larger row of each of the 13 look-alike pairs,
  `lo = 0` otherwise;
* `inv : invFp G = f`: the fingerprint, from `prof0`, `prof1`, `prof2` of `RowNNN.lean` (`invFp_row`);
* `hosts : NoHalfHost G`: `no_host` of `HostsNNN.lean`; for the rows with surviving pools `no_host_of_unsat` of
  `PoolsNNN.lean` with the verdict on the formula of the row's class (`unsat_of_spec`); for the rows without roots
  (rows 0 and 1, no hosts file) `noHalfHost_of_no_root` from `prof1` of the row file.

`CatalogueFacts T`: `RowFacts` for every row `k`, with `N = autOrder k` and `(f, lo) = T[k]` (a table of the
final file), and the kernel check `sepB T`: for rows `i < j` the fingerprints differ, or the bounds
`lo ≤ |Aut| ≤ N` of the two rows are disjoint.  Then the rows are pairwise non-isometric (the fingerprint is an
isometry invariant, `invFp_iso`, and so is `|Aut|`), the mass formula makes them complete (`typeI_complete`,
`sum_inv_autOrder`), and the glue gives a host in some row, which `hosts` excludes.

**The fingerprint** `invFp G = Σ_q Σ_p N_q(p) · profW q p` (`q = 1, 2, 3`), where `N_q(p) = profCount G q K_q p` is
the number of vectors of norm `q` with profile `p` (keys `K_1 = K_2 = []`, `K_3 = keys3`, the keys of the row files)
and `profW` a fixed hash.  It is a function of the histograms of the row files (`invFp_row`: a sum over the
entries, if the profiles of each block are distinct, as `histOKr` checks), so the kernel computes it per row; the
final check compares 665 numbers.
-/

universe u

namespace KovalSRG69.Det8.Assembly

open Finset Module Matrix
open LinearMap (BilinForm)
open IntegralLattices EvenExtension DiscriminantQuadratic ElementaryModels CyclicModels
open KovalSRG69.Catalogue (Q Bf autGroup profCount autOrder autOrders RowData lget nget)
open KovalSRG69.Det8.Host

/-! ### Coordinates on the whole space -/

section Coords

variable {E' : Type*} [AddCommGroup E'] [Module ℚ E'] {B' : BilinForm ℚ E'} {U : Submodule ℤ E'} {n : ℕ}

theorem single_eq_ofInt (i : Fin n) : (Pi.single i (1 : ℚ) : Fin n → ℚ) = ofInt (Pi.single i 1) := by
  funext j
  by_cases h : j = i
  · subst h; simp [ofInt]
  · simp [ofInt, h]

/-- **Coordinates on the whole space.**  Coordinates `ψ : U ≃ ℤⁿ` of an odd unimodular lattice with
`B' x y = ψ(x)ᵀ G ψ(y)` extend to a linear isometry `φ : E' ≃ (ℚⁿ, formG G)` with `φ x = ψ x` on `U` (`φ` is the
coordinate map of the `ℚ`-basis `ψ⁻¹(e_i)`). -/
theorem exists_isometry_of_coords (hU : OddUnimodular B' U n) {G : Matrix (Fin n) (Fin n) ℤ}
    (ψ : U ≃ₗ[ℤ] (Fin n → ℤ)) (hψ : ∀ x y : U, B' x y = ((ψ x ⬝ᵥ G *ᵥ ψ y : ℤ) : ℚ)) :
    ∃ φ : E' ≃ₗ[ℚ] (Fin n → ℚ), (∀ x : U, φ x = ofInt (ψ x)) ∧ ∀ x y, formG G (φ x) (φ y) = B' x y := by
  classical
  set b : Module.Basis (Fin n) ℤ U := (Pi.basisFun ℤ (Fin n)).map ψ.symm with hb
  set bq : Module.Basis (Fin n) ℚ E' := GramBridge.qbasis hU b with hbq
  have hbq_apply : ∀ i, bq i = ((ψ.symm (Pi.single i 1) : U) : E') := fun i => by
    rw [hbq, GramBridge.qbasis_apply, hb, Module.Basis.map_apply, Pi.basisFun_apply]
  have hφb : ∀ i, bq.equivFun (bq i) = ofInt (Pi.single i 1) := fun i => by
    rw [← single_eq_ofInt]
    funext j
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨bq.equivFun, fun x => ?_, fun x y => ?_⟩
  · have e : x = ∑ i, (ψ x i) • ψ.symm (Pi.single i 1) := by
      apply ψ.injective
      rw [map_sum]
      simp only [map_smul, LinearEquiv.apply_symm_apply]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hx : (x : E') = ∑ i, ((ψ x i : ℤ) : ℚ) • bq i := by
      conv_lhs => rw [e]
      simp only [Submodule.coe_sum, Submodule.coe_smul, hbq_apply, Int.cast_smul_eq_zsmul]
    rw [hx, map_sum]
    simp only [map_smul, hφb]
    funext j
    simp [ofInt, Finset.sum_apply, Pi.single_apply]
  · have key : (formG G).compl₁₂ (bq.equivFun : E' →ₗ[ℚ] Fin n → ℚ) (bq.equivFun : E' →ₗ[ℚ] Fin n → ℚ) = B' := by
      refine LinearMap.ext_basis bq bq fun i j => ?_
      rw [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hφb, hφb, formG_ofInt, hbq_apply, hbq_apply, hψ,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rfl
    have := congrArg (fun F : BilinForm ℚ E' => F x y) key
    simpa using this

/-- **A host with `u = 2z` in a catalogue row.**  If every odd unimodular Gram matrix of rank 25 is isometric to a
row `G k`, a host with `u = 2z` in an odd unimodular lattice `U` of rank 25, orthogonal to a root `t ∈ U`, gives a
host with `u = 2z` in `(ℤ²⁵, G k)` (`latZ 25`, `formG (G k)`) orthogonal to a root `t₀` of `G k`. -/
theorem exists_coord_host (hU : OddUnimodular B' U 25) {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {w : V → E'} {z : E'} (H : HalfHost B' Γ w U z) {t : E'}
    (ht : t ∈ U) (htt : B' t t = 2) (htv : ∀ k, B' (w k) t = 0) {ι : Type*}
    (G : ι → Matrix (Fin 25) (Fin 25) ℤ)
    (hcomplete : ∀ H, SMSFormula.Statements.IsPosDefGram H → SMSFormula.Statements.IsTypeI H →
      ∃ k, SMSFormula.Statements.Isometric H (G k)) :
    ∃ (k : ι) (v : V → Fin 25 → ℚ) (z₀ : Fin 25 → ℚ) (t₀ : Fin 25 → ℤ),
      HalfHost (formG (G k)) Γ v (latZ 25) z₀ ∧ Q (G k) t₀ = 2 ∧ ∀ l, formG (G k) (v l) (ofInt t₀) = 0 := by
  obtain ⟨k, ψ, hψ⟩ := exists_row_coords G hcomplete hU
  obtain ⟨φ, hφU, hφ⟩ := exists_isometry_of_coords hU ψ hψ
  have hsymm : (formG (G k)).IsSymm := ⟨fun x y => by
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, hφ, hφ]
    exact hU.symm.eq _ _⟩
  have hpos : ∀ x, x ≠ 0 → 0 < formG (G k) x x := fun x hx => by
    rw [← φ.apply_symm_apply x, hφ]
    exact hU.pos _ fun h0 => hx (by rw [← φ.apply_symm_apply x, h0, map_zero])
  have Hm := H.map (φ : E' →ₗ[ℚ] Fin 25 → ℚ) (fun x y => hφ x y) hsymm hpos
  have hmap : U.map ((φ : E' →ₗ[ℚ] Fin 25 → ℚ).restrictScalars ℤ) = latZ 25 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ψ ⟨x, hx⟩, (hφU ⟨x, hx⟩).symm⟩
    · rintro ⟨a, rfl⟩
      refine ⟨_, (ψ.symm a).2, ?_⟩
      show φ (ψ.symm a : E') = ofInt a
      rw [hφU, LinearEquiv.apply_symm_apply]
  rw [hmap] at Hm
  refine ⟨k, _, _, ψ ⟨t, ht⟩, Hm, ?_, fun l => ?_⟩
  · have h := hψ ⟨t, ht⟩ ⟨t, ht⟩
    change B' t t = _ at h
    rw [htt] at h
    have h' : ((Q (G k) (ψ ⟨t, ht⟩) : ℤ) : ℚ) = 2 := h.symm
    exact_mod_cast h'
  · show formG (G k) (φ (w l)) (ofInt (ψ ⟨t, ht⟩)) = 0
    rw [← hφU, hφ]
    exact htv l

end Coords

/-- **Lemma 7.3 up to the catalogue, in coordinates**: if the rows `G k` are complete, a configuration in a lattice
`N` of `G8` gives a host with `u = 2z` in `(ℤ²⁵, G k)` for some row `k`, orthogonal to a root `t₀` of `G k`
(`exists_half_host_of_g8`, then `exists_coord_host` for `U' ⊆ E × ℚ`, `t = (0, 1)`). -/
theorem exists_catalogue_host {ι : Type*} (G : ι → Matrix (Fin 25) (Fin 25) ℤ)
    (hcomplete : ∀ H, SMSFormula.Statements.IsPosDefGram H → SMSFormula.Statements.IsTypeI H →
      ∃ k, SMSFormula.Statements.Isometric H (G k))
    {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E] {B : BilinForm ℚ E} {N : Submodule ℤ E}
    (hN : EvenLattice24 B N) (hq : Realizes (quadratic B hN.symm N hN.even) (pairNorm 3 0))
    {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {v : V → E}
    (hconf : IsConfiguration B N Γ v) :
    ∃ (k : ι) (v' : V → Fin 25 → ℚ) (z₀ : Fin 25 → ℚ) (t₀ : Fin 25 → ℤ),
      HalfHost (formG (G k)) Γ v' (latZ 25) z₀ ∧ Q (G k) t₀ = 2 ∧ ∀ l, formG (G k) (v' l) (ofInt t₀) = 0 := by
  obtain ⟨U', hU', ht', htv, hH⟩ := exists_half_host_of_g8 hN hq hconf
  exact exists_coord_host hU' hH ht' sumForm_root_root htv G hcomplete

/-! ### The hosts of a row -/

/-- **No host with `u = 2z` in a row**: no configuration with `u = 2z` lies in `(ℤ²⁵, G)` orthogonal to a root `t`
of `G`.  For a row without survivors this is `no_host` of `HostsNNN.lean`; with survivors, `no_host_of_unsat` of
`PoolsNNN.lean`. -/
def NoHalfHost (G : Matrix (Fin 25) (Fin 25) ℤ) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (v : V → Fin 25 → ℚ)
    (z : Fin 25 → ℚ) (t : Fin 25 → ℤ), HalfHost (formG G) Γ v (latZ 25) z → Q G t = 2 →
      (∀ k, formG G (v k) (ofInt t) = 0) → False

/-- **No host in a row without roots** (rows 0 and 1 of Borcherds' table): if the histogram of the vectors of norm 2
in the row file is empty (`prof1`, with the keys `R.invKeys 1 = []`), no `t` has `Q G t = 2`, so there is no host. -/
theorem noHalfHost_of_no_root {R : RowData} (hn : R.n = 25) {front : List (ℕ × ℕ)} {lcounts : List (List ℕ)}
    {kcounts : List (List (List (List ℕ)))} (hrow : R.RowOK front lcounts kcounts) (hc : 2 ≤ R.c)
    {K : List (ℤ × ℤ)} (hK : K = []) {h : List (List (List ℕ × ℕ))}
    (p1 : ∀ p, profCount R.G ((2 : ℕ) : ℤ) K p = (h.map fun H => (H.lookup p).getD 0).sum)
    (h0 : (h.map fun H => (H.lookup []).getD 0).sum = 0) : NoHalfHost.{u} (R.gramAt 25) := by
  subst hK
  have hno : ∀ t : Fin R.n → ℤ, Q R.G t ≠ 2 := by
    intro t ht
    have hfin : {x : Fin R.n → ℤ | Q R.G x = ((2 : ℕ) : ℤ) ∧ Catalogue.profile R.G [] x = []}.Finite :=
      (RowData.short_finite hrow.hs hrow.he).subset fun x hx => by
        have h2 : Q R.G x = 2 := by exact_mod_cast hx.1
        refine ⟨fun hx0 => ?_, ?_⟩
        · rw [hx0] at h2
          simp [Q] at h2
        · have hc' : (2 : ℤ) ≤ R.c := by exact_mod_cast hc
          omega
    have h1 : profCount R.G ((2 : ℕ) : ℤ) [] [] = 0 := (p1 []).trans h0
    rw [profCount, Set.ncard_eq_zero hfin] at h1
    have ht' : t ∈ {x : Fin R.n → ℤ | Q R.G x = ((2 : ℕ) : ℤ) ∧ Catalogue.profile R.G [] x = []} :=
      ⟨by exact_mod_cast ht, rfl⟩
    rw [h1] at ht'
    simp at ht'
  have e : (∀ t : Fin 25 → ℤ, Q (R.gramAt 25) t ≠ 2) = ∀ t : Fin R.n → ℤ, Q R.G t ≠ 2 :=
    R.gramAt_transport hn fun k G => ∀ t : Fin k → ℤ, Q G t ≠ 2
  intro _ _ _ _ _ _ _ t _ ht _
  exact e.mpr hno t ht

/-- **The verdict on the formula of one pool class** (`PoolData.lean`, `Pools.specs`) from the hypothesis that the six
formulas `Pools.formulas` of the main theorem are unsatisfiable. -/
theorem unsat_of_spec (hcnf : ∀ F ∈ PoolCNF.Pools.formulas, GraphCert.Sat.CNF.Unsat F) {s : String × PoolCNF.Spec}
    (hs : s ∈ PoolCNF.Pools.specs) : GraphCert.Sat.CNF.Unsat s.2.cnf :=
  hcnf _ (List.mem_map.2 ⟨s, hs, rfl⟩)

/-! ### The fingerprint -/

/-- The keys of the profiles of the vectors of norm 3 (`R.invKeys 2` of every row file): the numbers of vectors of
norm 2 with inner product 1 and 2, and of norm 1 with inner product 1. -/
def keys3 : List (ℤ × ℤ) := [(2, 1), (2, 2), (1, 1)]

/-- The weight of the profile `p` of a vector of norm `q` in the fingerprint: `(x³ mod (2⁶¹ − 1))³ mod (2⁸⁹ − 1)` for
the code `x = (…(1000003 · B + q + 1) · B + p₀ + 1)…` of `q :: p` in base `B = 4294967311` (a hash; fingerprints
are only compared, `sepB`).  In Python: `x = 1000003; for a in [q] + p: x = x * 4294967311 + a + 1`, then
`(x**3 % (2**61 - 1))**3 % (2**89 - 1)`.  One cube modulo one prime is not enough: it is a polynomial in each entry
of `p` modulo that prime, so its fourth differences vanish there, and rows 251 and 256, whose counts of the profiles
`(a, 0, 0)`, `a = 6, 8, …, 14`, differ by `48 · (1, −4, 6, −4, 1)`, had equal fingerprints; with the second modulus
only the 13 pairs of rows with equal histograms share a fingerprint. -/
def profW (q : ℕ) (p : List ℕ) : ℕ :=
  (((q :: p).foldl (fun h a => h * 4294967311 + a + 1) 1000003) ^ 3 % 2305843009213693951) ^ 3 %
    618970019642690137449562111

/-- **The fingerprint** of a Gram matrix: `Σ_p N_q(p) · profW q p` over the norms `q = 1, 2, 3`, where `N_q(p)` is
the number of vectors of norm `q` with profile `p` for the keys `[]` (`q = 1, 2`) and `keys3` (`q = 3`). -/
noncomputable def invFp {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : ℕ :=
  (∑ᶠ p, profCount G 1 [] p * profW 1 p) + (∑ᶠ p, profCount G 2 [] p * profW 2 p) +
    ∑ᶠ p, profCount G 3 keys3 p * profW 3 p

/-- The fingerprint is an isometry invariant. -/
theorem invFp_iso {n : ℕ} {G G' : Matrix (Fin n) (Fin n) ℤ} (h : SMSFormula.Statements.Isometric G G') :
    invFp G' = invFp G := by
  simp only [invFp, Catalogue.profCount_iso (Catalogue.isometric_iff_statements.2 h)]

/-- The value of a histogram (blocks of pairs `(profile, count)`, as in the row files) at the profile `p`. -/
def histVal (Hs : List (List (List ℕ × ℕ))) (p : List ℕ) : ℕ := (Hs.map fun H => (H.lookup p).getD 0).sum

/-- The weighted total `Σ count · w(profile)` of a histogram. -/
def histSum (Hs : List (List (List ℕ × ℕ))) (w : List ℕ → ℕ) : ℕ :=
  (Hs.map fun H => (H.map fun e => e.2 * w e.1).sum).sum

/-- A property of all blocks of a histogram from the property of the blocks by index (as the theorems `histsN` of
the row files state `histOKr`, which contains the distinctness of the profiles of a block). -/
theorem forall_mem_of_getD {Hs : List (List (List ℕ × ℕ))} {P : List (List ℕ × ℕ) → Prop}
    (h : ∀ k < Hs.length, P (Hs.getD k [])) : ∀ H ∈ Hs, P H := by
  intro H hH
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hH
  have := h k hk
  rwa [List.getD_eq_getElem _ _ hk] at this

theorem lookup_eq_none_of_not_mem {H : List (List ℕ × ℕ)} {p : List ℕ} (hp : p ∉ H.map Prod.fst) :
    H.lookup p = none := by
  rw [List.lookup_eq_none_iff]
  intro q hq
  have : p ≠ q.1 := fun h => hp (List.mem_map.2 ⟨q, hq, h.symm⟩)
  simpa using this

theorem finsum_lookup (H : List (List ℕ × ℕ)) (hH : (H.map Prod.fst).Nodup) (w : List ℕ → ℕ) :
    ∑ᶠ p, (H.lookup p).getD 0 * w p = (H.map fun e => e.2 * w e.1).sum := by
  induction H with
  | nil => simp
  | cons e H ih =>
    obtain ⟨a, c⟩ := e
    simp only [List.map_cons, List.nodup_cons] at hH
    obtain ⟨ha, hH⟩ := hH
    have hsplit : ∀ p, (((a, c) :: H).lookup p).getD 0 * w p =
        (if p = a then c * w a else 0) + (H.lookup p).getD 0 * w p := by
      intro p
      rw [List.lookup_cons]
      by_cases hpa : p = a
      · subst hpa
        simp [lookup_eq_none_of_not_mem ha]
      · have hb : (p == a) = false := by simpa using hpa
        simp [hb, hpa]
    have hf1 : Function.HasFiniteSupport fun p : List ℕ => if p = a then c * w a else 0 :=
      (Set.finite_singleton a).subset fun p hp => by
        by_contra h
        exact hp (by simp only [Set.mem_singleton_iff] at h; simp [h])
    have hf2 : Function.HasFiniteSupport fun p : List ℕ => (H.lookup p).getD 0 * w p :=
      (H.map Prod.fst).toFinset.finite_toSet.subset fun p hp => by
        by_contra h
        rw [Finset.mem_coe, List.mem_toFinset] at h
        exact hp (by simp [lookup_eq_none_of_not_mem h])
    rw [finsum_congr hsplit, finsum_add_distrib hf1 hf2, ih hH,
      finsum_eq_single _ a fun p hp => by simp [hp]]
    simp

theorem histVal_cons (H : List (List ℕ × ℕ)) (Hs : List (List (List ℕ × ℕ))) (p : List ℕ) :
    histVal (H :: Hs) p = (H.lookup p).getD 0 + histVal Hs p := by
  simp [histVal]

theorem finsum_histVal (Hs : List (List (List ℕ × ℕ))) (hnd : ∀ H ∈ Hs, (H.map Prod.fst).Nodup)
    (w : List ℕ → ℕ) : ∑ᶠ p, histVal Hs p * w p = histSum Hs w := by
  induction Hs with
  | nil => simp [histVal, histSum]
  | cons H Hs ih =>
    have hH := hnd H List.mem_cons_self
    have hHs : ∀ H' ∈ Hs, (H'.map Prod.fst).Nodup := fun H' h' => hnd H' (List.mem_cons_of_mem _ h')
    have hf1 : Function.HasFiniteSupport fun p : List ℕ => (H.lookup p).getD 0 * w p :=
      (H.map Prod.fst).toFinset.finite_toSet.subset fun p hp => by
        by_contra h
        rw [Finset.mem_coe, List.mem_toFinset] at h
        exact hp (by simp [lookup_eq_none_of_not_mem h])
    have hf2 : Function.HasFiniteSupport fun p : List ℕ => histVal Hs p * w p :=
      (Hs.flatMap fun H => H.map Prod.fst).toFinset.finite_toSet.subset fun p hp => by
        by_contra h
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap] at h
        push Not at h
        refine hp ?_
        have h0 : histVal Hs p = 0 := by
          unfold histVal
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨H', hH', rfl⟩ := List.mem_map.1 hx
          simp [lookup_eq_none_of_not_mem (h H' hH')]
        simp [h0]
    simp only [histVal_cons, add_mul]
    rw [finsum_add_distrib hf1 hf2, finsum_lookup H hH w, ih hHs]
    simp [histSum]

/-- **The fingerprint of a row** from the theorems `prof0`, `prof1`, `prof2` of its row file: `K₁`, `K₂`, `K₃` are
the keys `R.invKeys 0`, `R.invKeys 1`, `R.invKeys 2` of its invariant levels (`[]`, `[]`, `keys3`, by
`decide +kernel`), and the profiles of each block of the histograms are distinct (from `hists0`, `hists1`, `hists2`
of the row file and `forall_mem_of_getD`). -/
theorem invFp_row (R : RowData) (hn : R.n = 25) {K₁ K₂ K₃ : List (ℤ × ℤ)} {h1 h2 h3 : List (List (List ℕ × ℕ))}
    (hk : K₁ = [] ∧ K₂ = [] ∧ K₃ = keys3)
    (p1 : ∀ p, profCount R.G ((1 : ℕ) : ℤ) K₁ p = (h1.map fun H => (H.lookup p).getD 0).sum)
    (p2 : ∀ p, profCount R.G ((2 : ℕ) : ℤ) K₂ p = (h2.map fun H => (H.lookup p).getD 0).sum)
    (p3 : ∀ p, profCount R.G ((3 : ℕ) : ℤ) K₃ p = (h3.map fun H => (H.lookup p).getD 0).sum)
    (hnd1 : ∀ H ∈ h1, (H.map Prod.fst).Nodup) (hnd2 : ∀ H ∈ h2, (H.map Prod.fst).Nodup)
    (hnd3 : ∀ H ∈ h3, (H.map Prod.fst).Nodup) :
    invFp (R.gramAt 25) = histSum h1 (profW 1) + histSum h2 (profW 2) + histSum h3 (profW 3) := by
  obtain ⟨rfl, rfl, rfl⟩ := hk
  have e : ∀ (q : ℤ) (K : List (ℤ × ℤ)) (p : List ℕ), profCount (R.gramAt 25) q K p = profCount R.G q K p :=
    fun q K p => R.gramAt_transport hn fun _ G => profCount G q K p
  have e1 : ∀ p, profCount (R.gramAt 25) 1 [] p * profW 1 p = histVal h1 p * profW 1 p := fun p => by
    rw [e, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, p1]; rfl
  have e2 : ∀ p, profCount (R.gramAt 25) 2 [] p * profW 2 p = histVal h2 p * profW 2 p := fun p => by
    rw [e, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, p2]; rfl
  have e3 : ∀ p, profCount (R.gramAt 25) 3 keys3 p * profW 3 p = histVal h3 p * profW 3 p := fun p => by
    rw [e, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, p3]; rfl
  rw [invFp, finsum_congr e1, finsum_congr e2, finsum_congr e3, finsum_histVal h1 hnd1, finsum_histVal h2 hnd2,
    finsum_histVal h3 hnd3]

/-! ### The facts of a row and of the catalogue -/

/-- **The facts of one row** with Gram matrix `G` (`G = R.gramAt 25` of the row data `R`): positive definite and
odd unimodular, `lo ≤ |Aut G| ≤ N`, the fingerprint `f`, and no host with `u = 2z`. -/
structure RowFacts (G : Matrix (Fin 25) (Fin 25) ℤ) (N lo f : ℕ) : Prop where
  /-- `RowData.gramAt_isTypeI` with `static_ok` of the row file -/
  posDef : SMSFormula.Statements.IsPosDefGram G
  typeI : SMSFormula.Statements.IsTypeI G
  /-- `aut_le` of the row file -/
  aut_le : Nat.card (autGroup G) ≤ N
  /-- `aut_ge` of `AutLowerNNN.lean` (the larger row of a look-alike pair), else `lo = 0` -/
  aut_ge : lo ≤ Nat.card (autGroup G)
  /-- the fingerprint from `prof0`, `prof1`, `prof2` of the row file (`invFp_row`) -/
  inv : invFp G = f
  /-- `no_host`, or `hosts_ok` with the surviving pools (`noHalfHost_of_survivors`) -/
  hosts : NoHalfHost.{u} G

/-- **The facts of a row from its generated files**: `static_ok` (`R.staticB = true`), `d_n = 1` and an odd
diagonal entry (`decide +kernel`), `aut_le`, a lower bound, the fingerprint (`invFp_row`) and the hosts. -/
theorem rowFacts_of_row {R : RowData} (hn : R.n = 25) (hs : R.staticB = true) (hd : nget R.d R.n = 1)
    (hodd : ∃ i < R.n, lget R.gram i i % 2 = 1) {N lo f : ℕ} (hle : Nat.card (autGroup R.G) ≤ N)
    (hge : lo ≤ Nat.card (autGroup (R.gramAt 25))) (hf : invFp (R.gramAt 25) = f)
    (hhost : NoHalfHost.{u} (R.gramAt 25)) : RowFacts.{u} (R.gramAt 25) N lo f :=
  ⟨(RowData.gramAt_isTypeI hn (RowData.staticB_spec hs) hd hodd).1,
    (RowData.gramAt_isTypeI hn (RowData.staticB_spec hs) hd hodd).2, RowData.card_aut_gramAt_le hn hle, hge, hf,
    hhost⟩

/-- **The lower bound of a look-alike row** from `aut_ge` of `AutLowerNNN.lean`, stated for the Gram matrix
`toMat 25 gram` of that file (`Matrix.of fun i j => lget gram i j`), which is the matrix of the row file if the lists
agree (`R.gram = gram`, by `decide +kernel`). -/
theorem aut_ge_of_gram {R : RowData} {M : List (List ℤ)} (hM : R.gram = M) {lo N : ℕ} (hlo : lo ≤ N)
    (hge : N ≤ Nat.card (autGroup (Matrix.of fun i j : Fin 25 => lget M i j))) :
    lo ≤ Nat.card (autGroup (R.gramAt 25)) := by
  have e : R.gramAt 25 = Matrix.of fun i j : Fin 25 => lget M i j := by
    simp only [RowData.gramAt, hM]
  rw [e]
  exact hlo.trans hge

/-- The fingerprint of row `k` in the table `T` of the final file. -/
def fpOf (T : List (ℕ × ℕ)) (k : ℕ) : ℕ := (T.getD k (0, 0)).1

/-- The lower bound on `|Aut|` of row `k` in the table `T` (0 for most rows). -/
def loOf (T : List (ℕ × ℕ)) (k : ℕ) : ℕ := (T.getD k (0, 0)).2

/-- Two rows `((f, lo), N)` are told apart: different fingerprints, or disjoint bounds `lo ≤ |Aut| ≤ N`. -/
def Separated (a b : (ℕ × ℕ) × ℕ) : Prop := a.1.1 ≠ b.1.1 ∨ a.2 < b.1.2 ∨ b.2 < a.1.2

/-- `Separated` as a Boolean function (`Nat.beq`, `Nat.blt`: the kernel evaluates them on literals). -/
def sepPairB (a b : (ℕ × ℕ) × ℕ) : Bool := !(Nat.beq a.1.1 b.1.1) || Nat.blt a.2 b.1.2 || Nat.blt b.2 a.1.2

/-- `a` is separated from every entry of `l` (plain recursion for the kernel). -/
def allSepB (a : (ℕ × ℕ) × ℕ) (l : List ((ℕ × ℕ) × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun b _ ih => sepPairB a b && ih) l

/-- The entries of `l` are pairwise separated (plain recursion for the kernel). -/
def pairwiseSepB (l : List ((ℕ × ℕ) × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a l ih => allSepB a l && ih) l

/-- **The separation check** of the table `T` of `(fingerprint, lower bound)` of the 665 rows (with the orders
`autOrders` of Borcherds' table as the upper bounds), for `decide +kernel` (a test with 665 random fingerprints:
16 s, about 1 GB above the imports). -/
def sepB (T : List (ℕ × ℕ)) : Bool := Nat.beq T.length 665 && pairwiseSepB (T.zip autOrders)

theorem sepPairB_spec {a b : (ℕ × ℕ) × ℕ} (h : sepPairB a b = true) : Separated a b := by
  simp only [sepPairB, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  unfold Separated
  rcases h with (h | h) | h
  · exact Or.inl (Nat.ne_of_beq_eq_false h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem allSepB_spec {a : (ℕ × ℕ) × ℕ} : ∀ {l : List ((ℕ × ℕ) × ℕ)}, allSepB a l = true → ∀ b ∈ l, Separated a b
  | [], _ => by simp
  | b :: l, h => by
    have h' : (sepPairB a b && allSepB a l) = true := h
    rw [Bool.and_eq_true] at h'
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact sepPairB_spec h'.1
    · exact allSepB_spec h'.2 c hc

theorem pairwiseSepB_spec : ∀ {l : List ((ℕ × ℕ) × ℕ)}, pairwiseSepB l = true → l.Pairwise Separated
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    have h' : (allSepB a l && pairwiseSepB l) = true := h
    rw [Bool.and_eq_true] at h'
    exact List.pairwise_cons.2 ⟨allSepB_spec h'.1, pairwiseSepB_spec h'.2⟩

theorem sep_spec {T : List (ℕ × ℕ)} (h : sepB T = true) {i j : Fin 665} (hij : i ≠ j)
    (hfp : fpOf T i = fpOf T j) : autOrder i < loOf T j ∨ autOrder j < loOf T i := by
  simp only [sepB, Bool.and_eq_true] at h
  obtain ⟨hlen, hpw⟩ := h
  have hlen : T.length = 665 := Nat.eq_of_beq_eq_true hlen
  have hpw := pairwiseSepB_spec hpw
  have hlen' : (T.zip autOrders).length = 665 := by
    rw [List.length_zip, hlen, Catalogue.autOrders_length, min_self]
  rw [List.pairwise_iff_getElem] at hpw
  have hget : ∀ k : Fin 665, ∃ hk : k.1 < (T.zip autOrders).length,
      (T.zip autOrders)[k.1]'hk = ((fpOf T k, loOf T k), autOrder k) := by
    intro k
    have hk : k.1 < (T.zip autOrders).length := by rw [hlen']; exact k.2
    refine ⟨hk, ?_⟩
    have hkT : k.1 < T.length := by rw [hlen]; exact k.2
    have hkA : k.1 < autOrders.length := by rw [Catalogue.autOrders_length]; exact k.2
    rw [List.getElem_zip]
    simp only [fpOf, loOf, autOrder, List.getD_eq_getElem _ _ hkT, List.getD_eq_getElem _ _ hkA]
  obtain ⟨hi, ei⟩ := hget i
  obtain ⟨hj, ej⟩ := hget j
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have := hpw i j hi hj hlt
    rw [ei, ej] at this
    rcases this with h1 | h1 | h1
    · exact absurd hfp h1
    · exact Or.inl h1
    · exact Or.inr h1
  · have := hpw j i hj hi hlt
    rw [ei, ej] at this
    rcases this with h1 | h1 | h1
    · exact absurd hfp.symm h1
    · exact Or.inr h1
    · exact Or.inl h1

/-- **The facts of the catalogue**: for every row `k` of Borcherds' table a Gram matrix with `RowFacts`, with the
upper bound `autOrder k`, the lower bound `loOf T k` and the fingerprint `fpOf T k` of the table `T`, and the
separation check of `T`. -/
structure CatalogueFacts (T : List (ℕ × ℕ)) : Prop where
  rows : ∀ k : Fin 665, ∃ G : Matrix (Fin 25) (Fin 25) ℤ, RowFacts.{u} G (autOrder k) (loOf T k) (fpOf T k)
  sep : sepB T = true

/-- **Kovaľ, Sections 7 and 8, from the facts of the catalogue.**  The rows are pairwise non-isometric (fingerprints
and bounds on `|Aut|`, `sepB`), so the mass formula makes them complete (`typeI_complete`, `sum_inv_autOrder`); a
configuration in a lattice of `G8` gives a host with `u = 2z` in some row (`exists_catalogue_host`), which the
facts of that row exclude. -/
theorem noG8Configuration_of_facts {T : List (ℕ × ℕ)} (h : CatalogueFacts.{u} T) : NoG8Configuration.{u} := by
  choose G hG using h.rows
  have hinj : ∀ i j, SMSFormula.Statements.Isometric (G i) (G j) → i = j := by
    intro i j hij
    by_contra hne
    have hfp : fpOf T i = fpOf T j := by
      rw [← (hG i).inv, ← (hG j).inv]
      exact (invFp_iso hij).symm
    have hcard := Catalogue.natCard_autGroup_eq_of_isometric hij
    have hi1 := (hG i).aut_le
    have hi2 := (hG i).aut_ge
    have hj1 := (hG j).aut_le
    have hj2 := (hG j).aut_ge
    rcases sep_spec h.sep hne hfp with h1 | h1 <;> omega
  obtain ⟨hcomplete, -⟩ := Catalogue.typeI_complete G autOrder (fun k => ⟨(hG k).posDef, (hG k).typeI⟩) hinj
    (fun k => (hG k).aut_le) Catalogue.sum_inv_autOrder
  intro E _ _ _ B N hN hq V _ _ Γ _ v hconf
  obtain ⟨k, v', z₀, t₀, H, ht, htv⟩ := exists_catalogue_host G hcomplete hN hq hconf
  exact (hG k).hosts V Γ v' z₀ t₀ H ht htv

end KovalSRG69.Det8.Assembly
