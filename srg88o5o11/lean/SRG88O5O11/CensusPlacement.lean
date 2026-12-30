import SRG88O5O11.CensusRank16
import SRG88O5O11.NoE6
import SRG88O5O11.E6InE8
import IntegralLattices.GramModelProduct
import IntegralLattices.E8E8Automorphisms

/-!
# The placement of the census lattice: `E₈ ⊕ ⟨6⟩` or `A₂ ⊕ E₇`

Let `σ` be an automorphism of order 5 of a strongly regular graph with parameters `(88, 27, 6, 9)`
and `M` a maximal even overlattice of the census lattice whose discriminant group has no element of
order 5.  By `Census.identification`, `M × 0` and `0 × (E₆ ⊕ A₁)` lie in an even unimodular lattice
`Λ` of rank 16, which is `E₈ ⊕ E₈` or `D₁₆⁺`.

A *frame* (`Frame B Λ`) is a rational isometry of the space onto `ℚ⁸ × ℚ⁸` which carries `Λ` onto
`E₈ × E₈`.  For a frame `F` of the glued lattice, `rho F j` are the images of the seven basis vectors
of `E₆ ⊕ A₁` and `emb F` is the embedding of the space of the census lattice; the image of `M` is
orthogonal to the `rho F j` (`map_orth`).

* `not_d16`: `Λ` is not `D₁₆⁺` or its mirror image, because their roots are integer vectors
  (`NoE6.no_E6`).
* `exists_frame`: a lattice with the block Gram model of `E₈ ⊕ E₈` which spans its space has a frame
  (`exists_isometry_of_hasModel`).
* `exists_frame_stdE6`, `exists_frame_std`: there is a frame with `rho F k = (stdE6 k, 0)` for the six
  roots of `E₆` and with the seventh root at `(e₅ − e₆, 0)` or at `(0, e₀ + e₁)`.  The images are roots,
  each in one factor (`rho_side`); the six of `E₆` are connected, hence in the same factor (the first,
  after swapping), and are moved to `stdE6` by an automorphism (`E6InE8.exists_aut_chainE6`); the
  seventh is moved to `e₅ − e₆` in the first factor (`exists_aut_a1_in_orth_E6`) or to `e₀ + e₁` in
  the second (`exists_aut_root`).

In the first case the image of `M` is orthogonal to `stdE6` and to `e₅ − e₆` in the first factor (the
lattice `⟨6⟩ ⊕ E₈`), in the second to `stdE6` in the first factor and to `e₀ + e₁` in the second (the
lattice `A₂ ⊕ E₇`).
-/

namespace SRG88O5O11

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots
  IntegralLattices.IntegralGramCoordinates IntegralLattices.ThreeArmCartan
  IntegralLattices.DSimpleRoots IntegralLattices.LatticeProduct IntegralLattices.RootLatticeD
  IntegralLattices.E8Lattice IntegralLattices.E8Automorphisms IntegralLattices.E8Subsystems
  IntegralLattices.AmbientShortVectors IntegralLattices.RootOverlatticeTransport
  IntegralLattices.RootLatticeFinite
open E6InE8

/-! ### Rational isometries onto `E₈ ⊕ E₈` -/

/-- A rational isometry of a space with a lattice `Λ` onto `ℚ⁸ × ℚ⁸` carrying `Λ` onto
`E₈ × E₈`. -/
structure Frame {V : Type*} [AddCommGroup V] [Module ℚ V] (B : BilinForm ℚ V)
    (Λ : Submodule ℤ V) where
  map : V ≃ₗ[ℚ] E 8 × E 8
  iso : ∀ x y, e8e8Form (map x) (map y) = B x y
  mem : ∀ x, x ∈ Λ ↔ map x ∈ e8e8

namespace Frame

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V} {Λ : Submodule ℤ V}
  (F : Frame B Λ)

/-- Compose with an automorphism of `E₈ ⊕ E₈`. -/
def comp (φ : AutProd) : Frame B Λ where
  map := F.map.trans φ.1
  iso x y := (φ.isometry _ _).trans (F.iso x y)
  mem x := (F.mem x).trans (φ.mem_iff _).symm

/-- Compose with an automorphism of the first factor. -/
def left (φ : Aut8) : Frame B Λ := F.comp (AutProd.ofPair φ LatticeAut.refl)

/-- Compose with an automorphism of the second factor. -/
def right (φ : Aut8) : Frame B Λ := F.comp (AutProd.ofPair LatticeAut.refl φ)

/-- Exchange the two factors. -/
def swap : Frame B Λ := F.comp AutProd.swap

end Frame

/-- A lattice with the block Gram model of `E₈ ⊕ E₈` that spans its space has a frame. -/
theorem exists_frame {V : Type*} [AddCommGroup V] [Module ℚ V] {B : BilinForm ℚ V}
    {Λ : Submodule ℤ V} (hΛ : PositiveEvenUnimodular B Λ 16)
    (hmodel : HasModel B Λ (Matrix.fromBlocks (matrix ![1, 2, 4]) 0 0 (matrix ![1, 2, 4]))) :
    Nonempty (Frame B Λ) := by
  have h8 : HasModel e8e8Form e8e8 (Matrix.fromBlocks (matrix ![1, 2, 4]) 0 0 (matrix ![1, 2, 4])) :=
    hasModel_prod e8_hasModel e8_hasModel
  obtain ⟨Ψ, hiso, hmem⟩ := D16Overlattice.exists_isometry_of_hasModel B e8e8Form hmodel h8
    hΛ.1.span_eq_top (prod_span _ _ e8_isLattice.span_eq_top e8_isLattice.span_eq_top)
  exact ⟨⟨Ψ, hiso, hmem⟩⟩

/-! ### No `E₆` in `D₁₆⁺` -/

/-- The roots of `D₁₆⁺` and of its mirror image have integer coordinates. -/
theorem int_coords_of_root16 (x : E 16)
    (hx : x ∈ D16Overlattice.d16plus ∨ x ∈ D16Overlattice.d16minus)
    (hn : dotForm 16 x x = 2) : ∀ c, ∃ k : ℤ, x c = k := by
  rcases hx with hx | hx
  · exact (mem_dLattice_of_d16plus_root x hx hn).1
  · rw [D16Overlattice.mem_d16minus_iff 0] at hx
    exact ((SignedPerm.signedPerm_mem_dLattice_iff _ _ x).mp (mem_dLattice_of_d16plus_root _ hx
      (by rw [SignedPerm.signedPerm_isometry]; exact hn))).1

/-- **No `E₆` chain in `D₁₆⁺` or its mirror image.** -/
theorem no_E6_d16 (ρ : Fin 6 → E 16)
    (hmem : ∀ k, ρ k ∈ D16Overlattice.d16plus ∨ ρ k ∈ D16Overlattice.d16minus)
    (hgram : ∀ k l, dotForm 16 (ρ k) (ρ l) = cartanE6 k l) : False := by
  have hint : ∀ k c, ∃ m : ℤ, ρ k c = m := fun k =>
    int_coords_of_root16 (ρ k) (hmem k) (by rw [hgram]; fin_cases k <;> rfl)
  choose u hu using hint
  have key : ∀ (k l : Fin 6) (v : ℤ), cartanE6 k l = v → ∑ c, u k c * u l c = v := by
    intro k l v hv
    have h1 : ((∑ c, u k c * u l c : ℤ) : ℚ) = v := by
      push_cast
      rw [← hv, ← hgram, dotForm_apply]
      exact Finset.sum_congr rfl fun c _ => by rw [hu, hu]
    exact_mod_cast h1
  have norm : ∀ k : Fin 6, cartanE6 k k = ((2 : ℤ) : ℚ) → ∑ c, u k c ^ 2 = 2 := by
    intro k hk
    simp only [sq]
    exact key k k 2 hk
  exact NoE6.no_E6 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5)
    (norm 1 (by rw [show cartanE6 1 1 = 2 from rfl]; norm_num))
    (norm 2 (by rw [show cartanE6 2 2 = 2 from rfl]; norm_num))
    (norm 3 (by rw [show cartanE6 3 3 = 2 from rfl]; norm_num))
    (norm 5 (by rw [show cartanE6 5 5 = 2 from rfl]; norm_num))
    (key 1 2 (-1) (by rw [show cartanE6 1 2 = -1 from rfl]; norm_num))
    (key 3 2 (-1) (by rw [show cartanE6 3 2 = -1 from rfl]; norm_num))
    (key 5 2 (-1) (by rw [show cartanE6 5 2 = -1 from rfl]; norm_num))
    (key 1 3 0 (by rw [show cartanE6 1 3 = 0 from rfl]; norm_num))
    (key 1 5 0 (by rw [show cartanE6 1 5 = 0 from rfl]; norm_num))
    (key 3 5 0 (by rw [show cartanE6 3 5 = 0 from rfl]; norm_num))
    (key 0 1 (-1) (by rw [show cartanE6 0 1 = -1 from rfl]; norm_num))
    (key 0 3 0 (by rw [show cartanE6 0 3 = 0 from rfl]; norm_num))
    (key 0 5 0 (by rw [show cartanE6 0 5 = 0 from rfl]; norm_num))
    (key 4 3 (-1) (by rw [show cartanE6 4 3 = -1 from rfl]; norm_num))
    (key 4 5 0 (by rw [show cartanE6 4 5 = 0 from rfl]; norm_num))

/-! ### The placement -/

namespace Census

open IntegralLattices.MaximalEvenEnlargement IntegralLattices.DiscriminantGroup

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- The form on `Space σ × ℚ⁷`. -/
abbrev ambForm (σ : G ≃g G) : BilinForm ℚ (Space σ × (Fin 7 → ℚ)) :=
  prodForm (form σ) ComplementE6A1.form

section Rho

variable {σ : G ≃g G} {Λ : Submodule ℤ (Space σ × (Fin 7 → ℚ))} (F : Frame (ambForm σ) Λ)
  (hK : ∀ y ∈ ComplementE6A1.lattice, ((0, y) : Space σ × (Fin 7 → ℚ)) ∈ Λ)

/-- The image of the `i`-th basis vector of `E₆ ⊕ A₁`. -/
def rho (i : Fin 7) : E 8 × E 8 := F.map ((0, Pi.single i 1) : Space σ × (Fin 7 → ℚ))

include hK in
theorem rho_mem (i : Fin 7) : rho F i ∈ e8e8 :=
  (F.mem _).mp (hK _ (ComplementE6A1.single_mem i))

theorem rho_gram (i j : Fin 7) : e8e8Form (rho F i) (rho F j) = ComplementE6A1.gram i j := by
  rw [rho, rho, F.iso]
  change form σ 0 0 + ComplementE6A1.form (Pi.single i 1) (Pi.single j 1) = _
  rw [ComplementE6A1.form_single]
  simp

include hK in
/-- Each image is a root in one of the two factors. -/
theorem rho_side (i : Fin 7) : (rho F i).2 = 0 ∨ (rho F i).1 = 0 := by
  have h2 : e8e8Form (rho F i) (rho F i) = 2 := by
    rw [rho_gram]
    fin_cases i <;> rfl
  rcases (roots_prod (rho F i) (rho_mem F hK i)).mp h2 with h | h
  · exact Or.inl h.2
  · exact Or.inr h.1

include hK in
/-- Images with non-zero inner product lie in the same factor. -/
theorem rho_left_of (i j : Fin 7) (hi : (rho F i).2 = 0) (hij : ComplementE6A1.gram i j ≠ 0) :
    (rho F j).2 = 0 := by
  rcases rho_side F hK j with h | h
  · exact h
  · exfalso
    apply hij
    rw [← rho_gram F i j, e8e8Form_apply, hi, h]
    simp

/-- A vector of `M × 0` is orthogonal to the images. -/
theorem map_orth (x : Space σ) (i : Fin 7) :
    e8e8Form (F.map ((x, 0) : Space σ × (Fin 7 → ℚ))) (rho F i) = 0 := by
  rw [rho, F.iso]
  change form σ x 0 + ComplementE6A1.form 0 (Pi.single i 1) = 0
  simp

/-- The embedding of the space of the census lattice given by a frame. -/
def emb : Space σ →ₗ[ℚ] E 8 × E 8 :=
  F.map.toLinearMap.comp (LinearMap.inl ℚ (Space σ) (Fin 7 → ℚ))

theorem emb_apply (x : Space σ) : emb F x = F.map ((x, 0) : Space σ × (Fin 7 → ℚ)) := rfl

theorem emb_iso (x y : Space σ) : e8e8Form (emb F x) (emb F y) = form σ x y := by
  rw [emb_apply, emb_apply, F.iso]
  change form σ x y + ComplementE6A1.form 0 0 = form σ x y
  simp

/-- The inner product of two images in the first factor. -/
theorem rho_dot_left (i j : Fin 7) (hi : (rho F i).2 = 0) :
    dotForm 8 (rho F i).1 (rho F j).1 = ComplementE6A1.gram i j := by
  have h := rho_gram F i j
  rw [e8e8Form_apply, hi] at h
  have h2 : dotForm 8 (0 : E 8) (rho F j).2 = 0 := by
    rw [map_zero, LinearMap.zero_apply]
  rw [h2, add_zero] at h
  exact h

/-- The inner product of two images in the second factor. -/
theorem rho_dot_right (i j : Fin 7) (hi : (rho F i).1 = 0) :
    dotForm 8 (rho F i).2 (rho F j).2 = ComplementE6A1.gram i j := by
  have h := rho_gram F i j
  rw [e8e8Form_apply, hi] at h
  have h2 : dotForm 8 (0 : E 8) (rho F j).1 = 0 := by
    rw [map_zero, LinearMap.zero_apply]
  rw [h2, zero_add] at h
  exact h

theorem rho_left (φ : Aut8) (i : Fin 7) :
    rho (F.left φ) i = (φ.1 (rho F i).1, (rho F i).2) := rfl

theorem rho_right (φ : Aut8) (i : Fin 7) :
    rho (F.right φ) i = ((rho F i).1, φ.1 (rho F i).2) := rfl

theorem rho_swap (i : Fin 7) : rho F.swap i = ((rho F i).2, (rho F i).1) := rfl

end Rho

section Steps

variable {σ : G ≃g G} {Λ : Submodule ℤ (Space σ × (Fin 7 → ℚ))}
  (hK : ∀ y ∈ ComplementE6A1.lattice, ((0, y) : Space σ × (Fin 7 → ℚ)) ∈ Λ)

include hK in
/-- A frame can be chosen with the `E₆` chain in standard position in the first factor. -/
theorem exists_frame_stdE6 (F₀ : Frame (ambForm σ) Λ) :
    ∃ F : Frame (ambForm σ) Λ, ∀ k : Fin 6, rho F k.castSucc = (stdE6 k, 0) := by
  obtain ⟨F, hF2⟩ : ∃ F : Frame (ambForm σ) Λ, (rho F 2).2 = 0 := by
    rcases rho_side F₀ hK 2 with h | h
    · exact ⟨F₀, h⟩
    · exact ⟨F₀.swap, by rw [rho_swap]; exact h⟩
  have g21 : ComplementE6A1.gram 2 1 ≠ 0 := by
    rw [show ComplementE6A1.gram 2 1 = -1 from rfl]; norm_num
  have g10 : ComplementE6A1.gram 1 0 ≠ 0 := by
    rw [show ComplementE6A1.gram 1 0 = -1 from rfl]; norm_num
  have g23 : ComplementE6A1.gram 2 3 ≠ 0 := by
    rw [show ComplementE6A1.gram 2 3 = -1 from rfl]; norm_num
  have g34 : ComplementE6A1.gram 3 4 ≠ 0 := by
    rw [show ComplementE6A1.gram 3 4 = -1 from rfl]; norm_num
  have g25 : ComplementE6A1.gram 2 5 ≠ 0 := by
    rw [show ComplementE6A1.gram 2 5 = -1 from rfl]; norm_num
  have h1 := rho_left_of F hK 2 1 hF2 g21
  have h0 := rho_left_of F hK 1 0 h1 g10
  have h3 := rho_left_of F hK 2 3 hF2 g23
  have h4 := rho_left_of F hK 3 4 h3 g34
  have h5' := rho_left_of F hK 2 5 hF2 g25
  have hleft : ∀ k : Fin 6, (rho F k.castSucc).2 = 0 := by
    intro k
    fin_cases k
    exacts [h0, h1, hF2, h3, h4, h5']
  have hchain : IsChainE6 (fun k : Fin 6 => (rho F k.castSucc).1) := by
    refine ⟨fun k => ((mem_e8e8 _).mp (rho_mem F hK k.castSucc)).1, fun k l => ?_⟩
    rw [rho_dot_left F k.castSucc l.castSucc (hleft k)]
    fin_cases k <;> fin_cases l <;> rfl
  obtain ⟨φ₁, hφ₁⟩ := exists_aut_chainE6 _ hchain
  refine ⟨F.left φ₁, fun k => ?_⟩
  rw [rho_left]
  exact Prod.ext (hφ₁ k) (hleft k)

include hK in
/-- The seventh root: after a further automorphism it is `(e₅ − e₆, 0)` or `(0, e₀ + e₁)`. -/
theorem exists_frame_std (F : Frame (ambForm σ) Λ)
    (hF : ∀ k : Fin 6, rho F k.castSucc = (stdE6 k, 0)) :
    ∃ F' : Frame (ambForm σ) Λ, (∀ k : Fin 6, rho F' k.castSucc = (stdE6 k, 0)) ∧
      (rho F' 6 = (e 5 - e 6, 0) ∨ rho F' 6 = (0, e 0 + e 1)) := by
  have h66 : ComplementE6A1.gram 6 6 = 2 := rfl
  rcases rho_side F hK 6 with h6 | h6
  · have hs1 : (rho F 6).1 ∈ e8Lattice := ((mem_e8e8 _).mp (rho_mem F hK 6)).1
    have hs2 : dotForm 8 (rho F 6).1 (rho F 6).1 = 2 := by
      rw [rho_dot_left F 6 6 h6, h66]
    have horth : ∀ k, dotForm 8 (stdE6 k) (rho F 6).1 = 0 := by
      intro k
      have h := rho_dot_left F k.castSucc 6 (by rw [hF k])
      rw [hF k] at h
      change dotForm 8 (stdE6 k) (rho F 6).1 = _ at h
      rw [h]
      fin_cases k <;> rfl
    obtain ⟨φ₂, hfix, hφ₂⟩ := exists_aut_a1_in_orth_E6 _ hs1 hs2 horth
    refine ⟨F.left φ₂, fun k => ?_, Or.inl ?_⟩
    · rw [rho_left, hF k]
      exact Prod.ext (hfix k) rfl
    · rw [rho_left]
      exact Prod.ext hφ₂ h6
  · have hs1 : (rho F 6).2 ∈ e8Lattice := ((mem_e8e8 _).mp (rho_mem F hK 6)).2
    have hs2 : dotForm 8 (rho F 6).2 (rho F 6).2 = 2 := by
      rw [rho_dot_right F 6 6 h6, h66]
    obtain ⟨φ₃, hφ₃⟩ := exists_aut_root _ hs1 hs2
    refine ⟨F.right φ₃, fun k => ?_, Or.inr ?_⟩
    · rw [rho_right, hF k]
      exact Prod.ext rfl (map_zero _)
    · rw [rho_right]
      exact Prod.ext h6 hφ₃

include hK in
/-- The glued lattice is not `D₁₆⁺` or its mirror image. -/
theorem not_d16 (φ : (Space σ × (Fin 7 → ℚ)) ≃ₗ[ℚ] E 16)
    (hφ : ∀ x y, dotForm 16 (φ x) (φ y) = ambForm σ x y)
    (hmap : Λ.map (D16Overlattice.zmap φ) = D16Overlattice.d16plus ∨
      Λ.map (D16Overlattice.zmap φ) = D16Overlattice.d16minus) : False := by
  apply no_E6_d16 (fun k : Fin 6 => φ ((0, Pi.single k.castSucc 1) : Space σ × (Fin 7 → ℚ)))
  · intro k
    have hmem : φ ((0, Pi.single k.castSucc 1) : Space σ × (Fin 7 → ℚ)) ∈
        Λ.map (D16Overlattice.zmap φ) :=
      Submodule.mem_map.mpr ⟨_, hK _ (ComplementE6A1.single_mem _), rfl⟩
    rcases hmap with h | h
    · exact Or.inl (h ▸ hmem)
    · exact Or.inr (h ▸ hmem)
  · intro k l
    rw [hφ]
    change form σ 0 0 + ComplementE6A1.form (Pi.single k.castSucc 1) (Pi.single l.castSucc 1) = _
    rw [ComplementE6A1.form_single, map_zero, zero_add]
    fin_cases k <;> fin_cases l <;> rfl

end Steps

end Census

end SRG88O5O11
