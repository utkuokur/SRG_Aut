import SRG88O5O11.CensusComplete
import SRG88O5O11.ConfSearchAll
import SRG88O5O11.ConfLink
import SRG88O5O11.LagrData.Rep_N_A
import SRG88O5O11.LagrData.Rep_N_E
import SRG88O5O11.LagrData.Rep_N_L

/-!
# srg(88, 27, 6, 9) has no automorphism of order 5

`no_order_five`: a strongly regular graph with parameters `(88, 27, 6, 9)` on `Fin 88` has no automorphism of order 5,
if the formulas of the census of orbit matrices (`CertE8`, `CertA2E7`) and of the configuration search (`CertAll`) are
unsatisfiable, as CakePB verified.  `five_not_dvd_card_aut` (`Main.lean`) follows with Cauchy's theorem, for graphs on any
finite vertex type and with one hypothesis for all formulas (`Certificates.lean`).

The argument: an automorphism `σ` of order 5 has 3 fixed vertices and a labelling; its orbit matrix is one of the 138
(`orbit_matrix_census_complete`); the structure theorem gives an even unimodular `ζ`-stable `N ⊇ L₀`
(`exists_unimodular`); `N` is one of the three models (`roots_model_canon`: `A₄⁶` or `E₈³` glue; else
`leech_model`); the Lagrangian `Λ = L₀ + (1 − ζ)N` is moved to a representative (`ModelData.N_*.transport`), which
is a class lattice (`rc_ok`); the vertex vectors give a configuration there (`ConfLink.isConf_of`), which the configuration search
excludes (`no_conf_all`).
-/

namespace SRG88O5O11.Order5

open IntegralLattices.EvenUnimodular IntegralLattices.IntegralLatticeRoots SRG88O5O11.ZetaComponents
  SRG88O5O11.CoxBlocks SRG88O5O11.GlueCode SRG88O5O11.BlockGlue SRG88O5O11.LeechStruct SRG88O5O11.Struct
  SRG88O5O11.Census SRG88O5O11.ConfSearch
open scoped Matrix

variable {G : SimpleGraph (Fin 88)} [DecidableRel G.Adj]

/-- **No automorphism of order 5.** -/
theorem no_order_five (hG : IsSRG88 G) (σ : G ≃g G) (hord : orderOf σ = 5) (hE8 : CertE8) (hA2 : CertA2E7)
    (h5 : CertAll) : False := by
  have hσ5 : σ ^ 5 = 1 := hord ▸ pow_orderOf_eq_one σ
  obtain ⟨L⟩ := exists_labelling σ hord (phi_eq_three_of_orderOf_eq_five σ hord hG)
  obtain ⟨c, hc, -, τ, hU, -⟩ := orbit_matrix_census_complete hG σ hord hE8 hA2 L
  have hU' : ∀ t t' : Fin 17, t ≤ t' → nbrIn G (L.orbS (τ t')) (L.pt (τ t) 0) = Qof c t t' := hU
  obtain ⟨N, hN, hz, hL0N⟩ := exists_unimodular hG σ hord hσ5
  by_cases hroot : ∃ x ∈ N, bE σ hσ5 x x = 2
  · obtain ⟨x, hx, h2⟩ := hroot
    obtain ⟨r, hr, ho, hM⟩ := roots_model_canon hN ⟨⟨x, hx, h2⟩⟩ hz
    rcases hM with hMA | hME
    · -- the `A₄⁶` model
      open SRG88O5O11.ModelData.N_A in
      obtain ⟨w, hw⟩ := transport hG hord hσ5 hN hz hL0N hr ho hMA
      have hb := SRG88O5O11.ModelMem.bv_mem_graph hN hz hr ho AX hMA data data_s rows_graph
      obtain ⟨v, hv⟩ := ConfLink.isConf_of hG hσ5 data_ok hN hz hr ho hN.integral hb hz.mem hL0N L hc hU'
        letter letter_G letter_Z (w / 32) (classes_ok _ (clsOf_mem (w % 32))) (rc_ok (w % 32))
        (fun y hy j => by
          obtain ⟨h1, h2, h3⟩ := hw y hy
          fin_cases j
          exacts [h1, h2, h3])
      exact no_conf_all h5 _ (clsOf_mem (w % 32)) c hc v hv
    · -- the `E₈³` model
      open SRG88O5O11.ModelData.N_E in
      obtain ⟨w, hw⟩ := transport hG hord hσ5 hN hz hL0N hr ho hME
      have hb := SRG88O5O11.ModelMem.bv_mem_graph hN hz hr ho AE hME data data_s rows_graph
      obtain ⟨v, hv⟩ := ConfLink.isConf_of hG hσ5 data_ok hN hz hr ho hN.integral hb hz.mem hL0N L hc hU'
        letter letter_G letter_Z (w / 32) (classes_ok _ (clsOf_mem (w % 32))) (rc_ok (w % 32))
        (fun y hy j => by
          obtain ⟨h1, h2, h3⟩ := hw y hy
          fin_cases j
          exacts [h1, h2, h3])
      exact no_conf_all h5 _ (clsOf_mem (w % 32)) c hc v hv
  · -- the Leech lattice
    push Not at hroot
    obtain ⟨N₀, r, hN₀, hz₀, hr, ho, hdef, hL⟩ := leech_model hN hz hroot
    open SRG88O5O11.ModelData.N_L in
    obtain ⟨w, hw⟩ := transport hG hord hσ5 hN hz hL0N hN₀ hz₀ hr ho hdef hL
    have hb := SRG88O5O11.ModelMem.bv_mem_leech hN₀ hz₀ hr ho hdef hL data data_s kk Q hQ rows_graph hBQ
    obtain ⟨v, hv⟩ := ConfLink.isConf_of hG hσ5 data_ok hN₀ hz₀ hr ho hN.integral hb hz.mem hL0N L hc hU'
      letter letter_G letter_Z (w / 32) (classes_ok _ (clsOf_mem (w % 32))) (rc_ok (w % 32))
      (fun y hy j => by
        obtain ⟨h1, h2, h3⟩ := hw y hy
        fin_cases j
        exacts [h1, h2, h3])
    exact no_conf_all h5 _ (clsOf_mem (w % 32)) c hc v hv

end SRG88O5O11.Order5
