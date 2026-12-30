import SRG88O5O11.ConfSearchCert
import SRG88O5O11.ConfSearchData.Ok1
import SRG88O5O11.ConfSearchData.Ok2
import SRG88O5O11.ConfSearchData.Ok3
import SRG88O5O11.ConfSearchData.Ok4
import SRG88O5O11.ConfSearchData.Ok5
import SRG88O5O11.ConfSearchData.Ok6
import SRG88O5O11.ConfSearchData.Ok7

/-!
# The configuration search for the seven classes

`CertAll`: the hypothesis `Cert` for the seven Hermitian lattices `cls1, …, cls7` (the statement
verified by CakePB on the instances printed by `EmitConfSearch.lean`; cluster runs with
`tools/srg88/hpc_search`).  `no_conf_all`: then none of the seven classes has a configuration for
any of the 138 census matrices.
-/

namespace SRG88O5O11.ConfSearch

/-- The seven classes. -/
def classes : List Cls := [cls1, cls2, cls3, cls4, cls5, cls6, cls7]

/-- **The statement verified by CakePB for the configuration search.** -/
def CertAll : Prop := Cert classes

theorem classes_ok : ∀ C ∈ classes, ClsOK C := by
  intro C hC
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cls1_ok
  · exact cls2_ok
  · exact cls3_ok
  · exact cls4_ok
  · exact cls5_ok
  · exact cls6_ok
  · exact cls7_ok

/-- **No configuration in any of the seven classes**, given the certificates. -/
theorem no_conf_all (hcert : CertAll) (C : Cls) (hC : C ∈ classes) (M : ℕ) (hM : M < 138)
    (v : Fin 17 → List ℤ) : ¬IsConf C (Qof M) v :=
  no_conf classes hcert C hC (classes_ok C hC) M hM v

end SRG88O5O11.ConfSearch
