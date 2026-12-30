import SRG88O5O11.ConfSearchSound
import SRG88O5O11.ConfSearchWit
import SRG88O5O11.PBCert

/-!
# The configuration search: the certificate hypothesis and what it excludes

The certificate of an instance `cs` is `GraphCert.PB.PBUnsat (toPB cs)`: the formula of the instance, in the
shared form of the repository, is unsatisfiable.  This is what CakePB verifies for the text which the emitter
`EmitConfSearch.lean` prints (`SRG88O5O11/PBCert.lean`).

`Cert classes`: for every class `C` of the list, every census matrix `M < 138`, every
representative `m ∈ R0` of `v₀` and `m1 ∈ R1 m` of `v_{t1}` (for the data `pre C` of `ConfSearchWit`), the
instance `inst C (Qof M) (pre C) m m1` is unsatisfiable, unless one of its constraints fails by its
bounds (an orbit without candidates; such instances are not written by the emitter).

`no_conf`: under `Cert`, a class of the list (with `ClsOK`) has no configuration for any census
matrix.  The proof is `ConfSearch.sound` with `pre_ok` (the type lists of `pre C` are complete).
-/

namespace SRG88O5O11.ConfSearch

open SRG88K

/-! ### The data `pre C` -/

theorem selfPat3_eq (C : Cls) (x : List ℤ) : selfPat3 C x = selfPat C x := rfl

/-- The type lists of `typeLists` are complete. -/
theorem mem_typeLists_aux (C : Cls) (x : List ℤ) : ∀ l : List (List ℤ), x ∈ l →
    (selfPat C x ∈ allowedSelf 0 → x ∈ (l.foldr (fun x acc =>
      let p := selfPat3 C x
      if p ∈ allowedSelf 0 then (x :: acc.1, acc.2)
      else if p ∈ allowedSelf 2 then (acc.1, x :: acc.2) else acc) ([], [])).1) ∧
    (selfPat C x ∈ allowedSelf 2 → x ∈ (l.foldr (fun x acc =>
      let p := selfPat3 C x
      if p ∈ allowedSelf 0 then (x :: acc.1, acc.2)
      else if p ∈ allowedSelf 2 then (acc.1, x :: acc.2) else acc) ([], [])).2)
  | [], h => by simp at h
  | y :: l, h => by
    have hdis : ∀ p : List ℤ, p ∈ allowedSelf 0 → p ∉ allowedSelf 2 := by
      intro p h0 h2
      simp only [allowedSelf, ite_true, List.mem_singleton] at h0
      subst h0
      revert h2
      decide
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · constructor
      · intro h0
        simp only [selfPat3_eq, h0, ite_true]
        exact List.mem_cons_self
      · intro h2
        have h0 : selfPat C x ∉ allowedSelf 0 := fun h0 => hdis _ h0 h2
        simp only [selfPat3_eq, h0, h2, ite_true, ite_false]
        exact List.mem_cons_self
    · obtain ⟨ih0, ih2⟩ := mem_typeLists_aux C x l h
      constructor
      · intro h0
        dsimp only
        split_ifs
        · exact List.mem_cons_of_mem _ (ih0 h0)
        · exact ih0 h0
        · exact ih0 h0
      · intro h2
        dsimp only
        split_ifs
        · exact ih2 h2
        · exact List.mem_cons_of_mem _ (ih2 h2)
        · exact ih2 h2

/-- **The data `pre C` are valid.** -/
theorem pre_ok (C : Cls) (hC : ClsOK C) : PreOK C (pre C) := by
  constructor
  · intro q x hx h
    have h8 := selfPat_norm C hC x hx q h
    have hall := mem_all8 C hC x hx h8
    obtain ⟨m0, m2⟩ := mem_typeLists_aux C x (all8 C) hall
    have hq : q = 0 ∨ q = 2 := by
      unfold allowedSelf at h
      split_ifs at h with h0 h2
      · exact Or.inl h0
      · exact Or.inr h2
      · simp at h
    simp only [pre]
    rcases hq with rfl | rfl
    · simp only [ite_true]
      exact m0 h
    · simp only [show (2 : ℕ) ≠ 0 by decide, ite_false]
      exact m2 h
  · intro k hk
    simp only [pre] at hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hk
    rw [List.getD_eq_getElem?_getD]
    cases h : (gensAll C)[k]? with
    | none => rw [h] at hk; simp at hk
    | some g => rw [h] at hk; simpa using hk

/-! ### The hypothesis and its consequence -/

/-- **The statement verified by CakePB**, for a list of classes. -/
def Cert (classes : List Cls) : Prop :=
  ∀ C ∈ classes, ∀ M < 138, ∀ m ∈ R0 C (Qof M) (pre C), ∀ m1 ∈ R1 C (Qof M) (pre C) m,
    (inst C (Qof M) (pre C) m m1).any boundsBad = false →
      GraphCert.PB.PBUnsat (toPB (inst C (Qof M) (pre C) m m1))

/-- **Under `Cert` a class has no configuration for any census matrix.** -/
theorem no_conf (classes : List Cls) (hcert : Cert classes) (C : Cls) (hmem : C ∈ classes)
    (hC : ClsOK C) (M : ℕ) (hM : M < 138) (v : Fin 17 → List ℤ) : ¬IsConf C (Qof M) v := by
  intro hv
  obtain ⟨m, hm, m1, hm1, x, hx⟩ := sound C hC (pre C) (pre_ok C hC) (Qof M) v hv
  cases ht : (inst C (Qof M) (pre C) m m1).any boundsBad with
  | true =>
    obtain ⟨c, hc, hbad⟩ := List.any_eq_true.mp ht
    have h1 := not_holds_of_boundsBad c hbad x
    rw [hx c hc] at h1
    exact Bool.noConfusion h1
  | false =>
    obtain ⟨c, hc, hf⟩ := exists_not_holds_of_pbUnsat (hcert C hmem M hM m hm m1 hm1 ht) x
    rw [hx c hc] at hf
    exact Bool.noConfusion hf

end SRG88O5O11.ConfSearch
