import SRG88K.Data.TriplesA2E7
import SRG88O5O11.CensusMoves

/-!
# The census in `A₂ ⊕ E₇`: normal form of the fixed-vertex vectors

For each of the two vectors `m` (`m1L`, `m2L`) the triples of fixed-vertex vectors in the chambers
(`SRG88K.triplesOf`, 42 and 105 triples, evaluated by the kernel: `leaves1_eq`, `leaves2_eq`) either
have a tied pair or are carried to one of the representatives (`reps1`: 5, `reps2`: 10) by an
explicit list of moves and a reordering (`table1_ok`, `table2_ok`).

`normal_a_true1`, `normal_a_true2`: after a symmetry and a reordering of the fixed vertices, the
fixed-vertex vectors of a configuration form one of the representatives.
-/

namespace SRG88O5O11.Census

open LinearMap (BilinForm)
open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.E8Lattice
  IntegralLattices.E8Automorphisms IntegralLattices.AmbientShortVectors SRG88K
open E6InE8

theorem tableOK_spec (second : Bool) (m : List ℤ) (reps : List (List (List ℤ))) :
    ∀ (leaves : List (List (List ℤ))) (table : List (List (List ℤ) × List ℕ × ℕ)),
      tableOK second m reps leaves table = true →
      ∀ t ∈ leaves, ∃ e, (tiedTriple t || leafOK second m reps t e) = true
  | [], [], _, t, ht => by simp at ht
  | t0 :: ts, e :: es, h, t, ht => by
    rw [tableOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨e, h.1⟩
    · exact tableOK_spec second m reps ts es h.2 t ht'
  | [], _ :: _, h, _, _ => by simp [tableOK] at h
  | _ :: _, [], h, _, _ => by simp [tableOK] at h

/-- **The normal form of the fixed-vertex vectors**, from the list of triples and a table. -/
theorem normal_a_of (mL : List ℤ) (hmL : mL.length = 16) (leaves reps : List (List (List ℤ)))
    (table : List (List (List ℤ) × List ℕ × ℕ))
    (hleaves : triplesOf rootsA2 rootsE7 (stdC true) mL = leaves)
    (htab : tableOK true mL reps leaves table = true) {a : Fin 3 → E 8 × E 8}
    {u : Fin 17 → E 8 × E 8} (h : IsConfig true (vec16 (fn16 mL)) a u) :
    ∃ (π : Equiv.Perm (Fin 3)) (a' : Fin 3 → E 8 × E 8) (u' : Fin 17 → E 8 × E 8)
      (r : Fin 3 → List ℤ), [r 0, r 1, r 2] ∈ reps ∧ (∀ i, (r i).length = 16) ∧
      IsConfig true (vec16 (fn16 mL)) a' u' ∧
      (∀ i j, e8e8Form (a' i) (a' j) = e8e8Form (a (π i)) (a (π j))) ∧
      (∀ i t, e8e8Form (a' i) (u' t) = e8e8Form (a (π i)) (u t)) ∧
      (∀ s t, e8e8Form (u' s) (u' t) = e8e8Form (u s) (u t)) ∧
      ∀ i, a' i = vec16 (fn16 (r i)) := by
  obtain ⟨a1, u1, h1, haa, hau, huu, L0, L1, L2, hmem, hl0, hl1, hl2, ha0, ha1, ha2⟩ :=
    triples_true mL hmL h
  rw [hleaves] at hmem
  obtain ⟨e, he⟩ := tableOK_spec true mL reps leaves table htab _ hmem
  obtain ⟨π, a2, u2, r, hr, hrl, h2, haa2, hau2, huu2, har⟩ := rep_of_leaf mL hmL reps
    ![L0, L1, L2] (fun i => by fin_cases i <;> assumption) e he h1
    (fun i => by fin_cases i <;> assumption)
  refine ⟨π, a2, u2, r, hr, hrl, h2, fun i j => ?_, fun i t => ?_, fun s t => ?_, har⟩
  · rw [haa2, haa]
  · rw [hau2, hau]
  · rw [huu2, huu]

theorem leaves1_eq : triplesOf rootsA2 rootsE7 (stdC true) m1L = leaves1 := by decide +kernel

theorem table1_ok : tableOK true m1L reps1 leaves1 table1 = true := by decide +kernel

/-- The normal form of the fixed-vertex vectors for the first `m`: five representatives. -/
theorem normal_a_true1 {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig true (vec16 (fn16 m1L)) a u) :
    ∃ (π : Equiv.Perm (Fin 3)) (a' : Fin 3 → E 8 × E 8) (u' : Fin 17 → E 8 × E 8)
      (r : Fin 3 → List ℤ), [r 0, r 1, r 2] ∈ reps1 ∧ (∀ i, (r i).length = 16) ∧
      IsConfig true (vec16 (fn16 m1L)) a' u' ∧
      (∀ i j, e8e8Form (a' i) (a' j) = e8e8Form (a (π i)) (a (π j))) ∧
      (∀ i t, e8e8Form (a' i) (u' t) = e8e8Form (a (π i)) (u t)) ∧
      (∀ s t, e8e8Form (u' s) (u' t) = e8e8Form (u s) (u t)) ∧
      ∀ i, a' i = vec16 (fn16 (r i)) :=
  normal_a_of m1L rfl leaves1 reps1 table1 leaves1_eq table1_ok h

theorem leaves2_eq : triplesOf rootsA2 rootsE7 (stdC true) m2L = leaves2 := by decide +kernel

theorem table2_ok : tableOK true m2L reps2 leaves2 table2 = true := by decide +kernel

/-- The normal form of the fixed-vertex vectors for the second `m`: ten representatives. -/
theorem normal_a_true2 {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig true (vec16 (fn16 m2L)) a u) :
    ∃ (π : Equiv.Perm (Fin 3)) (a' : Fin 3 → E 8 × E 8) (u' : Fin 17 → E 8 × E 8)
      (r : Fin 3 → List ℤ), [r 0, r 1, r 2] ∈ reps2 ∧ (∀ i, (r i).length = 16) ∧
      IsConfig true (vec16 (fn16 m2L)) a' u' ∧
      (∀ i j, e8e8Form (a' i) (a' j) = e8e8Form (a (π i)) (a (π j))) ∧
      (∀ i t, e8e8Form (a' i) (u' t) = e8e8Form (a (π i)) (u t)) ∧
      (∀ s t, e8e8Form (u' s) (u' t) = e8e8Form (u s) (u t)) ∧
      ∀ i, a' i = vec16 (fn16 (r i)) :=
  normal_a_of m2L rfl leaves2 reps2 table2 leaves2_eq table2_ok h

end SRG88O5O11.Census
