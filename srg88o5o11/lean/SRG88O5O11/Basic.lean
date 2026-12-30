import GraphCert.Strata

/-!
# SRG88O5O11 — automorphisms of prime order of a putative srg(88, 27, 6, 9)

The target: if a strongly regular graph with parameters `(88, 27, 6, 9)` exists, then neither `5`
nor `11` divides the order of its automorphism group — the two primes whose orbit matrices
Behbahani and Lam found but could not expand (138 for `p = 5` with three fixed points, 5 for
`p = 11` without fixed points).

The frame is the shared one of `GraphCert.Strata`, used here under its short names:

* `phi σ` — the number of fixed vertices of the automorphism `σ`, and `perm σ`, its permutation;
* `phi_modEq` — `σ ^ p = 1` gives `phi σ ≡ 88 (mod p)`;
* `perm_pow_of_orderOf_eq` — an automorphism of order `p` satisfies `perm σ ^ p = 1`;
* `ExcludesStratum G p n` — no automorphism of order `p` has exactly `n` fixed vertices.

The statements are for graphs on `Fin 88`; the final theorems (`Main.lean`) are for
graphs on any finite vertex type, by `GraphCert.not_dvd_card_aut_of_fin`.
-/

namespace SRG88O5O11

/-- `G` is a strongly regular graph with parameters `(88, 27, 6, 9)`. -/
abbrev IsSRG88 (G : SimpleGraph (Fin 88)) [DecidableRel G.Adj] : Prop := G.IsSRGWith 88 27 6 9

export GraphCert (perm phi adjCount adjCount_inv adjCount_one phi_eq_card_compl_support phi_modEq
  perm_pow_of_orderOf_eq ExcludesStratum)

end SRG88O5O11
