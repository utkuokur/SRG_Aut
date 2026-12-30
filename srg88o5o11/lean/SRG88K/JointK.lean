import SRG88K.MovesK

/-!
# The candidates of the orbit vectors with a joint bound, for the kernel

For `m`, three fixed-vertex vectors and a pattern `e` of inner products (doubled units: `e_i` is 0
or 20), the batches `batchP … S (e, A, p)` list the lattice vectors `u` (16 doubled coordinates)
orthogonal to the standard roots with sum of squares `S`, `⟨u, m⟩ = 80` and `⟨u, a_i⟩ = e_i`, by
first half `A`, parity and a prefix `p` of the second half (`keysK`: the empty prefix, and longer
ones where the data `splits` ask for it, so that every batch is small enough for one kernel
evaluation; the result is complete for any `splits`).

The search over the second half (`enumJ`) carries the residuals `c_k` of the five rows `f_k` (the
second halves of `e₀ + e₁`, `m`, `a₁`, `a₂`, `a₃`) still to be produced by the remaining coordinates
and the remaining sum of squares.  A branch is abandoned when `c_k² > |f_k rest|² · rest` for some
`k` (Cauchy–Schwarz), or when the joint test fails: with the data `(M, D)` of the depth,
`cᵀ M c ≤ D · rest`.  The data are certified in Lean
(`SRG88O5O11.Census.Cert`): `D · (D |y|² − cᵀ M c)` is a sum of squares for every tail `y`.
Completeness: `SRG88O5O11.Census.mem_batch`.
-/

namespace SRG88K

/-- `f` with its first `d` entries replaced by 0. -/
def maskL (d : Nat) (f : List Int) : List Int := List.replicate d 0 ++ f.drop d

/-- The quadratic form `cᵀ M c`. -/
def quadL (M : List (List Int)) (c : List Int) : Int := dotI c (M.map fun row => dotI row c)

/-- The separate tests: `c_k² ≤ t_k · rest` for all `k`. -/
def sepOK : List Int → List Nat → Nat → Bool
  | x :: c, t :: ts, rest => decide (Int.mul x x ≤ Int.ofNat (Nat.mul t rest)) && sepOK c ts rest
  | _, _, _ => true

/-- The tests after one more coordinate: `rows` are the rows without that coordinate, `c` the
residuals `Σ_j y_j f_k(j)` still to be produced by the remaining coordinates, `rest` the remaining
sum of squares, and `md` the data of the joint test for this depth. -/
def stepOK (rows : List (List Int)) (md : List (List Int) × Nat) (rest : Nat) (c : List Int) :
    Bool :=
  sepOK c (rows.map sqI) rest && decide (quadL md.1 c ≤ Int.ofNat (Nat.mul md.2 rest))

/-- **Depth-first search with residuals.**  `enumJ par n rows cert rest c pre` lists the lists
`pre ++ [y₁, …, y_n]` with `y_i ≡ par (mod 2)`, `Σ y_i² = rest` and `Σ_j y_j f_k(j) = c_k` for the
rows `f_k`, abandoning a branch when `stepOK` fails. -/
def enumJ (par : Nat) : Nat → List (List Int) → List (List (List Int) × Nat) → Nat → List Int →
    List Int → List (List Int)
  | 0, _, _, rest, _, pre => bif Nat.beq rest 0 then [pre] else []
  | n + 1, rows, cert, rest, c, pre =>
    (sqRange rest (Nat.add rest 1) par).flatMap fun x =>
      bif stepOK (rows.map List.tail) (cert.tail.headD ([], 0))
          (Nat.sub rest (Nat.mul (Int.natAbs x) (Int.natAbs x)))
          (subMulL x c (rows.map fun f => f.headD 0)) then
        enumJ par n (rows.map List.tail) cert.tail
          (Nat.sub rest (Nat.mul (Int.natAbs x) (Int.natAbs x)))
          (subMulL x c (rows.map fun f => f.headD 0)) (pre ++ [x])
      else []

/-- The five rows of the joint test. -/
def rowsJ (m a1 a2 a3 : List Int) : List (List Int) :=
  [[2, 2, 0, 0, 0, 0, 0, 0], m.drop 8, a1.drop 8, a2.drop 8, a3.drop 8]

/-- The constraints with single values. -/
def csJ (std : List (List Int × List Int)) (m a1 a2 a3 : List Int) (e : List Int) :
    List (List Int × List Int) :=
  std ++ [(m, [80]), (a1, [e.getD 0 0]), (a2, [e.getD 1 0]), (a3, [e.getD 2 0])]

/-- The values of the five rows for the second half, given the first half `A`. -/
def valsJ (m a1 a2 a3 : List Int) (e A : List Int) : List Int :=
  [0, 80 - dotI A m, e.getD 0 0 - dotI A a1, e.getD 1 0 - dotI A a2, e.getD 2 0 - dotI A a3]

/-- The eight patterns. -/
def patterns : List (List Int) :=
  [[0, 0, 0], [0, 0, 20], [0, 20, 0], [0, 20, 20], [20, 0, 0], [20, 0, 20], [20, 20, 0],
    [20, 20, 20]]

/-- **The search below a prefix**: as `enumJ`, but the first coordinates are those of the list
`p` (with the same tests). -/
def enumP (par : Nat) : List Int → Nat → List (List Int) → List (List (List Int) × Nat) → Nat →
    List Int → List Int → List (List Int)
  | [], n, rows, cert, rest, c, pre => enumJ par n rows cert rest c pre
  | _ :: _, 0, _, _, _, _, _ => []
  | x :: p, n + 1, rows, cert, rest, c, pre =>
    bif stepOK (rows.map List.tail) (cert.tail.headD ([], 0))
        (Nat.sub rest (Nat.mul (Int.natAbs x) (Int.natAbs x)))
        (subMulL x c (rows.map fun f => f.headD 0)) then
      enumP par p n (rows.map List.tail) cert.tail
        (Nat.sub rest (Nat.mul (Int.natAbs x) (Int.natAbs x)))
        (subMulL x c (rows.map fun f => f.headD 0)) (pre ++ [x])
    else []

/-- A key of a batch: the pattern, the first half, the parity of the second half, and a prefix of
the second half. -/
abbrev KeyJ := List Int × List Int × Nat × List Int

/-- **One batch**: the candidates with the pattern `k.1`, the first half `k.2.1` and a second half
of parity `k.2.2.1` that begins with `k.2.2.2`. -/
def batchP (m a1 a2 a3 : List Int) (cert : List (List (List Int) × Nat)) (S : Nat) (k : KeyJ) :
    List (List Int) :=
  ((enumP k.2.2.1 k.2.2.2 8 (rowsJ m a1 a2 a3) cert (S - sqI k.2.1)
        (valsJ m a1 a2 a3 k.1 k.2.1) []).filter fun Y => decide (sumI Y % 4 = 0)).map fun Y =>
    k.2.1 ++ Y

/-- The keys with the empty prefix: the patterns, the first halves that pass the separate tests,
the two parities. -/
def keys0 (std : List (List Int × List Int)) (m a1 a2 a3 : List Int) (S : Nat) : List KeyJ :=
  patterns.flatMap fun e =>
    ((firstHalves S).filter fun A =>
        Nat.ble (sqI A) S && keepG [] [] (csJ std m a1 a2 a3 e) S A).flatMap fun A =>
      [(e, A, 0, []), (e, A, 1, [])]

/-- The keys with one more coordinate. -/
def childrenK (S : Nat) (k : KeyJ) : List KeyJ :=
  (sqRange (S - sqI k.2.1 - sqI k.2.2.2) (Nat.add (S - sqI k.2.1 - sqI k.2.2.2) 1) k.2.2.1).map
    fun x => (k.1, k.2.1, k.2.2.1, k.2.2.2 ++ [x])

/-- A key whose prefix is in the list `sp` is replaced by its children (repeatedly). -/
def expandK (S : Nat) (sp : List (List Int)) : Nat → KeyJ → List KeyJ
  | 0, k => [k]
  | fuel + 1, k =>
    bif sp.contains k.2.2.2 then (childrenK S k).flatMap (expandK S sp fuel) else [k]

/-- The keys with their lists of prefixes to split (the empty list if none is given). -/
def zipD : List KeyJ → List (List (List Int)) → List (KeyJ × List (List Int))
  | [], _ => []
  | k :: ks, [] => (k, []) :: zipD ks []
  | k :: ks, sp :: sps => (k, sp) :: zipD ks sps

/-- All keys: `splits` gives, for every key with the empty prefix (in the order of `keys0`), the
prefixes below it that are split further. -/
def keysK (std : List (List Int × List Int)) (m a1 a2 a3 : List Int) (S : Nat)
    (splits : List (List (List Int))) : List KeyJ :=
  (zipD (keys0 std m a1 a2 a3 S) splits).flatMap fun ks => expandK S ks.2 8 ks.1

/-- Every vector of the batch is in the list `cands`. -/
def batchOK (m a1 a2 a3 : List Int) (cert : List (List (List Int) × Nat)) (S : Nat)
    (cands : List (List Int)) (k : KeyJ) : Bool :=
  (batchP m a1 a2 a3 cert S k).all fun u => cands.contains u

/-- The bins are the list of all keys, cut into pieces. -/
def coverOK (std : List (List Int × List Int)) (m a1 a2 a3 : List Int) (S : Nat)
    (splits : List (List (List Int))) (bins : List (List KeyJ)) : Bool :=
  keysK std m a1 a2 a3 S splits == bins.flatten

end SRG88K
