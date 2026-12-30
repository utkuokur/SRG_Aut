/-!
# The enumeration of short vectors (definitions)

Fincke–Pohst enumeration in natural numbers, written for evaluation by the kernel (`decide +kernel`): explicit
recursors (`List.rec`, `Nat.rec`), explicit `Nat.add`, `Nat.mul`, … (no type-class unfolding), small function bodies
and no `let` (the kernel copies the rest of a body for every `let` and caches every intermediate term), and the
coordinates packed into one natural number.  No imports: the file only uses the core library.

A positive definite integral Gram matrix `G` of rank `n` is written as `Λ Q(x) = ∑_k w_k (ℓ_k · x)²` with an upper
triangular integer matrix `L` (rows `ℓ_k`, `L k k = d (k+1)`), positive `d 0 = 1, d 1, …, d n` and
`w_k d_k d_{k+1} = Λ` (fraction-free Cholesky decomposition).  The coordinates are chosen from `x_{n-1}` down to
`x_0`.  With `x_{k+1}, …, x_{n-1}` fixed, the state is `E = (c - A) d_{k+1}`, where `A` is the part of the sum which
those coordinates determine; `x_k` is admissible when `u² ≤ E d_k` for `u = ℓ_k · x = d_{k+1} x_k + s_k`, and then the
new state is `(E d_k - u²) / d_{k+1}`.  At the end `E = c - Q(x)`.

Packing: the coordinate `x_j` is stored as the digit `x_j + OFF ∈ (0, 2 OFF)` at position `j` of a number in base
`2^F`; `s_k` is read off one product (`Lp`, `Lm`: the positive and negative parts of `ℓ_k`, reversed).  Only one of
`±x` is listed: while all chosen coordinates are zero (`z`), the next one must be `≥ 0`.  Anything unexpected (a
coordinate outside `(-OFF, OFF)`, an inexact division, too little fuel) puts the record `bad = (0, 0)` into the list.
-/

namespace KovalSRG69.Catalogue

/-- The data of one level (coordinate `k`). -/
structure Level where
  /-- `d_k` -/
  dk : Nat
  /-- `d_{k+1}` -/
  D : Nat
  /-- `∑_{j>k} max(L k j, 0) 2^(F (n-1-j))` -/
  Lp : Nat
  /-- `∑_{j>k} max(-L k j, 0) 2^(F (n-1-j))` -/
  Lm : Nat
  /-- `OFF ∑_{j>k} max(-L k j, 0)` -/
  cP : Nat
  /-- `OFF ∑_{j>k} max(L k j, 0) + d_{k+1} OFF` -/
  cB : Nat
  /-- `2^(F k)` -/
  w : Nat
deriving DecidableEq

/-- The record which marks a failure. -/
def bad : Nat × Nat := (0, 0)

/-- The global constants: `SH = 2^(F (n-1))`, `MOD = 2^F`, `TOP = 2 OFF`, the bound `c` and the fuel of a scan. -/
structure Consts where
  SH : Nat
  MOD : Nat
  TOP : Nat
  OFF : Nat
  c : Nat
  fuel : Nat

/-- `|D v + P - B|`. -/
def absU (D P B v : Nat) : Nat :=
  Nat.add (Nat.sub B (Nat.add (Nat.mul D v) P)) (Nat.sub (Nat.add (Nat.mul D v) P) B)

/-- The kind of a scanned value: `0` not admissible, `1` admissible but outside `(0, TOP)`, `2` admissible. -/
def kind (TOP R v uu : Nat) : Nat :=
  cond (Nat.ble uu R) (cond (Nat.ble TOP v || Nat.beq v 0) 1 2) 0

/-- One step of the downward scan, for the value `v` with `uu = u²`. -/
def downStep (lo : Nat) (f : Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (ih : Nat → List (Nat × Nat) → List (Nat × Nat)) (v uu k : Nat) (acc : List (Nat × Nat)) :
    List (Nat × Nat) :=
  Nat.casesOn (motive := fun _ => List (Nat × Nat)) k acc
    (fun k' => Nat.casesOn (motive := fun _ => List (Nat × Nat)) k' (bad :: acc)
      (fun _ => cond (Nat.ble v lo) (f v uu acc) (ih (Nat.pred v) (f v uu acc))))

/-- Downward scan from `v`: the admissible values `v, v-1, …` (stopping after `lo`), each handed to `f`. -/
noncomputable def scanDown (D P B R lo TOP : Nat) (f : Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (fuel : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat) → List (Nat × Nat)) (fun _ acc => bad :: acc)
    (fun _ ih v acc => downStep lo f ih v (Nat.mul (absU D P B v) (absU D P B v))
      (kind TOP R v (Nat.mul (absU D P B v) (absU D P B v))) acc) fuel

/-- One step of the upward scan. -/
def upStep (f : Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (ih : Nat → List (Nat × Nat) → List (Nat × Nat)) (v uu k : Nat) (acc : List (Nat × Nat)) :
    List (Nat × Nat) :=
  Nat.casesOn (motive := fun _ => List (Nat × Nat)) k acc
    (fun k' => Nat.casesOn (motive := fun _ => List (Nat × Nat)) k' (bad :: acc)
      (fun _ => f v uu (ih (Nat.succ v) acc)))

/-- Upward scan from `v`: the admissible values `v, v+1, …`, each handed to `f`. -/
noncomputable def scanUp (D P B R TOP : Nat) (f : Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (fuel : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat) → List (Nat × Nat)) (fun _ acc => bad :: acc)
    (fun _ ih v acc => upStep f ih v (Nat.mul (absU D P B v) (absU D P B v))
      (kind TOP R v (Nat.mul (absU D P B v) (absU D P B v))) acc) fuel

/-- The child for the value `v` (with `uu = u²`, `R = E d_k`): the next level, or `bad` for an inexact division. -/
def child (OFF : Nat) (hd : Level) (ih : Nat → Nat → Bool → List (Nat × Nat) → List (Nat × Nat)) (X R : Nat)
    (z : Bool) (v uu : Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  cond (Nat.beq (Nat.mod (Nat.sub R uu) hd.D) 0)
    (ih (Nat.add X (Nat.mul v hd.w)) (Nat.div (Nat.sub R uu) hd.D) (z && Nat.beq v OFF) acc)
    (bad :: acc)

/-- One level, with `P`, `B` (so that `u = D v + P - B`), `R = E d_k`, the centre `v0` and the lower end `lo`.
A centre below `0` (`B < P`) is recorded as `bad`. -/
noncomputable def levelStep (K : Consts) (hd : Level)
    (ih : Nat → Nat → Bool → List (Nat × Nat) → List (Nat × Nat)) (X : Nat) (z : Bool) (acc : List (Nat × Nat))
    (P B R v0 lo : Nat) : List (Nat × Nat) :=
  cond (Nat.ble P B)
    (cond (Nat.ble lo v0)
      (scanDown hd.D P B R lo K.TOP (child K.OFF hd ih X R z) K.fuel v0
        (scanUp hd.D P B R K.TOP (child K.OFF hd ih X R z) K.fuel (Nat.succ v0) acc))
      (scanUp hd.D P B R K.TOP (child K.OFF hd ih X R z) K.fuel lo acc))
    (bad :: acc)

/-- `P` of a level: `OFF ∑ L⁻ + ∑_{j>k} max(L k j, 0) (x_j + OFF)`. -/
def Pof (K : Consts) (hd : Level) (X : Nat) : Nat :=
  Nat.add (Nat.mod (Nat.div (Nat.mul X hd.Lp) K.SH) K.MOD) hd.cP

/-- `B` of a level: `OFF ∑ L⁺ + d_{k+1} OFF + ∑_{j>k} max(-L k j, 0) (x_j + OFF)`. -/
def Bof (K : Consts) (hd : Level) (X : Nat) : Nat :=
  Nat.add (Nat.mod (Nat.div (Nat.mul X hd.Lm) K.SH) K.MOD) hd.cB

/-- The enumeration below a list of levels, from the packed partial vector `X`, the state `E` and the flag `z`
(all chosen coordinates zero); at the bottom, `leaf X E z acc`. -/
noncomputable def goL (K : Consts) (leaf : Nat → Nat → Bool → List (Nat × Nat) → List (Nat × Nat)) (lv : List Level) :
    Nat → Nat → Bool → List (Nat × Nat) → List (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → Nat → Bool → List (Nat × Nat) → List (Nat × Nat)) leaf
    (fun hd _ ih X E z acc =>
      levelStep K hd ih X z acc (Pof K hd X) (Bof K hd X) (Nat.mul E hd.dk)
        (Nat.div (Nat.sub (Bof K hd X) (Pof K hd X)) hd.D) (cond z K.OFF 0)) lv

/-- The leaf of the full enumeration: the record `(X, c - E)` of a nonzero vector. -/
def recLeaf (K : Consts) (X E : Nat) (z : Bool) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  cond z acc ((X, Nat.sub K.c E) :: acc)

/-- The leaf of the top levels: the state `(X, 2 E + z)`, the start of one chunk. -/
def stLeaf (X E : Nat) (z : Bool) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  (X, Nat.add (Nat.mul E 2) (cond z 1 0)) :: acc

/-- The enumeration with records at the bottom. -/
noncomputable def go (K : Consts) (lv : List Level) : Nat → Nat → Bool → List (Nat × Nat) → List (Nat × Nat) :=
  goL K (recLeaf K) lv

end KovalSRG69.Catalogue
