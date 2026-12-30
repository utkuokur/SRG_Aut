import SRG88K.PieceK

/-!
# Vectors of `E₈ × E₈` with linear constraints, for the kernel

`enum16 R1 R2 cs final S` lists the lists `A ++ Y` of 16 integers (doubled coordinates) with

* `A = (0, 0, 0, 0, 0, P, Q, −P − Q)`, `P`, `Q` even (the vectors of the first factor orthogonal to
  the six roots of `E₆`), `Y` eight integers of one parity with sum divisible by 4;
* sum of squares `S`;
* `0 ≤ ⟨A, r⟩` for the roots `r` of `R1` and `0 ≤ ⟨Y, r⟩` for the roots of `R2` (a chamber);
* `⟨A ++ Y, f⟩ ∈ vals` for every constraint `(f, vals)` of `cs`;
* `⟨A, f⟩ mod M ∈ res` for the congruences `(f, M, res)` of `cg1`, and the same for `Y` and `cg2`;
* the test `final`.

The search is depth-first on the coordinates of `Y` (`enumI`).  A prefix `p` is abandoned if a root
supported on the prefix has negative inner product, or if for a constraint no value `v` satisfies
`(v − ⟨p, f⟩)² ≤ |f_rest|² · (S − |p|²)` (Cauchy–Schwarz for the coordinates still to come; when `f`
is supported on the prefix this is the equation itself).  Completeness:
`SRG88O5O11.mem_enum16`.
-/

namespace SRG88K

/-- `f` vanishes after position `d`. -/
def supportWithin (f : List Int) (d : Nat) : Bool := (f.drop d).all fun x => decide (x = 0)

/-- The sum of the squares of the entries of `f` after position `d`. -/
def tailSq (f : List Int) (d : Nat) : Nat := sqI (f.drop d)

/-- `f` vanishes after position `d` and not before: its last nonzero entry is at `d − 1`. -/
def endsAt (f : List Int) (d : Nat) : Bool :=
  supportWithin f d && !decide (f.getD (d - 1) 0 = 0)

/-- The test of a prefix `p` of a vector with sum of squares `S`:
* `0 ≤ ⟨p, r⟩` for the roots `r ∈ R` whose last nonzero entry is the last position of `p`;
* `⟨p, f⟩ mod M ∈ res` for the congruences `(f, M, res) ∈ cg` whose `f` ends there;
* for every constraint `(f, vals) ∈ cs` some `v ∈ vals` with
  `(v − ⟨p, f⟩)² ≤ |f after p|² · (S − |p|²)`. -/
def keepG (R : List (List Int)) (cg : List (List Int × Nat × List Int))
    (cs : List (List Int × List Int)) (S : Nat) (p : List Int) : Bool :=
  (R.all fun r => !endsAt r p.length || decide (0 ≤ dotI p r)) &&
    ((cg.all fun c => !endsAt c.1 p.length ||
        c.2.2.any fun v => decide (Int.emod (dotI p c.1) (Int.ofNat c.2.1) = v)) &&
      (cs.all fun c => c.2.any fun v =>
        decide ((v - dotI p c.1) * (v - dotI p c.1) ≤
          Int.ofNat (tailSq c.1 p.length * (S - sqI p)))))

/-- The constraints for the second half, given the first half `A` (those supported on the first
half are tested on `A`). -/
def halves (cs : List (List Int × List Int)) (A : List Int) : List (List Int × List Int) :=
  (cs.filter fun c => !supportWithin c.1 8).map fun c =>
    (c.1.drop 8, c.2.map fun v => v - dotI A c.1)

/-- The first halves `(0, 0, 0, 0, 0, P, Q, −P − Q)` with `P`, `Q` even, `P², Q² ≤ S`. -/
def firstHalves (S : Nat) : List (List Int) :=
  (sqRange S (Nat.add S 1) 0).flatMap fun P => (sqRange S (Nat.add S 1) 0).map fun Q =>
    [0, 0, 0, 0, 0, P, Q, Int.neg (Int.add P Q)]

/-- A congruence `⟨A, f⟩ mod M ∈ res` holds. -/
def congOK (c : List Int × Nat × List Int) (A : List Int) : Bool :=
  c.2.2.any fun v => decide (Int.emod (dotI A c.1) (Int.ofNat c.2.1) = v)

/-- **The vectors of the chamber with the constraints `cs`** and the congruences `cg1` (first
half) and `cg2` (second half). -/
def enum16 (R1 R2 : List (List Int)) (cg1 cg2 : List (List Int × Nat × List Int))
    (cs : List (List Int × List Int)) (final : List Int → Bool) (S : Nat) : List (List Int) :=
  ((firstHalves S).filter fun A =>
      Nat.ble (sqI A) S && (nonnegAll R1 A && (cg1.all (congOK · A) && keepG [] [] cs S A))).flatMap
    fun A =>
      [0, 1].flatMap fun par =>
        (((enumI (keepG R2 cg2 (halves cs A) (S - sqI A)) par 8 (S - sqI A) []).filter fun Y =>
            decide (sumI Y % 4 = 0)).map fun Y => A ++ Y).filter final

/-! ### The roots of `A₂` and `E₇` -/

/-- The positive roots of `A₂` on the coordinates 5, 6, 7 (doubled). -/
def rootsA2 : List (List Int) :=
  [[0, 0, 0, 0, 0, 2, -2, 0], [0, 0, 0, 0, 0, 0, 2, -2], [0, 0, 0, 0, 0, 2, 0, -2]]

/-- A lattice vector that is positive on `rootsA2`. -/
def wA2 : List Int := [0, 0, 0, 0, 0, 2, 0, -2]

/-- The sign patterns of length `n` with an odd number of `−1`. -/
def oddSigns : Nat → List (List Int)
  | 0 => []
  | n + 1 => (oddSigns n).map (1 :: ·) ++ (evenSigns n).map (-1 :: ·)
where
  evenSigns : Nat → List (List Int)
    | 0 => [[]]
    | n + 1 => (evenSigns n).map (1 :: ·) ++ (oddSigns n).map (-1 :: ·)

/-- The 63 positive roots of `E₇ = (e₀ + e₁)^⊥` (doubled coordinates): `e₀ − e₁`, `e_p ± e_q` for
`2 ≤ p < q ≤ 7`, and `(½, −½, ±½, …, ±½)` with an odd number of minus signs among the last six. -/
def rootsE7 : List (List Int) :=
  [2, -2, 0, 0, 0, 0, 0, 0] ::
    (((List.range 8).flatMap fun p => (List.range 8).flatMap fun q =>
        if 2 ≤ p ∧ p < q then [twoL p q 2 (-2), twoL p q 2 2] else []) ++
      (oddSigns 6).map fun s => 1 :: -1 :: s)

/-- A lattice vector that is positive on `rootsE7`: `(12, −12, 7, 5, 4, 3, 2, 1)` doubled. -/
def wE7 : List Int := [24, -24, 14, 10, 8, 6, 4, 2]

/-! ### Normal forms by stages -/

/-- The vectors of sum of squares `S` in the chamber of the roots that fix the vectors of `Fx`, with
the prescribed inner products with them (`Fx`: vector and allowed dot products) and with `std`. -/
def stageList (R1 R2 : List (List Int)) (std Fx : List (List Int × List Int)) (S : Nat) :
    List (List Int) :=
  enum16 (R1.filter (orthAll (Fx.map fun f => f.1.take 8)))
    (R2.filter (orthAll (Fx.map fun f => f.1.drop 8))) [] [] (std ++ Fx) (fun _ => true) S

/-- The triples of pairwise orthogonal vectors of norm 4 with inner product 4 with `m`, each in the
chamber of the roots that fix `m` and the vectors before it. -/
def triplesOf (R1 R2 : List (List Int)) (std : List (List Int × List Int)) (m : List Int) :
    List (List (List Int)) :=
  (stageList R1 R2 std [(m, [16])] 16).flatMap fun a1 =>
    (stageList R1 R2 std [(m, [16]), (a1, [0])] 16).flatMap fun a2 =>
      (stageList R1 R2 std [(m, [16]), (a1, [0]), (a2, [0])] 16).map fun a3 => [a1, a2, a3]

end SRG88K
