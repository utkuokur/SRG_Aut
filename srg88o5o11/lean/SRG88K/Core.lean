import SRG88K.Tables

/-!
# The search for the kernel

The tests of `SRG88Check.Search`, organised by four orbits and written so that `decide +kernel`
evaluates them quickly: no arrays, literal tables, the functions `Nat.add`, `Nat.mul`, … (which
the kernel computes on binary numbers) written out in the inner loops.

A *core* is `(S_0, D_0u, D_0v, S_u, S_v, D_uv)`: the blocks among the first orbit and the two
base orbits.

* **Positivity.**  A polynomial in `ℤ[x]/(x¹¹ − 1)` with non-negative coefficients is packed into
  one number, `Σ c_d W^d` with `W = 2⁶⁴`, modulo `N = W¹¹ − 1`; products of polynomials are products
  of numbers.  A principal minor of `M = 3 − B` or of `9 − M`, written as `P − Q` with `P, Q`
  non-negative, is refuted by a witness `w = β β*` when `11 (w P)₀ + (Σ w)(Σ Q) < 11 (w Q)₀ +
  (Σ w)(Σ P)` (`pairBadP`, `triBadP`).
* **Tables.**  For `(S_0, D_0b, S_b)`, `b` a base orbit, a table lists for every `D_0j` and `S_j`
  the blocks `D_bj` that pass the positivity tests of the orbits `0, b, j` (`tabOKK` checks it).
* **Four orbits.**  The candidates `(S_j, D_uj, D_vj)` of an orbit `j` are the entries of the two
  tables for which the principal minor on `0, u, v, j` vanishes at every character (`candsT`);
  `refuteT` continues with the next orbits, `leafK` is the whole test of a list of cores.
-/

namespace SRG88K

open SRG88Check

/-! ### Packed polynomials -/

/-- The polynomial `Σ_{d ∈ m} x^d`. -/
def spread (m : Nat) : Nat := Nat.land (Nat.mul m spK) spM

/-- The polynomial `Σ_{d ∈ m} x^(−d)`. -/
def spreadNeg (m : Nat) : Nat := Nat.land (Nat.mul m spK') spM

def mulN (x y : Nat) : Nat := Nat.mod (Nat.mul x y) Nw

def packL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul Wb (packL xs))

def sumL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (sumL xs)

/-- The witnesses `w = β β*` (packed, not reduced) with the sums of their coefficients; the lists
of `betaP` are symmetric, so `β* = β`. -/
def witP : List (Nat × Nat) :=
  betaP.map fun l => (Nat.mul (packL l) (packL l), Nat.mul (sumL l) (sumL l))

/-- The witness `(ww, sw)` refutes `P − Q ≥ 0`; `sP`, `sQ` are the sums of the coefficients. -/
def negW1 (P Q sP sQ ww sw : Nat) : Bool :=
  Nat.blt (Nat.mul sw sP) W1 && (Nat.blt (Nat.mul sw sQ) W1 &&
    Nat.blt (Nat.add (Nat.mul 11 (Nat.mod (Nat.mod (Nat.mul ww P) Nw) Wb)) (Nat.mul sw sQ))
      (Nat.add (Nat.mul 11 (Nat.mod (Nat.mod (Nat.mul ww Q) Nw) Wb)) (Nat.mul sw sP)))

def negAnyP (P Q sP sQ : Nat) : Bool := witP.any fun w => negW1 P Q sP sQ w.1 w.2

/-- Two orbits with the diagonal blocks `a`, `e` (sizes `na`, `ne`) and the block `b` between
them (size `nb`; `bs` is `b*`): a `2 × 2` principal minor of `M` or of `9 − M` is negative under
a witness. -/
def pairBadP (na ne nb a e b bs : Nat) : Bool :=
  negAnyP (Nat.add 9 (mulN a e)) (Nat.add (Nat.mul 3 (Nat.add a e)) (mulN b bs))
      (Nat.add 9 (Nat.mul na ne)) (Nat.add (Nat.mul 3 (Nat.add na ne)) (Nat.mul nb nb)) ||
    negAnyP (mulN (Nat.add 6 a) (Nat.add 6 e)) (mulN b bs)
      (Nat.mul (Nat.add 6 na) (Nat.add 6 ne)) (Nat.mul nb nb)

/-- Three orbits with the diagonal blocks `a, e, i` and the blocks `b, c, f` between the first and
second, first and third, second and third: a `3 × 3` principal minor of `M` or of `9 − M` is
negative under a witness. -/
def triBadP (na ne ni nb nc nf a e i b bs c cs f fs : Nat) : Bool :=
  negAnyP
      (Nat.add (Nat.add 27 (Nat.mul 3 (Nat.add (Nat.add (mulN a e) (mulN a i)) (mulN e i))))
        (Nat.add (Nat.add (mulN (mulN f fs) a) (mulN (mulN b bs) i)) (mulN (mulN c cs) e)))
      (Nat.add (Nat.add (Nat.mul 9 (Nat.add (Nat.add a e) i)) (mulN (mulN a e) i))
        (Nat.add (Nat.mul 3 (Nat.add (Nat.add (mulN f fs) (mulN b bs)) (mulN c cs)))
          (Nat.add (mulN (mulN b f) cs) (mulN (mulN c bs) fs))))
      (Nat.add (Nat.add 27 (Nat.mul 3 (Nat.add (Nat.add (Nat.mul na ne) (Nat.mul na ni)) (Nat.mul ne ni))))
        (Nat.add (Nat.add (Nat.mul (Nat.mul nf nf) na) (Nat.mul (Nat.mul nb nb) ni)) (Nat.mul (Nat.mul nc nc) ne)))
      (Nat.add (Nat.add (Nat.mul 9 (Nat.add (Nat.add na ne) ni)) (Nat.mul (Nat.mul na ne) ni))
        (Nat.add (Nat.mul 3 (Nat.add (Nat.add (Nat.mul nf nf) (Nat.mul nb nb)) (Nat.mul nc nc)))
          (Nat.add (Nat.mul (Nat.mul nb nf) nc) (Nat.mul (Nat.mul nc nb) nf)))) ||
    negAnyP
      (Nat.add (mulN (mulN (Nat.add 6 a) (Nat.add 6 e)) (Nat.add 6 i))
        (Nat.add (mulN (mulN b f) cs) (mulN (mulN c bs) fs)))
      (Nat.add (Nat.add (mulN (mulN f fs) (Nat.add 6 a)) (mulN (mulN b bs) (Nat.add 6 i)))
        (mulN (mulN c cs) (Nat.add 6 e)))
      (Nat.add (Nat.mul (Nat.mul (Nat.add 6 na) (Nat.add 6 ne)) (Nat.add 6 ni))
        (Nat.add (Nat.mul (Nat.mul nb nf) nc) (Nat.mul (Nat.mul nc nb) nf)))
      (Nat.add (Nat.add (Nat.mul (Nat.mul nf nf) (Nat.add 6 na)) (Nat.mul (Nat.mul nb nb) (Nat.add 6 ni)))
        (Nat.mul (Nat.mul nc nc) (Nat.add 6 ne)))

/-! ### Tables of blocks that pass positivity -/

/-- `D_0j ↦ (S_j ↦ entries of the blocks D_bj)`. -/
abbrev Tab := List (Nat × List (Nat × List BEntry))

/-- For lists of orbits `j` with the same sizes: their table. -/
abbrev KTab := List (List Nat × Tab)

def lk {α : Type} (key : Nat) : List (Nat × List α) → List α
  | [] => []
  | (k, v) :: rest => bif Nat.beq k key then v else lk key rest

def memN (j : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => Nat.beq x j || memN j xs

def lkJ (j : Nat) : KTab → Option Tab
  | [] => none
  | (js, t) :: rest => bif memN j js then some t else lkJ j rest

/-- The entries to try for the orbit `j`: those of the table, all of them without a table. -/
def listFor (full : List BEntry) (D0j S : Nat) : Option Tab → List BEntry
  | none => full
  | some t => lk S (lk D0j t)

def mkEntryS (B : Nat) : BEntry :=
  ⟨B, neg (trSlow B 1), neg (trSlow B 10), neg (trSlow B 2), neg (trSlow B 9)⟩

/-- The list contains the entry of the block `X`. -/
def hasEntry (X : Nat) (l : List BEntry) : Bool :=
  l.any fun en => Nat.beq en.B X && (Nat.beq en.c1 (neg (trSlow X 1)) &&
    (Nat.beq en.r1 (neg (trSlow X 10)) && (Nat.beq en.c2 (neg (trSlow X 2)) &&
      Nat.beq en.r2 (neg (trSlow X 9)))))

/-- The table `t` of `(S0, D, S)` (blocks of the orbits 0 and `b`; sizes `n0`, `nb`, `n0b`) for an
orbit `j` (sizes `nj`, `n0j`, `nbj`) contains every block `X = D_bj` that passes positivity. -/
def tabCheck (n0 nb nj n0b n0j nbj S0 D S : Nat) (t : Tab) : Bool :=
  rotMin3L.all fun D0j =>
    (symL nj).all fun Sj =>
      pairBadP n0 nj n0j (spread S0) (spread Sj) (spread D0j) (spreadNeg D0j) ||
        (setsL nbj).all fun X =>
          pairBadP nb nj nbj (spread S) (spread Sj) (spread X) (spreadNeg X) ||
            (triBadP n0 nb nj n0b n0j nbj (spread S0) (spread S) (spread Sj) (spread D) (spreadNeg D)
                (spread D0j) (spreadNeg D0j) (spread X) (spreadNeg X) ||
              hasEntry X (lk Sj (lk D0j t)))

/-- The tables of `(S0, D, S)` (for the base orbit `u`) are complete. -/
def tabOKK (sp : Spec) (S0 D S : Nat) (T : KTab) : Bool :=
  T.all fun p =>
    match p.1 with
    | [] => true
    | j0 :: _ =>
      p.1.all (fun j => Nat.beq (sp.q j j) (sp.q j0 j0) && (Nat.beq (sp.q 0 j) (sp.q 0 j0) &&
        Nat.beq (sp.q sp.u j) (sp.q sp.u j0))) &&
      tabCheck (sp.q 0 0) (sp.q sp.u sp.u) (sp.q j0 j0) (sp.q 0 sp.u) (sp.q 0 j0) (sp.q sp.u j0)
        S0 D S p.2

/-- The table of `(S0, D, S)` for the orbit `j0`, computed (used to generate the files). -/
def buildTab (n0 nb nj n0b n0j nbj S0 D S : Nat) : Tab :=
  rotMin3L.map fun D0j =>
    (D0j, (symL nj).map fun Sj =>
      (Sj, if pairBadP n0 nj n0j (spread S0) (spread Sj) (spread D0j) (spreadNeg D0j) then []
        else ((setsL nbj).filter fun X =>
          !(pairBadP nb nj nbj (spread S) (spread Sj) (spread X) (spreadNeg X) ||
            triBadP n0 nb nj n0b n0j nbj (spread S0) (spread S) (spread Sj) (spread D) (spreadNeg D)
              (spread D0j) (spreadNeg D0j) (spread X) (spreadNeg X))).map mkEntryS))

def buildKTab (sp : Spec) (groups : List (List Nat)) (S0 D S : Nat) : KTab :=
  if pairBadP (sp.q 0 0) (sp.q sp.u sp.u) (sp.q 0 sp.u) (spread S0) (spread S) (spread D)
      (spreadNeg D) then []
  else groups.map fun js =>
    let j0 := js.headD 0
    (js, buildTab (sp.q 0 0) (sp.q sp.u sp.u) (sp.q j0 j0) (sp.q 0 sp.u) (sp.q 0 j0) (sp.q sp.u j0)
      S0 D S)

/-! ### The four-orbit test over `F_67` -/

def dgS (S k : Nat) : Nat := (3 + neg (trSlow S k)) % 67

def adjAtS (S0 D0u D0v Su Sv Duv k : Nat) : Adj3 :=
  let k' := (11 - k) % 11
  mkAdj3 (dgS S0 k) (neg (trSlow D0u k)) (neg (trSlow D0v k)) (neg (trSlow D0u k')) (dgS Su k)
    (neg (trSlow Duv k)) (neg (trSlow D0v k')) (neg (trSlow Duv k')) (dgS Sv k)

def minorOKS (A3 : Adj3) (D0j S A B k : Nat) : Bool :=
  let k' := 11 - k
  quad A3 (neg (trSlow D0j k')) (neg (trSlow A k')) (neg (trSlow B k')) (neg (trSlow D0j k))
    (neg (trSlow A k)) (neg (trSlow B k)) == dgS S k * A3.det % 67

def mixedOKS (A3 : Adj3) (D0i Ai Bi D0j Aj Bj D k : Nat) : Bool :=
  let k' := 11 - k
  quad A3 (neg (trSlow D0i k')) (neg (trSlow Ai k')) (neg (trSlow Bi k')) (neg (trSlow D0j k))
    (neg (trSlow Aj k)) (neg (trSlow Bj k)) == neg (trSlow D k) * A3.det % 67

/-- A core: the blocks `S_0, D_0u, D_0v, S_u, S_v, D_uv`. -/
structure CoreK where
  S0 : Nat
  D0u : Nat
  D0v : Nat
  Su : Nat
  Sv : Nat
  Duv : Nat

def CoreK.adj (c : CoreK) (k : Nat) : Adj3 := adjAtS c.S0 c.D0u c.D0v c.Su c.Sv c.Duv k

/-- The compiled version of `scanT`. -/
def scanTImpl (t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 : Nat) (full : Nat → Bool) (S A : Nat) :
    List BEntry → List (Nat × Nat × Nat)
  | [] => []
  | b :: bs =>
    bif Nat.beq (Nat.mod (Nat.add (Nat.add α1 (Nat.mul β1 b.c1))
          (Nat.mul b.r1 (Nat.add γ1 (Nat.mul δ1 b.c1)))) 67) t1 &&
        (Nat.beq (Nat.mod (Nat.add (Nat.add α2 (Nat.mul β2 b.c2))
          (Nat.mul b.r2 (Nat.add γ2 (Nat.mul δ2 b.c2)))) 67) t2 && full b.B)
    then (S, A, b.B) :: scanTImpl t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 full S A bs
    else scanTImpl t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 full S A bs

/-- The entries `b` of the list whose value of the quadratic form at the characters 1 and 2 is the
right-hand side `t1`, `t2`, and that pass the full test: as triples `(S, A, b.B)`.  Written with
the recursors, which the kernel evaluates in the fewest steps. -/
@[implemented_by scanTImpl]
def scanT (t1 α1 β1 γ1 δ1 t2 α2 β2 γ2 δ2 : Nat) (full : Nat → Bool) (S A : Nat)
    (l : List BEntry) : List (Nat × Nat × Nat) :=
  @List.rec BEntry (fun _ => List (Nat × Nat × Nat)) [] (fun b _ ih =>
    @Bool.rec (fun _ => List (Nat × Nat × Nat)) ih
      (@Bool.rec (fun _ => List (Nat × Nat × Nat)) ih
        (@Bool.rec (fun _ => List (Nat × Nat × Nat)) ih ((S, A, b.B) :: ih) (full b.B))
        (Nat.beq (Nat.mod (Nat.add (Nat.add α2 (Nat.mul β2 b.c2))
          (Nat.mul b.r2 (Nat.add γ2 (Nat.mul δ2 b.c2)))) 67) t2))
      (Nat.beq (Nat.mod (Nat.add (Nat.add α1 (Nat.mul β1 b.c1))
        (Nat.mul b.r1 (Nat.add γ1 (Nat.mul δ1 b.c1)))) 67) t1)) l

/-- The candidates `(S_j, D_uj, D_vj)` of the orbit `j` with the block `D0j` at orbit 0: the
entries of the tables (all blocks without a table) for which the principal minor on `0, u, v, j`
vanishes at every character. -/
def candsT (sp : Spec) (c : CoreK) (j D0j : Nat) (TU TV : KTab) : List (Nat × Nat × Nat) :=
  (symL (sp.q j j)).flatMap fun S =>
    (listFor (entL (sp.q sp.u j)) D0j S (lkJ j TU)).flatMap fun a =>
      scanT (dgS S 1 * (c.adj 1).det % 67)
        (coefα (c.adj 1) (neg (trSlow D0j 10)) a.r1 (neg (trSlow D0j 1)) a.c1)
        (coefβ (c.adj 1) (neg (trSlow D0j 10)) a.r1) (coefγ (c.adj 1) (neg (trSlow D0j 1)) a.c1)
        (c.adj 1).a22
        (dgS S 2 * (c.adj 2).det % 67)
        (coefα (c.adj 2) (neg (trSlow D0j 9)) a.r2 (neg (trSlow D0j 2)) a.c2)
        (coefβ (c.adj 2) (neg (trSlow D0j 9)) a.r2) (coefγ (c.adj 2) (neg (trSlow D0j 2)) a.c2)
        (c.adj 2).a22
        (fun B => ks.all fun k => minorOKS (c.adj k) D0j S a.B B k) S a.B
        (listFor (entL (sp.q sp.v j)) D0j S (lkJ j TV))

/-- The orbit `j` with `D0j` and its triple is compatible with every chosen orbit
`(i, D_0i, S_i, D_ui, D_vi)`: some block `D i j` makes the mixed minor vanish at every `k`. -/
def compatT (sp : Spec) (c : CoreK) (chosen : List (Nat × Nat × Nat × Nat × Nat)) (j D0j : Nat)
    (t : Nat × Nat × Nat) : Bool :=
  chosen.all fun p =>
    (setsL (sp.q p.1 j)).any fun D =>
      ks.all fun k => mixedOKS (c.adj k) p.2.1 p.2.2.2.1 p.2.2.2.2 D0j t.2.1 t.2.2 D k

/-- No choice of the blocks of the remaining orbits (the block at orbit 0 least among its
translates) is compatible with the chosen ones. -/
def refuteT (sp : Spec) (c : CoreK) (TU TV : KTab) :
    List Nat → List (Nat × Nat × Nat × Nat × Nat) → Bool
  | [], _ => false
  | j :: rest, chosen =>
    rotMin3L.all fun D0j =>
      (candsT sp c j D0j TU TV).all fun t =>
        !compatT sp c chosen j D0j t || refuteT sp c TU TV rest ((j, D0j, t) :: chosen)

/-- No graph in standard form has the blocks `S0, D0u, D0v, Su, Sv` and `D_uv` in the list;
`TU`, `TV` are the tables of `(S0, D0u, Su)` and `(S0, D0v, Sv)`. -/
def leafK (sp : Spec) (S0 Du Dv Su Sv : Nat) (Duvs : List Nat) (TU TV : KTab) : Bool :=
  pairBadP (sp.q 0 0) (sp.q sp.u sp.u) (sp.q 0 sp.u) (spread S0) (spread Su) (spread Du)
      (spreadNeg Du) ||
    (pairBadP (sp.q 0 0) (sp.q sp.v sp.v) (sp.q 0 sp.v) (spread S0) (spread Sv) (spread Dv)
        (spreadNeg Dv) ||
      Duvs.all fun Duv =>
        pairBadP (sp.q sp.u sp.u) (sp.q sp.v sp.v) (sp.q sp.u sp.v) (spread Su) (spread Sv)
            (spread Duv) (spreadNeg Duv) ||
          (triBadP (sp.q 0 0) (sp.q sp.u sp.u) (sp.q sp.v sp.v) (sp.q 0 sp.u) (sp.q 0 sp.v)
              (sp.q sp.u sp.v) (spread S0) (spread Su) (spread Sv) (spread Du) (spreadNeg Du)
              (spread Dv) (spreadNeg Dv) (spread Duv) (spreadNeg Duv) ||
            refuteT sp ⟨S0, Du, Dv, Su, Sv, Duv⟩ TU TV sp.others []))

/-! ### The cases -/

/-- The first orbit matrix with another order of the orbits `1, 2, 3, 4, 7`: the third coclique
orbit first, which leaves the fewest candidates. -/
def spec1K : Spec := { spec1 with others := [7, 1, 2, 3, 4] }


/-- The mask of `m · D`. -/
def mulMask (m D : Nat) : Nat :=
  ((List.range 11).map fun d => if D.testBit d then 2 ^ (m * d % 11) else 0).sum

/-- Representatives of the symmetric 6-sets up to multiplication by a unit of `Z_11`. -/
def repsS0 : List Nat := (symL 6).filter fun S => (List.range 10).all fun m => S ≤ mulMask (m + 1) S

/-- The triples `(S_0, D_0u, D_0v)` of the search: `S_0` a representative, `D_0u ≤ D_0v` least
among their translates. -/
def triplesK : List (Nat × Nat × Nat) :=
  repsS0.flatMap fun S0 => rotMin3L.flatMap fun Du =>
    rotMin3L.filterMap fun Dv => if Du ≤ Dv then some (S0, Du, Dv) else none

end SRG88K
