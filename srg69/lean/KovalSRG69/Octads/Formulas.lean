import GraphCert.PB.Syntax
import KovalSRG69.Octads.Data.Lists
import KovalSRG69.Octads.Data.Planes

/-!
# The pseudo-Boolean formulas of the case split

The formulas of the hypothesis `hpb` of the main theorem (`pbFormulas`), without Mathlib: the compiled program
`octadsopb` (`OctadsOPB.lean`) prints them with the printer of `GraphCert/PB/Syntax.lean`, and CakePB checks the
printed text.  What "unsatisfiable" means: `GraphCert.PB.PBUnsat` (`GraphCert/PB/Semantics.lean`).

In the case formulas the variable of the octad with message `msg` (its first twelve coordinates) is `x_{msg+1}`;
the other variables of `x_1, …, x_4096` do not occur.  A constraint `Σ_O q(O) x_O ⋈ b` is given by the function `q` of
the octad's mask (`termsOf q`).

The formulas:
* `baseFormula`: points (23), pairs (7), disjoint octads, the counts 0/3 and 20/26;
* `compS` (variables: the 35 bisections of `B₀` = `Data.b0`): twenty are met, four in each parallel class of
  hyperplanes, and one blocking constraint per direction set of `Data.allSets`;
* `compO r` (variables: the 70 tetrads of `B₀`): one side per bisection, twenty in all, N3, "the direction set is the
  representative of class `r`", and one blocking constraint per orientation of class `r`;
* `caseFormula c`: `baseFormula`, `B₀` a member, the members meeting `B₀` in four points given by the orientation
  representative of `c`, and one of them fixed.
-/

namespace KovalSRG69.Octads

open GraphCert.PB KovalSRG69.Octads.Data

local notation "ℕ" => Nat
local notation "ℤ" => Int

/-! ### The octad variables -/

/-- The messages of the octads. -/
def octMsgs : List ℕ := (List.range 4096).filter fun msg => pop24 (xorSpan msg) == 8

/-- The terms `Σ_O q(O) x_O` (octads with weight 0 left out). -/
def termsOf (q : ℕ → ℤ) : List SignedTerm :=
  (octMsgs.filter fun msg => q (xorSpan msg) != 0).map fun msg => ⟨((msg + 1 : ℕ) : ℤ), q (xorSpan msg)⟩

/-! ### Constraints -/

/-- `Σ_O q(O) x_O = b`. -/
def cEq (q : ℕ → ℤ) (b : ℤ) : PBConstraint := ⟨termsOf q, true, b⟩

/-- `Σ_O q(O) x_O ≥ b`. -/
def cGe (q : ℕ → ℤ) (b : ℤ) : PBConstraint := ⟨termsOf q, false, b⟩

/-- `[cond]` as an integer. -/
def ind (b : Bool) : ℤ := if b then 1 else 0

/-! ### The design -/

def pointC (p : ℕ) : PBConstraint := cEq (fun m => ind (m.testBit p)) 23

def pairC (p q : ℕ) : PBConstraint := cEq (fun m => ind (m.testBit p && m.testBit q)) 7

/-- Two disjoint octads (masks `o`, `o'`) are not both members. -/
def disjC (o o' : ℕ) : PBConstraint := cGe (fun m => -ind (m == o) - ind (m == o')) (-1)

/-- `n₀(O) + 3 [O ∈ F] = 3`. -/
def zeroC (o : ℕ) : PBConstraint := cEq (fun m => ind (m &&& o == 0) + 3 * ind (m == o)) 3

/-- `n₄(O) + 6 [O ∈ F] = 26`. -/
def fourC (o : ℕ) : PBConstraint := cEq (fun m => ind (pop24 (m &&& o) == 4) + 6 * ind (m == o)) 26

/-! ### The tetrads and the bisections of `B₀`

The formulas of levels 1 and 2 have other variables than the octads: `compS` has the variable `y_{i+1}` for the
bisection `dirs[i]` of `B₀` ("some member meets `B₀` in a side of it"), `compO r` the variable `t_{i+1}` for the
tetrad `tetsB0[i]` ("some member meets `B₀` in it"). -/

/-- The complement of `h` in the complement of `B₀`. -/
def cohyp (h : ℕ) : ℕ := 16777215 ^^^ b0 ^^^ h

/-- The bisection of `B₀` with the side `a`, given by its smaller side. -/
def dirOf (a : ℕ) : ℕ := if a < b0 ^^^ a then a else b0 ^^^ a

/-- The 35 bisections of `B₀`, by their smaller sides. -/
def dirs : List ℕ := tetsB0.filter fun a => a < b0 ^^^ a

/-- The four octads through the tetrad `a` of `B₀` other than `B₀`. -/
def throughOf (a : ℕ) : List ℕ := masks 4 (throughP.getD (tetsB0.idxOf a) 0)

/-- The planes of the bisection `d` lie in the parallel class of the hyperplane `h`: the octads through `d` miss `h`
or its complement. -/
def wDir (h d : ℕ) : Bool := (throughOf d).any fun q => q &&& h == 0 || q &&& cohyp h == 0

/-- The terms `Σ_i q(keys[i]) y_{i+1}` (terms with weight 0 left out). -/
def keyTerms (keys : List ℕ) (q : ℕ → ℤ) : List SignedTerm :=
  ((List.range keys.length).filter fun i => q (keys.getD i 0) != 0).map
    fun i => ⟨((i + 1 : ℕ) : ℤ), q (keys.getD i 0)⟩

/-- `Σ_i q(keys[i]) y_{i+1} = b`. -/
def kEq (keys : List ℕ) (q : ℕ → ℤ) (b : ℤ) : PBConstraint := ⟨keyTerms keys q, true, b⟩

/-- `Σ_i q(keys[i]) y_{i+1} ≥ b`. -/
def kGe (keys : List ℕ) (q : ℕ → ℤ) (b : ℤ) : PBConstraint := ⟨keyTerms keys q, false, b⟩

/-- Level 1: twenty bisections are met. -/
def dSumC : PBConstraint := kEq dirs (fun _ => 1) 20

/-- Level 1: four of the met bisections have their planes in the parallel class of `h`. -/
def dHypC (h : ℕ) : PBConstraint := kEq dirs (fun d => ind (wDir h d)) 4

/-- Level 1: some bisection of `L` (given by one side each) is met. -/
def dBlockS (L : List ℕ) : PBConstraint := kGe dirs (fun d => ind (L.contains d || L.contains (b0 ^^^ d))) 1

/-- Level 2: at most one of `a`, `B₀ ∖ a` is met. -/
def tBisC (a : ℕ) : PBConstraint := kGe tetsB0 (fun t => -ind (t == a || t == b0 ^^^ a)) (-1)

/-- Level 2: twenty tetrads are met. -/
def tSumC : PBConstraint := kEq tetsB0 (fun _ => 1) 20

/-- Level 2: `#{met a : |a ∩ x| = 3} - 2 [B₀ ∖ x met] = 4`. -/
def tN3C (x : ℕ) : PBConstraint :=
  kEq tetsB0 (fun t => ind (pop24 (t &&& x) == 3) - 2 * ind (t == b0 ^^^ x)) 4

/-- Level 2: no side of a bisection of `L` is met. -/
def tUnchosenC (L : List ℕ) : PBConstraint := kEq tetsB0 (fun t => ind ((sides b0 L).contains t)) 0

/-- Level 2: at most 19 tetrads of `o` are met. -/
def tBlockO (o : List ℕ) : PBConstraint := kGe tetsB0 (fun t => -ind (o.contains t)) (-19)

/-! ### The formulas -/

/-- The 759 octads (masks), by message. -/
def octList : List ℕ := octMsgs.map xorSpan

def pairList : List (ℕ × ℕ) :=
  (List.range 24).flatMap fun p => ((List.range 24).filter fun q => p < q).map fun q => (p, q)

def disjList : List (ℕ × ℕ) :=
  octList.flatMap fun o => (octList.filter fun o' => o < o' && o &&& o' == 0).map fun o' => (o, o')

def baseFormula : List PBConstraint :=
  (List.range 24).map pointC ++ pairList.map (fun pq => pairC pq.1 pq.2) ++
    disjList.map (fun oo => disjC oo.1 oo.2) ++ octList.map zeroC ++ octList.map fourC

/-- **Level 1**: the bisections met form one of the direction sets of `Data.allSets` (in the variables `y`). -/
def compS : List PBConstraint := [dSumC] ++ hyps.map dHypC ++ allSets.map fun e => dBlockS (masks 15 e.1)

/-- The constraints of level 2 which every design satisfies (in the variables `t`). -/
def tetLocal : List PBConstraint := tetsB0.map tBisC ++ [tSumC] ++ tetsB0.map tN3C

/-- **Level 2**: with the direction set of class `r`, the tetrads met form one of the orientations of class `r`. -/
def compO (r : ℕ) : List PBConstraint :=
  tetLocal ++ [tUnchosenC (masks 15 (reps.getD r 0))] ++ (allOrients r).map fun e => tBlockO (masks 20 e.1)

/-- The orientation representative of a case. -/
def caseRep (c : ℕ × ℕ × ℕ × ℕ) : List ℕ := masks 20 ((oreps.getD c.1 []).getD c.2.1 0)

def caseFormula (c : ℕ × ℕ × ℕ × ℕ) : List PBConstraint :=
  baseFormula ++ [cGe (fun m => ind (m == b0)) 1] ++
    tetsB0.map (fun a => cEq (fun m => ind (m &&& b0 == a)) (if (caseRep c).contains a then 1 else 0)) ++
    [cGe (fun m => ind (m == (masks 4 c.2.2.2).getD 0 0)) 1]

end KovalSRG69.Octads
