import SRG88O5O11.ConfSearchCore
import SRG88K.Data.OrbitMatrices
import Std.Data.HashMap

/-!
# The configuration search: the witness words of the symmetry breaking (no Mathlib)

`ConfSearch.sound` holds for every pair of witness tables `wit0`, `wit1` (a candidate is excluded from
`R0` or `R1` only when a listed word is checked to map it to a smaller key).  This file defines the
tables the emitter uses, as total functions (no `partial`, no `while`), so that `pre C` below is
an honest Lean term and the instances `inst C Q (pre C) m m1` are well defined:

* `wit0`: on the type list of `v₀`, the orbits of the checked generators are computed with hash
  tables; a vector that is not the least of its orbit gets one word to a smaller vector (one
  letter if a letter decreases the key, otherwise the path to the minimum).  So `R0` is the list
  of the orbit minima.
* `wit1 m`: for an orbit minimum `m`, up to 40 Schreier words of the stabiliser of `m` (pseudo-
  random, fixed seed) act on the vectors `c` whose pattern with `m` is a block pattern; a vector
  that is not the least of its orbit gets a word fixing `m` to a smaller vector, and one more
  witness that also uses a rotation `ζ^r` (valid for the merged orbits only).

Nothing here is trusted or proved; a mistake can only make `R0`, `R1` longer.
-/

namespace SRG88O5O11.ConfSearch

open Std (HashMap)

/-- Rows to columns (24 × 24). -/
def transp (A : List (List Int)) : List (List Int) :=
  (List.range 24).map fun i => A.map fun c => c.getD i 0

/-- The matrix (columns, for `vm`) of a word: `applyW C x w = vm x (matOfW C w)`. -/
def matOfW (C : Cls) (w : List Nat) : List (List Int) :=
  transp ((List.range 24).map fun i => applyW C (unit i) w)

/-- The table from keys to positions. -/
def mkIdx (keys : Array Int) : HashMap Int Nat := Id.run do
  let mut m : HashMap Int Nat := {}
  for i in [0:keys.size] do
    m := m.insert keys[i]! i
  return m

/-- The permutation of the positions induced by `f` (a vector outside the list stays put). -/
def permOf (V : Array (List Int)) (idx : HashMap Int Nat) (f : List Int → List Int) : Array Nat :=
  V.mapIdx fun i x => idx.getD (key (f x)) i

/-- The inverse of a permutation of `0, …, n − 1`. -/
def invPerm (p : Array Nat) : Array Nat := Id.run do
  let mut q := Array.replicate p.size 0
  for i in [0:p.size] do
    q := q.set! p[i]! i
  return q

/-- For every position: `none` for the least key of its orbit under the permutations, otherwise
`(k, j)` with `perms[k][i] = j` and `j` one step closer to that minimum. -/
def toMin (keys : Array Int) (perms : Array (Array Nat)) : Array (Option (Nat × Nat)) := Id.run do
  let n := keys.size
  let invs := perms.map invPerm
  let order := (List.range n).mergeSort fun a b => decide (keys[a]! ≤ keys[b]!)
  let mut vis := Array.replicate n false
  let mut nxt : Array (Option (Nat × Nat)) := Array.replicate n none
  let mut queue : Array Nat := Array.mkEmpty n
  for m in order do
    if !vis[m]! then
      vis := vis.set! m true
      let start := queue.size
      queue := queue.push m
      -- every position enters the queue once: at most `n` steps
      for h in [start:n] do
        if h < queue.size then
          let y := queue[h]!
          for k in [0:invs.size] do
            let x := invs[k]![y]!
            if !vis[x]! then
              vis := vis.set! x true
              nxt := nxt.set! x (some (k, y))
              queue := queue.push x
        else break
  return nxt

/-- The letters on the way from position `i` to the minimum of its orbit. -/
def wordTo (nxt : Array (Option (Nat × Nat))) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, i =>
    match nxt[i]! with
    | none => []
    | some (k, j) => k :: wordTo nxt fuel j

/-- The data of the first table. -/
structure W0 where
  f : List Int → List (List Nat)
  V : Array (List Int)
  keys : Array Int
  perms : Array (Array Nat)
  nxt : Array (Option (Nat × Nat))

/-- The first table, for the type list `tl0`. -/
def mkW0 (C : Cls) (tl0 : List (List Int)) : W0 :=
  let V := tl0.toArray
  let keys := V.map key
  let idx := mkIdx keys
  let perms : Array (Array Nat) := ((gensAll C).map fun g =>
    if autB C g then permOf V idx (fun x => vm x g) else Array.range V.size).toArray
  let nxt := toMin keys perms
  { f := fun c =>
      match idx[key c]? with
      | none => []
      | some i =>
        match nxt[i]! with
        | none => []
        | some _ =>
          match (List.range perms.size).find? fun k => decide (keys[perms[k]![i]!]! < keys[i]!) with
          | some k => [[k]]
          | none => [wordTo nxt V.size i]
    V := V, keys := keys, perms := perms, nxt := nxt }

/-- One step of the pseudo-random sequence (64 bits). -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- The 32 block patterns. -/
def allPats : List (List Int) := (List.range 6).flatMap allowed

/-- The table of `wit1` for one `m`: the vectors, their keys and positions, the Schreier words,
the permutations (the last one is `ζ`), and the two structures of minima (without and with `ζ`). -/
structure T1 where
  keys : Array Int
  idx : HashMap Int Nat
  words : Array (List Nat)
  perms : Array (Array Nat)
  nxtA : Array (Option (Nat × Nat))
  nxtB : Array (Option (Nat × Nat))

/-- The letters of the tree path from the root to position `y` (in front of `acc`). -/
def rootPath (par : Array (Option (Nat × Nat))) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, y, acc =>
    match par[y]! with
    | none => acc
    | some (k, j) => rootPath par fuel j (k :: acc)

/-- The number of Schreier words. -/
def nSchreier : Nat := 40

/-- The table for the orbit minimum at position `i0` of the first table. -/
def mkT1 (C : Cls) (tl0 tl2 : List (List Int)) (w0 : W0) (i0 : Nat) : T1 := Id.run do
  let n := w0.V.size
  let m := w0.V[i0]!
  -- the tree of the orbit of `m`: `par[x] = (k, j)` with `perms[k][j] = x`
  let mut par : Array (Option (Nat × Nat)) := Array.replicate n none
  let mut vis := Array.replicate n false
  let mut orb : Array Nat := #[i0]
  vis := vis.set! i0 true
  for h in [0:n] do
    if h < orb.size then
      let j := orb[h]!
      for k in [0:w0.perms.size] do
        let x := w0.perms[k]![j]!
        if !vis[x]! then
          vis := vis.set! x true
          par := par.set! x (some (k, j))
          orb := orb.push x
    else break
  -- Schreier words: path to `j`, a letter `k`, the path from the image back to `m`
  let idm := matOfW C []
  let mut s := lcg (12345 + i0)
  let mut words : Array (List Nat) := #[]
  let mut mats : Array (List (List Int)) := #[]
  for _ in [0:20 * nSchreier] do
    if words.size < nSchreier then
      s := lcg s
      let j := orb[(s / 4294967296) % orb.size]!
      s := lcg s
      let k := (s / 4294967296) % w0.perms.size
      let w := rootPath par n j [] ++ [k] ++ wordTo w0.nxt n (w0.perms[k]![j]!)
      let M := matOfW C w
      if M != idm && !mats.contains M then
        words := words.push w
        mats := mats.push M
  -- the vectors that can be candidates for this `m`
  let mA := xAof C m
  let S := ((tl0 ++ tl2).filter fun c => decide (patWith mA c ∈ allPats)).toArray
  let keys := S.map key
  let idx := mkIdx keys
  let permsH := mats.map fun M => permOf S idx (fun x => vm x M)
  let permZ := permOf S idx (fun x => vm x C.Z)
  return { keys := keys, idx := idx, words := words, perms := permsH.push permZ
           nxtA := toMin keys permsH, nxtB := toMin keys (permsH.push permZ) }

/-- The word and the number of rotations along a path of the second structure. -/
def pathB (t : T1) : Nat → Nat → List Nat × Nat
  | 0, _ => ([], 0)
  | fuel + 1, i =>
    match t.nxtB[i]! with
    | none => ([], 0)
    | some (k, j) =>
      let r := pathB t fuel j
      if k < t.words.size then (t.words[k]! ++ r.1, r.2) else (r.1, (r.2 + 1) % 5)

/-- The word along a path of the first structure. -/
def pathA (t : T1) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, i =>
    match t.nxtA[i]! with
    | none => []
    | some (k, j) => t.words[k]! ++ pathA t fuel j

/-- The witnesses of a vector: a word fixing `m` to a smaller vector, and one with a rotation. -/
def lookT1 (t : T1) (c : List Int) : List (List Nat × Nat) :=
  match t.idx[key c]? with
  | none => []
  | some i =>
    let nH := t.words.size
    let kc := t.keys[i]!
    -- one Schreier word, then `r` rotations
    let step := fun (h r : Nat) =>
      let j := (List.range r).foldl (fun a _ => t.perms[nH]![a]!) (t.perms[h]![i]!)
      decide (t.keys[j]! < kc)
    let a : List (List Nat × Nat) :=
      match t.nxtA[i]! with
      | none => []
      | some _ =>
        match (List.range nH).find? fun h => step h 0 with
        | some h => [(t.words[h]!, 0)]
        | none => [(pathA t t.keys.size i, 0)]
    let b : List (List Nat × Nat) :=
      match t.nxtB[i]! with
      | none => []
      | some _ =>
        match ((List.range nH).flatMap fun h => (List.range 5).map fun r => (h, r)).find? fun p =>
            step p.1 p.2 with
        | some p => [(t.words[p.1]!, p.2)]
        | none => [pathB t t.keys.size i]
    a ++ b

/-- The second table: one lazily built `T1` per orbit minimum. -/
structure W1 where
  f : List Int → List Int → List (List Nat × Nat)

def mkW1 (C : Cls) (tl0 tl2 : List (List Int)) (w0 : W0) : W1 :=
  let tabs : List (Int × Thunk T1) := (List.range w0.V.size).filterMap fun i =>
    match w0.nxt[i]! with
    | none => some (w0.keys[i]!, Thunk.mk fun _ => mkT1 C tl0 tl2 w0 i)
    | some _ => none
  { f := fun m c =>
      match tabs.find? fun p => p.1 == key m with
      | none => []
      | some p => lookT1 p.2.get c }

/-- The first three entries of `pat5 C x x` (equal to `selfPat C x`). -/
def selfPat3 (C : Cls) (x : List Int) : List Int :=
  [0, 1, 2].map fun d => dot (vm x (C.A.getD d [])) x

/-- Both type lists in one pass over the vectors of norm at most 8: `(typeList C 0, typeList C 2)`. -/
def typeLists (C : Cls) : List (List Int) × List (List Int) :=
  (all8 C).foldr (fun x acc =>
    let p := selfPat3 C x
    if p ∈ allowedSelf 0 then (x :: acc.1, acc.2)
    else if p ∈ allowedSelf 2 then (acc.1, x :: acc.2) else acc) ([], [])

/-- **The precomputed data of a class** (type lists, checked generators, witness tables). -/
def pre (C : Cls) : Pre :=
  let tls := typeLists C
  let w0 := mkW0 C tls.1
  let w1 := mkW1 C tls.1 tls.2 w0
  { tl := fun q => if q = 0 then tls.1 else tls.2
    aut := (gensAll C).map (autB C), wit0 := w0.f, wit1 := w1.f }

/-- The 17 × 17 block of the census matrix number `c` (`SRG88K.omP5`). -/
def Qof (c : Nat) : Fin 17 → Fin 17 → Nat := fun t t' =>
  ((SRG88K.omP5.getD c []).getD (3 + t) []).getD (3 + t') 0

end SRG88O5O11.ConfSearch
