import SRG88O5O11.ConfSearchWit
import SRG88O5O11.ConfSearchData.Class1
import SRG88O5O11.ConfSearchData.Class2
import SRG88O5O11.ConfSearchData.Class3
import SRG88O5O11.ConfSearchData.Class4
import SRG88O5O11.ConfSearchData.Class5
import SRG88O5O11.ConfSearchData.Class6
import SRG88O5O11.ConfSearchData.Class7
import SRG88K.Data.OrbitMatrices

/-!
The emitter of the configuration search (compiled, no Mathlib): `lake build emitconfsearch && .lake/build/bin/emitconfsearch MODE …`.

* `info C`: the sizes of the type lists of class `C`, the checked generators and the list `R0` of the
  representatives of `v₀` (one JSON line).
* `search C M V OUTDIR [J …]`: for class `C`, census matrix `M` (0..137, or a range `A-B` for `A, …, B − 1`; the
  tables of the class are built once per run) and `v₀` = number `V` of `R0`: the
  candidate lists, the orbit `t1`, the list `R1`, and for every `m1` in `R1` (or only the numbers `J …`) the
  instance `inst C Q (pre C) m m1`, printed in the OPB format (the text `SRG88K.opb`, by the shared printer of `GraphCert/PB`) to
  `OUTDIR/cC_mM_vV_sJ.opb`.  An instance with a constraint that fails by its bounds (`SRG88K.boundsBad`: an orbit
  without candidates) is not written; it is reported as trivial.  One JSON line per instance and one per search.
-/

open SRG88O5O11.ConfSearch SRG88K

def clsOf : Nat → Option Cls
  | 1 => some cls1 | 2 => some cls2 | 3 => some cls3 | 4 => some cls4
  | 5 => some cls5 | 6 => some cls6 | 7 => some cls7 | _ => none

/-- Writes `SRG88K.opb n cs` (the text `GraphCert.PB.serializeWith n (toPB cs)`) to a file, line by line. -/
def writeOpb (path : String) (n : Nat) (cs : List PBC) : IO Unit :=
  IO.FS.withFile path .write fun h => do
    let L := toPB cs
    h.putStrLn (GraphCert.PB.headerOf n L)
    for c in L do
      h.putStrLn (GraphCert.PB.constraintText c)

def vecStr (x : List Int) : String := "[" ++ ",".intercalate (x.map toString) ++ "]"

def say (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  match args with
  | ["info", cls] =>
    let some C := clsOf cls.toNat! | IO.println "unknown class"
    let t0 ← IO.monoMsNow
    let P := pre C
    let n0 := (P.tl 0).length
    let n2 := (P.tl 2).length
    let t1 ← IO.monoMsNow
    let R := R0 C (Qof 0) P
    say ("{\"class\": " ++ cls ++ ", \"tl0\": " ++ toString n0 ++ ", \"tl2\": " ++ toString n2 ++
      ", \"aut\": " ++ toString (P.aut.map fun b => if b then 1 else 0) ++ ", \"r0\": " ++ toString R.length ++
      ", \"reps\": [" ++ ", ".intercalate (R.map vecStr) ++ "], \"ms_lists\": " ++ toString (t1 - t0) ++
      ", \"ms_r0\": " ++ toString ((← IO.monoMsNow) - t1) ++ "}")
  | "search" :: cls :: mat :: v :: out :: js =>
    let some C := clsOf cls.toNat! | IO.println "unknown class"
    let verbose := (← IO.getEnv "S5_TIMES").isSome
    let tm {α : Type} (name : String) (f : Unit → α) : IO α := do
      let t0 ← IO.monoMsNow
      let a ← IO.lazyPure f
      if verbose then say ("  " ++ name ++ ": " ++ toString ((← IO.monoMsNow) - t0) ++ " ms")
      return a
    let t0 ← IO.monoMsNow
    let P ← tm "pre" fun _ => pre C
    IO.FS.createDirAll out
    let sel := js.map String.toNat!
    -- the matrices: one number, or a range `A-B` (A, …, B − 1)
    let mats : List Nat := match mat.splitOn "-" with
      | [a, b] => (List.range (b.toNat! - a.toNat!)).map (· + a.toNat!)
      | _ => [mat.toNat!]
    let tsetup ← IO.monoMsNow
    for M in mats do
      let ts ← IO.monoMsNow
      let Q := Qof M
      let tag := "c" ++ cls ++ "_m" ++ toString M ++ "_v" ++ v
      let R ← tm "R0" fun _ => R0 C Q P
      let some m := R[v.toNat!]?
        | say ("{\"search\": \"" ++ tag ++ "\", \"r0\": " ++ toString R.length ++ ", \"no_such_v0\": true}")
      let cT ← tm "cT" fun _ => cTof C Q P m
      let t := t1Of cT
      let R1l ← tm "R1" fun _ => R1From C Q P m cT
      let mut written := 0
      let mut trivial := 0
      for (m1, j) in R1l.zipIdx do
        if sel.isEmpty || sel.contains j then
          let L ← tm "free" fun _ => freeLists C Q cT m1
          let I ← tm "inst" fun _ => instL C Q L
          let n := (L.map fun p => p.2.length).sum
          if I.any boundsBad then
            trivial := trivial + 1
            say ("{\"inst\": \"" ++ tag ++ "_s" ++ toString j ++ "\", \"trivial\": true}")
          else
            let tw ← IO.monoMsNow
            writeOpb (out ++ "/" ++ tag ++ "_s" ++ toString j ++ ".opb") n I
            if verbose then say ("  write: " ++ toString ((← IO.monoMsNow) - tw) ++ " ms")
            written := written + 1
            say ("{\"inst\": \"" ++ tag ++ "_s" ++ toString j ++ "\", \"vars\": " ++ toString n ++
              ", \"constraints\": " ++ toString I.length ++ ", \"literals\": " ++
              toString (I.map fun c => c.terms.length).sum ++ "}")
      say ("{\"search\": \"" ++ tag ++ "\", \"r0\": " ++ toString R.length ++ ", \"v0\": " ++ vecStr m ++
        ", \"t1\": " ++ toString t ++ ", \"candidates\": " ++ toString (cT.map fun p => p.2.length) ++
        ", \"cand_t1\": " ++ toString (candOf cT t).length ++ ", \"r1\": " ++ toString R1l.length ++
        ", \"written\": " ++ toString written ++ ", \"trivial\": " ++ toString trivial ++
        ", \"ms_setup\": " ++ toString (tsetup - t0) ++ ", \"ms\": " ++ toString ((← IO.monoMsNow) - ts) ++ "}")
  | _ => IO.println "usage: emitconfsearch info C | emitconfsearch search C M V OUTDIR [J ...]"
