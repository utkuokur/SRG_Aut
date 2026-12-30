/-!
# The computations which the kernel runs

Every definition evaluated by `decide +kernel` in the checks of the case split, without Mathlib, so that the check
files load quickly.  What they mean is proved in `Masks.lean`, `CodeMasks.lean`, `PackedPerm.lean` and
`Checks.lean`.
-/

namespace KovalSRG69.Octads

local notation "ℕ" => Nat

/-- The number of the bits `0, …, 23` which are set. -/
def pop24 (m : ℕ) : ℕ := ((List.range 24).filter fun i => m.testBit i).length

/-- The masks of the generator rows `row 0, …, row 11`. -/
def rowMasks : List ℕ :=
  [16769025, 12103682, 7434244, 14864392, 12955664, 9138208, 1503296, 3002496, 6000896, 11997696, 7222272,
    14440448]

def rowMask (i : ℕ) : ℕ := rowMasks.getD i 0

/-- Twelve parity checks. -/
def inCodeB (m : ℕ) : Bool := (List.range 12).all fun i => pop24 (m &&& rowMask i) % 2 == 0

/-- The xor of the rows `i < k` whose bit is set in `msg`. -/
def xorSpanAux (msg : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => xorSpanAux msg k ^^^ (if msg.testBit k then rowMask k else 0)

/-- The codeword with message `msg`. -/
def xorSpan (msg : ℕ) : ℕ := xorSpanAux msg 12

/-- The image of `i` under the packed permutation `n`. -/
def pget (n i : ℕ) : ℕ := (n >>> (5 * i)) % 32

/-- The packed permutation `n` maps `0, …, 23` injectively into `0, …, 23`. -/
def validP (n : ℕ) : Bool :=
  ((List.range 24).all fun i => pget n i < 24) && ((List.range 24).map (pget n)).Nodup

/-- Move the bits `0, …, k-1` of `m`. -/
def pmaskAux (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pmaskAux n m k ||| (if m.testBit k then 1 <<< pget n k else 0)

/-- The action of a packed permutation on masks. -/
def pmask (n m : ℕ) : ℕ := pmaskAux n m 24

/-- `n` maps the generator rows into the code. -/
def preservesP (n : ℕ) : Bool := (List.range 12).all fun i => inCodeB (pmask n (rowMask i))

/-- A generator: a valid packed permutation preserving the code. -/
def genOK (n : ℕ) : Bool := validP n && preservesP n

/-- Apply the generators of the word `w` (the last one first). -/
def wordMask (gens w : List ℕ) (m : ℕ) : ℕ := w.foldr (fun g acc => pmask (gens.getD g 0) acc) m

/-- Every letter of the word is a generator. -/
def wordOK (gens w : List ℕ) : Bool := w.all fun g => genOK (gens.getD g 0)

/-- The `k` base-`2^w` digits of `n`. -/
def digits (w : ℕ) (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => (n % 2 ^ w) :: digits w (n / 2 ^ w) k

/-- A packed list of `k` masks. -/
def masks (k n : ℕ) : List ℕ := digits 24 n k

/-- The letters of a packed word (at most 16). -/
def decodeWordAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n % 64 = 0 then [] else (n % 64 - 1) :: decodeWordAux f (n / 64)

def decodeWord (n : ℕ) : List ℕ := decodeWordAux 16 n

/-- Both sides of the bisections given by `L`. -/
def sides (b₀ : ℕ) (L : List ℕ) : List ℕ := L ++ L.map fun a => b₀ ^^^ a

/-- The letters are indices of generators. -/
def inRange (gens w : List ℕ) : Bool := w.all fun g => g < gens.length

/-- The word sends the octad `o` to `B₀`. -/
def checkLvl0 (gens : List ℕ) (b₀ o : ℕ) (w : List ℕ) : Bool := inRange gens w && wordMask gens w o == b₀

/-- The word sends the bisections of `L` into those of `R`. -/
def checkSet (gens : List ℕ) (b₀ : ℕ) (R L w : List ℕ) : Bool :=
  inRange gens w && (L.all fun a => (sides b₀ R).contains (wordMask gens w a)) && (sides b₀ L).Nodup &&
    (sides b₀ R).Nodup

/-- The word sends the tetrads of `o` into `R`. -/
def checkOrient (gens : List ℕ) (R o w : List ℕ) : Bool :=
  inRange gens w && o.all fun a => R.contains (wordMask gens w a)

/-- A stabilizer generator: preserves the code and fixes `B₀`. -/
def stabGenOK (b₀ n : ℕ) : Bool := genOK n && pmask n b₀ == b₀

/-- A translation: preserves the code and fixes every point of `B₀`. -/
def transOK (b₀ n : ℕ) : Bool := genOK n && (List.range 24).all fun i => !(b₀.testBit i) || pget n i == i

end KovalSRG69.Octads
