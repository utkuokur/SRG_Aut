import KovalSRG69.Det8.HostLemmas
import KovalSRG69.Catalogue.Checks
import KovalSRG69.Catalogue.Exact

/-!
# The hosts of one catalogue row, checked by the kernel

The certificates of the hosts of a row (`HostsData`, written by `tools/g8/hosts/emit_hosts.py`) and the checks
which `decide +kernel` evaluates: `HostsData.staticB` (the certificates themselves) and `HostsData.recB` (one pass
over the vectors of norm `≤ 3`, the records of the verified enumeration of `Catalogue/`).  All vectors are lists of
integers, coordinates in the basis of the row; `D.gram` is the Gram matrix `G`; next to a vector `y` we store
`G y` (checked), so an inner product with a record is one plain dot product (`dotN`).  A record is decoded by
`decodeF` (digits of the packed value); lookups go through the candidates and roots of the record's chunk, found by
a key (the packed value modulo `keyP`; only a filter, the vectors are compared).

* **Candidates** (Lemma 7.4): `z₀` is orthogonal to the roots and units `kill`, so the record `±z₀` is one of
  `cands` (listed per chunk, `candsC`).
* **Representatives** (Kovaľ: one root `t` per component, the Weyl group moves any root there): the roots
  `order`, the first `m` the representatives, every later one moved to an earlier one by a reflection in one of
  `gens` (`parent`); every root record and its negative are in `order` (positions per chunk, `rootsC`).
* **Hosts**: for each representative a certificate `HostCert`: a unit of `K`, a host rank vector, or per candidate
  a characteristic vector (Corollary 3.3), a pool rank vector, or "survives".

`rowHostsOK`: for a lattice `ℤⁿ` with the form `G` and the complete list of its short vectors, every host with
`u = 2z` at a root `t` gives a host at a representative `c` with `z` a surviving candidate of `c`
(`HostsData.survivors`).  With no survivors: no configuration in any host of the row.  `complete_of_enum`: the
records of the enumeration of a row are such a complete list.
-/

namespace KovalSRG69.Det8.Host

open Finset Matrix
open KovalSRG69.Catalogue (Q Bf dotN dotN_eq lsum_eq lget RowData bad)

/-! ### Lists as vectors -/

/-- A list of integers as a vector (zero outside). -/
def toVec (n : ℕ) (l : List ℤ) : Fin n → ℤ := fun i => l.getD i 0

/-- `G y` for the Gram matrix given by its rows. -/
def gmul (n : ℕ) (gram : List (List ℤ)) (y : List ℤ) : List ℤ :=
  (List.range n).map fun i => dotN n (gram.getD i []) y

/-- `−x`. -/
def negL (x : List ℤ) : List ℤ := x.map fun a => -a

/-- The reflection `r − (r · h) g` (with `h = G g`). -/
def reflL (n : ℕ) (r g h : List ℤ) : List ℤ := (List.range n).map fun i => r.getD i 0 - dotN n r h * g.getD i 0

/-- Some coordinate below `n` is nonzero. -/
def nonzeroB (n : ℕ) (y : List ℤ) : Bool := (List.range n).any fun i => decide (y.getD i 0 ≠ 0)

variable {n : ℕ}

theorem dotN_sum (u w : List ℤ) : dotN n u w = ∑ i : Fin n, u.getD i 0 * w.getD i 0 := by
  rw [dotN_eq, lsum_eq, ← Fin.sum_univ_eq_sum_range (fun a => u.getD a 0 * w.getD a 0)]

theorem getD_range_map {α : Type*} (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem toVec_neg (x : List ℤ) : toVec n (negL x) = -toVec n x := by
  funext i
  simp only [toVec, negL, List.getD_eq_getElem?_getD, List.getElem?_map, Pi.neg_apply]
  cases x[(i : ℕ)]? <;> simp

/-- The inner product of the Gram matrix from a list of rows. -/
theorem dotN_gmul (gram : List (List ℤ)) (G : Matrix (Fin n) (Fin n) ℤ) (hG : ∀ i j : Fin n, G i j = lget gram i j)
    (x y : List ℤ) : dotN n x (gmul n gram y) = Bf G (toVec n x) (toVec n y) := by
  rw [dotN_sum]
  simp only [Bf, dotProduct, Matrix.mulVec, toVec]
  refine sum_congr rfl fun i _ => ?_
  rw [gmul, getD_range_map _ _ i.2, dotN_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [hG]; rfl

theorem toVec_reflL (gram : List (List ℤ)) (G : Matrix (Fin n) (Fin n) ℤ)
    (hG : ∀ i j : Fin n, G i j = lget gram i j) (r g : List ℤ) :
    toVec n (reflL n r g (gmul n gram g)) = reflZ G (toVec n g) (toVec n r) := by
  funext i
  simp only [toVec, reflL, reflZ, getD_range_map _ _ i.2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    dotN_gmul gram G hG]

theorem nonzeroB_spec {y : List ℤ} (h : nonzeroB n y = true) : toVec n y ≠ 0 := by
  simp only [nonzeroB, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨i, hi, hne⟩ := h
  intro h0
  exact hne (by have := congrFun h0 ⟨i, hi⟩; simpa [toVec] using this)

/-! ### Complete lists of short vectors -/

/-- `vs` lists every nonzero integer vector of norm `≤ c` up to sign, with its norm. -/
def Complete (G : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) (vs : List (ℕ × List ℤ)) : Prop :=
  ∀ x : Fin n → ℤ, x ≠ 0 → Q G x ≤ c → ∃ p ∈ vs, (x = toVec n p.2 ∨ x = -toVec n p.2) ∧ (p.1 : ℤ) = Q G x

theorem Complete.mono {G : Matrix (Fin n) (Fin n) ℤ} {c c' : ℤ} {vs : List (ℕ × List ℤ)} (h : Complete G c' vs)
    (hc : c ≤ c') : Complete G c vs := fun x hx0 hxc => h x hx0 (hxc.trans hc)

/-- The vector of a packed record: the digits in base `MOD`, minus `OFF` (plain recursion for the kernel). -/
def decodeF (MOD OFF : ℕ) : ℕ → ℕ → List ℤ :=
  Nat.rec (motive := fun _ => ℕ → List ℤ) (fun _ => [])
    (fun _ ih X => Int.subNatNat (Nat.mod X MOD) OFF :: ih (Nat.div X MOD))

theorem getD_decodeF (MOD OFF : ℕ) : ∀ k X j, j < k →
    (decodeF MOD OFF k X).getD j 0 = ((X / MOD ^ j % MOD : ℕ) : ℤ) - OFF := by
  intro k
  induction k with
  | zero => intro X j hj; omega
  | succ k ih =>
    intro X j hj
    rcases j with _ | j
    · show (Int.subNatNat (X % MOD) OFF :: decodeF MOD OFF k (X / MOD)).getD 0 0 = _
      simp [Int.subNatNat_eq_coe]
    · show (Int.subNatNat (X % MOD) OFF :: decodeF MOD OFF k (X / MOD)).getD (j + 1) 0 = _
      rw [List.getD_cons_succ, ih (X / MOD) j (by omega), Nat.div_div_eq_div_mul, pow_succ, mul_comm (MOD ^ j)]

theorem toVec_decodeF (R : RowData) (r : ℕ × ℕ) : toVec R.n (decodeF (2 ^ R.F) R.OFF R.n r.1) = R.decode (r, true) := by
  funext i
  simp only [toVec, getD_decodeF _ _ _ _ _ i.2, RowData.decode, RowData.packOf, ite_true, RowData.vecOf,
    Catalogue.Setup.unpack, ← pow_mul]
  rfl

/-- The facts of `EnumOK` from the checks of the front (`enumB`, as in the row files) and of the chunks. -/
theorem enumOK_of (R : RowData) {front : List (ℕ × ℕ)} (he : R.enumB front = true)
    (hfront : R.toSetup.front R.fuel R.k0 R.E0 = front)
    (hbad : ∀ st ∈ front, bad ∉ R.toSetup.chunk R.fuel R.k0 st) : R.EnumOK := by
  simp only [RowData.enumB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := he
  refine ⟨h1, h2, h3, ?_, ?_, h4⟩
  · rw [hfront]; intro hb; exact h5 bad hb rfl
  · rw [hfront]; exact hbad

/-- **The records of the enumeration are complete**: every nonzero `v` with `vᵀ G v ≤ c` is `±` the vector of a
record, and the record carries its norm. -/
theorem complete_of_enum (R : RowData) (hs : R.StaticOK) (he : R.EnumOK) {front : List (ℕ × ℕ)}
    (hfront : R.toSetup.front R.fuel R.k0 R.E0 = front) :
    Complete R.G R.c ((R.allRecs front).map fun r => (r.2, decodeF (2 ^ R.F) R.OFF R.n r.1)) := by
  intro v hv0 hvc
  obtain ⟨r, hr, s, x, hin, hpack, hvec, hq⟩ := RowData.cover hs he v hv0 hvc
  rw [hfront] at hr
  refine ⟨(r.2, decodeF (2 ^ R.F) R.OFF R.n r.1), List.mem_map.2 ⟨r, hr, rfl⟩, ?_, hq⟩
  have hdec : R.decode (r, s) = v := by
    rw [← hvec]
    funext a
    simp only [RowData.decode, hpack, RowData.vecOf]
    exact Catalogue.Setup.unpack_packFrom (S := R.toSetup) he.digits x hin a a.2
  obtain ⟨x', hin', -, h1, -⟩ := RowData.rec_genuine hs he hfront r hr
  have ht := RowData.decode_true he x' hin' r h1
  have hf := RowData.decode_false he x' hin' r h1
  simp only [toVec_decodeF, ht]
  cases s
  · right; rw [← hdec, hf]
  · left; rw [← hdec, ht]

/-! ### The certificates of the hosts of a row -/

/-- The certificate of a candidate `z` at a host. -/
inductive CandCert where
  /-- a characteristic vector (Corollary 3.3): the entry `k` of `HostsData.duals` -/
  | dual (k : ℕ)
  /-- a rank vector `y` of the pool, with `G y` -/
  | rank (y hy : List ℤ)
  /-- the pool survives the screens -/
  | survive

/-- The certificate of a host. -/
inductive HostCert where
  /-- a unit of `K = U ∩ t^⊥` -/
  | unit (e : List ℤ)
  /-- a vector `y ≠ 0` orthogonal to `t` and to every norm-3 vector of `K`, with `G y` -/
  | hostrank (y hy : List ℤ)
  /-- per candidate `(z, G z, certificate)`, in the order of the candidates of the row, and the rank certificates
  `(G z, y, G y)` among them (`rankOf`, the record passes run through these only) -/
  | cands (cs : List (List ℤ × List ℤ × CandCert)) (rk : List (List ℤ × List ℤ × List ℤ))

/-- The certificates of the hosts of one row. -/
structure HostsData where
  n : ℕ
  gram : List (List ℤ)
  /-- roots and units (norm 1 or 2) spanning the span of all roots and units -/
  kill : List (List ℤ)
  /-- `G r` for `r ∈ kill` -/
  killD : List (List ℤ)
  /-- the records of norm 3 orthogonal to `kill`, per chunk of the enumeration, with keys to find them fast -/
  candsC : List (List (ℕ × List ℤ))
  /-- the reflections: simple roots -/
  gens : List (List ℤ)
  /-- `G g` for `g ∈ gens` -/
  gensD : List (List ℤ)
  /-- all roots, both signs; the first `m` are the representatives -/
  order : List (List ℤ)
  /-- per chunk, for each record `x` of norm 2: its key and the positions of `x` and `−x` in `order` -/
  rootsC : List (List (ℕ × ℕ × ℕ))
  m : ℕ
  /-- for `order[m + i]`: `(a, j)` with `s_{gens[a]}(order[m + i]) = order[j]`, `j < m + i` -/
  parent : List (ℕ × ℕ)
  /-- per representative `c < m`: `G t` and the certificate of the host `t = order[c]` -/
  hosts : List (List ℤ × HostCert)
  /-- the characteristic vectors `y` of the certificates, with `G y` -/
  duals : List (List ℤ × List ℤ)

namespace HostsData

variable (D : HostsData)

/-- The candidates. -/
def cands : List (List ℤ) := D.candsC.flatten.map (·.2)

/-- The check of a candidate certificate (`hz = G z`, `ht = G t`). -/
def candB (hz ht : List ℤ) : CandCert → Bool
  | .dual k => decide (k < D.duals.length) && decide (2 * dotN D.n (D.duals.getD k ([], [])).1
      (D.duals.getD k ([], [])).2 - dotN D.n (D.duals.getD k ([], [])).1 ht ^ 2 +
      7 * dotN D.n (D.duals.getD k ([], [])).1 hz ^ 2 < 23 * |dotN D.n (D.duals.getD k ([], [])).1 hz|)
  | .rank y hy => decide (hy = gmul D.n D.gram y) && nonzeroB D.n y && decide (dotN D.n y ht = 0)
  | .survive => true

/-- The rank certificates `(G z, y, G y)` among the candidate certificates. -/
def rankOf (cs : List (List ℤ × List ℤ × CandCert)) : List (List ℤ × List ℤ × List ℤ) :=
  cs.filterMap fun q => match q.2.2 with
    | .rank y hy => some (q.2.1, y, hy)
    | _ => none

/-- The check of a host certificate (`ht = G t`). -/
def hostB (ht : List ℤ) : HostCert → Bool
  | .unit e => decide (dotN D.n e (gmul D.n D.gram e) = 1) && decide (dotN D.n e ht = 0)
  | .hostrank y hy => decide (hy = gmul D.n D.gram y) && nonzeroB D.n y && decide (dotN D.n y ht = 0)
  | .cands cs rk => decide (rk = rankOf cs) && decide (cs.map (·.1) = D.cands) &&
      cs.all fun q => decide (q.2.1 = gmul D.n D.gram q.1) && D.candB q.2.1 ht q.2.2

/-- The checks of the data of a row except the hosts (no records). -/
def coreB : Bool :=
  decide (D.killD = D.kill.map (gmul D.n D.gram)) && decide (D.gensD = D.gens.map (gmul D.n D.gram)) &&
  D.kill.all (fun r => decide (dotN D.n r (gmul D.n D.gram r) = 1 ∨ dotN D.n r (gmul D.n D.gram r) = 2)) &&
  D.gens.all (fun g => decide (dotN D.n g (gmul D.n D.gram g) = 2)) &&
  decide (D.m + D.parent.length = D.order.length) && decide (D.hosts.length = D.m) &&
  ((List.range D.parent.length).all fun i => decide ((D.parent.getD i (0, 0)).2 < D.m + i) &&
    decide ((D.parent.getD i (0, 0)).1 < D.gens.length) &&
    decide (D.order.getD (D.parent.getD i (0, 0)).2 [] = reflL D.n (D.order.getD (D.m + i) [])
      (D.gens.getD (D.parent.getD i (0, 0)).1 []) (D.gensD.getD (D.parent.getD i (0, 0)).1 []))) &&
  D.duals.all fun q => decide (q.2 = gmul D.n D.gram q.1) &&
    (List.range D.n).all fun i => decide (2 ∣ q.2.getD i 0 - lget D.gram i i)

/-- The checks of the host of the representative `c` (no records). -/
def hostOK (c : ℕ) : Bool :=
  decide ((D.hosts.getD c ([], .cands [] [])).1 = gmul D.n D.gram (D.order.getD c [])) &&
    decide (dotN D.n (D.order.getD c []) (D.hosts.getD c ([], .cands [] [])).1 = 2) &&
    D.hostB (D.hosts.getD c ([], .cands [] [])).1 (D.hosts.getD c ([], .cands [] [])).2

/-- The checks of the certificates (no records). -/
def staticB : Bool := D.coreB && (List.range D.m).all D.hostOK

/-- `staticB` from the checks of its parts (one kernel check per host in a row file). -/
theorem staticB_of (hc : D.coreB = true) (hh : ∀ c < D.m, D.hostOK c = true) : D.staticB = true := by
  simp only [staticB, hc, Bool.true_and, List.all_eq_true, List.mem_range]
  exact hh

/-- The pass condition of a record `x` of norm 3 for a host (`ht = G t`). -/
def passB (ht x : List ℤ) : HostCert → Bool
  | .unit _ => true
  | .hostrank _ hy => decide (dotN D.n x ht ≠ 0) || decide (dotN D.n x hy = 0)
  | .cands _ rk => rk.isEmpty || decide (dotN D.n x ht ≠ 0) || rk.all fun q =>
      (decide (dotN D.n x q.1 ≠ -1) || decide (dotN D.n x q.2.2 + dotN D.n q.2.1 q.1 = 0)) &&
      (decide (dotN D.n x q.1 ≠ 1) || decide (-dotN D.n x q.2.2 + dotN D.n q.2.1 q.1 = 0))

/-- The keys of the lookups are the packed values modulo the prime `2⁶¹ − 1`: stored literals then differ in their
lowest 64 bits (by which the kernel hashes number literals). -/
def keyP : ℕ := 2305843009213693951

/-- The checks of one record `(norm, vector)` with the packed value `X` (only a key for the lookups), with the
candidates `cs` and the root positions `rs` of its chunk: candidates, roots, and the passes of the hosts. -/
def recB (cs : List (ℕ × List ℤ)) (rs : List (ℕ × ℕ × ℕ)) (X : ℕ) (p : ℕ × List ℤ) : Bool :=
  (decide (p.1 ≠ 3) || D.killD.any (fun h => decide (dotN D.n p.2 h ≠ 0)) ||
    cs.any (fun c => Nat.beq c.1 (Nat.mod X keyP) && decide (c.2 = p.2))) &&
  (decide (p.1 ≠ 2) || rs.any (fun c => Nat.beq c.1 (Nat.mod X keyP) && decide (c.2.1 < D.order.length) &&
    decide (c.2.2 < D.order.length) && decide (D.order.getD c.2.1 [] = p.2) &&
    decide (D.order.getD c.2.2 [] = negL p.2))) &&
  (decide (p.1 ≠ 3) || D.hosts.all fun h => D.passB h.1 p.2 h.2)

/-- The surviving pairs `(c, z)` of a representative `c` and a candidate `z`. -/
def survivors : List (ℕ × List ℤ) :=
  (List.range D.m).flatMap fun c => match (D.hosts.getD c ([], .cands [] [])).2 with
    | .cands cs _ => (cs.filter fun q => match q.2.2 with
        | .survive => true
        | _ => false).map fun q => (c, q.1)
    | _ => []

end HostsData

/-! ### Soundness -/

theorem mem_flatten_of_getD {α : Type*} (l : List (List α)) (j : ℕ) {a : α} (h : a ∈ l.getD j []) :
    a ∈ l.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hj : l[j]? with
  | none => rw [hj] at h; simp at h
  | some b =>
    rw [hj] at h
    exact List.mem_flatten.2 ⟨b, List.mem_of_getElem? hj, h⟩

theorem cands_of_getD (D : HostsData) (j : ℕ) : ∀ c ∈ D.candsC.getD j [], c.2 ∈ D.cands := fun c hc =>
  List.mem_map.2 ⟨c, mem_flatten_of_getD _ j hc, rfl⟩

section Sound

variable {V : Type*} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} [DecidableRel Γ.Adj]

/-- The root of `order` at position `c`, as a vector. -/
def HostsData.rep (D : HostsData) (c : ℕ) : Fin D.n → ℤ := toVec D.n (D.order.getD c [])

theorem mem_of_complete {G : Matrix (Fin n) (Fin n) ℤ} {vs : List (ℕ × List ℤ)} (hvs : Complete G 3 vs)
    {x : Fin n → ℤ} {q : ℤ} (hq : Q G x = q) (hq0 : q ≠ 0) (hq3 : q ≤ 3) :
    ∃ p ∈ vs, (x = toVec n p.2 ∨ x = -toVec n p.2) ∧ p.1 = q := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hq0 (by rw [← hq]; simp [Q])
  obtain ⟨p, hp, hx, hp1⟩ := hvs x hx0 (by rw [hq]; exact hq3)
  exact ⟨p, hp, hx, by rw [hp1, hq]⟩

/-- From `x = ±y`: `⟨x, a⟩ = 0 ↔ ⟨y, a⟩ = 0`. -/
theorem Bf_pm_zero {G : Matrix (Fin n) (Fin n) ℤ} {x y : Fin n → ℤ} (h : x = y ∨ x = -y) (a : Fin n → ℤ) :
    Bf G x a = 0 ↔ Bf G y a = 0 := by
  rcases h with rfl | rfl
  · rfl
  · rw [Bf_neg_left, neg_eq_zero]

/-- **The certificate of one host.**  With `t = tl` of norm 2 and `ht = G t`: a host with `u = 2z` at `t`, `z`
a candidate of the row, is excluded by the certificate unless the certificate says that `z` survives. -/
theorem host_sound (D : HostsData) (hn : D.n = 25) (G : Matrix (Fin D.n) (Fin D.n) ℤ)
    (hG : ∀ i j : Fin D.n, G i j = lget D.gram i j) {vs : List (ℕ × List ℤ)} (hvs : Complete G 3 vs)
    (hduals : ∀ q ∈ D.duals, q.2 = gmul D.n D.gram q.1 ∧ ∀ i < D.n, 2 ∣ q.2.getD i 0 - lget D.gram i i)
    {tl ht : List ℤ} (hht : ht = gmul D.n D.gram tl) (hQt : Q G (toVec D.n tl) = 2) {cert : HostCert}
    (hcert : D.hostB ht cert = true) (hpass : ∀ p ∈ vs, p.1 = 3 → D.passB ht p.2 cert = true)
    {v : V → Fin D.n → ℚ} {zl : List ℤ} (H : HalfHost (formG G) Γ v (latZ D.n) (ofInt (toVec D.n zl)))
    (hzl : zl ∈ D.cands) (htv : ∀ k, formG G (v k) (ofInt (toVec D.n tl)) = 0) :
    ∃ cs rk, cert = .cands cs rk ∧ ∃ q ∈ cs, q.1 = zl ∧ q.2.2 = .survive := by
  have hdot := dotN_gmul D.gram G hG
  have hsymm := HalfHostZ.Bf_comm H
  have hdt : ∀ x, dotN D.n x ht = Bf G (toVec D.n x) (toVec D.n tl) := fun x => by rw [hht, hdot]
  cases cert with
  | unit e =>
    simp only [HostsData.hostB, Bool.and_eq_true, decide_eq_true_eq] at hcert
    obtain ⟨h1, h2⟩ := hcert
    rw [hdot] at h1
    rw [hdt] at h2
    exact (false_of_unit H hn hQt htv h1 h2).elim
  | hostrank y hy =>
    simp only [HostsData.hostB, Bool.and_eq_true, decide_eq_true_eq] at hcert
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcert
    rw [hdt] at h3
    refine (false_of_hostrank H hn hQt htv (nonzeroB_spec h2) h3 fun x hx hxt => ?_).elim
    obtain ⟨p, hp, hxp, hp1⟩ := mem_of_complete hvs hx (by norm_num) (by norm_num)
    have hps := hpass p hp (by exact_mod_cast hp1)
    simp only [HostsData.passB, Bool.or_eq_true, decide_eq_true_eq] at hps
    rw [hdt, h1, hdot] at hps
    rcases hps with h | h
    · exact absurd ((Bf_pm_zero hxp _).1 hxt) h
    · rw [hsymm]; exact (Bf_pm_zero hxp _).2 h
  | cands cs rk =>
    simp only [HostsData.hostB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
    obtain ⟨⟨hrk, hmap⟩, hcs⟩ := hcert
    obtain ⟨q, hq, hq1⟩ : ∃ q ∈ cs, q.1 = zl := by
      rw [← hmap] at hzl
      obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hzl
      exact ⟨q, hq, hq1⟩
    obtain ⟨hzD, hqc⟩ := hcs q hq
    obtain ⟨zq, hz, cq⟩ := q
    simp only at hq1 hzD hqc
    subst hq1
    cases cq with
    | dual k =>
      simp only [HostsData.candB, Bool.and_eq_true, decide_eq_true_eq] at hqc
      obtain ⟨hk, h2⟩ := hqc
      have hmem : D.duals.getD k ([], []) ∈ D.duals := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
      obtain ⟨hyD, hpar⟩ := hduals _ hmem
      set y := (D.duals.getD k ([], [])).1
      rw [hyD] at h2
      simp only [hzD, hdot, hdt] at h2
      have hchar : ∀ i, 2 ∣ (G *ᵥ toVec D.n y) i - G i i := by
        intro i
        have := hpar i i.2
        rw [hyD, gmul, getD_range_map _ _ i.2] at this
        rw [hG]
        convert this using 2
        simp only [Matrix.mulVec, dotProduct, toVec, dotN_sum]
        exact sum_congr rfl fun j _ => by rw [hG]; rfl
      exact (false_of_char H hQt htv rfl hchar h2).elim
    | rank y hy =>
      simp only [HostsData.candB, Bool.and_eq_true, decide_eq_true_eq] at hqc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hqc
      rw [hdt] at h3
      refine (false_of_pool_rank H hn hQt htv rfl (nonzeroB_spec h2) h3 fun pv hp4 hp2 hp0 => ?_).elim
      -- `w = pv − z` has norm 3, is orthogonal to `t`, and pairs `−1` with `z`
      set z₀ := toVec D.n zq
      have hz3 : Q G z₀ = 3 := HalfHostZ.Q_z H rfl
      have hzt : Bf G z₀ (toVec D.n tl) = 0 := by
        rw [hsymm]; exact HalfHostZ.zperp_int H rfl _ (Or.inr hQt)
      have hw3 : Q G (pv - z₀) = 3 := by
        rw [Q_eq_Bf] at hp4 hz3 ⊢
        rw [Bf_sub_left, Bf_sub_right, Bf_sub_right, hsymm z₀ pv]
        omega
      have hwt : Bf G (pv - z₀) (toVec D.n tl) = 0 := by rw [Bf_sub_left, hp0, hzt, sub_zero]
      have hwz : Bf G (pv - z₀) z₀ = -1 := by
        rw [Bf_sub_left, hp2, ← Q_eq_Bf, hz3]; norm_num
      obtain ⟨p, hp, hxp, hp1⟩ := mem_of_complete hvs hw3 (by norm_num) (by norm_num)
      have hps := hpass p hp (by exact_mod_cast hp1)
      have hmrk : (hz, y, hy) ∈ rk := by
        rw [hrk, HostsData.rankOf, List.mem_filterMap]
        exact ⟨(zq, hz, .rank y hy), hq, rfl⟩
      simp only [HostsData.passB, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at hps
      rcases hps with (h | h) | h
      · rw [h] at hmrk; simp at hmrk
      · rw [hdt] at h
        exact absurd ((Bf_pm_zero hxp _).1 hwt) h
      · have hr := h (hz, y, hy) hmrk
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
        simp only [hzD, h1, hdot] at hr
        obtain ⟨hr1, hr2⟩ := hr
        have hpv : pv = (pv - z₀) + z₀ := by abel
        rw [hpv, Bf_add_right, hsymm (toVec D.n y) (pv - z₀)]
        rcases hxp with hx | hx
        · rw [hx] at hwz ⊢
          rcases hr1 with h' | h'
          · exact absurd hwz h'
          · exact h'
        · rw [hx] at hwz ⊢
          rw [Bf_neg_left] at hwz
          rw [Bf_neg_left]
          rcases hr2 with h' | h'
          · exact absurd (neg_inj.1 hwz) h'
          · exact h'
    | survive => exact ⟨cs, rk, rfl, (zq, hz, .survive), hq, rfl, rfl⟩

/-- **The checks of a row give the theorem of its hosts.**  `G` is the Gram matrix of the rows `D.gram`, `vs` a
complete list of the short vectors of `ℤⁿ` (`complete_of_enum`) passing `recB`.  A host with `u = 2z` at any root
`t` gives one at a representative `c` with `z` a surviving candidate of `c`. -/
theorem rowHostsOK (D : HostsData) (hn : D.n = 25) (G : Matrix (Fin D.n) (Fin D.n) ℤ)
    (hG : ∀ i j : Fin D.n, G i j = lget D.gram i j) {vs : List (ℕ × List ℤ)} (hvs : Complete G 3 vs)
    (hst : D.staticB = true)
    (hrec : ∀ p ∈ vs, ∃ cs : List (ℕ × List ℤ), (∀ c ∈ cs, c.2 ∈ D.cands) ∧ ∃ rs X, D.recB cs rs X p = true)
    {v : V → Fin D.n → ℚ} {z : Fin D.n → ℚ} {t : Fin D.n → ℤ} (H : HalfHost (formG G) Γ v (latZ D.n) z)
    (ht : Q G t = 2) (htv : ∀ k, formG G (v k) (ofInt t) = 0) :
    ∃ p ∈ D.survivors, ∃ v' : V → Fin D.n → ℚ, HalfHost (formG G) Γ v' (latZ D.n) (ofInt (toVec D.n p.2)) ∧
      ∀ k, formG G (v' k) (ofInt (D.rep p.1)) = 0 := by
  have hdot := dotN_gmul D.gram G hG
  simp only [HostsData.staticB, HostsData.coreB, HostsData.hostOK, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hst
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hkD, hgD⟩, hkill⟩, hgens⟩, hlen⟩, hhl⟩, hpar⟩, hdu⟩, hhosts⟩ := hst
  -- Step 1: move `t` to a representative
  have hgensQ : ∀ g ∈ D.gens.map (toVec D.n), Q G g = 2 := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    have := hgens g' hg'
    rwa [hdot] at this
  set P : (Fin D.n → ℤ) → Prop := fun r => ∃ (v' : V → Fin D.n → ℚ) (z' : Fin D.n → ℚ),
    HalfHost (formG G) Γ v' (latZ D.n) z' ∧ ∀ k, formG G (v' k) (ofInt r) = 0 with hPdef
  have hP : ∀ g ∈ D.gens.map (toVec D.n), ∀ r, P r → P (reflZ G g r) := by
    rintro g hg r ⟨v', z', H', h'⟩
    obtain ⟨H'', h''⟩ := HalfHost.refl H' (hgensQ g hg) h'
    exact ⟨_, _, H'', h''⟩
  have hstep : ∀ i (hi : i < (D.order.map (toVec D.n)).length), D.m ≤ i →
      ∃ g ∈ D.gens.map (toVec D.n), ∃ j, ∃ hj : j < i,
        (D.order.map (toVec D.n))[j]'(hj.trans hi) = reflZ G g (D.order.map (toVec D.n))[i] := by
    intro i hi hmi
    obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hmi
    have hi' : i' < D.parent.length := by simp at hi; omega
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpar i' hi'
    refine ⟨toVec D.n (D.gens.getD (D.parent.getD i' (0, 0)).1 []), ?_, (D.parent.getD i' (0, 0)).2, h1, ?_⟩
    · refine List.mem_map.2 ⟨_, ?_, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      exact List.getElem_mem _
    · have hgd : D.gensD.getD (D.parent.getD i' (0, 0)).1 [] =
          gmul D.n D.gram (D.gens.getD (D.parent.getD i' (0, 0)).1 []) := by
        rw [hgD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD (l := D.gens),
          List.getElem?_eq_getElem h2]
        rfl
      rw [hgd] at h3
      have h3' := congrArg (toVec D.n) h3
      rw [toVec_reflL D.gram G hG] at h3'
      have hj' : (D.parent.getD i' (0, 0)).2 < D.order.length := by simp at hi; omega
      have hi'' : D.m + i' < D.order.length := by simpa using hi
      simp only [List.getElem_map]
      rw [← List.getD_eq_getElem D.order [] hj', ← List.getD_eq_getElem D.order [] hi'']
      exact h3'
  have hall : ∀ r, Q G r = 2 → r ∈ D.order.map (toVec D.n) := by
    intro r hr
    obtain ⟨p, hp, hx, hp1⟩ := mem_of_complete hvs hr (by norm_num) (by norm_num)
    obtain ⟨cs, -, rs, X, h⟩ := hrec p hp
    simp only [HostsData.recB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨-, h2 | ⟨c, -, ⟨⟨⟨-, hl1⟩, hl2⟩, he1⟩, he2⟩⟩, -⟩ := h
    · exact absurd (by exact_mod_cast hp1) h2
    · have hm1 : p.2 ∈ D.order := by
        rw [← he1, List.getD_eq_getElem _ _ hl1]; exact List.getElem_mem _
      have hm2 : negL p.2 ∈ D.order := by
        rw [← he2, List.getD_eq_getElem _ _ hl2]; exact List.getElem_mem _
      rcases hx with rfl | rfl
      · exact List.mem_map.2 ⟨_, hm1, rfl⟩
      · exact List.mem_map.2 ⟨_, hm2, toVec_neg _⟩
  obtain ⟨c, hc, hcm, v₁, z₁, H₁, h₁⟩ :=
    orbit_rep (G := G) (D.gens.map (toVec D.n)) (D.order.map (toVec D.n)) D.m P hP hstep hall t ht ⟨v, z, H, htv⟩
  have hc' : c < D.order.length := by simpa using hc
  have hrep : (D.order.map (toVec D.n))[c] = D.rep c := by
    simp [HostsData.rep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc']
  rw [hrep] at h₁
  obtain ⟨⟨hhD, hhQ⟩, hhB⟩ := hhosts c hcm
  have hQc : Q G (D.rep c) = 2 := by
    rw [hhD, hdot] at hhQ
    exact hhQ
  -- Step 2: `z₁ = ±` a candidate
  obtain ⟨⟨z₀, hz₀⟩, -⟩ := HalfHostZ.exists_int H₁
  obtain ⟨p, hp, hzp, hp1⟩ := mem_of_complete hvs (HalfHostZ.Q_z H₁ hz₀) (by norm_num) (by norm_num)
  have hpc : p.2 ∈ D.cands := by
    obtain ⟨cs, hcs, rs, X, h⟩ := hrec p hp
    simp only [HostsData.recB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨(h1 | ⟨hD, hDm, hDne⟩) | ⟨c1, hc1, -, hc1e⟩, -⟩, -⟩ := h
    · exact absurd (by exact_mod_cast hp1) h1
    · exfalso
      rw [hkD] at hDm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hDm
      rw [hdot] at hDne
      have hrQ := hkill r hr
      rw [hdot] at hrQ
      have h0 : Bf G (toVec D.n r) z₀ = 0 := HalfHostZ.zperp_int H₁ hz₀ _ hrQ
      rw [HalfHostZ.Bf_comm H₁] at h0
      exact hDne ((Bf_pm_zero hzp _).1 h0)
    · rw [← hc1e]; exact hcs c1 hc1
  -- Step 3: normalize the sign of `z`
  obtain ⟨v₂, H₂, h₂⟩ : ∃ v₂ : V → Fin D.n → ℚ, HalfHost (formG G) Γ v₂ (latZ D.n) (ofInt (toVec D.n p.2)) ∧
      ∀ k, formG G (v₂ k) (ofInt (D.rep c)) = 0 := by
    rcases hzp with h | h
    · exact ⟨v₁, by rw [← h, hz₀]; exact H₁, h₁⟩
    · refine ⟨fun k => -v₁ k, ?_, fun k => by rw [map_neg, LinearMap.neg_apply, h₁ k, neg_zero]⟩
      have := HalfHost.neg H₁
      rwa [← hz₀, h, ofInt_neg, neg_neg] at this
  -- Step 4: the certificate of the host
  have hpass : ∀ p ∈ vs, p.1 = 3 →
      D.passB (D.hosts.getD c ([], .cands [] [])).1 p.2 (D.hosts.getD c ([], .cands [] [])).2 = true := by
    intro p' hp' hp'1
    obtain ⟨cs, -, rs, X, h⟩ := hrec p' hp'
    simp only [HostsData.recB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨-, h3 | h3⟩ := h
    · exact absurd hp'1 h3
    · have hcl : c < D.hosts.length := by omega
      exact h3 _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcl]; exact List.getElem_mem _)
  obtain ⟨cs, rk, hcs, q, hq, hq1, hq2⟩ := host_sound D hn G hG hvs hdu hhD hQc hhB hpass H₂ hpc h₂
  refine ⟨(c, p.2), ?_, v₂, H₂, h₂⟩
  simp only [HostsData.survivors, List.mem_flatMap, List.mem_range]
  refine ⟨c, hcm, ?_⟩
  rw [hcs]
  simp only [List.mem_map, List.mem_filter]
  exact ⟨q, ⟨hq, by rw [hq2]⟩, by rw [hq1]⟩

end Sound

end KovalSRG69.Det8.Host
