import SRG88O5O11.ConfSearchCore

/-!
# The configuration search: finite facts about block patterns

`rot L r` is the pattern after replacing `v_t` by `ζ^r v_t` (`b(x, ζ^d ζ^r y)` is entry `d + r`).
* `allowed_rot`: the allowed pair patterns are closed under rotation;
* `exists_rot_min`: every allowed pattern of a block of size 1 to 4 has a rotation in normal form;
* `allowedMin_sub`: normal forms are allowed;
* `allowed_zero`: blocks of size 0 and 5 have the zero pattern.
-/

namespace SRG88O5O11.ConfSearch

/-- The rotated pattern. -/
def rot (L : List Int) (r : Nat) : List Int := (List.range 5).map fun d => L.getD ((d + r) % 5) 0

theorem allowed_rot : ∀ q < 6, ∀ L ∈ allowed q, ∀ r < 5, rot L r ∈ allowed q := by decide

theorem exists_rot_min : ∀ q < 6, ∀ L ∈ allowed q, ∃ r < 5, rot L r ∈ allowedMin q := by decide

theorem allowedMin_sub : ∀ q < 6, ∀ L ∈ allowedMin q, L ∈ allowed q := by decide

theorem allowed_zero : allowed 0 = [[0, 0, 0, 0, 0]] ∧ allowed 5 = [[0, 0, 0, 0, 0]] ∧
    allowedMin 0 = [[0, 0, 0, 0, 0]] ∧ allowedMin 5 = [[0, 0, 0, 0, 0]] := by decide

theorem rot_zero (r : Nat) : rot [0, 0, 0, 0, 0] r = [0, 0, 0, 0, 0] := by
  unfold rot
  have : ∀ d, ([0, 0, 0, 0, 0] : List Int).getD ((d + r) % 5) 0 = 0 := by
    intro d
    have h := Nat.mod_lt (d + r) (show 5 > 0 by decide)
    generalize (d + r) % 5 = k at h ⊢
    match k, h with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  simp only [this]
  rfl

end SRG88O5O11.ConfSearch
