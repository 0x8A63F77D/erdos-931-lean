module
public import Mathlib.Data.Nat.Choose.Basic
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case7LookupBlock : List (List Int) → ℕ → List Int
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => case7LookupBlock xs n

def case7RawContraction (i r m : ℕ) (g : Case7Group) : ℤ :=
  g.entries.foldl (fun acc e =>
    let a := e.1
    let q := a.v / 2
    acc + if r ≤ a.u ∧ q ≤ m ∧ q ≤ 5 then
      e.2 * (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^q *
        (Nat.choose (5 - q) (m - q) : ℤ)
    else 0) 0

def case7RawBlock (i r m : ℕ) : List ℤ :=
  case7Groups.map (fun g =>
    case7RawContraction i r m g +
    if g.s = 6 ∧ g.t = 0 then
      if r ≤ 24 ∧ 0 ≤ m ∧ 0 ≤ 5 then
        case7TopCoeff * (Nat.choose 24 r : ℤ) * (i : ℤ)^(24 - r) * 4^0 *
          (Nat.choose (5 - 0) (m - 0) : ℤ)
      else 0
    else 0)

def case7BlockIndex (i r m : ℕ) : ℕ :=
  if i = 1 then r * 6 + m else 72 + r * 6 + m

def case7BlockParam (bi : ℕ) : ℕ × ℕ × ℕ :=
  if bi < 72 then (1, bi / 6, bi % 6) else (3, (bi - 72) / 6, (bi - 72) % 6)

end Conjectures.Erdos.P931.FourThree
