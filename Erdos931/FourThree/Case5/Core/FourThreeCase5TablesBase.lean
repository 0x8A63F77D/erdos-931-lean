module
public import Mathlib.Data.Nat.Choose.Basic
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case5LookupBlock : List (List Int) → ℕ → List Int
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => case5LookupBlock xs n

def case5RawContraction (i r m : ℕ) (g : Case5Group) : ℤ :=
  g.entries.foldl (fun acc e =>
    let a := e.1
    let q := a.v / 2
    acc + if r ≤ a.u ∧ q ≤ m ∧ q ≤ 6 then
      e.2 * (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^q *
        (Nat.choose (6 - q) (m - q) : ℤ)
    else 0) 0

def case5RawBlock (i r m : ℕ) : List ℤ :=
  case5Groups.map (fun g =>
    case5RawContraction i r m g +
    if g.s = 6 ∧ g.t = 0 then
      if r ≤ 24 ∧ 0 ≤ m ∧ 0 ≤ 6 then
        case5TopCoeff * (Nat.choose 24 r : ℤ) * (i : ℤ)^(24 - r) * 4^0 *
          (Nat.choose (6 - 0) (m - 0) : ℤ)
      else 0
    else 0)

def case5BlockIndex (i r m : ℕ) : ℕ :=
  if i = 1 then r * 7 + m else 77 + r * 7 + m

def case5BlockParam (bi : ℕ) : ℕ × ℕ × ℕ :=
  if bi < 77 then (1, bi / 7, bi % 7) else (3, (bi - 77) / 7, (bi - 77) % 7)

end Conjectures.Erdos.P931.FourThree
