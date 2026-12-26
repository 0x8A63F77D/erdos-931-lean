module
public import Mathlib.Data.Nat.Choose.Basic
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case4LookupBlock : List (List Int) → ℕ → List Int
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, n + 1 => case4LookupBlock xs n

def case4RawContraction (i r m : ℕ) (g : Case4Group) : ℤ :=
  g.entries.foldl (fun acc e =>
    let a := e.1
    let q := a.v / 2
    acc + if r ≤ a.u ∧ q ≤ m ∧ q ≤ 5 then
      e.2 * (Nat.choose a.u r : ℤ) * (i : ℤ)^(a.u - r) * 4^q *
        (Nat.choose (5 - q) (m - q) : ℤ)
    else 0) 0

def case4RawBlock (i r m : ℕ) : List ℤ :=
  case4Groups.map (fun g =>
    case4RawContraction i r m g +
    if g.s = 7 ∧ g.t = 0 then
      if r ≤ 23 ∧ 0 ≤ m ∧ 0 ≤ 5 then
        case4TopCoeff * (Nat.choose 23 r : ℤ) * (i : ℤ)^(23 - r) * 4^0 *
          (Nat.choose (5 - 0) (m - 0) : ℤ)
      else 0
    else 0)

def case4BlockIndex (i r m : ℕ) : ℕ :=
  if i = 1 then r * 6 + m else 72 + r * 6 + m

def case4BlockParam (bi : ℕ) : ℕ × ℕ × ℕ :=
  if bi < 72 then (1, bi / 6, bi % 6) else (3, (bi - 72) / 6, (bi - 72) % 6)

end Conjectures.Erdos.P931.FourThree
